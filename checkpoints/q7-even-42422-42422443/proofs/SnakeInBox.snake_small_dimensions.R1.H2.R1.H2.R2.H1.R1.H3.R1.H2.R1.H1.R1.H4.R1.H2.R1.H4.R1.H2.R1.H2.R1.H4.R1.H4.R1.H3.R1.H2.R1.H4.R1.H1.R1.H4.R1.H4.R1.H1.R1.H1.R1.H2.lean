import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 828743699055018004) (lf 90117)) (node (lf 10805813401) (lf 1080983770423492698) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1117012562409111596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1044928579018416170) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 3441023) (lf 93464662720548) (lf 13624500363)) (node (lf 61026049810471) (lf 8855256889685120040976) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650887) (lf 8855446061760190873654) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 115455097012306) (lf 16712114409) (lf 16712114409))) (node (node (lf 1243008891927830546) (lf 878301993364799516) (lf 6936804527508742930474) (lf 1243008891927830546)) (node (lf 101717107957927) (lf 8264961083723387158552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 122608834625599) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 828753594659684360) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 119859855130714) (lf 8707746009480191049784) (lf 8043618171440365453450)) (node (lf 1135011022429913244) (lf 1080949679992602652) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846266603) (lf 882810540257738772) (lf 16846266603) (lf 16846266603)) (node (lf 3473695) (lf 666609713080860684) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3440993) (lf 8560054943508725055508) (lf 1335443)) (node (lf 1315106069726666786) (lf 5756068777307456864272) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 131405532717199) (lf 1116988373153087534) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 1004418177973239864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246853) (lf 89619861700624) (lf 101161244229668) (lf 10537246853)) (node (lf 1974447) (lf 8043744265628499492880) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 1008919572671742016) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 134155384815708) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 882798991627550762) (lf 10537312389)) (node (lf 101717107974297) (lf 9150512885654113337368) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315693605) (lf 107764957872136) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 97862709297160) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 7748515319844572790844) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429734148749317144620) (lf 105014500835364) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326251) (lf 945832893064970252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 7231970434992514236436) (lf 13221666949)) (node (lf 1515687) (lf 8043483056850111528976) (lf 1515687) (lf 1515687)) (node (lf 7584096273) (lf 131953475846208) (lf 7584096273) (lf 7584096273)) (node (lf 8121147479) (lf 945863680263340100) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 1044943972181000228) (lf 11745222791)) (node (lf 133602810945683) (lf 8043483061248158040088) (lf 133602810945683) (lf 133602810945683)) (node (lf 1567320846489067610) (lf 8043744299713359953998) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852565098911132447113276) (lf 891789696731021320) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 119857706909740) (lf 9003074050948594499626) (lf 14429642887)) (node (lf 103916399648939) (lf 98966515843100) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798631) (lf 129755190755336) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 945859281344233480) (lf 3293443) (lf 3293443))) (node (node (lf 516129) (lf 113260637044800) (lf 8560181070686570725444) (lf 516129)) (node (lf 5839118407) (lf 837769590141796396) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 12818546724) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 6936777489418304241676) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 1044916484390486036) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 810743600102359056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728661) (lf 1135039059573309552) (lf 1728661) (lf 1728661)) (node (lf 70926621122617) (lf 1044943978019749958) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3422773267) (lf 107212584779800) (lf 6936741474914936373286) (lf 3422773267)) (node (lf 134702859493557) (lf 810743600639229976) (lf 134702859493557) (lf 134702859493557)) (node (lf 17248821409) (lf 9150566962934502342742) (lf 17248821409) (lf 17248821409)) (node (lf 1056887) (lf 1044916484389896200) (lf 1056887) (lf 1056887))) (node (node (lf 828750302635278484) (lf 927837191689322542) (lf 945853784457363506) (lf 828750302635278484)) (node (lf 35738222026797) (lf 981883685282988060) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044900) (lf 1004413776973873164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227925) (lf 1098987168514752520) (lf 3227925) (lf 3227925))) (node (node (lf 1564823) (lf 981897979403911246) (lf 8707908146763358076998) (lf 1564823)) (node (lf 860229) (lf 123151745286188) (lf 860229) (lf 860229)) (node (lf 132507192107241) (lf 945860936248999974) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195205) (lf 882782498953134092) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 945837291111481364) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 1135026965952036954) (lf 15100813465) (lf 15100813465)) (node (lf 15906414733) (lf 1135030259721961516) (lf 15906414733) (lf 15906414733)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 89619861889040) (lf 846774590507466788) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 927820693310537744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 1062964968028889170) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516071190675) (lf 107212853215260) (lf 828755796099006506) (lf 99516071190675)) (node (lf 135801968418983) (lf 837753097870065688) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 81370235961352) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 828755793682972680) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 131954483036272) (lf 9002902921859335503928) (lf 18143888187405)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3162467) (lf 8560090972305744085012) (lf 872488965)) (node (lf 1368103) (lf 6862873421732043227152) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 837769598329110582) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 1099000916973879352) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 107214464483344) (lf 882808885621522468) (lf 5301739535)) (node (lf 1466419) (lf 8265123208911926280208) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 981902372551442496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1062977070374420584) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 12080930860) (lf 8560181056392919564330) (lf 1237015)) (node (lf 12416622745) (lf 9150548914451132366872) (lf 12416622745) (lf 12416622745)) (node (lf 15906709733) (lf 122608834625544) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 846777889042399240) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 9002893916859104002108) (lf 103914654638229)) (node (lf 614467) (lf 95661806960684) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 105015306240036) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 1098955282677268492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 8560136008302017871892) (lf 4764803079)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 1008919578309034062) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 122608700588100) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1098989367538040868) (lf 1187857)) (node (lf 6863008549520194945170) (lf 9297861658262689251352) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826911) (lf 9298122896727891165262) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 1062926485121237000) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13745439023113) (lf 131952334995500) (lf 8707691962986127622194) (lf 13745439023113)) (node (lf 138001394393259) (lf 963856087935975452) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638257863) (lf 134148203995144) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 1098981670956531720) (lf 3211529) (lf 3211529))) (node (node (lf 778263) (lf 119859854393408) (lf 8560199085085080240196) (lf 778263)) (node (lf 127008023044231) (lf 1008906378532012076) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194287) (lf 127550328922148) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 9002812825677532119052) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 33538124898317) (lf 98965710700560) (lf 33538124898317) (lf 33538124898317)) (node (lf 2007237) (lf 9150422830154240180278) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 1099000917913403462) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 9002812839971183280166) (lf 12013707411)) (node (lf 1098981675520925874) (lf 819754098428919832) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 942181) (lf 9298239994716249522262) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 93461307228168) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 1008913530592428078) (lf 8707908135768241799218) (lf 3959644179)) (node (lf 68723570860077) (lf 1135006072613863452) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712016101) (lf 1044940126306500620) (lf 16712016101) (lf 16712016101)) (node (lf 3375385) (lf 1062960569982205960) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8707908148962381332554) (lf 8191210140627507527822)) (node (lf 1663051) (lf 963883575726948396) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 1044957720237375526) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 8707754992490189996044) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1098959680723779604) (lf 1335429)) (node (lf 303139) (lf 1117015865977405536) (lf 303139) (lf 303139)) (node (lf 15839346828) (lf 1008905284255219758) (lf 15839346828) (lf 15839346828)) (node (lf 2007157) (lf 1062972119552196658) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605194) (lf 119857706909763) (lf 1044932977064558628) (lf 9887652997286160605194)) (node (lf 16040452267) (lf 1116971880478670864) (lf 16040452267) (lf 16040452267)) (node (lf 16711950551) (lf 1135009369000771642) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 1099000918718709842) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925139) (lf 981870486713819164) (lf 7231970447087142141994) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 981868287690801176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 14965571592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 909820588183601160) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 138551552802940) (lf 8707809059874974351416) (lf 51131384569877)) (node (lf 1564859) (lf 8265123215508996046876) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 81370236551188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326245) (lf 9002677717688710758412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 7231952420594004721684) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8264825971336519286800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 925775) (lf 1116992775226589238) (lf 925775) (lf 925775)) (node (lf 136905641205941) (lf 1044957721713770556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723143) (lf 107212047908880) (lf 1044938474622779428) (lf 5301723143)) (node (lf 11289920815357227327522) (lf 9150593946049359642640) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 999919527894007962) (lf 1080983764853276736) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 1099008066416705644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 100060054863916) (lf 9002920928561263624234) (lf 5838921751)) (node (lf 1531963) (lf 9150566928849641881624) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 122609640030216) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 945857082320945160) (lf 17248952545) (lf 17248952545))) (node (node (lf 720662262378037388) (lf 963872585778118714) (lf 8560235109484052758588) (lf 720662262378037388)) (node (lf 1663171) (lf 102266661453868) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 103360468844580) (lf 16175177957) (lf 16175177957)) (node (lf 3162419) (lf 8560036924712169029644) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 882786896999645204) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 837748699420786704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309215443) (lf 1080981570393604182) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 1062957277017636932) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 89620398571544) (lf 127550328897572) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 83567179038744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 8855446074954330406990) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 801722100888010760) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345598984) (lf 136352529055788) (lf 9002857882564526833714) (lf 10330428900450345598984)) (node (lf 138001260109979) (lf 1116978477548273692) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 122604942032908) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 1044942872669356040) (lf 3260685) (lf 3260685))) (node (node (lf 1319055) (lf 131952334995520) (lf 8707908145663846449220) (lf 1319055)) (node (lf 1035945575395639430) (lf 102258876825644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 129757338239012) (lf 16040911023) (lf 16040911023)) (node (lf 3375425) (lf 828739303424589836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 891803990382395428) (lf 9597722763)) (node (lf 59927477723173) (lf 1008905282241953808) (lf 59927477723173) (lf 59927477723173)) (node (lf 134154513055892) (lf 1080963973643763766) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554793) (lf 122609103241290) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 1499191) (lf 981883685014552600) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 9298239996915272777818) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 107756703219720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 7305757431078695960632) (lf 10537361547)) (node (lf 68723839311901) (lf 9297978754052024352796) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 1098955282677751820) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 1062964968028782600) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 1008923975214694486) (lf 8707908153360427843666) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 1117005965339246636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 860288695306485802) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 9002956940865608237068) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 8707610881700160389140) (lf 1335431)) (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 8264961095818015064110) (lf 5302214727) (lf 5302214727)) (node (lf 1675407239156768882) (lf 1004410481391730744) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9731940491) (lf 734170311808974864) (lf 882806686598234148) (lf 9731940491)) (node (lf 96218744414351) (lf 8265069165716397735952) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843353) (lf 8855446063959214129210) (lf 1843353) (lf 1843353)) (node (lf 16980599027) (lf 129755190755420) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 8707709972986590625834) (lf 99516071190661)) (node (lf 66524816023607) (lf 1134990677303099416) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 122607492284424) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 1062942977795899400) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 927841589735833654) (lf 1098979471933538360) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 9150593952646429409308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930605) (lf 1062972117538930708) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326247) (lf 846753699786424332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 828743701471100948) (lf 4630683653)) (node (lf 15503581351) (lf 702640709660016656) (lf 15503581351) (lf 15503581351)) (node (lf 7583948817) (lf 1135009372759359546) (lf 7583948817) (lf 7583948817)) (node (lf 16980549813) (lf 1004411581708681284) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745239183) (lf 981874338628845584) (lf 1044942872669356068) (lf 11745239183)) (node (lf 100617462112403) (lf 9298275985030361579536) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057755) (lf 1135030259721961536) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 801717702841434120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 4496818220) (lf 1062942977796309034) (lf 14429659287)) (node (lf 67623924949035) (lf 9298167903037351002136) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449944167) (lf 14966030344) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 1098979471933243400) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413179532) (lf 1080966176089964602) (lf 9003056046445689634876) (lf 846764701413179532)) (node (lf 1876165) (lf 123157382692908) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 122608834625572) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 7231889365801174908940) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 8560199058696801173524) (lf 13356032135)) (node (lf 837765199679471754) (lf 1008885487811002384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 1080987067951743072) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 1098986069003329604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 107214464548888) (lf 1099005860212703268) (lf 1812111379)) (node (lf 103915996995733) (lf 1008889885857513496) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827023) (lf 9298239990318203011150) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910140) (lf 891794094777597960) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 101715631349909) (lf 819750800632234030) (lf 8560181060790966075442) (lf 101715631349909)) (node (lf 9224227824150620029082) (lf 8264925057125391384604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 860290892316508172) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 945864778902454280) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 136352529055808) (lf 8560235114981610897478) (lf 1269903)) (node (lf 4765294601) (lf 1135009369000722476) (lf 4765294601) (lf 4765294601)) (node (lf 7584211053) (lf 860285396503117862) (lf 7584211053) (lf 7584211053)) (node (lf 3506497) (lf 7231970430594467725324) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 846770192460890148) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 819734301314039824) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12618104422856248573974) (lf 9150512902146787754038) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 1062972121162809418) (lf 16712130745) (lf 16712130745))) (node (node (lf 15944596496403) (lf 878297595318222876) (lf 6936777505910978658346) (lf 15944596496403)) (node (lf 30239992635415) (lf 1135006072345427992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 9298276029010826690656) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 6174310408) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 113261778591822) (lf 8707709980683172020280) (lf 14698111123)) (node (lf 139100906021021) (lf 9150422815860589019164) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449960523) (lf 860278798225293332) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 134148203970568) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 1135024766928781398) (lf 1099005860212703324) (lf 6509830169)) (node (lf 13893197963) (lf 1080981565829988396) (lf 13893197963) (lf 13893197963)) (node (lf 8255332403) (lf 882810541734133802) (lf 8255332403) (lf 8255332403)) (node (lf 3227987) (lf 8707908114877520871436) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 846758097832935444) (lf 155653)) (node (lf 10805813393) (lf 1117012565295038554) (lf 10805813393) (lf 10805813393)) (node (lf 15906463941) (lf 1135026961187029036) (lf 15906463941) (lf 15906463941)) (node (lf 16443662515) (lf 1044957720505810986) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 1044928579017981988) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 9150404794865009737744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430036119) (lf 9150593966940080570422) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 122609640112210) (lf 16712114361) (lf 16712114361))) (node (node (lf 1243006692703223812) (lf 837759151358033948) (lf 7231952432688632627242) (lf 1243006692703223812)) (node (lf 101717107957911) (lf 8855256894083166552088) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 105012755791880) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 945847186716147720) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 123157383241824) (lf 9002893914660080746552) (lf 1286173)) (node (lf 138551150198940) (lf 1116978477548437532) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726091) (lf 882786897200971796) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 6272559594774731063308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8707628896098669903892) (lf 1597587)) (node (lf 10773348923200854310916) (lf 684626311150501904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532684431) (lf 8265105211006091182126) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 1044957721445335096) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 702640716170477700) (lf 107212047745040) (lf 1044936275599491108) (lf 702640716170477700)) (node (lf 16174669969) (lf 8265105194513416765456) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278219) (lf 1080977167783411776) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1062977062656868415) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147990677) (lf 1135014318951071772) (lf 8560172049193664806954) (lf 12147990677)) (node (lf 136901614297269) (lf 9298086838244058185752) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 107758515421192) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 1044932977064558600) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 1080963977066709046) (lf 882808887232200764) (lf 103914386186389)) (node (lf 1597507) (lf 98967723819052) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314407980) (lf 122606686879780) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375405) (lf 76971988254732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 107762072780933) (lf 3285391) (lf 7305757411287486660628) (lf 107762072780933)) (node (lf 1908903) (lf 8264843985735028801552) (lf 1908903) (lf 1908903)) (node (lf 1513271053890732048) (lf 136351522422848) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8121147447) (lf 1004418178778546244) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 1062958370958917668) (lf 13892706439)) (node (lf 102816619585683) (lf 8264843990133075312664) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567305453124927516) (lf 8265105228598277226574) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792886373586534460) (lf 945832893064773640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429905047) (lf 119859854393388) (lf 6936804531906789441586) (lf 14429905047)) (node (lf 103916399648923) (lf 819740897712635932) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 129749620613128) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 103360267517960) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 113262784528448) (lf 8707755023276515573828) (lf 778273)) (node (lf 127008023109831) (lf 100059853537324) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 6376095780) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 7748434228663000907788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1062930883168403476) (lf 1138699)) (node (lf 33538124898341) (lf 783705504295010320) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443400389) (lf 1135043457619820664) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 1044943972181205062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 927831143637172248) (lf 7453250308979743342630) (lf 5570453523)) (node (lf 134702591025301) (lf 6715398552731947221016) (lf 134702591025301) (lf 134702591025301)) (node (lf 140752589668512) (lf 9298140915524447191126) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 1062930883167813640) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 963865988708352046) (lf 8707809056576439468082) (lf 1269787)) (node (lf 35738222026781) (lf 1008905283047260188) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175145191) (lf 945832893937762316) (lf 16175145191) (lf 16175145191)) (node (lf 3277077) (lf 945866977925742600) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 1008919577168183374) (lf 9003056051943247773766) (lf 1826967)) (node (lf 565257) (lf 131948912050220) (lf 565257) (lf 565257)) (node (lf 16175194349) (lf 1004418176765280294) (lf 16175194349) (lf 16175194349)) (node (lf 3227973) (lf 8560172032700990390284) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 81370034765844) (lf 1106053)) (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 15839346884) (lf 1117024657037197356) (lf 15839346884) (lf 15839346884)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957888517) (lf 89620667195420) (lf 882803388063301668) (lf 24740957888517)) (node (lf 91277957943849737030778894) (lf 981863889644290064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843415) (lf 1008908577555349562) (lf 1843415) (lf 1843415)) (node (lf 9445854497302812360888) (lf 1062972121699680338) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876947) (lf 927831143905607708) (lf 8560118005998136262698) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 8855274908481676066840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 122605478772744) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 846770192460890120) (lf 1958111) (lf 1958111))) (node (node (lf 51129505521677) (lf 136351522775160) (lf 8560199078488010473528) (lf 51129505521677)) (node (lf 516155) (lf 8855364982673246896156) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187)) (node (lf 3227941) (lf 666609716838957068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 8707664924895688933396) (lf 1409359877)) (node (lf 30239724199943) (lf 684626312492679184) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998018190) (lf 100067638247478) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 882810542942093372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 819744752043212816) (lf 909830483788398628) (lf 3154239499)) (node (lf 32439284424723) (lf 9150566924451595370512) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410684874907) (lf 1008923970718318656) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1099005865245966440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 12080144428) (lf 8707755008982864412714) (lf 3691192343)) (node (lf 16711622837) (lf 9298122867041077215256) (lf 16711622837) (lf 16711622837)) (node (lf 16443580645) (lf 111063492804616) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 882806686598234120) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914654638221) (lf 102265520652346) (lf 8560181066288524214332) (lf 103914654638221)) (node (lf 680003) (lf 963865983540641836) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 122607492284452) (lf 16175177963) (lf 16175177963)) (node (lf 3408175) (lf 6272640659568023879692) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 8707709960891962720276) (lf 4764852231)) (node (lf 32438747504683) (lf 783705503087034384) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 1080977172347093070) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 1044942878508122180) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 1135014318145765392) (lf 115454895603748) (lf 1140957193)) (node (lf 8929061901273753084066) (lf 98966247407640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794719) (lf 8265123242996786741326) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 1098955282677071880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301641) (lf 131954482479148) (lf 9002839868166017318962) (lf 31337759301641)) (node (lf 138001394393243) (lf 981870486713892892) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257831) (lf 134155384815624) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 891820483057057800) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 123156241842240) (lf 945863680062013508) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 1080963973643681836) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 127558314950692) (lf 16040943823) (lf 16040943823)) (node (lf 3473723) (lf 6936804511016068513804) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 9003074038853966594068) (lf 5033271307)) (node (lf 59927477723179) (lf 927840488949137424) (lf 59927477723179) (lf 59927477723179)) (node (lf 1613973) (lf 927841584031465526) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 945866978798223434) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 1080971123154092056) (lf 6936804525309719674918) (lf 12013723795)) (node (lf 1098979476296319124) (lf 837768496938434584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827459) (lf 8855446081551400173658) (lf 827459) (lf 827459)) (node (lf 1007711) (lf 97859890610184) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 1080959579020197934) (lf 9003056040948131495986) (lf 3959644171)) (node (lf 68723570860061) (lf 819740898383806492) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081641) (lf 1044912086343999500) (lf 16712081641) (lf 16712081641)) (node (lf 3408153) (lf 1098989367538040840) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 1117005970372755534) (lf 9003056054142271029322) (lf 1318945)) (node (lf 12175328519692063694914) (lf 981897974504865836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952553) (lf 1098983323579875366) (lf 17248952553) (lf 17248952553)) (node (lf 3162443) (lf 8560199054298754662412) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 6789149498030877360148) (lf 1597573)) (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 1116991675312308270) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867109) (lf 1098983324385181746) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997285959254020) (lf 123158389325859) (lf 1062947375842476068) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 1134986279256588304) (lf 11745419407) (lf 11745419407)) (node (lf 15101255833) (lf 7896134307331279798330) (lf 15101255833) (lf 15101255833)) (node (lf 8255332411) (lf 127556167467100) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 7453331375972059414570) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 1008889885857677336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 122606686879752) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 945849385739436040) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 837769597188259894) (lf 9002956965054864048184) (lf 51131384569869)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 122605479362580) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 765688905285795852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 7305739396888977145876) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 8855121781696298680336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 647185) (lf 102266661503034) (lf 647185) (lf 647185)) (node (lf 16712114357) (lf 1099000917242314812) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 927831143100301328) (lf 1062952873400696868) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 9298167898639304491024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126021967331868826) (lf 1135026961187029056) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366077) (lf 666609712007053320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 102265520603180) (lf 8560235099588448108586) (lf 10268893331)) (node (lf 33539064487979) (lf 9298140881439586730008) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 6174531592) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281824) (lf 101161244229640) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 846764701413228692) (lf 981886984287633466) (lf 1044938474623041596) (lf 846764701413228692)) (node (lf 1728707) (lf 12080119852) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 107764957872164) (lf 16980517101) (lf 16980517101)) (node (lf 3195187) (lf 6567806579146423091212) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 8560172037099036901396) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 79169132527632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430134419) (lf 1008926175378800730) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1062957271447494724) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 83567380365336) (lf 129749620588580) (lf 87970662170764)) (node (lf 103916265447603) (lf 927825091356885016) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 828743699054886920) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715094462613) (lf 138549404860460) (lf 882803389674061874) (lf 101715094462613)) (node (lf 138001260044443) (lf 1134992876326191132) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 765688908842614796) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 1062957271447273480) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 131948912074816) (lf 9003056050843736145988) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1008908577555300396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 134153237332004) (lf 16040714415) (lf 16040714415)) (node (lf 3408193) (lf 8560117989505461846028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 1044926379994693668) (lf 10403029131)) (node (lf 59926403915789) (lf 1080962876280012816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 1135007169977516086) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 1044946177043005514) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161436819) (lf 89620667007004) (lf 8707745999584586399782) (lf 14161436819)) (node (lf 31339772796967) (lf 1008905282778824728) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 9298276025712291807322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 108856349065224) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 102266662314042) (lf 7748479288848530505784) (lf 12550643867)) (node (lf 68723570745373) (lf 837755296893321244) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255283307) (lf 1099000914021089292) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 1098993765584617480) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 1008923977362178134) (lf 9003056058540317540434) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1135020364117164076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 828755796300333098) (lf 7852679219) (lf 7852679219)) (node (lf 3342667) (lf 1044912086343974924) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 6789167512429386874900) (lf 1204363)) (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 7449731143) (lf 9150404811357684154414) (lf 7449731143) (lf 7449731143)) (node (lf 1675405039932162148) (lf 1004411580903374904) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537246859) (lf 878285499884830736) (lf 891813885987192868) (lf 10537246859)) (node (lf 131403384971407) (lf 8855364976076177129488) (lf 131403384971407) (lf 131403384971407)) (node (lf 2039961) (lf 9150593969139103825978) (lf 2039961) (lf 2039961)) (node (lf 16980599019) (lf 129749620613212) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876933) (lf 1080953531236483100) (lf 9002857878166480322602) (lf 10268876933)) (node (lf 66524279136281) (lf 7896134288639582126104) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258149) (lf 105015708942344) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 1098971775351734280) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 8707908139066776682552) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792429613) (lf 1098983322371915796) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162411) (lf 882782497342259212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 8560117993903508357140) (lf 4630814725)) (node (lf 12282290311) (lf 810733704497561616) (lf 12282290311) (lf 12282290311)) (node (lf 925793) (lf 113261777895488) (lf 925793) (lf 925793)) (node (lf 16443547829) (lf 909834889686761540) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 1062957271447273508) (lf 13892722831)) (node (lf 133602945179827) (lf 702645107706527768) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555816989) (lf 1117024657037197376) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 828739301008310280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 13086752812) (lf 1098971775352143914) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 9150666008041444212760) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7986815079) (lf 127556167467016) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 882808885621522440) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 1116994973108994106) (lf 9003074060844199149628) (lf 270363)) (node (lf 1613957) (lf 131953475846188) (lf 1613957) (lf 1613957)) (node (lf 7584211023) (lf 111063492804644) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 7305676342096147333132) (lf 3326259) (lf 3326259)))) (node (node (node (lf 891803995751956615) (lf 3342709) (lf 9002920916466635718676) (lf 891803995751956615)) (node (lf 1053944579064422562) (lf 1080943082922672144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1117015864970772576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1099000917779185732) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 1099008059235991588) (lf 3422724115)) (node (lf 134702859460787) (lf 1080947480969183256) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843297) (lf 9298276019115222040654) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 909808493555515400) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 837765199141748782) (lf 9002902918560800620594) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 8855220867485170778140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032807) (lf 882810539720867852) (lf 8121032807) (lf 8121032807)) (node (lf 3457297) (lf 108857825738760) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 138549404860480) (lf 9002956972751445442630) (lf 1564827)) (node (lf 860231) (lf 113254932676652) (lf 860231) (lf 860231)) (node (lf 7584194665) (lf 860290894061338662) (lf 7584194665) (lf 7584194665)) (node (lf 3522881) (lf 846753701934104588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 882798990016725028) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 7896026197850478526480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134471) (lf 8855401025763917086774) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 1098989367538212938) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 98966986522652) (lf 8560090984400371990570) (lf 15944596496389)) (node (lf 65424633258023) (lf 7600878297068635340824) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 127550328438792) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 113262785364046) (lf 9002857885863061717048) (lf 12550627467)) (node (lf 139100905971869) (lf 9297996768450533867548) (lf 139100905971869) (lf 139100905971869)) (node (lf 8255266891) (lf 1004396185324437524) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 1062977062656868360) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 1008926174237950042) (lf 1099008059235991644) (lf 4362346513)) (node (lf 15772377291) (lf 1135024762163740716) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 1004410480452206634) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 9003056020057410568204) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 882786895388770324) (lf 155655)) (node (lf 15100813469) (lf 1117012567442522202) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 1080987063388209196) (lf 13624713357) (lf 13624713357)) (node (lf 16577880275) (lf 1062954526829281322) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 3506559) (lf 1062942977795899428) (lf 1155085)) (node (lf 11142328850567594852390) (lf 9297978747454954586128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650839) (lf 9298167919530025418806) (lf 16577650839) (lf 16577650839)) (node (lf 17249018089) (lf 1044950569250971730) (lf 17249018089) (lf 17249018089))) (node (node (lf 1243008891726479364) (lf 878304192388087836) (lf 7305739408983605051434) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 9150404799263056248856) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 122604941836296) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 1098969576328445960) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 123158390014048) (lf 8560181064089500958776) (lf 15944730714125)) (node (lf 138551150149788) (lf 1134992876326354972) (lf 138551150149788) (lf 138551150149788)) (node (lf 15906726059) (lf 1004410478975811604) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 6567707499954620760076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9002776801278559600660) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 810731505474273296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 8855446057362144362542) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 1062954527768805432) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 783715955024183312) (lf 1062950674377408548) (lf 1171471)) (node (lf 1974417) (lf 9150548910053085855760) (lf 1974417) (lf 1974417)) (node (lf 67626072694859) (lf 1117005965339246656) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1062977068226936936) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925125) (lf 95668450738220) (lf 8707746001783609655338) (lf 12147925125)) (node (lf 12416639129) (lf 8043744270026546003992) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 122608700391432) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 1062947375842476040) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186381) (lf 1116999922186387510) (lf 8560172059089269456956) (lf 103914386186381)) (node (lf 565315) (lf 819750793317302316) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 105014769303588) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391789) (lf 1044912086343516172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7748479269057321205780) (lf 1105927)) (node (lf 1908921) (lf 8855139796094808195088) (lf 1908921) (lf 1908921)) (node (lf 1728595) (lf 138550545711168) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 107764958068804) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 1098987168514752548) (lf 13892968591)) (node (lf 133603213631667) (lf 8855139800492854706200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1567320846287716380) (lf 8855401038958056620110) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245805) (lf 76971988058120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7896026202252887867526) (lf 123156241842220) (lf 7748461271151486107698) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 85766202294300) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040927463) (lf 129757338238984) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 1044938474622779400) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 117660831105088) (lf 9002902928456405270596) (lf 221199)) (node (lf 118211393151111) (lf 927841584031383596) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 14966030372) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 801717705660317708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1098959680724238356) (lf 1006739467)) (node (lf 24741897609229) (lf 9150368766067990708240) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161584277) (lf 837769590544482358) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515496) (lf 1044957722384859206) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659219) (lf 927848735823216664) (lf 8560054953404329705510) (lf 10134659219)) (node (lf 134702859460757) (lf 783709902341521432) (lf 134702859460757) (lf 134702859460757)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 1098959680723648520) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 1044932977064902706) (lf 3959660571)) (node (lf 68723839311931) (lf 1080962877085319196) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016103) (lf 1004418175020449804) (lf 16712016103) (lf 16712016103)) (node (lf 3293461) (lf 111056849027080) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 1008919579315667022) (lf 1044946171204436042) (lf 1564815)) (node (lf 7046995977) (lf 136347495432236) (lf 7046995977) (lf 7046995977)) (node (lf 16175194345) (lf 105014501277734) (lf 16175194345) (lf 16175194345)) (node (lf 3260741) (lf 8707745985290935238668) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1044916484390027284) (lf 1138821)) (node (lf 1008894837687255184) (lf 1080987068958376032) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13557596300) (lf 1135039055815114796) (lf 13557596300) (lf 13557596300)) (node (lf 16309182643) (lf 122607492628530) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 95668450910254) (lf 945853783786012708) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 1008885487811166224) (lf 11745452199) (lf 11745452199)) (node (lf 2040023) (lf 1080966172667019322) (lf 2040023) (lf 2040023)) (node (lf 2056315) (lf 1098993770618060882) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626131) (lf 927848736091652124) (lf 8707691958588081111082) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 9297996766251510611992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 12818087944) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 882798990016725000) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 136352529547384) (lf 9002920936257845018680) (lf 33537050976269)) (node (lf 516151) (lf 8043744272225569259548) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 945837291984273428) (lf 16846250155) (lf 16846250155)) (node (lf 3260709) (lf 8559955859918876213260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 9002812830075578630164) (lf 2483101701)) (node (lf 56628540203047) (lf 7600743184681767469072) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 1008906384169500726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 1004410481660166204) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 837759150552727568) (lf 945859281344233508) (lf 5301723147)) (node (lf 63225878470707) (lf 9298140877041540218896) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407790235) (lf 1080981565829988416) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 1099005867393450088) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 13087703084) (lf 7748542331546732412970) (lf 5838675991)) (node (lf 16711622809) (lf 8265123213309972791320) (lf 16711622809) (lf 16711622809)) (node (lf 15638241477) (lf 122609103093768) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 891813885987192840) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 107214866481210) (lf 8707755018878469062716) (lf 103914386137229)) (node (lf 1614019) (lf 1008901980485435436) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 105015708942372) (lf 16980484331) (lf 16980484331)) (node (lf 3457327) (lf 6789149493632830849036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 9002857866071852417044) (lf 4764917767)) (node (lf 58827026571307) (lf 98965710536720) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512453668770955282) (lf 1117005969366122574) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 1044942872669577284) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 734172511369134104) (lf 1044950569250865188) (lf 10035172900632860393480)) (node (lf 8929043885775664726162) (lf 819738698689380376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778331) (lf 8855419053356566134862) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 81366276538376) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 136350381572140) (lf 846774592655032370) (lf 31337759285257)) (node (lf 102816351084699) (lf 1008892084880769052) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 1004384090159480844) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 909834881834975240) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 123158389325888) (lf 1044942872669552708) (lf 1319067)) (node (lf 963883583311200390) (lf 1116992771199516716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 129755190755364) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 7231952416195958210572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033287691) (lf 3187075) (lf 765703198936973348) (lf 5033287691)) (node (lf 59926403964941) (lf 963869285968166928) (lf 59926403964941) (lf 59926403964941)) (node (lf 2007189) (lf 981884780365217846) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 111063492952138) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 846767995585265702) (lf 14161207443)) (node (lf 1098981675319574676) (lf 98966247571480) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 876647) (lf 9150593986731289870426) (lf 876647) (lf 876647)) (node (lf 974943) (lf 101158828146696) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 1116988376039227438) (lf 9003074055346641010738) (lf 6107389979)) (node (lf 35738221912093) (lf 8264961085922410414108) (lf 35738221912093) (lf 35738221912093)) (node (lf 1117024664621465828) (lf 1044957718492545036) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424537) (lf 115454895603720) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 1135020366734786638) (lf 9003074068540780544074) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1008919572671741996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011731837160) (lf 1099000915765919782) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3244363) (lf 9002920912068589207564) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 7231871355800711905300) (lf 1138823)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 15839297676) (lf 819750793988456494) (lf 15839297676) (lf 15839297676)) (node (lf 13724936103172250681444) (lf 1099000916571226162) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652997286160605188) (lf 123156241842243) (lf 1098976173398310948) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 7896134284241535614992) (lf 16040452263) (lf 16040452263)) (node (lf 16711868569) (lf 8265105217603160948794) (lf 16711868569) (lf 16711868569)) (node (lf 8255266875) (lf 127550328922204) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 846770194608521258) (lf 99516339658901)) (node (lf 1515577) (lf 1080947480969347096) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 105014769303560) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 93464662720520) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 100066497396790) (lf 1044936275599786040) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 68726792478765) (lf 1044957719029415956) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211559) (lf 801717702841630732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 7453313349478921994260) (lf 4630618117)) (node (lf 12282355879) (lf 9150269686876188377104) (lf 12282355879) (lf 12282355879)) (node (lf 7584096335) (lf 1080966177230815290) (lf 7584096335) (lf 7584096335)) (node (lf 16980549861) (lf 891820491177246788) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 1098981670956531748) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 9150666003643397701648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126021967331803290) (lf 1080987063388209216) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 76968229961736) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893319) (lf 102259078152236) (lf 8707809052178392956970) (lf 10268893319)) (node (lf 33539064422427) (lf 8855446045267516456984) (lf 33539064422427) (lf 33539064422427)) (node (lf 1099008067021611204) (lf 12818546696) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162371) (lf 1044936275599491080) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 1008908582051905594) (lf 1062952873400959036) (lf 846764701413228684)) (node (lf 1613893) (lf 113261777895468) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 107758515421220) (lf 16980484325) (lf 16980484325)) (node (lf 3227955) (lf 6789167508031340363788) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 102816082649227) (lf 927820693310373904) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309248211) (lf 1080983769416859738) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 1062972120760156228) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 107212584615960) (lf 134148203970596) (lf 1204243)) (node (lf 101716973740181) (lf 963853888912719896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 846758097832804360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 138551552344108) (lf 8560172053591711318066) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 6715398554930970476572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 1004400582834143244) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 1098986069003108360) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 131954482479168) (lf 9003074065242245660740) (lf 1826977)) (node (lf 581701) (lf 1080966172666970156) (lf 581701) (lf 581701)) (node (lf 8855513644349823500462) (lf 134155384815652) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440961) (lf 8707691942095406694412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476770955) (lf 3416479) (lf 801734195516096548) (lf 11476770955)) (node (lf 59927477723149) (lf 1116991673299042320) (lf 59927477723149) (lf 59927477723149)) (node (lf 12617996332616565440534) (lf 8265069186607118663734) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554745) (lf 1044957722653294666) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 107212853051420) (lf 8560199068592405823526) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1080962876816883736) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892581) (lf 9150666047623862812768) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 111055640756232) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 12080930880) (lf 846777891189915704) (lf 14698127515)) (node (lf 103916399665309) (lf 8264979100320919928860) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315742795) (lf 105013292859412) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 127550328897544) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 1080981571400237142) (lf 9003074072938827055186) (lf 2214797329)) (node (lf 14698537163) (lf 981902372551442476) (lf 14698537163) (lf 14698537163)) (node (lf 7986896947) (lf 1004403883382341674) (lf 7986896947) (lf 7986896947)) (node (lf 3260753) (lf 1062926485121892364) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 6936741465019331723284) (lf 1335435)) (node (lf 1466531) (lf 1135043456478969976) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1008901980485582894) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407238955417700) (lf 909832140437930040) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 909828284765110308) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 9150512881256066826256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950489) (lf 9298276008120105762874) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 129757338239068) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147957909) (lf 1116982328255512604) (lf 7305793452179133595690) (lf 12147957909)) (node (lf 66524816023577) (lf 8265069170114444247064) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 122607894986760) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 882803388063301640) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 981891933365026870) (lf 9003074058645175894072) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 9150666010240467468316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 1098959680724262932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 891789696731217932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 8707691946493453205524) (lf 10000375941)) (node (lf 15503646887) (lf 702640711002193936) (lf 15503646887) (lf 15503646887)) (node (lf 794641) (lf 117659824472128) (lf 794641) (lf 794641)) (node (lf 9298276040563618513076) (lf 1004413780731969604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 1098986069003108388) (lf 11745222795)) (node (lf 102816485367955) (lf 6715317487938654404632) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605853) (lf 1135039055815114816) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 846753699786227720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 113260637044780) (lf 8707908131370195288106) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 9298239960631389061144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 127550328922120) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 891816085010481160) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 1135009371618508858) (lf 7453376426261984362564) (lf 270359)) (node (lf 15369543813) (lf 136351522422828) (lf 15369543813) (lf 15369543813)) (node (lf 7584210991) (lf 115461539381284) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 8560054939110678544396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795333) (lf 3252619) (lf 8560235087493820203028) (lf 1677795333)) (node (lf 1053937981793255562) (lf 1116971880478507024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728709) (lf 1135030263480287328) (lf 1728709) (lf 1728709)) (node (lf 66528440393785) (lf 1004418178912763974) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570207763) (lf 837759151089598488) (lf 6567806593440074252326) (lf 5570207763)) (node (lf 134702322573461) (lf 1116976278525018136) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321697) (lf 8265123247394833252438) (lf 6510321697) (lf 6510321697)) (node (lf 1153060609204256956) (lf 945837291111350280) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12416393365) (lf 95668450885678) (lf 8560199075189475590194) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 837768497206870044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8121032805) (lf 1004410478438940684) (lf 8121032805) (lf 8121032805)) (node (lf 3490065) (lf 1044943972181000200) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 138551552344128) (lf 1044943972181180486) (lf 1826971)) (node (lf 581641) (lf 117653516058668) (lf 581641) (lf 581641)) (node (lf 8657969261) (lf 882810541465698342) (lf 8657969261) (lf 8657969261)) (node (lf 3547567) (lf 8560136003903971360780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 891806189405683748) (lf 11476885643)) (node (lf 1433647) (lf 8043600150440423374864) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 8265123229802647207990) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 1099000918181838922) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182728842672787832836) (lf 107214464581660) (lf 8707664936990316838954) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 122606687084582) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 129749620129800) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 117660831875158) (lf 882806688208945208) (lf 14698111115)) (node (lf 103916332548252) (lf 981870486714056732) (lf 103916332548252) (lf 103916332548252)) (node (lf 7181262891) (lf 828743699524943892) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 1099005860212703240) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 1008926176385433690) (lf 9003074085033454960744) (lf 6509830161)) (node (lf 14698504331) (lf 1008926169741606956) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 122606955757610) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 765693303332306964) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 909808493555646484) (lf 155659)) (node (lf 10805780625) (lf 1135026963804553306) (lf 10805780625) (lf 10805780625)) (node (lf 15906463885) (lf 1117015860944044076) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 1062972119015325738) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957888523) (lf 3539327) (lf 828760191729549348) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 9150422809263519252496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 9150666024534118629430) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018041) (lf 1044957723190165586) (lf 17249018041) (lf 17249018041))) (node (node (lf 1243008891927830532) (lf 89620667170844) (lf 7453313361573549899818) (lf 1243008891927830532)) (node (lf 135802102669463) (lf 9297978751853001097240) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 105013292728328) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 801734195516096520) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 131953476264048) (lf 8707755016679445807160) (lf 33537051025421)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 1004411578487455764) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 6789068428839538032652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3539297) (lf 6789203541226405904404) (lf 1089541)) (node (lf 10773348923200854310916) (lf 6715299469142098378768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 9150593962542034059310) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664576181) (lf 1062972119954849848) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 98966986424336) (lf 1098979471933243428) (lf 3154255887)) (node (lf 16107552912) (lf 9298122862643030704144) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357961242) (lf 1135020364117164096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1062977062656868447) (lf 16846250171) (lf 16846250171))) (node (node (lf 6641530511650192507012) (lf 95662008287276) (lf 7453376411968333201450) (lf 6641530511650192507012)) (node (lf 16711622839) (lf 8855401009271242670104) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 108864469516296) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 1098976173398310920) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 1135007172595253302) (lf 8707746011679214305340) (lf 88521223348365)) (node (lf 581699) (lf 837765192095219756) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 122606955348004) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457325) (lf 1062926485121433612) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 846758099980615700) (lf 2617319431)) (node (lf 15570763942) (lf 9150287701274697891856) (lf 15570763942) (lf 15570763942)) (node (lf 12470512453668972421186) (lf 963883582035247182) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 107758515617860) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 1044946171204288548) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 9150287705672744402968) (lf 133602945163411) (lf 133602945163411)) (node (lf 1567320846489067548) (lf 9150548944137946316878) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067245757) (lf 1044912086343319560) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 123158389325868) (lf 828760194145517618) (lf 1253401)) (node (lf 103916399583387) (lf 927827290380140572) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577798375) (lf 134153237331976) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1062952873400696840) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 119857706909760) (lf 909834883042984004) (lf 188431)) (node (lf 127007486173319) (lf 963870381587218476) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 127556167467044) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 8560090967907697573900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 8707908119275567382548) (lf 1812045835)) (node (lf 59926403964965) (lf 819754097892048912) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443400341) (lf 8264979114614571089974) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950943288) (lf 1062972120894373958) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 981891931351760920) (lf 8707628905994274553894) (lf 10403094675)) (node (lf 846777897163571348) (lf 9150368770466037219352) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 876645) (lf 9150666042126304673878) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 91262015537160) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 1008901984982138926) (lf 1098976173398655026) (lf 6107144219)) (node (lf 33539064438813) (lf 1116991674104348700) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145189) (lf 122604942491660) (lf 16175145189) (lf 16175145189)) (node (lf 3326229) (lf 1044946171204288520) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 1080977171206242382) (lf 1098989367538188362) (lf 1826959)) (node (lf 860169) (lf 138546787123244) (lf 860169) (lf 860169)) (node (lf 16175177961) (lf 122606687322150) (lf 16175177961) (lf 16175177961)) (node (lf 3293509) (lf 8560181039900245147660) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1062930883167944724) (lf 1204357)) (node (lf 1335331) (lf 1117015863829921888) (lf 1335331) (lf 1335331)) (node (lf 129755929673868) (lf 1135043453861691436) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224480056519836713138) (lf 1044957721042681906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 113260637044803) (lf 97862709297188) (lf 9887652990688889487364)) (node (lf 11745452175) (lf 1080943082922835984) (lf 11745452175) (lf 11745452175)) (node (lf 1761433) (lf 1116994970222854202) (lf 1761433) (lf 1761433)) (node (lf 8389615707) (lf 1098993765584724050) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 9002839863767970807850) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 927825091357048856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 6375637000) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 891806189405683720) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 138550546030716) (lf 945857082992246840) (lf 51129237020685)) (node (lf 516143) (lf 8265105201110486532124) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187)) (node (lf 3309861) (lf 8707529812508821061644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 6936804515414115024916) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8043465042451602014224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 794703) (lf 1080963978207559734) (lf 794703) (lf 794703)) (node (lf 139104933028021) (lf 122608163717180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154239495) (lf 89619861864464) (lf 103360267517988) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 8855446040869469945872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126021967331868874) (lf 1008926169741606976) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926889492573) (lf 1099008059235991647) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3691175955) (lf 100066497314860) (lf 8560199070791429079082) (lf 3691175955)) (node (lf 1116994424628740248) (lf 8855419023669752184856) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443613413) (lf 115455096930312) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 909828284765110280) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 927843788759089210) (lf 8707773033276978577468) (lf 6936696433977169445004)) (node (lf 1630403) (lf 100067638165548) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 105015977410596) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 6936723446222775697420) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 7453367392674450538516) (lf 4765048839)) (node (lf 58827831894059) (lf 819734300642869264) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 1135020367875637326) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 1044957722250641476) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 878287699444989976) (lf 1098993765584617508) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 837753097467297816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778327) (lf 9298140911126400680014) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 765693303332175880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598996) (lf 136347495456812) (lf 8707709977384637136946) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1080949679992438812) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 105012755988492) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 107758314094600) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 131948912050211) (lf 1062957271447470148) (lf 1319063)) (node (lf 1035941177349128326) (lf 1135007169977434156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 129749620613156) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 7748461250260765179916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033517067) (lf 3219847) (lf 846767993437601828) (lf 5033517067)) (node (lf 33538124849165) (lf 981883684477681680) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443285653) (lf 1008906378532094006) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710125199416) (lf 111057050501194) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 1134996726496591896) (lf 8707709970787567370278) (lf 12013756563)) (node (lf 1098981675520925844) (lf 927840489486008344) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 909407) (lf 103358119837704) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 7231970454783723536440) (lf 10537361555)) (node (lf 68723839311917) (lf 9150404801462079504412) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925227) (lf 1062926485121916940) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 1044950569250865160) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 1135020368882270286) (lf 1044950569250947154) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1080977167783411756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 801734198536060970) (lf 1990771) (lf 1990771)) (node (lf 3260747) (lf 8560235083095773691916) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 8560036929110215540756) (lf 1204359)) (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 8043600166933097791534) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 882810542673657912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720907) (lf 138549404860483) (lf 846777889042399268) (lf 86321394720907)) (node (lf 16040452239) (lf 8043708236831480463376) (lf 16040452239) (lf 16040452239)) (node (lf 2040033) (lf 8265123232001670463546) (lf 2040033) (lf 2040033)) (node (lf 8255135803) (lf 127558314950748) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537345173) (lf 1008895937198424092) (lf 8560136020396645777450) (lf 10537345173)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 122606955347976) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 1044928579017981960) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 107214598045750) (lf 1062950674377703480) (lf 85837127537679366701088780)) (node (lf 70922862534689) (lf 8855446047466539712540) (lf 70922862534689) (lf 70922862534689)) (node (lf 62129722662957) (lf 1062930883168428052) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309863) (lf 828739301008506892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 7748461254658811691028) (lf 2483200005)) (node (lf 11745419399) (lf 9297843639466133225488) (lf 11745419399) (lf 11745419399)) (node (lf 6510206993) (lf 1116994974249844794) (lf 6510206993) (lf 6510206993)) (node (lf 139104664461493) (lf 891820484734795844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 891820483057057828) (lf 9731956871)) (node (lf 102816619602099) (lf 9298239956233342550032) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 1117015860944044096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 765688905285599240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282175639) (lf 10939269164) (lf 1044928579018391594) (lf 12282175639)) (node (lf 32439015923739) (lf 9150593950447406153752) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 6376095752) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1062950674377408520) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 1008913531397734458) (lf 8707908141265799938108) (lf 846763051944411276)) (node (lf 1459221259480481796) (lf 119858847760428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 122608700391460) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 6936741460621285212172) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 9002902902068126203924) (lf 13355901063)) (node (lf 129205167022219) (lf 981863889644126224) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698569875) (lf 1117012566435889242) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1098986074036666436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 1062977062656868388) (lf 1543675923)) (node (lf 134702591025331) (lf 981868287690637336) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 9150666037728258162766) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 882786895388639240) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393367) (lf 98967724777518) (lf 9002893911361545863218) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 783712101364776988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266164902) (lf 1004403881369075724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 909835981346619400) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 136350381572160) (lf 8560199086184591867974) (lf 1269911)) (node (lf 7047012421) (lf 1116994970222805036) (lf 7047012421) (lf 7047012421)) (node (lf 1974385) (lf 765703202493775910) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 9002839847275296391180) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 828755793682972708) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 1135006071808557072) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12618104422856248672278) (lf 8855364996966898057270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 1062960569982378058) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 783715955829489692) (lf 6789203553321033809962) (lf 1220629)) (node (lf 31339772698647) (lf 1116991673835913240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925349) (lf 9298240000213807661152) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 115454224138248) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 13087703104) (lf 8560136028093227171896) (lf 12550627475)) (node (lf 139100906021045) (lf 8855274910680699322396) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742763) (lf 122605478903828) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 129749620588552) (lf 3490077) (lf 3490077))) (node (node (lf 4362346521) (lf 1117010368419266646) (lf 1062977062656868444) (lf 4362346521)) (node (lf 15772278987) (lf 1008923970718318636) (lf 15772278987) (lf 15772278987)) (node (lf 8255332435) (lf 846770194809847850) (lf 8255332435) (lf 8255332435)) (node (lf 3162451) (lf 1098955282677727244) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 7453250299084138692628) (lf 1597579)) (node (lf 1315075282931302404) (lf 1135043458626453624) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113813078204559) (lf 1080959575597252654) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768868) (lf 1004413779926663224) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 945857082320945188) (lf 10537279629)) (node (lf 1433745) (lf 9298086833846011674640) (lf 1433745) (lf 1433745)) (node (lf 136354475983000) (lf 963883575726948416) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980598971) (lf 134148203995228) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626117) (lf 1116999920441557020) (lf 7453367404769078444074) (lf 99516339626117)) (node (lf 12416639157) (lf 8855364980474223640600) (lf 12416639157) (lf 12416639157)) (node (lf 7315693637) (lf 105015977410568) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 945853783786012680) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 1008906383028650038) (lf 7305793462074738245692) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 9298239962830412316700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824881924623630630956) (lf 1099000914557960212) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 909804095509135372) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 9002839851673342902292) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 925713) (lf 123157382692928) (lf 925713) (lf 925713)) (node (lf 2023543) (lf 945863686705791044) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 909835981346619428) (lf 13892706443)) (node (lf 133603213615283) (lf 702645109048705048) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057693) (lf 1135043453861691456) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 882782497342062600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 117658683621420) (lf 9003056036550084984874) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9298275989428408090648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 127558314950664) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 909830483788398600) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1135014320964337722) (lf 891820484533469252) (lf 270351)) (node (lf 1630279) (lf 138550545711148) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 122609640030244) (lf 7449960495) (lf 7449960495)) (node (lf 3424567) (lf 8707628891700623392780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 9002956945263654748180) (lf 1677860873)) (node (lf 1053944578863022218) (lf 1134986279256424464) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007251) (lf 1117024661063794800) (lf 2007251) (lf 2007251)) (node (lf 70926621122665) (lf 122608834805830) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422740499) (lf 89620398735384) (lf 6789167522324991524902) (lf 3422740499)) (node (lf 103916265447573) (lf 1134990677302935576) (lf 103916265447573) (lf 103916265447573)) (node (lf 12987084341976450695200) (lf 8855419057754612645974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 81370034634760) (lf 1056891) (lf 1056891))) (node (node (lf 12416458905) (lf 107214061174830) (lf 9002920932959310135346) (lf 12416458905)) (node (lf 1548349) (lf 98966516006940) (lf 1548349) (lf 1548349)) (node (lf 8121098345) (lf 909804096918732812) (lf 8121098345) (lf 8121098345)) (node (lf 3178773) (lf 1062958370958917640) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1062958370959097926) (lf 1237135)) (node (lf 7047012361) (lf 119852807749676) (lf 7047012361) (lf 7047012361)) (node (lf 13577380161132323242088) (lf 1004410480183771174) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 8707709956493916209164) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624369291) (lf 3408255) (lf 909820588183601188) (lf 13624369291)) (node (lf 25841409253391) (lf 8264961079325340647440) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 8855419040162426601526) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283577) (lf 115461539463250) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 9002812842170206535722) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 8043600154838469885976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 107764958093380) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 134148203511816) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 119858848358490) (lf 8560172056890246201400) (lf 14698373275)) (node (lf 138551150198964) (lf 1008892084880932892) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040960235) (lf 860288693830090772) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 1099008059235991560) (lf 3440927) (lf 3440927))) (node (node (lf 6510092321) (lf 1080983768276009050) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 1080983764853276716) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 1044940128319766570) (lf 16846332147) (lf 16846332147)) (node (lf 3342675) (lf 801722100888141844) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p36116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec37844f3905e13ca416c82d09e520ae41584f2905320a42794785906613ca3c1c83109e5072e3c181ca8f031e040e5477f8f0a072a3bdc77f03951d163bd81ca80131d1400447418e82002239ec73d00111cee39d80088e6b1cd4004422784221474113433b87160cea19ec38b06790cfe1c5833e894f13342534477899e11da23ac4cf08e911e6267847887db0ea41f643f187520fc21f5c3a907d511361d5844c89bf132c26f52e584364b9296dc1ff25b54b4e1c892d2a45b135491652c384364b0a95ac391256949e63929278a54f15f495347e18c1a1f82926c3a52499496e290925aa4ef0e2c93b527d89aa49f2914c39124510a761ca829c885b136421642598436096212ec21b04b9096e10d825a895f1354257440187621002907c21d241d109e26c8426884b1364212442b89b210aa186c39306190c461c9831086270e4c189435d87220d721abc39106ad0d561c88354847f086411f425f8436097a164c21d05910b3610e82cc88b70ecc22d43d1875e0f42244c4d709110c2e1c9830a861f0e4c18742d1843a0b42165c21d05950b3e10e82ce84c3086c13043d3875e0f4a1e7c3af079d0f2e1d783ca879b0ebc1e652eb8b8e485225bc4d5096d12ce26a84b28963135425844b589aa12d2271c4d309c54b861d792e0a557086c95541b9843a06e2927c393249d4ba6295863ca5cf0acc94a81048edb21943b6477d8efa072a403c825100d1efe43287bea5cb0a3c03c825ca5c71d9442c52e180b215541e952df843a1a7c34c82d0a5bb030405e8024a5b7132c39284dea5b31a7436b52d783e20d8c0b281988ef31f743bc52c583fe4b1296ac20702c14b4e34f8356a5a317142e18510a59f0e4c09b830a90c7219443152cd9e8a3b1c0c68ee0a5934b24965d2cb0322064c75952cb9dbe063476252c99daa3af40c78f42a58f0a3412d4c8f8dea1bf43694b79991e2e0c5bc836116a14b16265872509be49ec90852c38762163c2884c8f991e2f941b18bd6a58300f42d3435987220d6295fc1cd03ae05823d0c7cf0f414af60ea81e302c14aee168802504aa05ec1ad52b98aa6153c38742b3842e0aca95bc20102c1323e1b3836d191d4ad634f8358a4e71ca4939474b90361d2a959c727250a4a4c288857f0da91d1e1d78549079d17d605382888a8315042fa82fb09e608cc3a38832a5630de4956435b87220d6a957c3910d3e0d6a956c17303694aae2c7808104bd30ae5768c2a986317442e685109857085403482528e6f09b439b4af7958e28d40448adc95db20d43a64ae995d22bb4615831d18612bb618b831b18852ba657b8ae906322bb23cfc3a90afa1e7c95352a9806a0eda953c21500de094a1dbc51f076d1cde28f8577074a085403480350e6d1f9e40d87e68ecb206c3b252a58bd6179438752a38a5e1b4431e526f874a063c926926f0fd21d9e3e78766a5431c0437984e2a53f13fc28086aa8853134c05d8428a53b16f41c780a7050d0e7e38b838903fe0dbc1cf529b8e320e7294cc06924c14a5e28e86b30b494a563d8875ea5274a14393870ea52301bc12847b190da1ec2947c207251b02ec06951d5a51a149429091d4a51b42ec28e90bc8fc303cc22d42fd871a0bf23a4c7490fc149e61c49278858f009490c82c7061d4a2e3e887a990fa1ea2944c1d303ca034a943c81f0ee721d43b952858d361a6428852838b0e1752940c69d0db149fe0b384a8a44313640629220a4fb1a8422a84b2a4f71f64411c825104549e60ff83a0a4ef1a5c0b6833ca4eb0e4435392738b861c3a938c62d0dad06e630680f3059906de0db81cd037149be06d8104a4db146c112486f8f121d264378748844f09c4113526b8e521b4a934c4e724cf20ec3c55265900221f43b452638d621692930c02924bf032c047525d8d62187292dc211006609cc11352598aea168292bc3a5076d495605181a1034e07a2929c7e31077217441d52518d6618723a1c7e70e861e6e3c782228e7f1cfc42b861c8e6f094c3cd87370fbe0eda927c65702860c3a3f5c7eb10da1f7a926c52300720eda925c0dd020949262928226a48f07cc0e584df0ef621f440e5245875617c406e844ca4870414920c78d0ec7210c3b1523f811e10e42d0523d8fd621b43a6523b8ce219ec3875239831e025291bc12d0c8248d60a892338cda48c63b7882510d148be3de887d10bd48b634e84b28b4f01d405145a38cee1a1438744e78b4e139c2d1522b8aea1692914c6a706ad489e03a828d04b94896093801b01ca034405140e581ce03940f452238f6221b442952218ba610a2840c4d90ba610b236ec26b21011b6e36d86f30db9482e10e82dd2415487e09b832102c11e6626c84288e8f1d1c3cc521d90a6486e43687ea906b21b43cd47fb8e7e1fea39cc73910691ede39f87b68f6b1fb442e87f88f3f0fbc3da879e8fe31fac43688388f2b21bc3ca47b58e861fc23c9c86d0f251e763da885d0f391d6e426875a827b04f40a08024a43304fc09d8024a42f04d40998024a42b13541fa8428a4271f1443e8870a4230e241cf520f85aa03a4166520d81120332905c0e90c060b32904c1cf03ae06d2903c1d103b206d2111c2110445481637d86f302e60d62901c05100aa07a2900d201240600a40168f80a407480476680331d6548060158031006e3ad28ffc1ff0739) (ReplayFast.packedGroup 6 0x4a6c35e537788b611c29abc3b3076212c2938c173036504ce0eb813502664c4c9ac9270a683191417e43fd87fa05f425a5323802e049a62fc3f518bd1dae3b5819498c71a842574c5f8de61bdc62dc4b5189b07643cc4c43a682066a61bc7770f99304e3b6877a977b00f40514b6783b212d242ecb6710ba080c609809f240e034a5b3c85d14ea4dc49ab8c5a94eb317c21f8a75086231349ad885c93170e449c1485d96ce310c42e8c5b1316082c271872b18c60dc43988c5f0dee4c8a42ed3a118c62d9c62181f1182621740428bbd06da4c143ec87770876317c39485b30db24ddc34f937b186d21766218b6726f24e846318b67188607c460993050fb21f3c21d8c5f0e5216cc36c841126ee1a3434e885ca74712fc962535d86da4e6a98dc76d0faa0e8262bc58f0f3126362a883d09317315c53a8c13131a262c21f8c5f0e5216cc36c86db0dfe17b42958563250949b634e931a98af318c53a93a118b62d9c62181f1265e1f643e7843f18be1cc427181d118ae49b49ae4c57897a315c975935ca7432d9c62181f1265e1f6441184bf25b54e7e39584e2a687097412c858f26854e762378414a73748440cd93998eee1f629cbc6070cb14dce0b29372a72b05bc0b88024a6e70dac9b95393825605429c8c173255d4e3e0b7810f03654e3637a86fd0db14e2e2d2875510814e26395869f0db14e1e258846103654e16327870ea7071a8c1ac93818c0e1c3a9bfc5c1050d4df6353835aa6f705941b1819aa65f0dc4997537986da2ef29bbcc1309761b6434e8c56a6eb05949b9c691067d4cfe39884e2a63b161412d4c13a67e0a9499f931d1826316c9b8c73125e94cd638c936c982729d41af81fd086e313462193050fa21f1499a8c1318c54cd698e86ad06fe05cc99a8c4306be4dbe25c92c4a6db484435f936b90ae1f4a609d31d177a0de461b933f06be4d8c62b82a10d2e05b4609936984960cfa9b3c83126bf201423c533fa63a4d7c1028c5f26ce29d404f928d267d4d9e21f8c5ea6cb1cac97a535f98be4d7c62d53638d3a4d860ba931aa6bf4c74220843514ea31349adc203013e4a329acc0a1024206c298ed35918be0e141be869f07220a9453a931d18b61cac269898d131616cc36984e303a24d6c9aec43318994d6e2e3879908561c3c2f683f70aa217f42b38510a6b30e1498e8c5b087e4d5453a531da63a317c1529357887a29d298ed31d07094d5639592f6a6a708943c887e8a6a3077c0b0534f873a4bcc0a8534da4320c429a5c6a9096d4d261e093478c8a04c423c534587d210429a1c17f09691df63b9877ca6831de443c533f8862313299ec16d0d2e0cfa984c7a90f8a4c24143533b8c4a1b4a99cc13706214cde12d8259255616ac04d8410a66b315c354931aa667099c7bb53318e624bda997c71924214cb62a48424a65705d425a53298aaa0f42993c17306fd4c960ec80d2a6474c8c21f8a74a6472d9c621930d0fb21f3c2188c4d08520fa41fa8c572643059c25e931f8d1e12a298ecb67086a313498e84bb18ae1a741fa84b502fe0df298ecc4306be4b1298dc3f509694c66290931784e6496c98ad2670b494c4e100811703614c461fa9220a61f05fc35484b4a61b07c4985c72324214c26374833ea60f1d743ec53058e4a4842981c5b50c6a1b4a943d28703354c0600a825ea5ff11a420a52fd81764baa97dc69d09694be636f921090a31f6c42852f78416138a3b5c7730ed54bd610284e2a5e71dbc3ec52f189160f42977c16303d14bb62e08288a58f1fec3f2485d98ae0fa442e52bb89be1afc94dc857103d49b62e392eb24da1e623d0c7a10f094a66417881ca52301e40408798a4ff072c4195273908613ca938c09b004949be2e385eca4db315c1f4925d8d1e217292ac4bf09bd49460969226a49303cc30682cea48f087495d5225807a489291cc03d24a90b1e1c982c6a44f132c923454184261502906c031247147fe28e925c910f149492848858a3a498a441c1ef2419220634d92728f3f01bc3cf487d84324b1a2fac38f0be921d61c4929a876f0e941db4873807249ba436c57d25212196136929890bb133493f484d806e4922412c21124d9206e3939270901f086c91342af842e0aba10fc211043d0e861c483a0850f0e3c1434253842a094a128c21504a10fce1d483f285ff0e3417f4233842608ca118c213046108be109822e85130e3c1444283871e0a0a1f7c3a907dd0a2e1c7828a850b0e3c142422584220892110c21104410ad610b82b48563085c15847dd871247fa1cec38907390e6e1c4839a87330e241cc444b8756112a223c3ab088d11261d5844889531334254477f8fba1dfa3edc7dd0fb51f0e3ee87c2839720940e54777904a1dda3e7c825101d1d76412875c8edf20943b740098f9e00223c8c7cf0f211d563e787548f771f3c3dd474190361d0240bc81b102d1d4e40d87528ffb206c3fe484b909a212a3d6c84d0f591e9e42687a6900b2194402485790ea21ca406c87510191f1e43a87c68f4b21d43d2482f90fa20ba3a2c87d0e89202e43e880a900321f440047c590fa1f123dec87d0f79210e4218856902b210c40a481390ba204a3f6c85d0fd91d3e42e874e905321b4414473590da1cd23fbc86d0fed1bc644186f090ff221c378487b90fe1bc2419c8850de120c644086f0905f)) (q (ReplayFast.packedGroup 6 0x13e42f7850124160f8c69d8d471a3e15b444385e71a815276331861aa9330f84a4c549b9ca2101c71d549987ce3482a4bc391072a1614a34549584e6088a442c5771109519625183f0a82b088493385a09cc316846bcd4651081349e73083db1cc235e4a0a83e71a4d524e1ca82a6a8b7356c1328df89cc3516c69d945b1af250541ee8e609ce715dc2ba8dff28c639caa48d21b07dd515e01b94571a0d523e35b9448a91b0c5c527548b807600bc68654898a0e0982a43c6810ad93a3606e83910726510416886031d19521606d80dd1b5251046de5483893e17c432d861aa90301a40358df928c638ea3d0c57d0f424a9aa3fc11d02c151f632d8ae8a8f70c6c18e8bc29b430e441c9839504b6368412c54798e721582a3bc391072651d607482d0a8e748c40a754718c661a2aa37c0db020551b6283863ca8d70e441c98e5728563822a34c07504c1519e034808ea8cb1e44111546387220e54a30c58f01020982a2fc02d10495176a0791fea8b7090c6bc54598afa0fbaa2bc02d005635d2a2ac7870449514e292822490df21bc111545189a202cc0e54a27944e0c64515524181b64902a27c5251d5551363fe878ea8971d043c7541587260e546ecc55500b208fa6d0c4ff002a08fa6bccdd91af23684a0a54498a42088c933922a9b4336849a9c03b0a4e48fe9a992569bd71e441124de58f0e1e3c3c5921b0ea620ec91f83ee9bc301ac6eec78f0ea6024a6edc06f0afa0fc26eccde51b4200dc6ee8deb0a4a08946ee8deb1bb236842928de1006e1e3c3c687651086376a6eecda1006e11a46ee852728921e3c11254499b42149c01b94478fce495a6edc1050c3a1ab46ed5445830650f2a21c36b17a150ee3c688430c2d30561c9839515cb305418d8ae49bb7060c1c881910706376a6ecc5f3287637626f0c0dd01b637846ec944187220e4ca1fc0f30c1a0b42a1ec6ad070550ee1c883930bde17c416880f31bc150e610f9427a84e023aa1bd25b0f1620ec29085a0a86b32ec18d8c70a8670e441ca9422979b2f9418b8bcca8630e441ca931ca85f040c971861aa85b06b41be542b8c060b2aa14c0690125509e3a7878aa84b1a0c197542380ea0962a10c18f0209490608192411049507e01b8103283b4904112541b8a920f42a0cc5fb01c6112aa0bcaf315e212e457c541588d63772a09c8430c35504630d940f90861e32a06c5f30c35502e368837ea8130e2c348882ea80f1ef43e84aa3954610f42178a9495472a8c2198cc2a703182c9c054058d221afaa01c037043d5006312863518614ffe320812d08f14ff604f93fb840606d29fcc86f04494fde0bf86a909654a6e38b929aa7eb02d405b8024a7e708249cf5307a60e0e829f8c65506254dd61b9824b26e94fbe25f819aa7db04b43208476a7d70aa49f4c61105d94f9e21a8ad28f871f0c41353e5a432009415c830ea7c7117c24453bb88764eea5c5c43b085e2e2a943c43b19e130de0f981670976300e94384de96a707cc61b42ff863604ac32182fe96972d2c60184bb16a52d2e25c84bf16954f860a18488a7bf12e456453dd8c8219a29edc12b025a2f1a078c0f101da07a29ecc1b5255a05c412f53d7872205cc0f453d582e60d6a66bd3d5086610fc66b53d5956a10c454e53d38406027c05b80d2a7a305d41fd84b4a79f017c9c953cd967e12e459853cb83b20efc20f8475088a12c29acd359270600929ddc42f19ad044e9dd81130db618e442e4c57846a0a72532c25d0b96315a089ca6526ca044c9e58203013e034c9dd9206a7974f2c67a8ab5086e335a9e5d3cb088210e466953cb956210d454e53bd8ba60314215534182624d0253ac36104964cf2089ca65277a4f2c2e980c5244210ac1d8858307f216d40898c27051a0de40b992b5036e4ab4100821d26ca29d416a832f058a14441e1849e94eb0de40db8173256a03a410e8a6514ea04840124a75878e181e2b68246822716d491083f90b06100c1d880c50ba60e5426c92ab053a086411c8237046a4a142888a750d9e1c3c303864f0c0a044c0b793cd0362073c07a53cd83520392089c0250086068c0d48113028a07a253ac1b714ea043408f8024a7974ef453282a72793080c94653c7867e4f0c90853c583fe4c1612583610d2e05b4982833f27871f1c3e953bda77e4ef29e0c07527214efe2039220a77b299404f82a6a723161412e4a65854a2992945d28b050d309e1bc9390950f07fc9824a65984e4edc61393bd152207fc1508a6514ba231c46287290b8e16cc2f685630ace4a149b186d915560d7c1bc9305150e1f44125869702da1f1419f53bd887a309a64dc69f06f21b62613d36505422ac465b8c9b184d4eee1bd885c8f4f16cc2f647a384960d8413c87a30f4e1ea43eb93ba9937029c0fd9365180e283c50887290866334c2e385b30bda4d8c2b1856719da4a1436c835f06f2326c125869702da0cfc3e587c50f5a1f449ddc2870dc648429dcd3b7156210cc66953b7887a10bc54e53b582e64ad29a1c3fd02fe4d0c1ad4c3782ca1a5c25d833f186e066a3e0c1310c8a072c3e082fca767042c08d8024a7631fec22653a1a74205e416453af8a5e18f29d6c04704654eae02f8150a74306e49d082caa753163412f53a78d1e1afa9d2c76f0f814e8630584b2a70705bc08781b0a6f303a4164529b89be) (q (ReplayFast.packedGroup 6 0x1442599c6d309a62bcc26c8aef0b6610d457a4af989a61be43838af90d16135c24f4af99d2e134c26a8af115f218e4560cac1279a2cb425f8b32a79b12ec25e8b3895f32bc47118e9703aa077457c812303652be60f1870709aa0dec16d830f15f22bfc58883190c662cc257cc4d309aa2be45898b01063218cc59b4af989722c6458383190c664f32578ce9709a6135c26a8af315e212e457c862d093d53c62368d94a6ff02cc9bf54efa9ca11c2a76c03b1b9553ae26b84d5097212fc5c64aa3a9d6134c26c84d7154553ae15294eaa51702cc2e0928aa9d7134c26b84d929d6330c2188ce4a9d7135c26c843b085e3312a74c7230735539e0ff836f26d920de42188369aab135c26a80d501ba036c6b28d550c1a116aa72c3b30fc1538e320812d0e3e0c741d087d50eda2014431815129c311e41ef866ca9bf1aa40bf835aa6db1c64347936ca46f147c91b45f98bf21a4415a532980b24ca29efc37725692b0656093df158553761928310a52b036c2f98103252a0ad2992c1cd2649536e39792f6a9b30cc412f54d7809e08c2a6ac2a104b951960359464a9a709cc42654d184ca3c62a67c4f108995336139852129973794139852104451e6e3a9879a9bcb01ac2ba8de4a9931d8c3a854c78a0e097aa62c3412555530e3fe87b8a9831c142f654bf8682097aa5ec69d095d52ee28d8222a917522c15a54b981960252a5bc06b011d52d60af815703d152ce2ba94b18bb61682a57c53f008e08c2a56c06b0aea0fbaa55c767020552a632b93e0a94700cc0168ebea937522c11254978f2a1e222cfd3530b3d0e062cf93530701511638f839d28173a3433443818b3e13ac6938391072638246ad8d81006e036ca4d82f31c2e525ca198df92946502c728826704461e3c3b281050206060c0a394451cae0b841c094858c5a0cbaa22c03709d6382406d8d5b286637e413382230be65112a05c0db2816395c2f99484a8170e44a0554a3872214942908e571ca2502e170940aa92f360401b8e2b294608942908e51292e37e41319402a94738ac7048d8101b600dca51549b806e036ca538e5708be38fc72285fb05661ee43db87fd0f1a510411284a30a42526aa53c5250be60894159948b8f621e1aa42c0370a4a5114112546b85c250929cdc1f1273551161c8878f0f1a1d944218105288a1872a20c0e32881511e293803b04451d0e293803b0e86495aa20c5fb08994b9ea2888328f0b349c1098391072a08b411587850e6a15bc0318260a47f0d945d94e8d8fb621aa2cfc4eb1b66167c6d682451b8e0f94686483d908620f26d7c2b50f761e126d4c1f7074135d638f8c698cd221ac3ed83a098cb1c7c1d04c1586e22f622cfcda91a4e0bcc6a7859f09d2147c2918dcd1ba6525c6d28c69182a31946ba84671b7a038ca544d1f89461132632c0db0072040c94a82b2982b525c6d28d2705e60e441c98147063a3054632824b178531a6a4b8da5072231a41998daf0da20dfc1c182e5030635d406d803925cd31a61c88393185218cc634459f9b52347c6ba859f01c611846de459f9aea522c2cf846d1ba5167e69382f30be6167a68fcda91a4e0bcc06d80391a3e36f474681030ebe1ec415985f308be374a746c14d1a19392e27782b29a3f00e406d8d2705e617ec2cfc2b3288e1ee2275c59f09d636cca538d1f1ba60b7416d8d751d1a35d46d7803924ae1fa43b3946a9a3f167c6d984eb1a9e529c68f94771c95347ea208dbd0be2141c68f8da5247e3734a4294a9880e37046dd806f0afa128c22687b507e15216a208dbd0be2000ca428d7505b236bc92b87e51086187435a8dc0a47f141c68f8da50aee51046de85f1247e35d416c8daf0d6609ac30e885510764a5a91fd4411b7a17c491f88590c3a1ac46e054a7a8820e441c993790596180c23854a58f2608c2275c59f09d6148c6d944eb8b3e0e441c98db31ba6180c16882cb05ba03546ba80390a3e13ac693821307220e4c30182cb05b636bc6a78dcd292e3694a35875f080e36ec0378735008e3432a35c105032237022cfc2a90b3e149c29285211ab651ac72b8e5105b60b74a4b8e2b1b0237e401b8e8d04c6500ca51c78f0eca04140c88e44a94315dc2d0523f8fce493291bd25724a616822cfc59f241700ec91f4e8d81aa3a32725c611288211c22cfc59f293251047258cff1ab638fc6c080372416528ca5082250be203741d58d2704260e1c3c3878f0f1a1fdc3b288430896113492581030c361874320812d0d1e12f40b381ed0e2619b491b8869008e1f3c0e5873500da12a2a50c0c9006e528469354a381920aa401b8d2728d6395c16b8e17294308943c7874b1a4251a6023814d00c1482e4438e51072a50cc1538df90bae099c2bb9414910f0e542f382a68b3f5264a2083910726482ca3b93790bde141c16a82d9110e392c6ad8e3f1cae385c7158d1f075637e413182210f0e1e3c3c6878b0e96210c41d8d21005a51a471582631cae0e5415385d70bce167c72854699a4e011c3c9839107260324030946929420c5c18e8bc106ca185aa50cd2704260e441c98bc317a2527e116824f105151a66938395045e0c5c5d4459f8d6615dc2cf48878076221c6f5cdeb10b52b8e18c831d15c5347e1c8839528d1221e1c994770bde482c443861b07c6351a443c39307224de432d82d928ee) (ReplayFast.packedGroup 6 0xaca701c2e11c05347e06e8d1ea9ef0b5c16654f181ba507aa6cc6030c79490e01b92430449533e0d692c0a96335440c78dc4a6cf14bc2c28cfca5c3200442f4ded8e3a30da6f1c28d04b1377e25194cf28c934061ed8d009b47006c00780a29a2720a4a2a4d0187ce344a67ec6d10b6d197e0d68bbc8a7b00dc112453b8f62085c41482b50ade5362272c53d0a7e15641f08ddf1a26139429cc46b1cc9139629e853f1a0237b41f08ddf19fa14ec29c84e509de13240158da3044a1e1c3c7878d0fee1d94421865f08ba378a32fc0dd0896040c226861b0c3a04b432f868f26cd34061f084691bbd33f626b84d91a024b8467e54ab8c5a0e12a4ac0370205510641d859c9bc7135c26c8de325c23972689c4d709b234a49708d12976f2edc5dc84bb16814ec611180030899368e26b84d91b454aa603a825c9d0f06b47564e3388da3992718c6b11d0d20de30d88370ac1381e7588ea10d6e38ca678ce7909463a2a5cfccf1173d36fe07185fb1b5d1f8e15285b6874b38c470387e30749369e21b8bf28fc7100c39bc7e107c236da1d2c3a51c0e35da1d2d3b11c0e38c43f095091b4e37141d2846b1b6d0e962bb826d00d214541d28035292a37542308dbf25521cdc3ef87e90fc60cc43fb87551076244404985a51b5612f4a2047798ef221fa30ac6b10c2952561d2888524a64aa29d8ce071ba1399e2f8861a9c0f38c43f093b11c0e399c6cc541d8036049a733d4fd1cce0f5c2358e549c0f38c49d8941d1c0d33c667884bb19ed50763f085772a12507428d94b10066146ca4a4e079c624ec4a848033283a381c3f08dfd2956146c38586f90bda176ca7884e7292b21043c89494a9e3134c26a84bd097e33aaa55c0330a36135426c94ab0f1e1e2c3a9883b0126018c200856f296153b61538241053952ae019851b2929507613982651c0d4ec671893b104ca1f84201950907c237ea9d8c4d51c6213642c1840100c600cc3f0851b0f3600cc04784d309b210cc21e8beca62703a4093528781c60ad2756c2df07093aa62c2825e9b4714fc29e8da325c236e274bc1ff0e4a0e8493d92da9d0f176c2ce4e319c62399273ac41907d939963f083e71a15377e26b84d90a7e14f46ef92e11c711cf61d48d3f01c61cf26f6c4d709b237b49708e689c9f03a41674e3188d602142064e239bce4b8472f4e0f8b0a16da701c6d10709372e01982229b2b1ffc3dd82b49a7f128ca2049118c0603a416e82ce8fc324443f0814709a6135c2368d95093e1a0c711814d1a7d35b63328b8790c620c251fc5f125c6492a488cead0e161c0437c84d309aa24447278a3f1d2e11747438405081239d475486d30bda128c3588af9a50e33ba578c4d509b210642518b86947f24447278d3f1d2e35b40f384d303aa077426c846b1b2a06c40c780d3019628fc2178a428e7b1fec39e4911a9da2442025c04b0e692446756852324ae1fa43c882251b951fae32d849e8fc3380c73a89110aea2bc47278e970fc23a1c2518e0f15f23ab42f8844d000e000c1f887eb076d383e2ba87f90ff61fb43f283f100020eda57cd4f115e2393c3f08e87122200e406e8af88fc324445788e4f09ae13541d987e11c1e11846ca803901b62be657c83b695e311a4756845d1d0e17c47018e7508d62bc474b8d950fde128c06e93b095e3117474384691d5a380c73a89110b261c0437c84d309aa3a5c36984a30d622a8c2178cee954715d425183ea9223244455184691c9d2a8e488846d1b2a00e455192570a4e372a551c91108be3a1c2368d950072037457c49119d2e3ab44888d6d1d52102472785231546372c01d92570fca210c578811d022e380c73a84d309aa38c470794ff1d0e17c4251861d16c212fc6294e318be6187435686b5070a38c2551ce4f1d5a135c26a8d9508e200e492683b30fc21fa4707876728dd2446a0e891108be3a1a488c46908da3a5c7018e7509462bc404281dd2626393c01a806b07522a8c26b84d509b236540c780dd12222e1c07f875f07821cd473280450799507674b941d006200d4a7b8d94a83b3ab4a0e846b2956118474354ab9d5a393c29192570fbe1fdc90d8e031cea01ac5788aa30be2128c1f6844d28820354707811d02ba52ac1e08e64a957078c26b870709b24b841e583110a020b32a0ecd95031e372c292941d020d221613688849c07380c6b684051c9e0f8c69f4e039b9652ac75495091c0654043a9878f24b5542626a84d92a0f02042c78400aa0300cca558ea904e6519c0658d3ea9eb180c16754ab8806393c1ea94fd1cc92cce01c924d15f352ac3f440b1802a028a056c0ad01621cd2578d5011d2e134c26a8b3315822be40ea81dd29ea06cc1718af0a9eb540474b8b3315f20b84a7a536ba6d61aeaa80ce9716665404a7a550586820dfaa80d5011b2a3a5c26984d51666048c56055019d5a3a5c26984d516662b040c18af903aa077407b81b32a020b4c7078dcb01b600dc2929503a83a03f2a80ce97166653d626984d5282d2ccea7a8af129ea1c0437c8b32a9ff135c26a94e4a9fb135c26a84d907960f3427f8015080153ee1a0837ca9ef11ac72754f595f21c0437c94f529ee53e631c86d6a9ef1ab416986d105be383c7568d951b96036c2f98525006e040c971d2e30c3953d638086f90db20b8436954f3861e0c4415d93cd847a)))) (q (q (ReplayFast.packedGroup 6 0x217418e88d8ac872c4c0f68b7eac83049c238563f8a5257e2b1ecc6106e22d929ccd399032930d65b28363186958462819610ac631c3437f870b0dee58c2b1dc07300e207a2b1cc03f014558de02983ceac6b162412e563380fa07a2ab5d56b101158c695c823ea7bf0adc9ef962f83ae0c3ab16c21b043a271cac489aaa69f0c749a7562ba4265012b14c5b32a25589e00a83cea53304a4189527389964a64a90428b8c860e3c05994510f5e21a4419828b012a19a43498695045a145c93952278976059c913562587664fdc50456238b12096ab10c8070fb151cea39866c88a31144244561f86360c74638561d91c20c6c4cb561b887a2952b0cc019079d585e9178094a9c3140428385d4a69f04b432081f70e3e0dc443a934f0faa201443194e0ac2b2d041b18bb0aa970d5caa58358ab2705ec12e477bab261deab06c6ff0e0a0b14b068312ac2716cc36956118a121752b07c2171b7d58360eb835cac1711541fa84aeac1300f409356078afe16dab02c17306ea0adc1ac5603813e06dab00c6392a2557fe10c821d061957f62c492a8abf71bfc37b86d6abf315142b6551b8b9e546aafbcb4f06e23032afac317179d55a60989568abe71bfc38284510c52183a860c55f218157c637b87050656188c34545f98bf218725e6d47b17994d0610e83b30c1a144246ac8d111aa14424a8c94d12a214424a3c945128e14428ebc2bb061d430618c80948cdf191409886ff0e0a20143df866e8dc343041ec90b88cdf11dc9a084450552183a335c66f0dc219aa8decf5723ae0f948de55ef818e07a252ac42f14a957b603c825cabd704b49a755e986de0c7443a55dfabbe127aaf3cbb3063a2b2aaf2c0dd2485578e22e8488abc30dc45a655df889e52a2aeec6352a2555c61959570abb70d0412d55d98036005c06355d7856e493aaeac1430625574e18e8317190d49969328150aba312fc1b8927aab9f03dc23855cd825a5712ae5c2b727bd57260eb8312ab8f04ac17e55c58782190423c55c38256053a3b5c1ed0ed6053a939d2730c3957061f283df216d4fe69fc8060ab7f00ec92b42bd85d60af41c155bd81ca0512addc431194156e6954913cab6f190c18d866c9827304c0a755b58c7656ce1dc8534ab6303bc0f455ad817656b2ad7c43108762fb2ad6c07300ee5494abe8426ab571adc3599198ab530f9c88b55a7889e127a918c151246219a2a4bd497044956960a18310ab4710ec52c55a187c63deaa52d4a50f0d567e5398433189556767bd91d107b24782a6bc54329ad566e21f843114a955ee077957aab3307c4acbc37110e9203640687d2ab2b00cc3cd9466812300cc3cd80909887059c62193a6a91717cca45419f86820baa0cec19d0376067a9f7c03704451de6265877927dd564e3df82fcab23312c539843718b1563e1a08382ab1b1c7c9a7558b970237b4658534f83ee4d3aabbc0732aed56260bf835ca467190c91993ce85ff1c7c0fb82feab0f328c21b8cb4ab0b07dcac1c39d1d1a19b2ac0c12d025631eaabfcf611efa0f5c7aa557d80ae120c1e8557b86860b3aabcc643025649fa058c00b016155d684c95751dd955de0d280a2aac300f4ab054078cba20ba17fc2ff280e0e72abac3d9213555ce18c8accaae31bdc38286310ad21a2a576c25115da519aab7c02b1de155b61a3825eaad71f6c1ce5569878211e2ab3c0e9059955960728126aac70f7c1f291c2a4f74b6c93d87dca5331a5c94c5561835a049c00d80a2a03352bc80c555f81e2116aaaec11d05dd556e11a8310812b190c3364091812a0004048555982e60d625c3cb870cd9555e4318848aaab0ccc8b4555381d60b32aa8c5f301b60ad2aa7c105000e024aaa6c0db29f9552e03e825c90df00b44374dbf875636fa39ec2170e79505629094148f430ea43d047c1899e1f02163c50d058d527628b949c8c2b147430a54b9805252e2920c03724814fbe0f993eea79f07d49e753438d524d0a099c1cf026554d62a29534aa4307cca9055118976544267ec52f19f9534e10894d2aa9300d492b54b38a2a52caa28c38f28a109461368250aa5f04fca9753e18cae4f82aa3c36d2619551601694baa9bb04dca6e54a38076528a997c1f1265d21b610a886c909b084442647dd8e4a1f726f4cd011bd1550e1bf9541870a05cc1ae425180d215dc128553f8a8a151c38742fd8c860bf2a9ec17509652a5e54b843d0866332a54bcaa9085e2a5aa9dc401081554e628184fb0ad947668ec83e707b63d628ecd1d907ba3dba22cc6a108b1334602b83cc955f075c0e781b088b305d422c84b295372a6c5578433087e3342557ca9b153210c455755378b0e1002a9ac57f0a52144254dc43d087610bc54d55338a9a0f3aa98c05303d154be11d8310aa5b10cc65051c1886631d27aec203016e07a27a5d1c11e963d741ed8f509e973d2c8e0c3e323813d2e7ae8f4aaa570f7486055298a7e08c28e0c3e707ba47027aec3e107aa3d72437c86f00c1549e9c082ceaa4b136405d81e8aa4707dc0a753e188be4f82a90c4bb09bd547e0f881fb03ee2882a8ec8130ff1546e2e58510aa330fd4a8bcc5f09c607340e884b50dfe1e629aec1f30e4a4d72a8ac07504bd544e37b86ff0da554460b3950f83e6066a9bdc1f126f5543618c8317166d542e38e93dcaa0300dc51f54fd8be6) (ReplayFast.packedGroup 6 0x10bc6514451ab7632d2142c29f054a110c14284508cdf0ddcac98803043a546a142c5450b6a58442bf963f050a19bc64c963f0dfe123440d835f087615fc12d85450baa1bfc60f8c7113a22f8c5c08c8d195a5604a9a816504961914b058cb109761a5c78a833f07ba4d7c3e4466f8c5e1c34385870506ee564c401821d25650a16b1f862f0afe15142ea80bb0ab24d54b0885930b722f8465a8b13183a272c6378b7f2a6a04ac401825b191605941258367091a32ac32282850bbe1b7c19f87c9100a11e41df83dd07aa109c2018f0c850b16e442488450cde1ea43e2828505e60cea4e9d11107c63c2a401c377057e564a228c28b173a16d49aa829f054a15fc22847f5900611e2145c443054a0a7c195831f06521fd414549cf813e153e99293fc851758449aa828b197610ec65b428b8b6a0c542c986ff0dee16e467286390dae2d6421d871d03f2132c1bb86ad0dfe16e460f8c7113a2274c4e78be3170232341c78643025605941259273051632c42a78ca296b332d4637871b0abe2d62401c8030f4a09e2672cb1508762c4a64cc43b16291dd6402877496b30254aab85de8887110c3fac37b013e59e223ac70d0e16021406792ef0329110e382857f053e0a94b0885b508860ca463482072d12164c38686ff0b7232642ac85452c7e1754317849501764a3cafd8085080e0d7c1bb8427077e55f41e881612a4a006407b82d902c654d4307844508ea07fc54395f30fb21fd43bb819488eb11d439195f30bbe07c442387a516b111d66408b9719ca07c40ca81310eea201423a4c9988860ca4103829f054a5844382857f0b6a31a45e9d47f2ca6091a5bacbd316ea0d845a64c7f8e46177a5cec6f70e0a2d6e317868a8a9f582ca8d44438a9e5a24b4185b5053e0a94b08857f0b261ab406486ff0dee16e43828b9d18d24dec2ac85452c7e175431780bb0dae0d7c1bb95f308864b1454387d50fea12ec2468b5b2a6a582c66f8c7f165e0c5c3374b5b803227fc1e883f5084d1fd654387d30f4a2ddc5ad8b4f04964c1413c8b93010a4c9493644438afe096c2a285d5082e32046028c99166a3094505824b062e54d483b910f0bde110c292861710861fd2af9c7230bbe21449854bd586da0d8c5ea4bd386da0d8c5e9537b8e0a0a94b4486f7173a0a7cb0885b50afe31a431c868b08a3127c2288246973b153cb449683053e0a942bf831506565a1c3ec88232d2233f41bb82d305be16d4b08849f2c6257cc992937b0e4a4eec5ce951b24da5484501537b941e546c9dd4b9d88762e72634d4f32bfe5a34b4b4ac38e3e196c321950d18d1153e38f96892d060a94382854f0742484418a831d26f62b0c9ef968e8a9f196c15296890b6a0a7cb08857f0e0a153c9e6849ead1b026404e9218a9e70c7caff94f2a79b0c7caff81432b4a475c9e6454fad12153cb46559584ca5652b46c57f053e0a942da865b093e1144b1f824688a3594c228537b863a0c64b46454f8a9e0a94b44829f0afe4decb488cfd06ee0b4c16f865b2c7e16d4b08857f0e0a127caf99631264a5a5cb4984bb2d3217542a6848908ba3d2ab4cd51b24da5a5621d89fead272e2ca8d843b123558c6386870b0812026406780d108e203c423f844f030207a2ac9d2d32b264ad29bdc5b50afe5a4467e82d305be196cb1f9611093e5a4c20496948a9f1f643bb88230faa218c15296892d0616d4b4c969106ee4dec042865b093e0a942bf963f053e5a5c12384518432153cb1885d500b21142b4cc2a52d121f5443187d910464b6c3bb96830b6a0a7cb08857f2d2233f41bb82d305be4dec0429695ad2e1f54431865b2c7e15fc382849f2be65a4c22e84890a9a5a542885697839e077c06956958e3e282c860899ead2711c423d8f4aad231bfc37b94f8ad0f0e641d087232d0d5a3e1b68363159d2b0e561843b15895a36580843b16052d665a68b7516b25a2e1258278a6f71c7c26f968b26f6319c8608c98ad171c7c5b690c1172d5a2637b92f6ad0f2e741b68c0aad0b157c2ef5683ac9e07dc0f88ac2ad03114c24f567f8d1e059c25e84a696df2dbc18b8ac6acfb07dc0f88ac69907543464153bba77633d42188cd2934b26944764c89967e0c5c644567b885e29aa335ce8d0cd5013e0278232acf3048c0db52558e264952b3bc4cf0c8249fab15d62b26e55776aee933b25a14f7674693dcaceb07dc0f68a3c96fb12e45be5673ab620092b38c85d14d20c745124a6794d2217418c8a66acdf58dc244566d822a4adab17c2b72c5e0d62b35c371146b190c18c9582944f28d4513831d063629e251aca91146a0c5c541566994ee0dc451d5667839a138ab32c3c500b529ee3208a7aacc710bc54f5661a38229faa96d52d1519597e15d860ea50f17cc943533b8dfe1bdc99d4abd957e0c6455e48dbac3a0c6446d49a593b20c5c4d2565d887610c458e55b18e1a1c2c07595b0acb71c7c1ce5611875e0ec4b0896598176109a61acc351881595e38e871f1969560e38f9582acab02dc02d55d396060c6458a5435aba650d2ac2c71f2b09594e02a963098f719043218c7aac9f07fcb275651996a0bfc640564f83e607e455f564daa5e4f92b25c18f0121592629695f8ac8f15341e5564580320054005823b2432016a228c705091211441d9951a99672e1425d8cb2858f54bc163497792ee)) (q (ReplayFast.packedGroup 6 0x3522158c5f3056134266848d4307c60f8469e4d439a123934691c3e71a45111e2f884cd099e111a687c4cd099e17c4687951d088d343e26684cb1cb134266848d0f1c8236d42898d23005a34dea2a85f1099a133c3fb84469a1f14a46848e531b6a144c26684cb08c2360c01b82251c8e1e3c3588817098134261f18d43099a132c687803b1b3a34bc2308d09249a1f9440a8e591a6d367626684cf0be236741db4e598d6213026a1c5291a85367696384469ae301c403b87989a9301ac1f64449889239641f18d48902309ccb6a4449ae0e367474f8d7110223abc26884cd080a117473d8e8f0aea0fac3da84489d3f5c1c6ce84cd0996117474f8e8f031e1124b86d51d09855c2e0c784c28893133426780dd0891204626884cd099610246b884031d3e39ec0c7806b09860fb490d8810ae131cc493757079a920f8c2358e58ae0b17ec15957038aea0fc2948c5c725224e423bdc4410872312206bc0d901ae036c3bd5623ac4651843cc57018c4218aca8d56ff8726193438756f980b25be2b7ec37b0db55bee325868aadef1cc42e384e303a210aa901d203047d447688e912307be3c32ae0c18f147d1b86b7b95c10dc15be62aa83ceadef3bec77883d71de55bd61d9845325b94ea61a493a88c134e0416546058c12181438756f38c9e1c3c3048488a427484c19f56f18bfe17f438753dd83f61c7c9ee83a0addf07bc1b980890335582e350960aaddb1a7c1ae56eb86de4842b74c10f02424b72b73c10d023e4b72b72c1fb06c24842976c0b325d95b8e39281ff07421f5443196b18c825ac2b70c5290ad95b7e32486470a215b760fd831726364f3ab6dd31b029d5b662c29514adaf190433656d5a96e48f4a5656c3854e03142e996c324414eae0fa93aaa5e74bcc22156d38e4e1b4a93cc31d24f15b4610181b09c0b099470256cf823e02840db56cd8b061002b65c3cb2c8e5b262a8870ead8f54fc2b656c584320a72acfd59f087e10c453556c3a5560a72b60c24102c15afe02983ccad7b07ec90856bb826e05828d0d1a123620f947a05503806e540ab5cc24502c1181e10c850509fa181ab5bc3b1075a142427d85b708155ad6b538424ad6715242b656b18abe19b2b0cc5052c315abe08b81b2ad5b13d427f85b6ad5709ac85856a987965a9e1e880530f3148fe5d8923f177d5a962c085b6ad4718b434556a18dfe1bcc2f653c78c721b6a985c241062506fe1b0824b0e4616f43d58287037e07149e347ab8f561ea43e387d1067e06ec985569f8d3a22e445d86ff0de60a9c2f68d018ac6159c94241079a021f82080c10700060402b4ec211008e512ea25821ead371514a435687875e5a1ab4cc7210e2e32f2b49cb7f197212f4657569199d633dc25e8b96aa031494a805469805651a2947c527251d2f4e2c98bd2aceb07d4b3a56578e36595ab1fc5e12c7d475e32891d6ab8f0c6cae355a58cae56929e8c6a527a14ed61bc93b49b5f085c6d7568f8c720bbab45c2e70da20baab43c54d0a215a0e1399076ace700cc6344803aca6200a7dccfb904e609b483d4fb99f72099c7cd5653ace6594a64cd0d719323fe2b39c27504d609c47c95653aa4a3e641338fb6aa4b09cca925643a1623f741329116ac634aac206561d82a24bcc1cc5611831e0414003808cab7756ecaab560184164a32a86d50d0885578e22e860eab7741dc1368f96aae709bc7df5557a14a3f54132910caa4b09b413a90789947328c13682731dd12dd67fc818d20cd2d5e5ba8b56aa1b214463f54e387ca0f648f154d183ee538aa3fc48d079551660379458a8731dd45f14eb784c63ada9c5c2691dd14dee034818f01194d7e75982651d9d4c1690b92d4a5df148c86c430185de0c0417652b38a3647f2947c51f0a32435a941c51b0a42149c8e852738be217cc78f4ce58be61872658c5f10c3921be023886e957b0d8c55e4cada0a60f8c77046978d2e3c341f08f168d2f0f9c34b4cab99563d141f08f3a99570f9c1f191a499473adc1338eb495f70c6457d4c9984ca44f2645cec929a23bf2641c41d250531c685d912504c6469a635c21d2ce504d609a960098d301a41329438983f00dc76b4c1d8a4208925eac57704da01a49c5808e97a7147c8ea4b5796ae2dfa5cecf0904ce3bb25bbd10304ce42625b7c6390da52116b41884496b32f345684b5799160d9c5f04abd82ca4e6a4d2c1f11469236e18d8c6a90932f34ab98adc908f578c24f466f8cde2dba422d64f2c85206e7ee82732161200e7ef911904ca42ca335c71f0cd60e823fac6412b051dd65ea8b4f06c22dda337c31d15791256a868c83063a2c02145c28b134911e628d959488eb246c25d89fe88871c8c1d0428b91b60c74b0e428599020c5c59a413588860a9414f857f0b261c3437f86f70b721c14b08828b26aa16d4142820718d2200c2ac85450baa02ec9ad866f251a02142038427077e58fc317849507a21b5c09a835f02c2549407b81630fea11d439085df109e211c3bb87a508f207cc0ca4479968a2d5cb458b7288eb31c45c08cad03e604c432284790eea11d23facbe1183a31bc6458cab049604c432287f490071c142bf85b505160a7c1529611050a31a41038bd28f930864123469787c6448a142c6ff0dee0a141bd94f8850b16d4145829f054a58442bf870518d20a12228c4510876) (q (ReplayFast.packedGroup 6 0x1bbc26681c3099e1cc42458ca919be199c2af950c8ccf098430886ed03861b942ed86669543112455084cd099e132c66e872f19c12a86245844904c21334265867d19d919b6336831d06322bfa336cb11063631b225bc425096e1e62300c66d085511261308d8d171a0f0c3008aa10996133422489fb1b2227f41fb85110c76314a5c6c4cd09962a8422482611b222a846c68449099a132c5c6860113f627f4130951b0856077c1fb85110ca64f8a5c6c2610a6614ac64a46019542132c266844913f627f46c682611a6e2e3454a84250c02546a5c6caa1089213342658261171a36463148c52971b2a842248d37099613344fd89fd2a362e3269bc2610a6614bc2054b8d8996112455084cd1b1a0f0c6c889fb13fa098426486e50f3207440ef81e501761c3c55486570c9610fc63e8ced19d634dc28885ab081649bc23785592d722e326c8caa10996133422489fb13fa363413086ff0bfe1e6421280bb07862aa421f8ceb1a6e14442c08469081511266c683f5089e11226c6caa1099e132c2668cdd164b09841fa845f08912a8624584e304124bdc13086110dda13340e181c90dca133ca8c8aa119522c9424b805f19c20c749184d6f899a133c654831d1649358e1fa840a9a8721e43ed92109a6f14bc29585ec9a470f8c1ee8e368ff31fe46918e4c8ccf0e8474686669a5f0a1465a4d0f863648c2684c5cf078610aa64acd0f07c20f6c71b4c93876214bc72c4c4d82f20092611c3fb095d12de0ec841f096d2e365968b67863648ca54ac425084e1c14336c1df0911115621284270dfe2d9a224c4af09621bfc62644478a9212221f5c17f2695098654a844709a2133c265826107d611246618cd5089e52f2224c45507d72a5422383eb09a2133426784cb19ba332c247848d165a33b461187990b8e33ac3368cae84c32a5422383eb1a12134426684cb04c21124665848f091a2cb46768c531846109c23d8b8c9847132c26684d1199602ec554805f1a852e3626584cd13f6134466589fd0dca109c3cc84810dfe172ca8d93cd0c1e31f415489f1ab6e48bcae344499a12111c54a826107d6112426884cb08aa278c4f2848d089e334c30984b1095e075c0be81790dfa1a8424483c90a9200947428dc9004e34da22ac44704c211543cc842503b211ec2584455888e098437f844f095d098626784cb152a111c2688cc32442308c2668cdd07d6342422a8799084a02fc06183d109fe15249878c9504c2394c7004455899e132c4f884d11986133466e89f30dfe546c22a84ae952b125c2458b8d088e545c223930f09160fac37684d10386133c6638c93193e126458d831d2b0634bc1b2805f19924d5454a46a18d421a942884cc18b8e1e6254cc5250d6a32c2223c4d1099e132c6b183f51532330c2238497198d111e1f58cc11d2a358c1fa84cf153213442658cc3193e111c24c8e851636117418e8e4d07c634ba660c4d1099e2a646b183f507d636346608cc70996330c64f8d0908921bb426481c31ade332424c8b1b063a34bcac183e30d66391c2018e9a9983133c26584d11986536c54a843f198233126c6c4cf099613446b183f51532330c1f58d090892125c26784d10996330c64f86ed0992070c66384991ade2c6c664831d0d6a560a54cc48b1532358c1fa84d1099612346694a999ac60fac54c8e9507d6113c2238e84953334246b1848b07d62a626b5c7292c252a6626583f509a20ec41fd89e30c9e196c3728c49091e113c58e93cd18ea0c6c9198d6b153203dc23884052d2e122415296b29adf4e7c395869d03a6584cb634d63971a122c6b14d6b8dda070c0e486e528e5358e1f58d631d2a2e342238e8508f61174687ce6307aa3932223c3eb0892343c2238ea70ff6100c20387e51c9a35ac29195489ac7134426684cb1996358c5c683eb1a12123c5968d8d0996133467683b109a2332c1fb89fb0c9e070c3728d6f19de314c9e68c7d063648cc554935b195e59ac5c8466d8dda070c372831d0cda3a342214d8d99d657e42b6843f0a922aa46c4c0bb085535be26584cd13f616cc3948d010da5358e2468b8c998315ac74a4b8d87d6133426784cb19ba32a45c68cdf26621cc455084e304122c94660849719c1330618e805f1a5d2e3626784cd0996337465484d119820fac37681c31ac6338424c843f164a2a8418e93552b06338c1b8935b1719358e26684cb099e3374a6d843f1541357eafc856d1a9315242154d439a5e34f618e8cae9a5f1bb40e181c90dca48d2691c3e31a79193e2a3864f0a210fae3fc83eb0892348c22e8e811b22370a691c3e708920fac6878d2e8ff30f8469143eb87c2348c1f584090806112426684cb08d611746a487f9088e358c7408e6b1b1a350c0c787ef102a130a6a4c4d1099a133c26587ed1a92357c1f68db500c6354c9c88ea924424c3c665848b1981352640987ed099a132c6a18e6f2e1636221f5c449099a132c1f58d6f1d3611ac22e8d971d12063cb86844687d711241f587ef0ff635221f5ce9b080a39dc26884cd07d613c4235845d1b2e3a2468f87ff0f2236746e74e598b061442729c24b17ed39062f1870e8ffb1ff442c4db589a21334037857d07e534be22e8d2e9b23111c3ff87911a1e36742358d909b3b00dc4124d838e5a17b26a4c44708ba3a22684c3b91a1211226a1c4d1099a) (ReplayFast.packedGroup 6 0xe4c1c343979b660cdc019948105620ab40978d2707220e4c9bc8e09070f0e1c5d78213055608ac495944a870f0e545d1433785620ab409783911ab613ac1c094331c1237e4199942d1c550ac60978db30e061bec0e981db07260e5458e8b251c56356c1c081ad28662cb46fc8267049639445aa8aa11c8a12d42718c1709763062156c12f1b6633fc693838707260e541d58e09055a2e945e182b11ab60e04a1980f71bf20ccc19b827f1c560b940d68e57168614942f981f1044206543c387710f621d1406f82b2856336cc019821f29020e4c1568bc3072a2e941d58e09025e36cc1c887870f161e4c90d883b056200140b480df01b6038c6c083971bf24aaca18825b1c7639442b78521295a4c5cb8185a126fe0d9434787aa872f38fc1c982ad178624c41ca8ba5075638240978db319fe349c1c3833306720a0413f824f1c560b7c1728e171cae149411985410a8638d423d8bc708ee2024402877f072e20c2158cdb3006652041c982ad12620ac2156c3ab1c1204bc6d98cff1a4e0e1c1ca82ab05e6385c1568e2b05be0b846c083811cae00dca40884d0f0e185c3c283a9124e38eca318df906520cac19b8339050209fc469894f03ee1c7cabc47859b660ac61588d268c2f349c109839512722ea41158734855b04bc15682ab1b660e441ca83331bf24aaca18943304b638ec7288d5b0ade0ea4290925b00664c5c3c3879106ca1e145d443ab825e36cc693821307220e4c1ca943f09d638fc01983ab126a360416a82d928ee0b7470b8e2b0bde141c72b825b0a4a087c6fc87870f1a210c5888617293e2ea230bc3650632185a588c39317860d8c1b28b430c2e0454a3d8acc926b0e4c1c8943f1c7e0eac6d98d2709d600cca4080dd05635a74690412f9b66349c109839107260e54158812f1b020e0401b9481164a2e9c49a822b043e1e1c39a80db01ba3824a1f8e3e825f0ac41c88b2d17620ac41c88b2d17a204bc18b8319159e126c5eb412f8562349c1ca8391165a2e9c1158b112902084c6d98033126a087c3c38735025e2f4407b8e1706520cac5678bd703ee1c7cb6d4b1187220ac45968d270e061bec6ad84eb1c120bcc70b8b111c562ec41718e571c8a1b5c35a8bd896230e445884b2d9a4e0e4458e8b251c56356c27581ad1c120df417982df1c2d0ac61c8839317822c94275838105623822592cdb3010a09cca2d94311ca10ac6158839307222f0458e8e2b1b662c941728e57294e00b46904b2587260e4461442b187260e445e08b1d1c562c941588e08964b03541c88393287e0b2416c8e3f01ba3602158cdb300060e441c980db1b0230a41728e570a4a526c1584b1d9b6609c41318e51286237e258dc39107260b541644b1185be50b2550c4071ab521f60fb81fb146116962bb85a48a7714ec6e2473ba992040a29dc87d0fc214ec5928e491a7255143c5883b0e76101473894b308123a7243ec74f1cbe0f7469c474f89ae1364430473b9a72359c39d8ea10a4a1d3c73895091bfa219e06595948e9f1cec75085251ace01ac019853b04461e3c3a9925e8e771cec26b84d9008e0124711473b9ace1d3c73895091bfa01a45508e4908c63a0c1d5873a8e9f359c1d4806b1542392439dc73b10ce21f239dc0330a76084439d874f24bd14ee29d8b2c9543135c26c83e507b21f844308e5e90fb11bc6c9453b88d214ec6fe826704ca3a745c68d668a773a84a848e7116222c6c29d8d6704e601ac74e8585006e219c550852504225154a848e7107521ec439a8b1d10fa379c0238d38963b0cc41a082b51c1914ee7508b1b10ce2c44a848e7107522a8429280751806383462687b10a760ad429b8b1d0662378c6f34c4d806e1494a2a4c0380ea00dca848e7107522a8429282110682097c12c856f09fe0a346f38d13163b135c26c85430796397a58dcea11b262c7458d87e10b0a54245c6840d08ca3a0c6b3803315fe1ab45c8c5251bd632c25c6c409165b3924592c3e31a712c766c9950908d6102a58dc3e71a712c4638086f91c5e1b5c13782711ace3a742c28aff0fc20f842048e4895ff14a42f385b690cf037406d8866954317cc2f888679c1a53fc74147f98be21132376d4a504451b9625f81f32535199e0ba8449840a06ca130c3950ba21c3a0e4c1f31805070e333844904c2184437684d10386072437284cf091612642348497198e327c58d831d2462348c3fc88618a920f2a0bec17d1899199e4338667099e132c26884491986218423d8481091a1fe426884cd0996332c4f289e309921524350856d0966076c95248678996112426884cf1986123c265844909a2133c66182610c221bb40e181c90dca2c744338cd308d24f846918d0f18e9219e265844909a2133c2468cc290c311a4130484b9a861aea375c44f0961199e130852b0a661fe2224cb2515421124333848b093235ba333c4cb099a2a8422484cf19ba123c69e8b2c88932bfc5508449099a132c375884b19de1ca4657866719d5212e5508b8d10d61f6c42f87bd15fe112437984cd038607242658caf1622596a375caa1171a219c4258aff0892098430886ef0dd613340e486e509962184b428cea90c31ca46778861195d2e3613086110dda1b9433448618de6217c43087bd10ae1aec588c35f06e20d946298b91192e4814b0282a905fa31f257fcaa10892))))) (q (q (q (ReplayFast.packedGroup 6 0x360247cc6ff0d1a1bf438b84cb075e0ec41d9816303ae0764244842d1a6e12fc467891f11f2243c48681f9071e04b43208cde9a6f0ebc37e83b303ae122434686110dca06f496d83711042233c48f890f10c60c74a8549438c22250c38b84db09960ebc1d883b3097e2454467891f07d64d5c25781f9120a058c0eb81d90dfa1a3437f838b085a1224486890f025a190466f88f9038257a418e940a99bf17049734943837a0ec41d981ff06de4b6c94d881f104e1a3434788570fb612bc66f88e68d73184438b83ad0762338435c84b91a6e281447381f9037a0dbcaf4831d0faa1f4c4318857081619a42c986e70d751ae635c894325b606f24a1cce10e2e207c41388570fb6250c0fc81bd19bf0dbcaf489091409250e67088e70d1e337c35e46b999c21c5c28684fb0a12140c46a894303f21a3c26f881f10ae1ae42c98dc49a6f338425c89429a470c740de4cdf86de06f2372c6e5253607e446749dd86e206f24ecc56b048d27561b88934939b10d44ef49c9888222da3cec5fb0f3927161c4838f038225a24e1c5bb0b7a26b64f28d2112d126a63b987d3150d265e1b9894692bf596c1b689469277429c88782651fad24e60f881670331242634787190d792386044939a9177077438748b18c9a0c323cec0e306660ad43ce92a680db05cc1aa404b80da012a43fc0090fe60fca43dc02d10ef14847304831856e0c3418586fd12711f1e0d680a28a87128c6ed404f8a86013a3cfc9a9295227e23b8c4bf097222ea378c01f0a12097461341bd8ee2273437881bd13ba0eb41d8877f1386373c205477f875e0ec4b2c4771837a27749aa86f183820a9c0de89dd0b7316cc6e241bd8de227542dc89cd037a24241d683b11886270c21b8db311611bc62dc89cd0de20ebc1d8843510ed1bc622088b08b7306f448486ad19bd06f669181c112be0e3c69b89d91a861c4c2dc8dc9139a06f4378887b0f8e4dd449d46f1899a13444e49519138506f66e489cd0ee207b447081bd092627120dec771037a1bc469b89d90e2616e40e0895f071e348c6a183b3076226b41f589c9099a20c440295c48ee3348c1d983b1135a0fac4e481671a6e27643898d430382257c1c785b9099a21fc6e489cd1b861dfc3b889c5025a12644704771875e0ecca548493132e04ac47046f187660ec44d683eb139212f40b38d231a6e27643898d430382257c1c785b9099a20cc3e7931f0de21eb44178771075e270c62189d52cb222c4b77879f2539348e1d883b30d22348a6e4c5b91a6e27643898d430382257c1c783b10766132c0f984bf09be207441188332812348a2dcc1c112be0ebc1d885b90b8210944e14d379b86125c4e687171a6e272424689c50382257c1c79227025a126c4704dc38382257c1d783b1014e02cc43b88b09a6f12344e28497139a12fc38b81c112be0e3c1d783b107660fac4d684af26ae059437f81d9085a270c059849b24a22382621c3af076233ba43bd659138507066e48dc313ba07046f18d3713aa34844e184fb0a120ebc1d8893b070616dc2cc91ad083246ba0e0cde31b92370c4ee8d3713aa1c5469089c30b76134448484fb0a120eb41d883b307d627240b3868f097a24ec2db8599274e21dc4388777081e0214a878c43139a07040f6882f11c2350c24e89d89bc7370c6e489dd12120dcc49d4d37854634da6b7c9151ade248a6e4cdc51b92273469089c31b9f16cc21a89d49b934d5469b4dc5875a0ec42054dc39a6e36d61d683b11b67027c2064d97875e0ecc095812d1b2726846c8d4a913e536362cc94049177227c67088ba9adf35bc50a4d81920252a44874d6f897628226b3cebd1d6e3ad26adc3b1076652f248ac915097a12fc4fe4915923212e448a4d43875e0ecc3218641132e52a44e24d37854234da69ec12308e134e69b8801f075a004c1d880a3081934de4588d21138610e44ea4d218ba63482691c9ad0d1e0fac4e44d21875e0ec4062842c9a27075c0e781b29a1f0ebc1d885c7085933fe13390ae8dbb33fc36e90d299ff098c138913899df171c2124ce182ea4d5a66fd3712d6d3376062908099a70adc1584cc7a78649da661d4f5249203bc916416f82de04340d947c383f249543e195c6833f067c1774caf84024f5a654c47b08e1327e1b29404992f1c9cb514c95885e3162636c57f0b021c3a626d63b2bdd30a61b68a48982f13dca364c03985e2bd418b8c4097b34a0c94790bb0a2a42e2315c6210c5614425ebc58d06b12f460d69608978313fc2004bb18be60ad25d4cfa5031e40325d3c12d24ca4ffa5d2c0bb19812e8e32b95d4971b1554120924f047d2d66040858f04b92d5628084f90ad92d0e25e8c42878b171c1e2842a965b096405f9622964b0c5c9c94b1d89ae4e12588d38105a1115e2f880dd285d05e60bc845709612a861a182d08853082c03b84290e1a173cad6494fa86a2cea49cc1d706b124d638c8167097a4e6a498c25900f258ca1cbc521072d24ae0fb931a924f038cb8248d38a360882424c5650ad214423d5d5bd03d11e167d382631f7d185e20696cd0829168628284fd0ad9146613a8f9688ef21245ac43ab8a324bba1cbc03304e6532a1c3c4ff09ee15b219bc21b2d890ac6326830e855b3ee489290bb04ca3f92097cdb3025e0ac41568337290200cc1cb8d81070e24d470443879a4e) (ReplayFast.packedGroup 6 0x268418d812b1ab627f445f81f501521da49e740a9917e02a426689c50f7a1d1433282fd02da0aa49da89b68027004c24c80ad051622fc00f84990b720daa145c0ad003e10f421d85b9118502b600f801309320ebc1d896590b7202b40cbc42f087627a2056c9e508622832009c01f0e9a004c46c828b11d202b41d783b12cb223942dc843511d502b66ad88e7119e1dc440f877303e612ec0b38639075a0ecc44d80ad2b9e065a056c50d09f6142428180ac85170a2c00f47718e3a548235cc7f710a632c2332c919138a22fc0b380a90e89004e009876d0faa348c0de871f1b51004e00f80130c7204b41d683b31a4606f4ae7952280271d3447e8641025a07b400f8665130a1cac00992f70c2206f44bb88a90e3e017c9184665875e0ec435c88a92cb225ec21a86648e9b007c31e9365130a36d445486b9888219962dc89888c7b0eb41d986391a790a2e1d683af26aa34e433240ad81122352011c7290d3e16cc36c401380460eb400983b326ca590200fc01f015a26420e0c3af076210f421788c72cb227aa056c50d09f6007c31e80ad037a25dc496885d11b207dcaf487d50fb21db4411828b130a0eb41d98471091603dc0e0897c85174b6c25c95d11302338447e41c1825a548a07dc717186d02b600f80ad037a0dbc49640ad837a007c24c80ad19c226149d188fc815b143427d801f0c7a0eb41d980ad1ade045c23840ada58a261200fc01f0932007c07d80ad037a070469082a1053e2a6a0e0c329023a0704152828b06de4b1421e8770851710f445141c1854e081c95f96bb038210ec4a541c18e2e0dbc1cf92c50faa12e44319357140a2804860899c815b03ec1d783b1085e10f405689ee81f703ec48c8a150a1a13ec2848503132e007c07d8919142204740e0828b037a07c451a86b88dcb0eb41d78665aa723d2a145c1d1040e22fc145836b887e2832145c1bd117e070448c8a150e26143427d85090a060ec41d98d0f13ca0a2c4db83eb1ade27f44a3816711c10a2e194848f13e6133c3728713023a0eb41d9869102ca0a2c332861108e1070650a87130abe283462189e5038206f448c850d09f6142428183b107660fac6b789fd02ce251c47082a5117d07062ac8919136e059450a869106d61c4c08e83ad075e0ecc238848f0c2227cc26783c10e9a07349ab81c11ade27f41ce83e5237d03ee50a8a110e26007c08e83ad0766080467089fd099a1a3c238841b091e18444db89f302da03ec50681bd06ca1d3462189e48e9b06f419489b70dca0a2c33483190d73487c4d0428b8dca2714434885f100e1f1441795c52ad20cf42e0812913420aa44b48235061503ee37289c51386157c6b6401f851603ec00f89190d7228341d683b118862794206809f086622fa35cc5d70d711b961d783b30c82190c6c946b9851603ec00f8919024628344e18a1514221c4c4e283ad075e0ecc2af8ce108e2127c4fe8611295213343478d6d0c86268207dc01f01f65ada20dc37524e10e8e2af8b66873b0ebc1d98f5b09463d620e0c3ad075e0ec48de40fb81f64cc49b8889e81f7032469c40adacb2232a00fc28b003e28541ce8d392d6d007e145801f11d2284437288bf015a25a43bf89e50166170420d40ad8dca22fc38981ed1b2e224c1d183af07620ecc69081c113ca0dc418e86b909a21f543ec87d10fa61db43bb87cf10ae548c07c80fb054628344e1841b038a02b43a6879f13fa0fac25789b726ae1bf4a0481d7091219044f9479f897a49749d3819b0b3252da372cd970152106c4e18a0d188627942e0896903820dc418e805f2b191ae618e959888371c4c0f68d97138a0ebc1d883b3083627f49ab84af02c6075c37e868d091259dc4f9441b8e2607b46cb89c5075e0ecc266868f02ce072cabc8833134219046c840a98152029c4d6401f8306007c009879f01460e7699896b685171ae414584bf0e2e07cc26f88270fb64cbc0de428b873a0eb41d9828b1a7a233a145c39d075a0ecc1458d3d123d0a2e0fc86b90e2e0e7426d84cb075a0ebc1d883b305161da43b688011042137c23881231a6e24541f59357095e115448281d70dfa2434a04848908364ffc487428b873a0eb41d783b3051652a46918d3d03f20eb41d9890f025a573c0a7428b851607e41d683b308e203dc091814f0256240235cc8f1143e0e741d683b308e203dc09189230d72207c3b986e50f3f0eb41d8840c8dcb248c3cf81f9010a1b940cb479f82c6059c9ab8a088dcb021449184db097635bcb129357137e058c4aa836703291ae638e81f909960ebc1d883b32a422824b129357095e26fc22a816303ae1bf4346838b13de122421b843513f2232c50d812d0c820a8c66f8970873b0eb41d886b9073a103404f96b71196310c21b89ee873b1ae450f88f10c22248c0de871d03f20ebc1d9831d073a19a4a8586430f3d0e76434886b10461f6ca90839d2c4a0d8c4df46b98c221ae44a188f90382277447a83b107660dc4ae884bf0dca0c74346868f095e239a4eec3b10766247c1b884bf0dca1a3434784af140923e635c89430e2e184426d83b1076623e42578d6f037a593c96d8821103e209c43188570fb6277448f8a0506e224224eec9dd119e34dc18e866893bb0dc4acb8909063a239a47cc4db11f24d5c6b786110d1a1b944ee88f49a6f0ebc1d986410c86)) (q (ReplayFast.packedGroup 6 0x1a442a0837f0de205d44ae871911361d3490887d310ae1f442ec8925071213f4285821b26e208143bf951912d616dc0d888a512c2166438a82df29b613442dd9557280e25b23b4c6f112de176449284fd0a16141410d87690972259c9b8849712d616dc4b6856d0b32157c64c476992de257444d874d0de224949b6859912d64dc43b446f191ee25bc2a0838307622594492895d11361c640b384bd11c222943a6936d0b3222fa2ecc74d0a8220042ec86f107620e0a2ecc011003a2004051889b12ba4d544b389a90022007440080a326aa259c47b85d9010a150444d951112ca1a741d8837d0c721ef43694801900222349b28966911b027c2cb4801813e22943a686f111461dfe9b8951912d610e44b0474d92ba07dc0ff880111ad1bc64b7896512ba021444d89250de216644b5874d126a23da3a6c96512ba226c9b8936f12cd1bc64ae8719010a226c5a188f7013e4db425c896726e20a9a2ecc0850a82226c4ae85930de225bc38c85d911ee0e0c0f883b1168625922ecc6f109fa142c2db809f0bb11bc62d9896b0de2227c47b46f1924a25742d9896b0a821b3c3648407010a226c00e80110306551c05187d925ee1ddc4b3951112ca0ec425a837d03b204d43cc843512c1150600e8011111a23dc2a0808501461d34378877e8a83257444688f703e215042c9889b124a22dc15388a5011216cc4b78719168625947ed84bf12ce10cca8c8960916f223447b88c712ce22dc3bf874d843a142c4638967116e25bcac9895b12ba1c9444688f70e9a2af2463c54109fa142c9aa93310b6d22de44d895d150e1f4c42b8725111a23dc2a08593043a086c37884bf075a1d343468356911b150427e850b111a1f8c454c88d26ca259c152888d12d610d49ad89608b2f10f445245418a82165c446c2a70bb322a445245978a82226c10d8925013e200a2a0c21b113622dc83c90b30aee0874844821920de36c44928803010a25741c4888d003a142c00888f701463bbc02386f112de564c9aa895b12ce0ce439288c7150e25ac3e885970bb2150441748c79136086c492880300220074461c2a501451bc644d895d0e3224d44b283b112b62af437884bf12cd22de44d821b124a200c00e80111186028c46188a5116e22a44b548c3916e22fe152896a916f226c49288b70436200c2eb82a7013e175c153895d0e4624941338085113623dc0f895470fa6215c45f896f168625941d8895b0d221bc41d68966917f25742eb82a70e46087428586ad2b26256c3bf8abc916f226c10d8925223222dc2eb8599054e25bc9aa843b12cd22de10d889b124a200c00e801112d60a9445280a311534dc4451c43d12cd227e04f9365114a11044b3489b924a25741b0836f12b625bc3cf89569127021455e486982460b9a42fc4bd12111c5638a85990d7520ce09182ec90431c546c6481f843a047417548018932259a1d8c17f07611ef69aa89670e5225ac21a8c5f12c11dfe4b789570f3e256c0b2863926aa259c25d89650d3a07cc10e82ed0db60ba436b80f70b660c54492896b0efe2574aa3836127311dfe4ab896f0f3e256c3bf895c8f3f087410d837725a51dfe4b7872b12ce07fc393896d0e22255c10e8363031e596c3ea86390efe1b3c17682e9023a0c7c46b814f12b11dfe4b789570c720214394896b0436032436d892501161dfc3cf82df20ee09b4aab479f8436403c7fe859717a91dfe042821b04e631a4aab82df20451df61fa8c5a8e9b256c47b80c90efa25bc99787d90fa21ddc3e292d700621d323bec95b11ee0d8c9aa8769a58a259a3a6c1f106c61a449b9933504da2bb2378d4db12da126424588d729a2258a2e6c5cd05391b0e10281b08d831b0c36f86c08dcb07cc92a428b8f9a208c145467d85860d72334c71d0129053e321812b0eda1efc431814f2b8e19a407b93ea8ccb11ec994463d86b20d542dcc58d25511436b6b92e127fd1426339867d0e1d140e9398f270bf63dca27dc8fb130612ec4bf43b1843a086c354835c875f07c40f788ae875b12fc35f42fd85fa3cec1ef91a485fb0f641eb8f44815307dc97995228027004c24b80a9087610fc1d688be8153004c17e856b01510bf61d783b105fa283421789e92cb210f446143b3973a3cda1d6c3af076210c421d965913c90e8e3938b5a873b328c645436b87ca44a217ec49700250a8e326831085171c5c26f41c1814e1df4b7741bd8c860c6433441bb8dfa1b5a0cbc1bb242502b638d83a2804707dc221401f8b264cd2009c013015a231c00f89eb188610fc50b401f802602b4463801f086e284200fc013015a231c01188ed003e356c50283af0762122c4fb805f07820e747ab40ad8026065c0568a10832f4d5400f40ad8026007c1d783b12cb227ac21a85b9142d008e009849903822842009c01f0b720ebc1d98013015a008c1d88a95032d004e00981bd13ea02b401189cd075e0ec4b2c89c8837b16e400f40ad8026122c3729331188622dc21989de81530eb41d78f4a8047004c00f83af076627cca54848f134223a405486e5004607dc0de402387622e944f2831b0256356c4fe84cd138a008c151896901661d140b3816d12321bc44db40238fa2008c4db80ad123218f44c240ad837a0d8cb2d40238a1a13ec2848503004624644af81bc80470de401140a9891e23a41d783b32952) (q (ReplayFast.packedGroup 6 0x4dc42c9821d21f2093434888c7041e1c6442f87d10fa61f143d2885714ea0cfc13c86bb01c205ac0428033294e481c112822b25d61e1c44887348d5f172419b813104961da427e850b075a16dc9b88593049a166c38c885f0fa21f4c3d487a526fe09e404281b7024625e22cdc9cb115e10dc4e043ad866e09f410d85c90ed2200c04f82a726e2065c12683ad139622bc25c8437138e27040cec17503390eb619b85c90262092c10d876904fa200c04f907922320a9c9b8824d032e1ac488d86af0b36087487c86910306217c3e887c5067e038423692432039067697583f503a24e1a098c5c9038226ac126819709fa142c0ce85b726e226d41cf88d70faa05d440293fd115a04c490392eb086e26ba098c21d0432101c21b84b1096a26bc22786fd0dfe4bac21289b103be4f2c1898131132506762e4833703821da413e821b1006027c45682a726e210f44da419783821da412685c9032e06744d583ad0b3226e49b884a9a58a26d21d6c5c909521da428590af236a099457f8fdb236610241f091a2833b1da42e483370436092c88a419783821da412685c9066e007410d8011033a241c481824b0d2206fc48d81971186594a0cbc6910e32327c0cb9334833b0eb40e08769049a172419b819d1356092c0b293750f9a1f2c3e287770f5a21c4b778821115e274497e87e2833b1da42e484a919fe172419b824d265e1f443e987c526ea12a442b87d90eee1da412681c10b9242bc132819d12e512a63b4821b22290eb62e4824d0ed207041d68337120e244c481868f049629d40b681bf0f9a1f2c3e2891b0f9e1eb43e884a926fe1b041f48ba512150eb60e08769049a172419b821b075a271c4d98719049658ac55e827320f10eb60e08769049a172419b868f02ce0eb44d5824b26ea1f343e587c50eee1f3c3d688712dde12a441088af07d227445d287e3a6fe27021d6c1670ed209342e4821b0e3207c43f1939a83831da412685c9043a086c1d88355119605cc0e083ad133623fc0f884bd126a1f8ea92936c875b0eb410e821b06ae1bcc1aa8173076209343f192f705f723a425f82fa8fc7087410d835502e61f8c04283ad0382093438c816306ae1a341d88769273621e4152880090f31c6499a86bf03fe07dc43c8917119a1f6c24e839b063224723f1c7e3075b17240e0824d0e32087410d8355039a0d5c379868d02e60ec43b4801d0022028c36096530fa6215c35f84e3075a23a648984b9122d0eb635f83ad05f712f44fd41c1843a086c1aa816302e6232c1d88769049a172419b838f003a086400889c7132a241c26684bd05f622bc05183af011207047d782f91f810bee17d87e28ef30a944e842fb843a086c1aa8173010a241c12683b1138e12f44658995039a058c1ab86f30d1a1da419b838f0432138c8a6911521da272c17d82810e2e1de23f1c7690b9213f4285821b0fc6200a3b4c24d0b92087410d836f06e61da40368906849b172410e821b13b609341b0836d137a01b4490424d93b6093418a898f063e0ca419589a711de28740fb871f2cb6119e0a787d4849b263c10e83370b9223a4125824d05d218cc10e82e905ce26f423388cb134e276c19b820f0432287418c846f2286425c875917322de08b42938dbe91d3276c10e82190436438487c910105e6269c47092cf143a0c7447748e7932623844dd48698d1a1a3c348962c90bf2a1cb5e88bc8d831c64b5e932f1139172610e893712a61c642e486c111e607c499787d90fa61ddc42b886912520b9c17480f70c22217c4a083b112661a440b286bb032a164c042939c90d34cbc3ea81f10e3224a418a831f06520cac49788d1029e2532360c9530b9224dc38c86c1062a0e6c3ea8929063e0ca4195892f11a225340fb814e8d8324a410e88688b9324dc10e821b0b920dc41aa817311e5067610e819d0d8203dc9f448e586520b9a470c21d04320c9c45845c98b9224da46cc63f2531235e4de84b91365235610096ae919f190441748cb843a086410d835706aa1bf4ae448c7866e086410d824b06d24382460c24b1299227e4818089115915061b088a089a31564123433789a20cdc14f889f0a8210dc15088c0917f0c7c18545418a820a844f34337866e13441508a0b053e227a45bc33905f20bec93f48a9993e4db42cb48a5adda0df23d3c7290f4d227e19b84d10a82229444f88bc914b0cdc2688541088210e44f148a3915e22b41b1889c913f10d4459489393a21c9450c89b9129213f428585b704360e0c48d8803097e224a44dc1230361214663f885129d111d623a8a0a911b27ec44689168b930d94499433789a2172405c9689066d2006400891b143224d44ff48018e4620044908a07111b059c9cd48018b3223cc49a89408f7b1ef4479836312651ef61b0836d12051dfe10d839c8ed324dc4ed836913551d3623582ea8b9313442a085c90e9a22cc21888c08e9b10cc21f89e68b93086410d85c90e621c5614e86f183a2138a2ecc08906e624d22ddc1df0539165e45c83b11159150606285d3066d1346268854112ce4d5415384d10a82259c9aa88a500321414219848b12c20f44b7b45418a8223dc44d895d258a12ec21d843d085e25944b588a525fa25822a0c8a909a313444b3876912ca0ec42a0837f0de205d42ec81230362080c2cb44d192de1da44b283b112b6) (ReplayFast.packedGroup 6 0x26c4043897313564f743088832838b087410d80e125a622b40fa831b13560e843ea814f12e50706070821d0c5e065e19582e8822b021c10e811511c9021e04380e126aa070419b827d054e065c00e801111e6028c11541c1843a086c07092d3032e1ef448341978382087410d80e125a60cdc13e801d0022071445088a30146065a0e2c08726aa03820e0c1f30192087410d80e125a60074008824d014607040e28932838308240e081f3010e0ce40b384cd066e07bc053821d04360384969838f05021d140e5827b0fa21ebc3e6892f2d7a0e6493b86e305e617d2140c21d0432132c4978ba309a1082612681f30192021c00e80110502028c1d68208899704ac265420981c21cac269821d04364b4c10c8993136624cc34e824f01121b5c7e08faf1ab2178c179870f09c63f2c33a82090c720cba1d6c1c10672093404380e1128216cc12743398192007400880a307590a060e081f303de0324043821d043603849698337003a08640088ba301460a0419c827b099e37dc4d8824b127d0ce619c83ad09a324fc09684cb893223421d6c1ef066e029c10d80892ca61e8a19cc0e1043a086c96989b1025a126446e428181c21cac10e821b25a6058c0b289b30d3a1344916427b866e029c1c7821d04321d140e587d10f5e5af41cc86e30e3e0c5414388b1118226ea127c72b2501093619b80c907590706064821d0436038496989ab066e007400880a3126e092c0e041f383e60d8c1b3893683e7087410d80e125a61ef44d5419d935605944834087849a021c10e821b01c24b4c3de8936810f09344a288f303e6087410d80e125a624cc0b28087033a087410d80e125a624cc8448339066e0864837827f0502093c497893709960cdc1c7821d04321c9454387d90fa2072c46c882e849f0cdc13f828109960e3c2e4419d849a2514349824d128a23cc0f9821d04360384969893302ca021c19b824f003a0044051819d0bae09ec2df8fc10b6650dc8a745bf866e0a0445080a709960e3c19c85bf125e172645b8725126d16fe2658337071e087410c8ba3127e24dc3928a8711c21f44467894c84f7175c008801d0146038410c8faf0b6650dc877424d810e087410d80e125a60cdc00e8011049626d42df824d04ca09ec05188ad1006172422089b88b9316cc070427b854a087410d80e125a6240c10e821b01c24b4c4dc89ab150e1f6421a8777135e54444d9869d0b9109362df821d0436038496983370496240c126808504f62a1c4d5427b843a086c07092d30fb21f4c3bb87a52a2209ec4d985930d3a1b643948c5f137210d44d7424d843a086c07092d3100616cc12645bf843a086c07092d3066e092c481836d13550676450894508822522043c087128a067404385bf0d270a9421d89488b7f087410d80e125a60cdc49b88f311421ef40b280a7150e4c243e844a1866e0eb613e82a6833b021c10e821b01c24b4c4994087843a086c07092d3010e26d44d5819d054a093621d89b8810f16fc1b3821d049a038419b82a5010e272c44a8a0b2a8e16f40df87d10d2a1a4c3d48287015e02ac1d684a11305021e10d8367054a021c0428b531e165a5410d80e10d5e2a1c3e987a504f2164c1f186db08d24442357c0e10d3a274421a89c10b930fd462f84af09a3117c36b408784360d9c15280e1010e274426889c70d3a172421a89c089a3086c25d9114810f086c1b38fb7010e0a94b2981f302ca038419b8219150e4f143e887a90f8a0cfc34686e90d2a1a4c14380af0d5e17244ff889109a117267db85c9222a063c80e46af866e2a1c3e887a9050e02bc9bf82a50432279c44784d1abe60eb426845c998be0fd436b846f081916fe12689170b7e0d8448345bf8b7e086c19b82a51236086487085bd1116241c7858a87037e011c3e886950d260eb43d480ab050d16fe10e80e111f6128631c82e8875b086c83c821d21f20864870820f048a445c785853f0a3600b43c1882b0e821e5415593ac849b086c070801d0022028cb29819d0382245c44e8441123608ac2d9821b2ae64212115c0e1043607162d988028383086c1b388211f6d0676008801d0146087410d80e125a60cdc13e87bd032f200c098c5b3054d038619b821d003a083c10d80110b9209343b481c1032e04c40ce80a32ca61f2c17d83ad0d5e128438c86c10496231c34887d10fa643e483c8fb70f521f1442b803326fe4dd419f86bb1116242c0e280e102d6529c1fa82870456444c2df887e8f9717240ce8011003a04c40518769049a0cdc10d87cb04963edc3f189071043022445747e3866e092c36087d10f521f149bf8a7526ea244ca8c890a8f97142c2e4821b0ed2004400e8131033a028c4018aff0382093419b89ab120622b444f86c1014e3f743ec875d07ce220a0cec13103821da412685c9066e067499894db0f96092c4d58903137226ec0f885bd0b32157caf947cb89fa142c2e485b7026207043b4824d043644642cc89b9123627449b993c3265d06760988197038209342e483370d5e092c152819c8d5f240c25f89b4875b241c25f89ca833b04c40e08769049a172427e850b043616dc88c85991126282a098c4fd0a160eb42db82a509fa142c1d685b726e2065c12686af0262272c25c819d138d04c6357821b0ed20cdc2e48131049641e428583ad15fe445c28d84fd0b6e)))) (q (q (ReplayFast.packedGroup 6 0x86c0cc812b05ea0be4477832921bd082619b824b010e0d7c3d787cd050e1ba49b44199810e0d7c19b838f043a086410d833b21ba1f340e5812b05ee23bc19490f681f703ec25088a7115e07ac2e386ad010e0824042819904f222e41d883f50efe0e0a13cc08706be4dbc45e4199914e22bc38c81eb010e0d7c10e93712a321cc444e86c1117207c43ec87d30d1e12f40b3877710ae066407b890e841322bc0f58209117a4dc4a8c889d13aa22e2104c8a1115e07ac2e3808706be0cdc38b839f03fe1f643e988230f4a215c10488c50e5a15ac937859304f222a412584b90b2d08260f5808706be006428292c50dca12e444e828b117103ee35681eb010e128448580fb04120e0c1d882fa8413021c10483b106ea1aea104c5c709521c640fd808706be48443e887c50b8e1af4104477f8f3207640e8889a8413082421e89fa8d7b0064282828a8bb3113c1e844a9803214144e584b9138e0a2e1fa81750962113c1e8842481f7128448586ad03d6021c07d828b07620fd462f936106fe1a34254843d139512a60f5808706be08740fd871924224cd43e9859310ae104493786bd0bb2091430882ea85170cdc043835f095224dc3bf897510d2272c4e38375135605b414593688953021c1af84a9258a27ea254c1fb0e32021c1af92110fa21f1419b850f09fa142c282888d06ea12a453a89148953021c1af84a884130cdc104843d14ea26d2446c43d130503ee485808706be03ec48392c5122d03ee04386ad07060ec41af8919011222344e580fb138d223604483b1010e0d7c38c843d11192466043835f0a1e13f42858505126e245696289469217242c0f5490f8d7a1afc308859324de0914175490b8032141497896f691c71d043c78c1c91bf087410c8325259d22ce1e88f4a841310f410447c78e2e12e495d477f83fa07d44e5849911bd1766043801d00221f1a1d7c72f25e907ae0f58915010e087410d83af130e25e421b898326e20e141be939f039a5bb21d7c4a1066e07ac0538087003a00441d7879f06f6028c2ec890b138226bc49e81ef01121e8c2c9877f087a278a3bfc1eb27e61dfc47145d9886607aa2cdc917092e24721d7c1eb010e0ebc1ba859b13da276c4de8953086e07ec48c8a130e224bd22cdc59b26e2278c21e81ea8b374dc40f584370b3625144da81fb0e3224621d7c1eb086607ac0438383076224f448589ed138217644f041eb875e22bc0f588c91166243c0ff81f7117a126444c490f914222bc38c8087123222b41ba88a6875f22bc0f588c91166021c1af8337113a0ebc450838307621b0445c87d1097a2754487936c83d722cc0f5842f117907ae043835f09324e7c44c8497091607ac45788c5116a1c7cae6831d2ad52466043835f066e092c9459210922b10fc21888b28fe316943f88dda921f1ea4136937e8eff017c3bf490d8a5216da484c0572a61241647681b09203030c01248ff81ba113247ec5050a96152402d802491f31c1437b868a91ef026406948f58a9a5b22315c2430539004e009862a9093004c42446a180261a82327c0130c9d05f6009817c91e3004cb7448ed80264e52475c0131a0123a600996de91cb004cb7348d980264d3246bc0132e01233e0099304919b004c63548cb80265a32463c01329e5230e00993cc9183004caee48bb8026591245bc0132c99228e009951a913f004ca9a489580265002449c01327e9224600993e4911f004c9d9488b80264d6243fc013186104ce009813290fb004c96848798026491a438c0132525217e0099284907b004c90c48338026485a09ec0130279009600980248a23004c288482f8d62139a415c885107a1852410c3f502591f8ea958efa8f97087410c832311611f0610e821906424b3a3dec4bb26b91e8606d85f31b5d1e0e0fb961c8ed3267c4cc843513451d1610d95ba8e3712cc30b46bb930612e44bf46af83b622ea34ac05917191a4e38d96b08cfb1a7436945f58a565a6a13dc50f04f517260bb867c8b7f0c8c66943c581860f122a7c0ef15410eae29383aa8a8307fc43e451f8e4a5a62268c0752751132e0748b1a875b004c13e833725b90ce6b0f965085ff00c4b0842c7863a561213dc651058d085610a87a084570e343e041f383da49520e2c31b279d045618b82fe81c3147c2ce4087838a021c07093650436045410e833703e608ac12590f90432438413d87290b664e3436c86ff0f4e0914880830d05e6267a0e2c22b01c209ec39481f3066e09f421e85b3038a1b64b4f93c5115d08ae13d81c5114210f4115427b8942021c04f8087240e128410180d2849b16f442841f3866e09f40e282a701c2021c0e2821b043a4b4c9b889b5087a22b20e2c9cf010d045608a8087013e04542a7808683830a944a4412d81761e6208ac1c503e609341b0827b099a05b40fd8337014e0e3c10e8219125204540e088d1129a1c7c18e83a10fb2072c095812d125e2e8c49f427b838a09341b080e109421ca44a092d90c7224a2126c4a112ea03842d993c68457021c104d371128907ce0e28541115d071610e821b01c24b4c0e289bb038225ca0e2c21d0436038496981c511ba04544b941c5810e087410d80e125a6071438e936513690716104821d0436038496988ad038a07cc4c94209843a086c07092d3063a26aa0f9c21d0436038496982191746) (ReplayFast.packedGroup 6 0x89472d8e551c161e3435885f30e7d07ae06b822b006e03dc3f08de9014e06642728409080e11c4a7f920b044a396c71e8e0b0f0e1e3410a80db0be61ec44218e2d24860ad430e818303d508ae3f081991bd2029c06b82771cca1c0437c822b0da63a1c905846b1c5908ae7328409241638b40d6815d045509de73287e109ca1c0437c84d309b20d7c36b82770812101c14086b5241638f410a82d518ba10bc627421586be1c040ee8e0b06b217ccb6c8dfb04c60ccc10a4281a416396a13bc35f04ee11ac1408e5b1d6256fc13887e90f22511a140d20b1caa08ce13882210f1a1e2c421883b0c3a13c494b40d79bd2029c06b873684570b7c1be803d0e020774ab0931306ba0a7c9e041eb866250f206bcdd50fc21c2c38086f909a6135426c84090da617b46e88a9b0d62176c04f8b9e814f1f840cc81eb014e0f9c68840a7814e35cc1d2818f08ba579474840a7862a029c29c80371aaa0894a0f878d028e210c22e84d309ae520c6b240a78fc2139426984d703aa077426483a5031e00cc07b81b12486089400280db01b21e1c3c7878d0f261d943a988432a5208cc08082ff071e029c0fa822b01ae2e3ca75861e83d71f840cc8281050635741d2818f01ee11c492194ff03d50a0e14087e10332482a140cdd51b6e35441d280f710e611c4a7f8daa84f3292452084b9148509de35a8e06841f52c46bb4209881211c20f5c0db1c15067630785108333145c28d8dd4803f007c2f6416d8bd239020b5c5ab0b6214420b4c4d5026a18bc393869d0da61c3c0a4c5ad0b6a23a2098c6310c461442094c1ab0b4d03ee05f80c3111d038e0748bd081bf053422b40af85a20b3416994de81572d8c25e8c528117021c1af833701f6037c46488a70f3e0dec45788ad113a22840f8816501161f343ec92f926d1022e19b8129015602bc06f88a7010e03ec464837b113a1e7c45681651142092c45781f1003a0044051888906be0874107821904361ddc403814902d204c404582ab01c622ac5d187c10f9622d444c93ed118904c606f80fb1192229c45083370f3e22b4125827d043a086c83a82a704e616cc87e408b841e037c07d88c9010e229c450837b113a086c10e835f1112007400880a3115e07c419b879f115a092c0b28129015e02ac0a4816901161d043dc87970e6a1e1c10c816b02da089427482b30262555c17990e68263037c07d88c9066e09f4098416d81be229c07d88c911420cdc3cf88ad049609f410d8131210905ae10c821b0b2609cc836874505e6392c11941699f263ecc0ca80f7006e036cb4587351f7e1e1c60e414981be229c07d88c90f3e22b404388a106be0dec44e8337115e07c418a83990fa21f1453a88b9025202940f5827d25d60a9a094c0df114e021c07d88c911420dec44e879f115a059419b824b115e07c41af838f041204a418a8329063e0e6444c88ab0fa204ac3d481cb0dde0a1a094c0df114e021c07d88c906f622743cf88ad02ca22841048337049622bc0f8838f043a086410d81291156052486e8def21ee0bdc0e54149866e0e3c10c821b0292072c17c82f521bd052610c821b1bae0bcc6f9412981be229c04380fb11920dec44e879f115a05944508209115e07c419b838f043a08645d1830b116a04a426781ca81bf03ec0f580df131e25d40a487230e3e261c42e85c70ad61e9a0a4c929010e0d7c10e821b2d7a1f643e887770f8a052447d837d01120ec4b76897f039a54449cf8982829324a419b808706f225cc53a936312fd037e19b80a703d6021c1af801d002205a43cf837b014605b406f88f31206092c0a496bd0fa21ea43e2828714ea1ba4489936902c649b20a4c08706f61c7c392859a81bf021c0b4879f06f6007400880a302da05ac19b80a706be143c27e850b0a0a037c499816502921ebc3e687d92d7a0e6436f86e30e3e0cf4144895105e623844974149866e07ac13e82a70a1e13f42858505029210f44a341498b8e1dbc3d393f30ad623444a68281063a4eaa06fc08702d21e7c1bd801d0022028c0b6816b03d6037c0cc87d90292058c0b3926d13650666043835f2d7a2a1c1cc871f136a26ec473849d062e23720a4c089066e029c043835f071e09f410c87770eba065444181c30396052446e83290f82091c4c982a70ab215ac51a89ba81bf022404381690f3e0dec00e8011014605b40b58337014e0d7c1c7821d0436092c0b287a31f263ecc6a982090a421ddc3ae81cb032a220c06f8149283d05b60b58337014e0e3c10e8219043624dc0ce89071356022412582091aa63ecc7d581cb05f204a445f899482d707ec0f7890682d303ec0b481fb13b505a607d833704fa021c0b489bd07620dd41538a071242059c4a98089099a276c19b80a7010e0d7c1c7816b110605b43ec877703960654a88814914261264477416d810e0d7c10c96bd07321c7c18a89d9143905ae503892112a602244ed808706be1d643ad87730fae5444b5e8a130e3e125c50e416981f6254c19b80a703d6092c0cc816502d605b40b48921140e276c25082770eae1d6c3d487d7050e1b8cb724277810e276c19b824b112e029c1af820f0b8e4dc45098a870fa21f4c3d487a5050609e43d180cd04ee00b402388e284f302141fa877e83330cdc12580a70412070c19b838f043a08640e58129033222fc4d341998432)) (q (ReplayFast.packedGroup 6 0x26401247ed84e615d4a1b47eb800608923f0d52d14ce47043ebc31910b91f0693e84008f5759ec53847a5874a0b323d1c431085e33da3cfc43117111e5e3cb843119291e5e625843b189112b6256877e8e9f1d3c3cb8fe904ca44aa3cbc26704e63eea3bfc58b08011dce3b98cd508662aca3b9c43d2cc51d6e987845a815703740c7803101561d7c08247598be2347a279d249261e53920f5c51d0aea0ea425185f1105a13cc3f687fb03d51cee018873b296d1d5e7cb90a1031e40023a7cf9d218609b483e474584ce426a0bdc17b02ee00923a0c4b30801121e243898c8e6f04ec07a47259126034a38bc1d126a11c3e1c9813703d11c2eaa083568e0f042408c83ac86430c84b364701889e308a37cc5272b7d1bbe1d6829c8dd30a345ac46e580aa01440f446e38062063c92546df834207a2360c121155d1af62e38799244257b235dc07d03d11ae618f88b68c2b07a447686148c63148411040498092242230dc04911e905b6024816c8a13012428446098092182230ac0492ac918160248c4c8b470124636459b809232ba2cbc0490f5514ee02485a28a730124a5a450f809224c2272c04916210986024826089b30124b7944d78092549a26ac0492d8d134e024963a899f012430244cd80925bc2264c0492d9512a6024920289430124b7f449d80923d7222bc0492a7d0ec602492a4874b01249c040f1809203c21cfc04913150cf6024923886770124440433380924ae217cc04910e10bde024923a85eb012493a40e580920392159c04924490aae024870e83d301240f4428380921814aaf4281a442299213bc04912120f3a047c0070006023a115c04904321b1436585ad257214420c2c02b01964dea06cc0d9030a0412107c58504b6079e5ac930e83c70c74b7141dda4b600cca1341d5987a0f0461d41078036097a071c00b26450126024853a814f0b640714049814e01240838229048d012605381e703c6134c0ea81dd09aa1364024846908d6058411584090362034c107827705662b041408a9a84ef083c0ee804908d6075411584090362100c17a874f1a5234b41418d04841f0774024846b03aa08ac20481b10806164c17a874f1b0e362c13b82ab041d0ace0ee804908d6075411584090362100c17a874f014e053470d8e1f1aae0a0e0c78af08457012423580a7050608ac17b8d4484570bd4053804908d211ac14182f90be208ac26984d703aa078c0b0849f0cb60acc30a88590ea60cec1998d8b2a1210146bd88651a990cee17a85f109a6012426b81d503c611ac0538161093e196c6969509080a345c4158d048667029c0a68e1f2a1210146fa88651aad0be671483331b3d08ae141804908d611a4053822b05ee1ac4714814d1b3d0bde6cc814d1c4d0a0e02484690df21c0436982f503aa078c23580a702c2117426981dd09aa136456081b1013e101417b82830d6233c454b42f7809211ac0ea84d303c6029c0b084d9164610bc59c42f583aa078c024846b014e058422e84690e9e1c0437c84d709b239746c78e211a62053417a82f70da62c8c1e08b2a85ef0124235845d1b1e029c7108d31029a07540f1816103ce077420481b11aca034c0c780cb14410bd6024846b08ba363c0538e211a6205342348e9103aa078c0b084d303ba135435686b115823a2c20481b08567012423486f90e02164c369846b0e9e135c26a84d90946333c67183c11cd2361c2f88d1f0ffa47fa107c1dd009211ac0ea84090362083c57842ab8092100c204846b08d21d3c1558d871b3e35346c585250832128c0358cb1243a0fb2155c1dd009211ac0ea84090362100c234874f0556063ca808e6915e239f2155cd731ac217c429286b91a3d0a0e024840508d21d3c26984d509b239a473e84a308322a5c665809f097e2bc213bc04908d61d3c26984d509b2361c6cc84031b16128c20c82f915e102ae90d87f71bbd012605582ab1a4a01242368e5b08c2390c2f884d309ae36dc0168525044a1e34421827681570aac692804908da396c2308e4309a6135408b811d1b6e00b45c880ab097e12e45b0404980920acc238828305ee0bd41ec8d0a85eb029c17a83d91a390be625f8cca85eb53fc17a80db07b2346217ac2f905ea1d7c3ef8103249a0cce0a68d4a85f3346470a814d16650bd63d882f90be60bd4aa642f987b2352a17ac523249a2ccc3f2831b2825012605382b308e253fc14183a709aa136470c8d851cb6382c10b80db0be60bd46928049029a4a5408183310ebe1d9439a885900c647fc72a96cd1c7a01ac0378d5d2db237ea17bc2f5007200bc68542f59b0a00ac69242b3814e1a0426984d7257a127a155c3d505050a2eb5c849e8513099c2d242838e9e36e43a793531c710a0638086f92c2508ae6a586b11a89029e12080a7048a1f82053c0a708d20a0405384d309ae1c1c26c8683093e051c1f0822b1a4a0b5c30183df1c720f3400b94dd05990a062ac8e33014d08ae6db92411c1508562c18afe83d75c0c00387f88333149467240d7805a2e42053c2450fc237a40cc80a701ae08ac07b803703d6085420282810fc20f9c6a54281806e08943c3878d0f161fdc421883b05020a0c27885f11c62135c26a8e1129ca3a2a141d1ff1cf2117468f8e8a850300dc112878d1086134c26b92410be6051c13bc7eb0c35085623894ff2416) (q (ReplayFast.packedGroup 6 0x22a62a788a8971f232cb4b49a9870a0e0c4d48b8e987b4bdc24f46538ca6155a61bd1031f9a099484c4c31872207a239bc2b90e6d30ae31696d2970b2e141388b8504ce445a614c6ff0db12d865b08efc984700b49fc4803835a200c1c24c1b92362fb61338696973b2e741f383e322fd2d865b08f1897a72f4c1f38b8497a7099c13895a897a3440484b826722f12e9637a94c0973b3cac1f08f3497270e0c1c28b8f856e0d725c6c26704e63ef25c4cb891dd209ac7774b8984ce09c47854b85ad56420a5c0c1a506860e0a4dac2db29b1200e16c89b48f0b200c3c2826904de42125bec17b07052dee1f38ef296e70f6c1ee8efa96cf2d9c8f083e71ebd2d9e1ed83dd1ef5037e01580de96c3098c7a34b5b827a20f452a4b53870a0e0c16989c496674434131917882fb016c0be47e98fd24932595cf5307ba470a58ecf5f14833bcc1338f0e947b28f45208b7306d22e1258dc381162238146e64b1184da09cc6d24afd8b1a0aaa578cebb1dda09cc79b4aed84de3f52573c27104e63f2a55ec2732301287e7d2826d210514267f790cd04ca44ca1a9ca1f072223d41a984c90a122594b7d48f5809223d40f44aa1aaae2a84136968295433e5c1338fb494eb11ac1774a558a8e1962520c36106de2dea51ec36d06e60d9c6484a1f84b6096427f9626943b13341d282ec9437182c1744a198b061e6250bc989061d28562c086aa942301f4ab64a0d85be5582505c1f7146928264c48312932713344c94a079dda0f8c84c4a058b221442500c1d303c205824efc38513be0e0a4ffc07d04bd27f629489d8919f027404c88ce93f7148c2938bd321b526461ae86a3132127e629496e12d5a1b3c36484d493ef0adc1c149f5816a222a4f9c2d305be03d24f7cb9f097e12e45c949eb8cae1ae2353c6a30d4e21224adc95b1e6d27a61c882ab13330bd44cc45fba0d647ec8fa91ed0bf645b24f2c1110049274694394c328311ffe37e89d08f771eec8a5918d2332464c2fdc0db1a7e17ec6ca47bb93ca03742f8844b0ffe1fdc3dd8853176245248ff914693cb46448a2918f01b617cc8ff92231761278eb4080f492d725ac28749e1a27e51648f549df85a60d724eec4bf16f9276e423840c93b3168c2db49b78b1a26da4e8c59113112736a1f8470939303ac3d249c58d5256224e1c5a30d5511f623e849e938325b42c295ed03d112864d484a0937f14bc60b85b6937b16d42d6898889fb142c27e85b69377169c03a837504b125e600a89789373120424f49b78692096a4dac35d070526ce1fc8798936301241e849af866612a24d6cda103a257b427f84a89357262415549a98dfa0d1418749a786fe0b1438549a3870604d41be43238c9a0c8c1d149a18e4e12824cfd58b1975267607a8024933716044ccc6a30a21265e58e86530a21265625c94e688fb11f42384919923232fa4afcc6f12be32da0fcc1f91455264e267847093231a9c288498f9f1a3acc1f28f88931b0d1c0d283829317186c1e749898caa194428849879ef63c5c1338efa930b190c57e498384be141c168498183a24e0a2c5c58b055525fe17083848e5f1cbc271497d82620baa33fc6750cfe0aaa4bdc5850a2125e600d81448b2f07a42cb814501e211c24bbc485093d25d6155835d074a19624b9c27d066e0e5412f813d12d525c61d2920e92df0d1c1be496d868e01f4754496b868e07a24b4c6c90d9e0aaa4b3c539065e259633c86870555258e4b18f3d07aa3cea4b1c3dd07c6467a485cfdd12163f62454c8a903d1258647586d892bf0c6c589495d86e62c624adc3e323011c1e0e881df0e0e05824acc1352c0d255e79483e322dd121e02b848692ab168c2db81351261254e78483e322052546ad2849e929f2e041b38c8c9297306c18b8ae6929308144a3cca9093d250e9718104928304f466843d7ab3a558c7a983d71ebd0dae88e894106d63c3a4a0c3d707b23c5a49fc941127e3d124a0c93f07ba46aa49fc3db07ce3cf249ec8e90d15243e0aa815b03d10bf617e890f233d24de3cc96f91e9524d603a863d04b124ce03980a2923331cc18d8b18922f246448b4931920616da497c2291a4e0e9418485a30a2124b61148d2703d220f425446d58e4e1b52494c48d2651249677e83e721ad248ea96842f151124860ec81d10365247e37e86f30d15246e48d8ef107ce42e248dc3e107c63bea48cc36f1851245e51e83731525245603a858f25564fdc20045f58dfe17d436b4913841a07a2487d1ab07ca3cf2485c3e51d792426994847b2341240e47482f88b3720cc2cd48fb8d96133247ac483079923ce85883e51ddd23bea70889e91cf10f461f48e3866608fa46ec0e90049234606880cf03d123266159466918b027c45e48bf90be1b4a45ec633295522e6350877e84af0b0c12b8024912f2ebc3eb8bb2911b225c44648b7870a563c17548b591561e3a457c13505f1226621d88988fc31f8421e8a66915b1a8425748ab80621d943a9954e915303ac0a248a79bba087a450d4352ba6253a44ecca5062e31e244dc2a30622151c2b64899885e31da44bd61b08662fb2446ca5514b1222638184b49107463c0c78fce9103149429e487388d6117481b482fa4ce20ba438c5210a4a41aa3cdc0330f36201a434c56b105b125c54d482b8b0a576a403c033296d1ff62f894108ff3) (ReplayFast.packedGroup 6 0x3742703cbe1062e2f22702d48d14a52d865c48b609bfb05046fe46298ad618a250dca1b1bb538062bb8876876f12344c9937681c303841db4dfd81865992687d66914d105f60eb81d902f92bf6a198afd2a2919be3378b6b157e0c6c5c142ad855a0f8c1ce46298c520a946874dfbaafa1d1cb1b80150162344432f8b1a9a1f25446fc4cd1ab4a022c66883d11ae2002c4308d0e9bf3289c21e84948c53091c2f38629082937de2bb8a0784ce21ea314c5e50bd6179c15085670ac618a46908a0698ef0fdc4464a07854a022c2eb8ce3111a31dc5038d710ade15dc32f85111be2264a671c3b307c62c32314c5630ace179c2f585e51bea2bb467184eb12ae322c314923e89d72bb4152808b0bae281c2b784eb0a21281e63b9415140d37d615085e71a4137ce1b9836d123137be5298a5d063a288a6f5c69f06f937a61508b589bcf155c4f44de390ba30fc18e8af29b1b043c0d08049004933b6230845f05de06e2314c2a5011627a437e93d489d718a41748415074a021427540e1a4a603825e8c4bd19d92c660e881cf1b420cf2493d54d124e40da586cb7723012bb65768d8d17a12c265868b1906d22c226efc38311d62dba652cca505dd377631286350a21376e174947505dd20be290882f044521861e8886100a60fdc3cc4dd78aee21ea6ead6a710c137462c686aa9b9f02e46354dc9adf233426e2c94f0599370e2e382a51ae22ef252ac5771a45161e2888a550b0d36fe2a489b09b732b649f38ada8ff302743fc4db788ae14426dac98906213346ad283cb19a215441884db38ba636ca157c0db055d121e1868487061536ce062829c9b634df42884b0d86de0d845864daf8556186c32c4dab93120c326c6c26b04e241da599c599167d2bb659990a48a3314646c68aed214936a64a782d095cf033c06880e48a33363457385189b4301dc205461f833e545230cc61f09d218624f2c12513c9367e06782b29b3301d46cbc2912c6936561fb8d93914604b2554c4bd1551364679986b11e6d363e4a782ce9b1b3f2c84b827322f1362e45184249b0f09bc7fc481b903646da6c2cfe3217209cc8e844f98a0e13e26c0d1cd0e8643426bdc18f115535de579843515dd35ce29291fc8f0b594c3c24d6f86060d0c0f44d6da3fa09cc7fd4879929e21e26b2cd651fc206447c44d65832606348284d618d961b144d54bef980a10bc5f74d11835606940f447ff8e0a1ffa4a7c0eb1a211dd63ba894f2871357635b90d49ab7469c8d486b1234535660b585c50aad355e34f84569aab14bc2d186c50b6d30c607780eb18620b2a2c5c7270d15161e2c3858a9aa7597458f842f166929ae4518d88919315dc464477bab221dec535843514e1354618e885c9a9b0be44b480869a970dcc1b68c449a8b16342c4867e927b1c9c49e4d438e4e1b5a4d5c393135534fe1a6948905a127de17789f705d534f631786da9a731bfc09a89de972f1acc9344b8b8e0a1bfc30788a28f3f2e2c3cf8b9687470e8cb5644f989f216da69bcc93081934c6451842a9a5b1d9c92543a78e3e0e9a687c98911b12d7609a896893df136c4f749c9805a089212bc21b04ad08ae2da822a874f0c74af5404b874e012a4d6cb5d2c2925660f089c885330a644d64941854a2562477d619128103662f088ee806300c406c42898a420a220dec71f037918ae2e9862a91ef02d447b48c38cae230a380c6a31a1d1a9635287009a53180ca7b4321826e0c820b5cd2502d50d4630583509a4b0a94045433384520cca691c273286d2246aff889097bb30545f2411f823e2f72690cb5908153476a6f94e4940b0a940458a048a9f0bac2a782ee98bb317461f837116c532a618795ff1079285e50b821906152366aff88d8960f2184654495f863a0c645834495892a257a68ccc3f15e60c5c6164b3996720c5c6424d178a8e152424f813d0912114c47e4d1181de07a2687c2bf06ad269661f8c2d10ba26945b14d0b8e324dac43a4ce3810e23ac6714d058c6a21f2680cdd9091133fe4e682ec99ef141c2c68a550555281643e8a0499e304f423d805a99c71ca436c4ce1abce217266fc31d17e1334e56c8c07063a2f824cbc997055532465df8c911765333e2028470996f32dc56c436586ca2b4265bcad115be574455d4cafab620b22645cc8b177132366468be0995359544474ca585d60ddc16847c18f821442651c49f08c252a264fc6af15a10e6e0ba839a992b0adcac94c1596a20dc4607436386c63052648c37116812b3e39487a70b6630a21b2cadf06ca2b3a646d5e11811047e5a4837117f50436086811f0049270e1ed8f608d5f2b7c1b88aba8737076c35781731385034e101809f01a5046638f839a821304640848024860311ac234830099172ecc5df95d116811c3e387957b259d2296452838498ff2e3c1884c7987ba42da63bd1810e8642920e4d27b03922d125bec8ed16f904c62e185c5026223e2199cd27066531ce5a689d517f931be992841116b20d72636cf3b22de05348204c6b8416034a444c1db11112da61328f0a96bf2d7c1b78b6886cf0d9c5af4c69856e0d5262dccab1236098c34b435186a203bc1684c53a2e23ca41ef917696bb0d841b68b5c989b3f2c84b8265220127d6b4b92d4893b027c10192892d2e4c94069849d13e9312e04f8c43a64a5b423c1c12b0f05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ba2ddc2bb13120c4443f85ba91b70c7446d494b92963082738d5fb2c0d39be72c819303223e1a735d38b1ddd229e01988a6836b23b40da4e5baab6077c62b4b41977e2d0425f8bb89917322c72d8b5e9cd309046d982a69ccb0034a0e4e6382e206d2730cd970555397e090810f004933ce6d1960897a32f4425f84bb19e524362c1890c91e323c41534e5d8b0a4b9272dcd4b191539668179175031e3f2a72bd221054d39562c295932639394e08382aa935b08d41534367935a30cc1b38bb285370a6caf64e51852e0a9a726c6ef054d392e11a95a48e131bd4384499b93360d6a463c989118d392612195a49c8f08f41884e45967a2b141b88b149c87109421386f70de139063cc84270b9e0f4271fc60d01e638f648088a30f3138eeabd81b0991b1cac6b240fb81f61e621d5cc8d075642f428b90b89c730c141a282aa9c6f24042154e35887627ba719ce3314e610f462c4e33887e10ec53842c987220b224d9c025120226ca2a8c551272d385e70b8a8e9c6350ec1104e2f80de00b439e4e1b91e642a2618ce1b07c20f8c7be498f931e30c20bec17d09651d9e3b381009c5b122c9bb4d8d834e363270bce17151938ae03c8e2980a6031a713c063012533e636286cb09a92d8e5b18a3b08822d925e8cbd119f133fe67f930f19cd388ea8f965a9c4300bc01c8ecc9c3f075c1a183129c373d541f391d29c332dfc94f4e17886a11045444ddf9bbe0f9c75f4ca18872328270acb3f097e2b1a233c4670741382635a8b909bf712fc55c4db19b620aaa480c0bf120137d6028842a9bbf3e949a98fe299cf53bc1764c878dee155a0ddc6f5037531ee0c6900c8ca731ec643864519cd0f0e1e186529b630ccc2ea4d6590be1b5a68ec83d062530c69648c311aca0f948308cd1831a3fca65cc6f32ccd32361d585250a36474a4c7c1910326263a63bc0cb1f3130c67a191a307ca46ca5cdd62127fd1e768a9912123961e748e34b7f82ea12c2595c94f0f492c760db92ad1c9d2c6ea708a1c95df0bb42388d1d19fd1c2637e87050e12265a533cc310599281630d8510940342bc801818f1f3126a608b92b6869f2174577831d187504ceabf94e3238a0f7c8e941078b1a0d3c08384e481c304cc24d80e092b3299c21e8860917300547544897991a225c65c837316fd225e1b7836d173504ce099824688b34f4422c851090c3217461f831918591f864c493388267038424c81328d770e0c16c89c48b0f22e46a044eb81f61c5a1eac833256d04e603c86ba82670f5407082a501162c7407083d5026617942f382a50272105415287e08273058495f8717140204e46df842b111904ce07083d5054a022c58e85e7082a04cc07085e50bce0f542f582a5011602c427587e102c24afcb5d89590ace158c2c3899106f91f866d08bbc8b0f5aec38b87e089d70f542f585e501c20a94a1992c102c25aec275413381c20a940458587026659b22c3c5e7082a0f5407088610ac6159c2f585e70bca0a94045848f023a2c6c90f88971326161a44bc5e708151c1e383829c90c30a942f585e528664b040b0921f09d704e467b83ff85424aa21eac5eb0ac617942b382a50116038410089a909d60df41ea83850d3e0a840e981cd0bce34844c883a50a2231dc50243d58542179c69082ad01c208044d484eb070a0df434f85670ac617942f382a10bd60a940458d2103a607344c883a5140a14441fb83ff0ade1ab42eb80a31bf6009c1ea44eb854a022c2f285eb039a159c2b18df5165626a4070820109d63344645923f112e21844b14cd1854a022c2f285eb039a159c2b18df5165603844d4820103a607442f387850162368c26b92cf0fc113ae2f585e709d51f862f38aed0ac61794152848f07a210ac3f04b2b873e36c2430d5a5267221844c4463189ce499c31849a99bea2cac2b1856701c208040e981cf039a17ac2f385e5054a022c4d48dde87ab2de41ea8c1d0a4231e6a20878a93530a94045837713d226a437e848f12e92cae59585e708292cae2b18567054a022c0e985e50bd603840ad8a1d0a220b9c10081d1039a37d49be8da309ca4ce466886fd085653e44468a3d12c50f5659583d507c63d7a5bccb7918f23bc25bcc3d507c63bca5b7c0a1013620ca58ec1170266058258cc15512c3134c5de43eb938a2d641f5495d92ba382455f495d86da2572473c3d1136200540c040e1848e179c07048b99c023452070c56b01c118a60fd8a3489d70a94045896083ab23ac93540e18ac6159c27586290e62138c0e981cf039a1054205807709164dc42ac82a50116175c0588b1901460f4400780270bca0a84b7b899316b222e43e08587076215bc1fd830b0c7e5394167847106b653641af86ad01c259c40ea8ce0858f10cc58741d590ba239c02f82c703aa2c72473c43315dd0386070895b2aea48dc43d8f2a81c32c340709353214913ae2b185670c521cc427181d3039e073420a840b00ee122c9b882a50116179415080b116322d641e889932dee161c45c830b056e2dbc5c984eb12c62de451e8c9f063a37bc2198bda8dc3239c534436b87ae0dac13386e098bb343c21e8c5c8c5318a41234131826217b2708c7991b16030c1e84e0d95be57d45f34e059c0a288a705d5ab233a1ad48cb484b8e32212a59ccb391971381e7038ad89c130dbc5644dd1869e) (ReplayFast.packedGroup 6 0x2f9a61ac21303d527fe4ff829c97af57b45eb850e985f186c1e843d397464fc41e94c098a423a6a5e2cbc508622f2a5dbc2a5070e0a7c9544b7dab4247425abcb7d0fc6099c5ab4b7d87b60f9c5204b579e2e2d061ee912893f727ec8ea499f933e2d7a583c4072bf61e624e9c21900b200924d2d1092142099c8cb499fa5a60d9a4cdd0d104ce44da4c1d65516f925be5e983e7236d23f6af895711145237e49f86db16bd233e6fd90d8911f021c4cd481f8baa35323f0c8a506a9036629482a5053e159406c89308e9309d4777470f8452349c2d186cf0d9225a414a8db08b4b021c42f8d42891330142af8c06840f2d7c5dc8b41258a2eca0cec07d129e0d344c1413780fa0d34a638d8e823731049628c5882171c2424440fb929e31f2000c001013e3a74000c0010726081c46f8137064a4b5408d810b1126207c269888f1176012408e827b04764b3c727817f069a11b4387952f03761c146e4804509361264042819d028e03ec20383f70fc2144c5af82a50192274c3a481b9169610ec2d2474996c21d248548267234d21869148e788faf551c0f8939883732f846398c0882ab18b436d400182aa04740dc881f0002021c46741b98652055640f8085033a05542cf812e82ab06e40ae800108da0a9424d819d091e0e04043811b0216224c103881f0486055424c84d3160e23f4b7086db08160fd43eb8c8b13490e0612393291e9506e640f8001010e233c103819d103e0004247849902ae02141c084d3062a0a9412280cf053e23446558c8b037230d441fc43b16ad06e67a5869f02ee06e469483572a96299464c41b9907e06e4238483f8d3e0d5c9e086da8b4b4b144cf4001903e033c75b811d06fa0e4424c810b02362edc0ce8147054a126c48781550c0e01cc4b7888f008a0002030c0611e460f8478e406187ce0f8c8aa4001819e0e141be839106621ab41528ee913f223f42b68513054a03243eb895b12a6338c2d28577107220fc42088350e961e4412980010446018477647d790c210ec62087d7185d2dde1d983e316ed3ba614f82471bb23d2a75bcbb70936207c1528607119d2ede0ae819d103e02145db8381103e055c4684e8da72222925dbc2a50936076c5db819d13f225b40ec8207091e207c194838506fa1ab436886cf02ee05fc23883ab080e0a0c22d85ef053e246c34b8c3129c218749a9841710a6216c90d879128b222048274bb7903e033c5db4749805e495c3a48060976f0ca41be83910932067429c8315048a0df40bf896f1d6e2edc7464eb792361a5c9a982671b8b47441f38f5297832f041e54c919caa383a5afcb5f192131f66e294e1059127d64fb8384903f4c9463e820713ea046c085872508da207a4facc7d13e93ac678583e522213abe994829d1b66591a753c29f16b131f61948c7c895711c467384ab19fd3a8635983d69d3f016c5be4e958dfa1bcc6aa4c7d89323a520cec19d013e31f20b0c117155e0582642d1952076063c7e94833977610ec5dc419d98fa00fc103819d02c2075c234881f013220ca40fc21b043a021c40f88a498fb081c0ce969702c311ac0b0474f943e0e741ef874e982b4ca41234b6d990a2db425e8c7c974330541b7836d174106760ce809f033a3a7608b8c429d373a3c86b851d21b13a3e28d85170a2a436a464c8c921a531d62188c74833b0a94194845d09361264247831508d20c9414f8e950812033c2028e9b0db6322c0ce8e8f134b269471a843b24f631021e3cbd316c106760438405054a1e5c720812d2cb20f1c38286ff0b960ee40ce4e9b819e0a941c295130f321e5a74ac207054a4a343cb4e91854a1e5a666c771087610bc6664e8fa6864e824d2c85d134a316273cc7010a21326627f83ca971b09d47d24a1f9932287c5c68c989ae7089460e8d729c2f063c2634dfba3fa099c89f49a58abe26926d3c38506fa1a7cb694a8d83d2253c4e44541969639e20fcc54103f11f062a087c103ea2a3253dc64314f503d60ef80f512012a2e6fd8ab08f8315040fc8b12838f2a2c54684b9152503360e380cc87f71df425583fb0f8132ce26f927b103a202c5efcbdf17ce4c845a249dd93ba32ca0e4c1c917c24e6c5a64d4b84ce44424c2cbc31d2e2f22320c641130932866048da714bd2d7e6a58b5e841f385cac38441194107f61078b5283f307f40fc48db86de4cd23d2c08b004a236c05142c985921e92502c5a314093a365d98e9717713a2e5348e9714e13a2652b8a590972297a743c071018d3a162678dae9d072d9425d8c54961f19541304abfaa3e2afa57dcafb161d3a0600988e904c1321e37a8c86933b23b44ce4e7da87e08f49a04d3f83f64c1c06648db91da03d244ec8db113908ce3598232939301f469f45cf8a4a27221e1c5cf0785345e38c96ea8533076414c462b818a18aa14dc589053512b603f84ac91bb087446e497b843625ea3bcc7790115279e04582a513cd07060e0808a960f2c1c24f49758a0a345a4aac2a512a925261c88974863708044a4414f8636053a678c00b19e125ce4b9825c906f145c41b4cf78b1233da73dc54928fd17d637b85f4925b0864496492f843a24ba119c51d046532561bb8c948f070c5c3c14e7998122ff425e8b4c9cef362c21382c112012f466cb8e529733210c30c4b9597a22e645d084b9172937ce23b8c219be6)) (q (ReplayFast.packedGroup 6 0x1b6c20485ad0b6a0254169805d037604d400082411ba1017604a82d32c060172057d6ad1c1e223a02ec05d053e090404a82d305520cac18f80af264a06fc19c889706a2246c9a981c904de377a0e4c897054a07221a8c2a52d5a14c4707888f08761dd219cc001093e0a943998cab127e14c424089d8837f0cac18f8315054a10445ac8785037e225c0e4c43b1a5106fe0008845054a11fc65b81bf08762f2c6058c0d0f862d3a057c001093e0a9439982d3043a0c5404280cf01a2026404e894f027a00944688a8d00b637f41e4835109022c6c15580af0baa15fc15281c9112e0ce471a86dc867310bc56641c989120ce202ec29f04820254195831f05a60c5402e8c6b2c0202dc67181c918d602d49c89601264a122c97b86f306b624fc51e846683930874b00841509164bdc1dd841108ba1bcc5ac817d0f0a119cb0083c080bb082c169821d062a0a940678099013a253c01283fb00920174203840909f20724168405d86a22724000848b25ee12ac37b840508ba04b425784c108ce0f1c36e895d16c2249402e82632282382489a44c1878212264b78b6087f759540a083fb2782102457743fb800230f464386f70de60264ada848908e2339c1fd8cfe8913000461e86f71b12101422e893f16ce119c13887e30912084c29f885523b2266c5b981eb217d122677383dd20e106be10181ae86e72e8465f8373170506be99281ae88cf00041528c9f08ce2f720dfc4891792301c51a8be082ef1b3c36485ad132d02560bb8241053e0cac18f8315012a4d541768001037e105423e8b5c837f4c94b4b9355026a0bb41bb837b06be00041dd83b908ba127c4f1922d037e1304596812d080617ea260c00106f64d54422835f054a11fc5ae85ad0c7e1c242288d5327761da4ac183e70f0511fe2088b590bf506fe19c8dfd136625140e0409585da05dc04a809901a2033c9aa837706f60cac000847101e206fc46895a7030106fe195847f093d0256176817706ee0a7c1bd935506be101409a812d00022114195831f062a0a9422e94bd06721e7c2288d5327760464b2b87d50fb2218c4118ccd012a0f9c2af878319010256ac180950dce306463381bf19010ce6152879f08a24eec08c96570faa1f644318823199a122404a8bc883735ab429884fd1c1e26420bbc31f06560bb414f817703720ce426043eb9762018219cd3250d860ce41c141b998860bb41c181b908ba0faa19cc20b264a5a5c97b86f317d2270463741b985da0e0c19893252d2e48041af8315054a0eec1dc845d13e60ce42a683492d4a10441f481b90bf6000442282a50192233c4bb9673119125de89b83e71e29233e5ca8b4b17922f842448a348373000442282a5037217ee1ce859587ce287a0dcc1b90a3e2d2c659454da64a0a945f48e0f18dd0ce6992820b25ee1c94379821b17d108b62a68c8282ef0c7c19582ed06be0904068809f053e05dc116840716b211c45a980cf01e20ce4260c0011bf63d2a19cc48b08b617bc23a83391236306c9a98d8107ce3d3a23ac91b06974d4c6e243398002306c1d586971862246c2bb86b1282a38c456f8bcf17ce157c505422d863e0cac14f824102ee0bb404f8383013a026406880cf054a0726238840b261e03c427c84fd08b633c4012417785da034406784c1080a102404f809d0132034406782ed000256d422e849f02ee086c09e896a82ef000424f82ed07064c3c19880d1019e02141af831512ee23440b1834b02ee17ec240860f054a08b446781b90a3e0722116c2a5045a38f417dc2fb08ea10ec509422d80022b045ca8845054a1ccc4c58045130627bc6028339190230945cf822d0b29260e21d855f16da28d422845fb87064c3c4c196590bf525de000849f03ae04f44bb84831a7218042fdcb6710aa00044228b9515860bec509843513d9130604f8383080a102419885fb255226342b792f70dee1e6426d845d11ea2d9c8ec899b0982215642a83e707b63d6a42ad1dd07ba3dd2260c51d0d6232c4429885910aa1ec440b883b250e13042ce84a30bb645724cdc99b07ce270a4cdd1e307ba3df22fdc315013e0e0c202930f25ee1bdc3cc8ad3013e0e0c97b84050dee1e6438884090662122c22e82a516ae0f341e580450a6e233c2ca85fb19f610c466d48cf8f420f9c77c93331e291e864cd91f68bf700041528b470b2a33a459e94d1197916564678e8f07ce16542fd8f191e4a3da477183a90afa1e822cac5950d623dccb078f26919f2b5435888ce968f2d5c1df855f08622b542cc8b230a1a332256ac92523d244f48b491f11c5e3dea569c35f07830a9473c848b07812b365f98bdb168e27545f543c180020a945d58acd15a60f0456a4e799816363e2188bf0959b00041528d8f02321f544028bab159a4d1c56a4baba7b62eaa727c057028937ee195894696af2d5c5b34dd18656127c238934108f6155a6dcd1b921622e448d84cb5860604dc0f444679b1e53440fb871f08ce2f1a0f3c1e713892b0e00082a513de2e7c65a8c810d622b0a4c1c98303d1251621d89449757363c5d594d11692059c5fa4d8f97c610c45ed4be9ada2277a5d5c11903ee53443ec8bab28a22fa2694d5f717c5338e24583cc993311c423d84f2988f172419741e3886a30ec0f18c46991700041528db8937325944dc4c7d874a37441554c73a886) (q (ReplayFast.packedGroup 6 0xf424ffc1ad078e55824f6c0011631056692d8d230f1213b4a3c4153941a06b40ac815312c127264cb8c2e938b2ee421e8a4c93871ca42f64745a20a1d148c349c19c7606da4cfc2a7130708e414e490baa2a242a4bbc237054d25be45d832e928b0a9c4a1c293048d23fe36988ff0d361a64424490b942206c2481d30b065d23fe48f86d291bf3724a5448cf892e27e2466c0331bc2372a465d3a905360aaa464c6f703b205cc4ff4833848a20ca44cc7290a561b142d485e111f636da1e4c3c91576000451c8499087a2d32419c24301c10f2641983c91699224e2f980db12850c8e34c869b10920c8a428c1d1273d1a2e34585ed107f191c324816a906720cc24b8b509067122c5a494d116890f261e4843d054a28e23f5c25d11491f0e235840c8f6b0a94419479da1322af47e64779a7523982390c50b003a1002373c57704a51b765ac8aa08dab3e0c7c782671f011b0e05d8405091a390235fc001054a34ba293c5250a4e460a142c001054a354c2288317113200041528d53062e31d41424617939610ec3bc44478b420e1c29496e10c9e111a304d0a10e8645f22eac7190d7d16e60c788a68aff1bdc614457ba83630522a6c52912065b82252c2ab060a18220bbc4a50da211c42bd84a512da4bec36786c90b0a50c410d817712d226ac2a681491d0a006c66e93908af7174cafe840c8a9b133c4cb845a894b161435e8e0e87e715ec25288ff0f6a0fca260c5111aae5452255c4831c9d12266ec8df5047d11fe35a9230838b07149d295c681eb076407a44678e5616d46b243519ace39ac1378b68815b02b45e742c989160f2a0dcd2ab0825049e241849e80bb09140dc8087093a01740d7832b064e049c0dc829f06a20f1c1644351800239949c882a509f2559c1e393250fc211ac0bf41b980ba049c0d78327065606e43648351013e4d6c0d180d3016a11ac23f43d397b610d45f1435180ba06bc1958127064e06e414f86cf0d920004071848d185e0f1c9928351262601047a543c78002367a0dcc2a509f20e141bf9567013e4d6c0d1829f01a606e420680b52d9a2d644e2412780ba0f1c0d7832b00ba000401e809f024d0d467328e8c824f2b9c09342b3a6aa0e120d7c245035d025638e8094835f0f4c043849d07a60004233805d053e0acc0d78e6527224c940008e65054a0324235848906a22d7c95783fa86a30eac1a84489a64a580497b86f308ff118438d435186a2242caca8e1a87a70004233832f00ba090415981af054a11fc9ad9697093a4f4c10e84fd07a64d54651447f8002119c197805d053e090415981af1cca0e141be939126aa16b436485b50d9e17240938011008226acb0688a32d0e577c30b446780ba048c02e829f056611ac992811105be021c092889318d60b541528cab081a2d641aa83fb907e1dd2159c1af00ba000404f840708120a7c06793c105660b7c16a8cab0756316c618891b0e860884230878d0f3a018442186b5033106be02e81af078f11ac20a423388d6104a0d7c09f00ba000406782b305be06bc235805c835f32ac618891b046611d208dc25d04b21634aac40b78b1a097204ac7211815017612280b7012a046c14f805d035e0b269929355054a1b6c2da8e710f2e04b45ac8403255e0d9c655411b812a310c02e8095053e02dc9aa835f264a0a943cb926d0592164c08d835f062a00041528c3f15e6316460885bd10a20f9c2af878310ba0c9c61642c986be0a94164811b88763a0c08d42c988fe2ee205bc09500ba0b2405b83c6879310ec5a743c7835e0f1c5af82a519561e5c20185311ce204b21e3c1af053e11fc10340b78592017404a829f18d602dcb0081af16be0a941e396ad079e24fa1e3d601054a0e843c283c196b210421d0cbbb08622ed2164c09500ba07266218384812b027c04a417f9956316c91f40fb926a05cca11409580ba025407d817f064e1c9c14f80cf01a257ec1a981c91656267c65541c98b724f0436a417f81f6021c04a805d0002090406780d1065e07244a7830311a2134c04e802506a60b240bf82c526ee33c4238435388121b6a1a8ceb1222d0b269248470839300041978087119606ec18940fb812a017415281c9064e1c9c1be829f019e03441a88343129e299c07d82c90132027446680492cb2101c99d435186fa1a7c19887270d5a0ce432d83ab1862246c030861910a6216c3d887910fd62ec219cc4090da5072604a805d0002090406780d106fa0cbc6b78001065e2e8c9aa849e829f01d4532409580ba2d7c04a814f0132072419386870cf22f4424b83388393017404a814f00020cbc18188d1019e034409b81c916be0ce61038cab081212220e4c13716be07240bf8cab010a0a94204840525ee1bdc0968b5f09122eec2188acc839303bc04c9249059e06043058ccf095d053e02e814f070a2d7c2048caa829f000404a8087029e0c9c1208ba311960c4c37a8c3c829f025402e814f037f2d7c655414f812a0174000840501320a7c06780d1065e1a1ca6d820716be237c24482811b2e0d4a04ac38500bb02541699603012a01740df800126aa07242da85ad048204d435682d3043a0cac18f8315093e1c246e8840308ba04b4000884524020a942288d530f3e4eec964965707ce0e846dc87d506da053c5e5843b1791072616986da837f017404a82d326aa) (ReplayFast.packedGroup 6 0x4f047078b590a621032115d3670a5e161410d822b15fe50c436286cb08ae1444301829f1ca908ae14f858504564d9c2978e0f0c5a1b2c36294310002086c648825d0c060b5c00d8ddd059a186c47dd3e1187908ae4b7852f1c1e50c447d822a92df4d9c2978e0f28620a446488603045708ac12349618a62100c6c94871914210ec24a42699f4a420c1349642902356bc5f747a38f46336421d8cd48ff73b841f08ed682ff0dfc0bf47ef8bb621ea013c02701464802226d0a704ce443a0b0c20102c1000e001896f20a9000e4b08ee5000610147c880cb20ca100c835899f1b36281c82b8e7b083a14ec1fc901110e209ccaca8091204a064c9d4904c800725844cf8a0720ae39ec20b89911dca366c82d80031f2200a40659011089a4094408821b0a5a152473d86770d0a168c2db8d4d08461692226d459247a2b52211c423244220ac1408b8b002a2832001c99f20b625842968a0720ae39ec20b8549081241ac832845d091a417ca0d8dd509462a8c00c88a30fe61fbc2f787910ff611340019011183a41aa503c3dd1dc9267e4b08ee50a5a26442b6854907ba415a408c81120d51fc625187f09323264441990691dca0f9482a4991933e3e445039025132241ac2eb82a116b2416c2ba8d232021267e8088ee5133e264483582a5140e409401f840520b615d477285d710f609c482682a128460d0403a80a306ea097428393a90116366c12282430ad60ec481f8b5b13520c2c5744a07932241ac2bb8ee50bae281c808499f87ce41a24c8c5e712c125be1f18ee492c341a41f38ee48dcf20e441a86e6925f3e945c88fee922747e47fd818f20d123c65d490d08f8f1a3c3e347ab8f5610cc21e8c48884f07640e881b0867b493c49795a482b706dc1e44153a65236ccb5f8eae827f11ac04589fd007a04fc49985a7177a02c40ad807708160cf46e185b30b6223c4213848b079a054c0708963014e0e0c4c8854b1e95054e213833d027e27f40588dc309160f34478846b02a6258a213c8f1027e11ac5de807708160cf46e1803d13fa056c0388933084e054c4b1820d11e9109e23580e12df2179c21348f1827e11ac5de807708160cf46e1803d0162169c478846b06be22342f38c5a91e3122c1e685e71e950cf609f846b177a01dc205803d00e2169c236808b122616d419e835f2bf623c44cf8c8c867b022c230846d027e2ef44fe815b08d601dc205891312de0cf403880b112c22a6a4b7c5b500e22c1c0538aee92c3102c2458e41079a3d2c4fc8962922704fc2358bbd00ee102c03889fd01625ab4478848b1c820f3c4658f4a91e304fc5de89fd02b623c403b833d007a1184038893315362a54093891291e30cf409f89fd02b6127a19ec13f177a01dc03880b1092e12347208a9a827f23c44fe81a70342022c04d8e5f0dca00f46c68117024611ac230813f01c22584205896f0e5a1a24937833d0bd92586235813f13fa069c0d0808b0136397c37280e111e200f46c6811708c216ac2d88961093e1a242134961827a042a213c46b1e9504fe47889fd0116026c01e8d8d027e101c54d8961084d0cf637f953d2a6d04fe235840b11e227f40d3808b0136397c01e8d8d035a4e3c091846d08c22c6454d93bd1c6e25845ac86ff067a4f5409f8caf171615a429a4b1991e227f40d381a10116026c72f86e5022e127c6fe8a9a91e327f40d381a10116026c72f86e5007a36340d6938f08d6118424b92f526ca4dc437986f72a7a38dc4788387119654ea478c8f1048d27be4f796909613473c7bb83d923bd25be651832e91e3045c091808b11e225ba554c4bf1551258604589fd03a2077c03880c31cbe2582579c56b0d0a15946b288ca95df2e2c6b84ae7827e0c2a1b2cb0906c927f6235859f825e02142cf49d79066524a4e5ce731d4925ae705917b22ea1ac48bc48998a5e226467c48cb8a525ab44b5856c8bc31c3437b87050bc227f21b4c369188a2efc1b08c3886d31ab491f836906de30ca03cc07911950a6e212829b084d271e146824692d71a1433b89fc83b7075c0ed896a920f021c1af89d7138e272c6f6890695ab00cc132946695a707b40f88ad087130e341c48bc2959b00cc139942724b52b0e173846f05d127764ee9692957b0b64186497992f204e255dd329277a1222532d24d17321f923a5d07f14ca1d2c12090e294cb2af48838ac3203e2aec88f874b21c63c4453286630a360f7c06f91270cca44b2561cabb08d6447a55ed12f0e96090c8714abb87c63c42533c52b290d1d2e788822907ce44bc15283e307ba447c893852d0a9215b434086890e9644c2532c4692261284e0c683c8941b11eca0d474ba20e03242e7878f0e96438ca34901f08d60f8c88f49bf8a5e5a94b03867f137d001e0038a1322d5001e793800707c6455a003c46b205a299c55e8f2707c6455c50690e9008e42548af854915763f24204916d0a4215d4532814d0a7a507c61187870866001ca484abb8a5a425470980cb157609cc132826f22da43fc8a885e70436383c4bd89f910be0524af14abd9e4e40b484a83e322ae10142018fc922da459c065852104e6592a55dc8070ea61e3ca014a67a2b60f747934a65848a452a51cc27d16b1284e1f38f2693db176c43b415b82b627b2506cf2704860f9c8b54a0b878e33ca2c5c64d0b151a562aa80590d2a)))) (q (q (ReplayFast.packedGroup 6 0xbf61e4836318e504ce0998ea105f902fe05f8e5e8df71bf44cc467b83da570a338d5c727d606f22eace5f036d161e18e965a8a0b189c31b85108587003c1618ca887230f442828024867303e44df401381f214a433d86710aca168c00989d885374ef45ac829a81af3b5419c904b20060e44820846908ba411c00190450d62035a253c46900050e5e13394a0872b568c52d433986723b5219ec33d1bb10ce619c83e720910ce619c904107230f8c76a433988d23b5419c83dd20850ce607c85e70a925b84043852915e5017607c805c83cb03e446740cd80be1dbc3ae80cd275507862e3899f19dd066e25e868f02ce07c43ec87d30eee1f3c42b893903364c7c25385d501ba166439d41d3808200f420a412f9b3a1e3442186630d62186207cc0f908d204ba07cc1d31a8e03e41f38eaa83a707840e980f903ca34ec01683391d4a272c1c8839704450e4607c8391072a09cc1338d69284637fa1cbc78b1076074c07c92631d250ce607c812f2862102419c8dff2b2a35a219cc0f9025e10240658d6883cb07840f283e71a060ce468388810f1e1d4c2c383971a81161e01994311a2a0994a14818f1a690e5e0198391072a164c2ed8273072e161ca308d2a872724aca9141e583c2074c09784091a4e14fc10983930df63a6469a8e6d28be0ea42ba878703ca20a42f88e7e8df70e4c4fe9457025e10241c8839507ce350469586b12892508c4eb459fa89a347a1c9c405025d079622e812e83c3343407c83e71b8d074e07c851b289d03e607c92892926074c37d84e30672079407c81e107220e542eb85e708225184122856b2d720e4c7128d1b1542375c6f8433988d604ba0f2c1e5110e37320f2c59f03ca1c3419c879901f20e541c894611a9e34346d288650eaa21046a7812f1b8222142348dd286730ce454d85e71b990ce619c83950722518407c8d4f1622223219cca9b0bce104407cc12f0e061c340f286fb081210142cf88890f3203e455f8dcd1b8236ec54b84a31b7a118c6e983390d621dca55fc0f9025e079438684050f32167c20489fd03c20e440e98395048a5ae44349423111a0e4c6f882671c490e4e1c98df893af35041338d1481f304bc0f2870d080a1e642cf840913fa0e441ca80d3284609144eb945700020a946938393050a1e7c6a98d7f1be2389470e8d1b01f2099c1d4806f2d39275e1c982851b59227644e8afb164125c65428a351571193e3279675157d167e37d81d309c504be2cf83e3025d167e2cf94991a75167e2cf928913ad0a0e0a6897082eb07640ba828295df0194143426b84d631c2575caeb20963e3c0c990628c870e343218b8695d72bac0c8818d1fe92bae7ef818f23692b868d991f90d6647da56acad50322063c7ee4ad599a246ca565c18d1fea1acc7fb4a95881206dc96483c88ff732b41f387fa84d709ac1388d4a84d741ec13590a88e933ad43a48efc812f025c0d0883d11a1092e5758ae104962b2a4d0c3e72be50c8e19189a092f7144442f85a30db125c6a0f800518451f2e0008c3c8f831f2c4bd44cb899625c203cc1e500f1076e0ec81da8ca31944b2f41078de6041a0fcc7c109b607e203ec2a500f91b7e0d389fd0dbd282e4fe8a0a90f30e5443c45bb843a16ea506c8a31c210c6e0d3831a940f087473b46bb8d760e120dac0870369276e10e8e3e933f15246ea41078dfe041a4aec95d193d26462e385670bd925ee32686b8919f04e412e45f580fa161410d85b50bea1b14467872b1d020a9a467c4230b6a01f42c2821b054e0a4414685f50c72358419782468beb4fcc2fa464f83da07bc0f88a2a8beb125c39584230bea4e7c0e885b500fa161410d864f0e0a1c244c482a72862233cb6c92ab01721e64235845d09921ab48ec87e324022e444cd47e38fc62dcc5bd496f944e10fc45048e391c646141ee8f3491c70f6c1f38f2c919f1b5c1bb832f138d193e03e872b084617d4153943105220aaa2fac5b50b0a086c37e86ff0d3e217c12d92ab1d52488400a848b079a0a342ab4423a862233c9cf81d10e5616d4a18807d0b0a086c2fa854d0a02152422b85471a621a7c6aa80b908d60914177959e84570db462941afa776114418e8d5280fb0a7c03e4177ac2e571a05cd6d92c6101f64b7931d0d3e2d642c294310456086c03e81770e4e350c4c880b90a5214ec33b8457103e108c14d40b9a63a08ac34f8d430b0a097400a9431017105de9aa858504ba0054af68b592782000410d849f2d2e05dc2948d5f0c9e1d1c4ed4177a86208ac98e93c1035e5a5c0009355093e01f42c2825d002a02e40dd81771ca91c3e7378e591fa2063481c417799da340412340b98d3e1b3c471824680fb4d54115897b000226442c5807d0cae127a03ed31d0b0a097403e95cb01720004732899112f6091c11e8b590b6a1a7c11585850436144416292b50c1e1b3c387845d02ed2646115943100b925ee115943100ba2d642c29355043614a44c4931d0d3e097400a95ed286200044bd850116aa0b1440f924f1c8125ee294821b113e25ec4d0854b12a1121638488e9093d02e6101899101724f04958931c8173121405c8001132250c49b282030b0a267c3648a1103d2050c24f8291134112164c880b9000250c41018585133e28441bc81e91d5225e4242829112d1267e1018585013e4f624c8c29f12df) (ReplayFast.packedGroup 6 0x2c1e301891125560b2c4908c56912b1b4443f86c50d9610b4155816d0da2021c04f8895054d10b621686d110ff11b40db442d88da1c142d986d11242027c04385fd080e1b142c0842d26ca18e43bd4643854a022c43e433784fa0cdc43f444183b206c2089c11308820c7457a41c38386190a567c1c324fd2a1e0e18c128f03070c3c041cb8386072a066cab1019a2cda528c6cd0d8e0aaa4d8c37b05dd221e2d686cf034606a436489b1137a221a4d5c201257e06c247fc72711fd0e561ca843d087e301241fc9ab11d20cba3dfca5314b2294452b8cc7150d1c762d98a9a8ce7247c6a146718476347215ec2bd07090d8e511871d14a619c43b6886306c60f9cadb467194a61f5493c463d8f7e218c33841bf94b2000456c417f8bce10240bf816b037e15547a541bf837e091a0bfc17f0ce617fe2ff816c89970dbc3ae41bf8d0605fe20485e30bce1cb4152808b037e05fc1d284070b561a2c2d8816b06560c9c26588e91932155a0dfc72d04821a2a0bfc2a12782179c2f1872d107e1bf448f832b159e06fc31e85b30b623d2c0bf805300da05cc583463d837e2b3c2f3883f123e0cac15286fd05424f042f1872d1e960f3c27a85010b66026c0bf839b018e18f4583c2a501160dfc0d588f51bcd06fe2f3883f123e0cac0df4acf8bce20fc48f832b0bc62c1c56781bf8b6606fa583c0c3080e1e62567c5e7054a178c04580a1136603540c182a5027e0eac4e5c91b24861fea41fc83f02d9260e29584cd0a2122d652f805f15bd227e0a694f085ef227c29596e105ee14422c0c52f0d9616b430d85108a1733f42858013070d0bde2c082f68b1b063c45a94d281074c9404141bf870a06fa2a9c58d0a750e8e2a983a2925f46dcaaa913c8e9701a4035874a80ab015411d89ca91d75a849354899a77a0a9a42cc049079920660248746902f1b4404388988e2b148498a82228e1f022c153887f29d9174614a82a68b3f4aac20845198a321c3c1e4454388d2020228bc9830db5020624c808084db1b5413682731ff914264128d7289831c5475a425fa0ce40341398f8c81031cac27181d109822b3c1dc935501164d9435680810b5a100c20482a70bea1744288846b04bd108e84e909f0946428212fc5ef054e117490084db0846097c28b85430a1224ba2a1d05d1722403228bd0d1172247ba284c18f1c2e0f2440c8d2d0a11097e12f80028847480413e84db0846145c0018543104a1e1c3c78835102e385c8f3913b04ca21b22a1d0c9219e02ac86a45178846480426d85170c3a214c42c885b24361d9440b8791104a2c1c588859f200e3ff42a1900a8b3f1b8c1f38ef88847480421185170c3a214c42d87f70f2220947c08f9f1f46347c7d0442380063b2c7f88fed1f523fdc2cf945e84bf47ac7fd91f9015647ca040c72b09c607442608acf08460ee49aa808b0db61b4c45f83770d362c6412f84d101021042260d35501161cac26085b311d5130624b93550772022c395856d16aa152426086f18de234c2260c3b90ada152c39595f916aa0e1c9aa808b26ca2c6c6d184c1007e393258dc3b90ada152c39584d50d3a1a7cafc935516364aac3bf800d0036393258dc72b077215b49aa84110bea138c0e88b198ba20a9a588d0cb031e4022583c4c72016435451f90ca91d723ac3694acfac521e9a4c1cdeb0da51c560c78ef888474d549b2872b08461c541be869f0da6100c2d982a72442567a2e8c5d113051c569aa808b0e561b6c2338acf2bf60a9c27181d10bea260a211d35501161cac58386db08ce57ec2f384230a961c541534b07a6ca1cac1be869f0da6179c24b88d095f70a9c18f8e5a95e72ffc21f8a568f971bd424087ca82eb3e9463d90b081f303e40ba409781f2025a4bdc0f912f52afe07c8da892f303e44bc48cb81f2232a44cc0f911312a3607c8af293ff03e44ff413981f204e24e4c0f913911de607c8778878f03e41e3454d81f21532260c0f90981129607c84a4947b03e46174a1d81f232d2502c0f91add27f607c8bd681b303e406c419d81f2067209bc0f9026d26e607c89b893f303e463e481f81f2207a4ecc0f91c71275e07c8a04939703e454649bf81f2394a4d8c0f91b610ede07c83b691cf03e4473410781f2041a4d7c0f91b5d266607c8dbe929f03e44a7499781f227624c9c0f91d29262e07c8d4492d303e468848af81f222ba4b3c0f912d1259607c8b5c92ab03e467b493981f2265a454c0f9115124c607c8a1c91eb03e447a492b81f226c2491c0f91325165e07c8596921f03e448748d181f227e2467c0f912cd222607c898a910f03e44d7467f81f219fa442c0f912c9215e07c89308dcb03e4372482981f225523e9c0f911a1185607c861484ef03e413b416981f205a2024c0f90091186e07c861a82db03e40b6460581f218122d1c0f90b4514ee07c853a8a7303e429c450f81f2143a272c0f909c9136607c84d889af03e426b44d581f21352269c0f909a5133e07c84ce899b03e426644c981f21322254c0f90951115e07c8456876303e41d843a581f20e92078c0f901e10cee07c833a85f303e417c42f781f20bda072c0f901c90aae07c82aa83d303e40f447bd82ce1ef23b7c3e707ba45623aec923087a54b239dc0f9047e12a406880b08e1b2b742af8ada8e07077cb3742fd947a0bf21b1c1f71649)) (q (ReplayFast.packedGroup 6 0xc5447f4113811623fa063c315096e044c050809b013e022c41e8171018e1bd4382938d191e038418582430bda26b2063c0a10136027c0b888d91952090c4d680c711d505c604585b3137a26b446c4113862a12dc0898171137a16b42da821d01165a5c50b4171862a12dc216837902261c1464780e102e208d418581df155e11bc0dc8c5682e3044c6478171054e080c069939d088105c602d85b31749044e18a84b72bfe116418a84b70a4605c4b389365085a0de46f182a7135a0c3407081d312ce174c089820e83a7544c2cf8e5a82e3074c18a84b7085a05c40e788f682e305c400d800d2a5e57fc1bc8523061e556c07082cf0c1635ac1538203016a1854b6841d3862a12dca9795ff085a135c2a9829f0ac64d6c2b3830f1886237444381d28acf0c5425b8553040654bcaff81d71115158eb4b83108aa70c5425b84d7054e26b4aad86c111b1135ea97842d00b6091c02d95ff047a135c0eb81cf1115135e2d987292bfe0c3c07095b3117d10b6043842d241206dca9783111cbe05c49fe84d71359148e1bd96cf085a54bc448809b2cf110b69c6842d0375135e04587290b661b6436d938d0d3615fc6ee823d061912f611d8ae6896f0c545748639024626c2252c94b15c62b9222cc5b31182016c3d3444b8b32236a1e2c82d19ad0ec629285f11532128c429885b0fee1e449d8439f8aa621221b1c2a50d865922161c0a101360b0a1acc37506f63862165c0511d0d0b0e161802484ef3b2475a82711d79096e21e8cd284b30d8c52742578a4222043588c7883c30a9404589b283ab075c0e781df198209da02dc05b1065071e3c684f10e7d03360168c1e80f3171c1fa84b708f633ba02dc079054217ac2f28243048a11ac2b3856b0bce0a94045845d019a237c0e3846903aa016a0e3c2a501164dc40b0849e80b7022c4fb83850f56126427181cf062236d418586fd00b6135c00d8da304b21e14670825a80b737243d584e3039a073c0e8937d06b2016c1dd8256819b01e415085eb0bca091423585670ad6179c2b182a50116033416592bf093211a40ea8161038e07841cf416182c22dbc4d4439f87060bbc3d542cb819a0a842f585e5048a11ac2b3856b0bce158c152808b093e11a49b884e303aa07340e381e107060bbc5748aed04b725ac5df41e1854a022c37d8948838f255445b8511073e096a066c48f09160a9404585630ace17942f58079054209142b585e70ab211a40ea82a51bf2223406684050db90336152877303f222343ae8d170fb20dbc6fc808b08ba10444568085038e27a431f9583276e03320e3d423038d01e62f585e50486091423585670ad6179c2b182a50116156422e844b08d200fc2028d7103aa028c45681e1198233bc9b883d512420f1409e95a509020d7c03c87a513d20aa416587bf087a0ec456c8be10f062f221d8c05f087a2b62165c08b115a071e0fc808b1bf226941d982cb038e25c41d8866b146a1ac453e87c714fd0b2e02f843d05962c4c51a8b0088970a842f585e50486091423585670ad6179c2b182a50116156420883f716b214444c183a503aa36ac175844b036e1e145d7885d16be29343148bb288970a94045837f0df6550a184c7f70eb10c1601b830484f30c2413c43b181162a2c5588a4709722aac350953c86132aa455684bb15650c16440878f0eca1e1c3fb8b91248a12f4925430391021e34421878f0eca1e1c3fb852501ba17c45c8844b24964d3c73342f596be4f541b442cd91da181202ac05100a90b2e59b8b3f1c2a12e422c8b3082871a940c0413b8a46495a09bc2d70c5a00041978303027604dc234824526aa0b5c0708c5b0f6904ee00082d70c5a0cbc1828603043a4bfc365852f0d8a275c47d413781a2033c09b87d281c3180c16d957b0d9a1b4436380e10276000497b82cb02861f4c97f42cb9856127a09dc6d10275038607086d125fd038630182db2aa655ec36887d301c10a5e24089ae827711a420a80e18276180c16d80c71b460b3407089ad06820a9c6d986cd0d8e2c3c10e8ddd0b9a0744271877a81c304ec366821d01c2294417a85c51bb9038606386c70d9a04ec6d18ba50c060b6c1668341043a14ac2f283b113b20c243ff840501c104ee30182db018e368c16740c78c0615fc1bd8379059e0b2c00d80170276031c2528969080a0a5c52883090b365b0c9b2877a8b3720cc5d244a58afe0de406392ab0c060dec167801b0596244466186cd0d8e27040e8859b14a21294184829d10fe0a9a2cdc603043a1054a9b85331145031e2bf860306f60de416782cb002e006c36686c7018e0c142528779052e166c31a870e8b37180c10e8d04852f0a5c2cd8e50818f180c2bf837b06f20b2c167813b002e006c366897b12d22c1c528831110fa0a547288991018d2c1e2bf83790c060dec167801b059604ec4bd8969160e087431a87fe960f0a3c12c497b8afe180c1bd8379059e0b2c09d801b0d9a1b1c316821d082614cc43e83090ffe096415084d5048d21fe23480e090fb180c10e8a51062221f42e8457f8c6a15fa2cdc5c7018d15fe2bf87291936166c9e3942a8b3715fc3948c9b1222344c301821d271a25ec43e8e47048a270a2bfc87f054e15fc202922126ca2a6a2bfd3c708160a9c050809b0afe18b49b28603043a2c1c613828f2586166c3bd8d09093d) (q (ReplayFast.packedGroup 6 0x18a66208d5115e9185637a92f483eb07ec0fa8b14815b07c40fd8a3a805f297c56f8c0d015a303a014c02f29463bc40148f9a82931c9c0a482aa80ff2404012807f0f31145e396868a828b145c1c2400f8a66180c321400b801e002c194831f028918367b68f7913a23c8203fc07f03d10236064874b0119182e5f182a514a517ae52e843d180d179631688fe8b9b2d549744269ac8609a4131826f1f79056e07b818f02b5166e8bd917522e60c1484b458d94ba10cc5f8457f85de38ca0acc52102b115b604392c100ea06840d388dd004a24d414780e4874f217457a8c41074e31422b5c7fd1101159e23580d68ac7206c2b18d8721ad158e1388b8c8aa700041ca45238a920202143c7810f5a0a1a186c6c5061913de240847b08e218e42978733132d135e29480808497053412544cf9cae2a6a266d43b1101068e0d181a903d1130e01d8e20807300e401b956e896f13fc27b808088af14ec22b808084db09b436a900f04ca408a25acb3b00be2ad2253d45d1101043608681b0889b3ad47618ecb060a3aca222cfd11f9e3f5c1828f96886f12c465c84ae86c3464481e836123390ed601b8271291d0e6602e8246870f099c700437384e616321b1cf711dc63dfc1828f768583264c36584cd0b0105de17092a282c30dcc5ee40f3ad5a13e469b408180b615b2038c05b054d013e29684050812013c02d84410aca0cac038812d2cb20d8ca89957d003211ac3e9844d17020bba038c04f080a016c220832b007e14b404584450dfe228c226846b0936183432882c1091a281c1778901095639044b480152c71013e1228161073212dc253804f0a5a1024202803f00b6181c12184d50ada0e1c5aa86f50a9201c435c80f300022edc0408177114210c444e417787660f743a240818a5a1564202804f094e12dc1cc816100b6090c1c38b5509aa1c442b68071007e181c37a86b901e6027c000835f010a204423b83c90102122c569838308d64c3c17582a9086e2f140bb8be513aa30020bbca3502ee2b42079c409007e0f1454d9577054e58e432f84db0932020424584b5030606ac1ba890b05d603cc37780d512de074c1da8af3086e108c3099242876b0ecc0e989a5005604143b0876310261e3426188810845058629683990de600fc02d856d02c2000404c92f706b3033c4ba41618a5a0e64253840502c2016c038856c82c3022c37986fd007e58e497a816108ba127c1ac813d0e0625a2038c09900ea01c458c43998656125c253835f081200fc02d88690002026404f8d530f821e7c4228451050a0e643ea876d099e0ed43b480f70cf5133e25384b710d2027c195840911fe040c1c144b78a8a1024a89852d080a00fc042805b2bf20cac24b846b08ba0ed445688690f46026404f87c10f3e114414289d52ba2332c2188cea81e750fc079875a894f091453a4445888a1092226c45d17151116246899e888314b4b24932d0ad910de21b8431167a32f467d94d119d110de5918ca719b6534466441038d4e14ea029cda30b4e1bba027c2450206013c23580030a5a016c029856d0a920f748c490c508ba148444f91da80a7016c235824505d60bbc204852d076a040c202803f092e23fc0298c4b01320e0c3e0819f057e364c142844d1021014e2b2805b08d6091417582ef0a5a101401f882d140e1234abe941b002a014c4b49638885b0d141c141038812040c122919c8207102420291ed23f6436c2358003009e00ac0a6843702060374216443780561d7c3b187f70f1a08942748d1f085b11748fa404f881211ac7bf84051ef210b4296803f04863c141228eff0a42000c01b82230f0e486c3c98f6b0aea21dc2eb8f3905d610dc4088499092e11dc1788dc9009e3d8221bcf6b082e276c5518f72885b11ac00184091efe3bfc290826704e23c6c7a4807509a2365c22e853b1ee62edc06e96390306490a19fcdc9117505960b281cb0f9a0cfa1bdc641160a19145944361a32e0c14852420fa4ce52ea0e9c20f20620dec7c381d3080a40d20e9c20f206221cc1079031094e40e4251844507d2083c81881d30a5a0dec7c38611081240f43588361076a22b402d856d11fe125c57c43b5843a021c0458d250b420bac6258da686c3074c1bd8f87041e40c429b854b06c2084c80941d386f63e1c1079031081240f4107903106f63e1c20290350aea40ec80085db1da6091c0e9887b203609c44e39423205e0d041ed869520650dee769820f20620f9c81d852d019635f41bd903d076a40d4800852104e6090c02d925b10ce024480983dd0f0e1e3c80d886f20661ec43a981ed0a92498496182cf0ada019c03280031cf61a14543841d074a04ac2678927204d0ed61bd903d200200a4a66437b841e40c41f3903b2002179c1ee90330a925b845338e7b00061494433901b00fa0de62018e56841f0ed41078ed286c3101481c81eb20690c3636582aa859f016c533420f87c640c20e9c57d04ce1fba017c035005e00ec75a41b9802a5352089c437113903661b78361063a3272063c0c70c5a0c549b281130b6616b42da80d901160a9c49e81490aca0be42e98a9a81b3044c2da85ad018e18b418a81b9127a4d6c06c41b9822616cc063831526ca086410e808711620dec0b8cd190876300a089c0c70c5a1c9c18a867d0226027c9ad81710e4210420b8c0c70c5a) (ReplayFast.packedGroup 6 0x5dc045807b04820a9c7348e5d2d864ef412a8107063e0c9c1928317143a08343ba831b1bfa175218bcba30ee9041e0bb82a71cd2041c12096c304aa022c03d8e3306520cac176849f1bfa2792083c1771cd20a9c9de8107033a39740bb82a7052201ec29c88cf110a0b5427b849e861b383c10442c185821c72118c6870e6506d603583ef07da13b425182311e0505de0bb809f00fa01740da82d702ee264c17083570026102403d83fb195506d602e800106721b4404381b5065a0c344de832e836b01740bb83390da204dc000808704821c1404e80991a3a50920bbc05d0a5e5a5c120800102ee1b442d68137010e282431c948482ef01742978611264a01f403d831509fa5ab427c83390b6e324c6c9832b05c20b5c914873327f60bf44cb863f062d01ee0bb864500f505de03d94db01c64d5403e96ad09f2232c02e852f02ee0ce416b84950331038e04f8703188501ee071807b0e564fcc34185ad1326022c31c8ddd065e195413082a681c701ec29783391c1e581c17082e301c606d449094ec836b14bc19c96ad1c1e0b8416b84950026066617e8caa81c711a403dc07b0a8614c4b038e0f0812038c03d85430a6216dc24b84b709f25ab470796a50e1e39a40ec963713be0d6c17e893e81c711ac21394ec816f25e405b407b8116126424b84672d5a038c2ab82df2ac20cbc1bf8385081a122c2308173040a4bd4087812127ee24ac37986f71c6e1c6ca83807b140a1c2a0afc385040a057a071c5570932125c23380e30b6e160c09f840c81c7155c09f8499092e119cb5684d7091616bc24c849708ce13e4245855708c2022c0da85132d5a135c07182d504825b0c01483311956246c6188061044a4d4c3c3878d0f62210c94381990d6a472a071c0e307a222620dac4970932081409192f502421c840da84f5065e1bd458e86708aaf125c24c84672d5a135c27c848b0aae54642d7c3cb1e95155e2458e2d002e22ca233c54308ce23442fa8e690aae122cb238f4a8aaf17d442894ec88cf06ecafd8467048a090415385f50aae148e245815283cb16140f244f3931227e4504444f88a21e7c1b887a2865b264c33f420998b61024134415d8a5a148a0abc69b0d32212448f40f982ba0ca40ab832d0b66080402d8147091e057c2048407041213cc15085e90bc603e449188d506fe079c22d80d507561feca0f891a865b055c1968329112a113c9d7415f83624c9c0db41578b6605741948b5f070a035c150805b195610242d5815f02ae07941348a9507920d461f38ad484d30d441f382688a172d5425d8d8a8583022c44c841d05810bde31c80f2802716bc02d80130a165ab426b862305ed142e28580868b5f016c00986810b99004e02d88170da2021c0094425880a10922d4c5af0b5223a44b347c782562a1a3dfcec51df23ddc52a8f148f6b07dc5cd8c648f5b566c04a478391a6511ca0190528f031e0421e843f16691e06519843b14611dee29092b28eeb0c94193849e852b0a546ec4771a6a63bb23b4c2fd18d22d7a3b0c2a518811d6e058840c8aa712ecb7c8246897f068c07144bb8a92135a18bc001054a354c9dd845103ee51120e0c2a5000218a421d8de282d3000457440958aa602540e0849d072902562a98c0507922eec04a84bf097605a4606409597c602545fc92c5062e3a5a2a9c55315b602545fc8be329a2125c60545538932154a04ac095091e2b6a04ac75b012a070424e475b94b6122c21e8c0483e7091472440958eb6025460683c917c64cbc3ec882303e61d8204ac48d0ec2302c5dd83c9012a1da441387db24f22f8a3b4c1ed09be1dc40b4c16917fd1d862458c048eb71234605431797761dd46948be30ec2075c3ad8adb29a20c5c60585bf17951d865f195cb17960c5c18c8adb0936302a3adc4db0aa51d6659d8b3315b91d2e997880d26411d2601f864312660d7239fc0750ef11cb616d89cc8c831264396800101162dbc3208c3e859b022c166472d89321ca41948c3e8e53045c4d54721827e1c0e236805c8a2f23e428b46fb8d62266a375cb591fd51b56234846b05d91b0e13a8a128d83041c1d289ae8d4b11a47a4417f8d625702098c2a501161cb40bf81308d3b54bc448468b90ea1f54402868b153a2a0c9a4848b15491a2eac1848b14f519f616f82e108e1056e042815a83c3171c0f04641865259b2285c5e70a1503e60e680f8872f14841cb400d801a190233dc0e1136903362a48a66807700ec066458783ee161a0edc1cd03b506760ec819c8bff14a454645fd917a369a2fbc9fd03d1176638289b889eb398c73243f38bee0fca233c08708cd12560438860833b07340ce4113944e044c24a44dd8206286c29d44af856e0c2a22ac38507060d14175444f8bfa17fa217c279087e27ba0bcc08b15360fd422a817909ea0ee4206842f0dfe4d8425780b10bb110be1fa92152d6a0764375417987ea05e4b0588a31c7a1df41dd86a12d5a102a0b4c4dd09b61a7431c8d6b0cf6000409a882108a2354c408843b085e279c24e81690f3e4eec1b694d124f233143ec844f0eee12cca5e8163264a021420295cf032919ee34e808b1536317cb05877d2606228a335c5db1909194646089c284db0e74550814d04d91916234805c8c8701d4b1c427784ee1d24139826f1e8d190600d80750ddd1166152808b08b1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1422e844c80ab15b402a824683530a444df417d83ae076474f4177acfa2c5a0b6c1b70a31049e04a843507a6337c645412191ae0be2066cef104e23d4a038c45f08d2016c06680130d0214ac16784b72bf2152c0908071277a1054205800d0802049c48a829c824f07640e892a10965043e0fd81f1148901c6087807082430b3c2a3845f00b60334340846d021e022c29595f916aa2a6c698860103a2077c14540398072401208fc7bd1239043e009810f0132027423482a5019a14ac34095f91b120b3c2a585a1096e0004067840b12ea100497b845f0de605f2087c01325fd03e63a18eec816f00cca65408388d23cac02d80131dda1d0c37c83b30fbe03343c98f2d04863c04a6b8a39081501ee46b8a5080db55c419b4045816a020a00fc05f03b9006e03d85b300da011403d80f90482178c2f4801b093e01fc170801e80ff0cbc1bf89d91745007e03f801b00da011403d801f01f2178c2f482df06ea19f4491847d2b4e05b42d186aa80ff01ec00f80f900da006c02282410bc617a402d8e03070a3ab423e81271246356200dc045003e01ec2f185e900b60a949b88e03070a0e0c75682d30662248c03f8e2d01aa006c013891b075608943c387b107d630c203fc04500f60a840fe406d891a01ec02285e3054a022c2d4832b070a060c00f805b0d060eac03680d5021e272a036c07b003e03e402285e3054a022c2d4832b070a17a41bf88850d4619e41cd86a90d060c9c120805b076e06a40908d5909562164024807e808b047c19582c1016e01ec07c82a10bc617a4152808b02ee24c40e2849f2cf24f04022852f05ae117c203806d16fe28542d58938808b01ec08f81c5016e05dc68980f90656127c0938044838b01ec9b880b682ef047c09180b6824f0cac03d801f01f2251a08fc07b054a007c02d80b726e20a843d5929118b6271205bc07b0b66007c08f80b70e42103208fc07b05422d6405b801f01f217a402d82a519562d7c17e832b063e0b540b083552cce096205bc07b003e0a8402d80b716b2101c6558c5b131e0f2205bc07b003e03e42f4805b054a02dc5af8f4b06560c7c0b0825909c60744660848b003e01ec152875b079902de03d801f00b632aa022c07b0b6216ac152808b0e1209042f185e900b613646ac401f80f60a9418b80f9008a08342d985310542016c00f83850b5605dc08f8327091a02dc1048206823f01ec08f85b3062e007c1c2846b00b624fc15280f9008a083420482a1038a049c0f28268803f11a4235807b054a0c5c07c8045041a0a8412085e30bd2016c195831f093e09e449882ed003e05ac55f84e50786576213cc07b0b660c5c1c1801f80f6100c987804501f20cac24f831f023e16cc18b82a50c9e14c412085e30bd2022c02d85930b56121449c89e90d1a0f0c446875d0ee64ee454b871f003e265413c8b6d2dba2b02022c11f00f6100c2d980f9054a0c5c20485310482178c2f4808b00b601141c2846b08ba125c2718437065e073c0e285ab09e608220e2c0d707920d449644045823e01ec20185b3062e0a9407c864f0bd2175c18a85930656138c22e848b039a07442588cc1008a16340e28bdb0866182a0e2c3c91c461f643e782c7038a2feca688ade858f2fd4a688ad6838b1d2cb3f84a326d9011603d84030bd2138c0e88cc1039a117425882a5062e10242359201091611a418f832b023e16cc07c864f0bc6016c2eb8315038a0e0c1698331058e0ce418d84c9079a0f2c1a480450a6e0cb402f83e715221a2c55c432d8a060cb41df88371d8e3dd41ad8f1686732bdc5638b171662275459f42c780f616cc18b8383080633041528409023e03e4327831506720dec1e883e72b060b1c51543ed87ce41821e8c331240201ec2f4831b09920f341a48045065a0efc94a8edf1d660d6c76743bf9d963c6c1ad8f78867301ec18b85b30706047c20182a501f2193c204833100f60a842f482a5062a0c6c1df84c9079a1a341a4804506720f9c02f8a7b2b062a245498a7914c6170438981c2867348045d3860d065a0ce4226835b84ca01a477b873d1de90ce678d89d11e250cb675c8f0704ca3baa18dd20100f6016c8ec899b0fc6149411287870f1e1ec43b292870ede3ae476886e31e410716176893f0d8209a208fc07b0b6603e4152831708120d7c5af895d06560c7c0b0846b08d20bb415482590916047c48b805f038a4b2c5b5836f16e1047e03d831716be0cac0b080f912ba0d7c1528315152a22d408f83dd07ce1c4c2864259912e10f448b8258817f030c05f8426862f01ec20482a508d64dc4213840319820c5c19587aa862f1024298846b084e01ec9b882c1080633040db835f054a03e40fc81830542178c2f4808b062a164c24f845d16fe4ee4446875d152e1dcc2d589950d1e4db449c87ab1a1626dc18f82d30c260c5c1f38a352cc10c5e18b8eb51dee3b340558ef4862f4d7c17bd2432bca036c78f42c18b6601ea0bbc07b0bc617a4152808b107e05b2083d30f26560df203dc31702ee01ec1538107277e2a6a083c177020e022c17b8177020e01ec19c82c10819041e03d81771c66041c03d817715360a9c91084071cd225b42c282412d86095406293bd062e0ca416f837706ea083402196ad12e624aa18bc07b02ee0c5a083c17700f6041c18bc403099d041e03d81771536) (ReplayFast.packedGroup 6 0x42cc63b90af036e280436d86b1149200045648245029a425a06fc071216a196c34480df212d056e50090af0036056c0da90a882b700d405f807d01ae3e6483c815b01ae006c84b814d030a1d443b18100836b035c84b814d11e601c40da90b482b71e140ad431b8636159c858831b08d246cc8dc830508ba46c2191c035017d0c6e8d283e31e890c5e3728246861b00f42b642ff82460bbc17583750e590bde8488fc704e645a2167c03505420f02163c201054a022c01a8b6f081607a420f82cc858300d4937428b887a34fc3204287884a3d2a13cc0351b0509a6234841284cb0d7c17e8b5f12ba58bc6108bcc84b3053406d941e849700d41528da10cbd043e152810e847b1c841234055834e0152007c00f0a66360c33d41c9871e0a1a0d0c03d0fa6034406780730342039c4f5869d004a1c1432a823b11760cfc41084af11cd05ae37a84e2827700d402d9708821f022c328406b846a36d201ac5e703923d2c2d9846b0bc617a401a83a5021d00d62f185e908d616cc20485e703920a9400d816b006a4bd424c806b0dfa356411e813b137e10b449f895d11c609a4702805f152901ae2f485e700360ccc12340358bd211ac2f385b3054a07242018cef03f610242d585b10036091c09d83330d1a00d430887ab05de11541a28e7d00d50846a23821f11a600cc7f141ff913a10cc51341fb83f61dca0e4c01b00b6091c99485b1039107ee265888c8393155400d85e30bd20a8419e40bf815a150c1bc871c815b02b423481c8815b02fc0fd838508d602b20fdc01b08d611a40fd835f05dd07ee2988403081202fc24b846b08d2122c0ff84e30dea5ab4b0384f90116283424c83bb1c1e006c3d68afb12de0a9c626810f057a07ea0ffd6ad09f2006c270899713ee19620bec01b0aa502fe2048403011614c4b0396ad077602fc54d848b040a11ac1e581b1120a06dc045897702f902fe05f879883f70eb4377897711510726201808b0a62581c27c840903920eec54d8e3d13021e620e4c531080613e40e481fb0116006c1dd8a9b0afe0af471e41fb811601040748e3d153507c675d8f0904ca3bb20e4c46b0277006c23482eb021e150c2d98e33021e11a42a185b30806102400d82eb0a6201f49928c430f2e04b44528e70821f04ec00d846905d614c408785e7054216ac28b933f0932073c1238a170d2a2ba4471410f8276179c234813b054a006c17587ab080616ac00d853119de488466081df142e376400d8246815b10240db84030b26567c910810f14e629a451d8d0f14c202b496485bd1341043e0db8593087e31846208b65021e546438c8371259231540658b428277100c00d846905d614c427e84f9081204ec6c988cb03920c341d0413b803611a417583792b3d031e53b8a71097229ba035cb7f06ea4a7a01ac01b0b261d743b9884b03e207e40fd81ff1356290a003c01b210e08448488007000201f483a8eeb00e200d48458409264a11ac14f8fff05d65b443f0824a806b0f8c7754007842242442f388cb04224244038806b000e031c35682112122101c2018f95211600d409d87e51086186432d88d1000e006c35680c700d6100c845908f080e3e5401a813b0fca205484482e90326131c26d8e3280d701ac063c2110bce4242035c01b04f201ac1748e3280d7423c13c8259000e006c843828b08123e54035846b00363ffcb45818f16c501ae03589ab018d0a2e367908b081a022c10890910a52217c26a86ad0cb6299409f8ffe84f3001c3568211212214a400d90870e56126427181cf0b5a150c50b908b081a04fc7ff968b28fa299212cc08b04224244294801b0a02151c2a2854912ce362c17485b32b3d084612c83e7042109661f0908a846314942b542258a4a1dea108c469000908263e089eb093d081e57883e30f3906f60de847083fb2d7c0b9836883cb000415282310bb20aaa0e2c8e1064502ae00080ab1c0d06f624694e4836b1d9c3f4410b896e0574085411980e20172055c0010d7e166459c40a9800211da035c117018d0136296854b0101012e08c87d510c606f2018c5470a8a259cb56402397ce2f3c9ed802301521f5407b863c800b100c204801b038a11ac90081e5000a012c29282250f1e00c40358f1104ca0132035d2010a4a08943c787530f0e486c03581b504ca3c54055845d1e2506d64668807031e3c54a2c841708725be404a818980b6091a035cedf1d9e15f4a32845d1db901367b28d7b1db500c62c2807d081211ac900801b03ca0714002804b0a4a08943c487390f1a210c3c787530eca100c02696f908ba081c0358edd1e623db4781803105fe3dbc331853f087e1582035c01b0be232c43568aff00d602ac0fe81d280d73ccca4e8f74809b161403e84030d7a395a025c4030095001623581c508060014025cf7900063dac055845d1ee500c62f38aff0a862a6a002c40908d648040f28525044a1e1c90d81c508061174103806b000a3b7c76e8ed9094639d2002c06b07521494112878f0eca1e1c90d87930422006c01880051e6634cc7ad8f6d08320374925856b07e60fbc39a804b031219743308579009a2b3a002c525031e02ac92188ab05ee3d64002826f04ca10647a08f13105609f414681b4840f3d9476d83051ec507f6a4e8ee083cb11ac0e284031dea3b3477c80ab08ba3bda0e2c46b0812)) (q (ReplayFast.packedGroup 6 0x2f240fb844307920fa45ac8bfd02561f644a9874b02ce072c5ea827f1f5902a600082a51aee2bd204bcf3307c645f2028d5150b122bf2011c02300a2082c14f80cf012e5be434a84290665025e028829f0046090c067809706720144234809908d602d204bd3550046090c24b8051053e086400082a50672238c01f840908d218a40b48097013e2d9c4fa8b5f01bd0146011960118d60144b7c935504860a7c10c82a525ee1bcc05496ad047e127403e932517261da449f40a9892e4d5401182190416000420a84110dd212741dd846b08d21c9415e80a90f0a33840b640b5813a4d54011821904160bac177894f004a2e0437240238046091c14f8071025e15641058001054a4d5424b848b25ee1c4437a86f30dee2d54303849d04ca31fc19e84770cde05a445084a5010a013c21885bd081622741f48d631b1226640b1854f01ee02d43eb8918816b19bc2cc85df109e1ddc3e78195264207b433681768047091c2ac80b5092e4d541058001054a122c97b809d013e026403884b716aa1c4437a86f30dee04bc14f92a911b2033c0cb895b004611c40e980f108b61df45bb80950c120cdc1e4819112ae0e0c0f382a91b1e0774568837b2b0507764f88bc30fea2f1a011c09f00020a941e38b77012a18240ee835f0d6e0584011895c83bb03dc042895710061aec0b183c9067e4f6c3b5419780e2027c9aa804f08ba11ac159817596be166c0e940b5892e4d54b008c6b264a02d412392f7096e1bcc57f8415082211743a0412f854a4d5446540fb92d20df434f838480ab5694151849e800b3bbc00293531e75001602a80fb1e8e01c400240fb80aa01c47a480fb1d7a09cc2c9846b01ae21343c781751e8503ee02a84091e8e03ec5c4807500e23d24027812f0c8610141a98f4308d61ac4490828114ee10cc627412f854a01542048f4701f601c40278f491712366420283531e8604b43588c610862313a07dc05500e23d2429084051e863cfc358822b2455015602a8ebd006609a4655826f04ee03ec7a3831b0a3607746f282a116b23cfa02ac269195609bc02a819706363d1c2ed851b0c86101439081831e7e035c7a1857504ae3d2423195e51e8103ee02a831b04d232ac1378f470bb6025413b84050e423cfc06b8f430aea095c35240559e52065c18d8269195609bc7a385db048e271c3748f3f0aea348c75e803f0c863d0c07d8055025d065e18d8269195609bc7a385db054a025418d826f1e8e176c13b80cf032e09042348398832f034403a803f00020a940438f29053e091c954942309fe24b40bd834d097a22846018633032d09be03e832284d332ac785831b04d23d1c19180c9081211e475e426986363c2c2bb85db17125052115c8410f2221342b341dd8a3655146e58ebc825f0c6c06b812f26a63d242348f3a82eb09dc6bd8ebc803f5a5c99280a902ea007c123807d054a14a4038889b128207742948b55096e376c95785b683bb14a4043856510ae223c2838dda803f05d4054801f05de061e0388246803f007c0c3846b04ee0f8c0c6c1dd031a42ea0eec27104de3f920c6c27704ea0f8c7cd4187803e05d40549697264a4fec1e482a5012a10ec0c69601112e08ac0ee8186845703dcb47418d854a0254218881126aa2f6c1b88bf2830f0a9404a843b2d2e0324b0081bf07f62f842578723179204ac1c9401f82ea02a4b4b932527f6000415280c9030e02541e48247053e1564038833705de0ba4074818d087606fc5d68be10b7a4c34af987d10f5207747948fcb212e59cc577801e83bb0a9404a843b00020c241518e06824f0004152812719a506361239325010e082cb008725008220644b141878f0a0a7c1e04175803605d43c2829f00ba2d64134417582324c949fd83c9054a025418f801b062a02a400080c9053e017419b82e305ae0a64180818d0bb605d4966852115aa3e3480b8193030e0774437898500ca08aa0c6cb75031a0f9c771418d831a0f9c764430180360c6c2ed83e71e8d0a66152809500364c94b4b80c9041617dc1aa829926aa0bf214cc31b0bb6446485996731fbd08ae1c687c68153090c14f80a904564c949fd82a50d2a5be415b960107f60c04655422b853e3762054c2990152090499293fb054a021c121834506a220443cf8451050a08aa1a8c8fd1b110d1619388e2853302a412083452d2e4c949fd82a5010e475c535824310221e7c49f836d08a102a699296970416373c12180a9053217dc15b850e85334c949fd893f26aa1da2054c20b0482090c99286e51b9e31ac152823f0532238c054833d07461e12054c49701510d161a283510a523d2a1a8c63b068a090c29a43458a6214b4ada433f87922b5c56889d515bd0cf600082a511420c9c218960111390ce606880cf1e961a5404c8333813a0cca0ccc38303310cde56983c88667253c4e9432d800207cc24f432780020a94438430980020a9404a843b19a506d636e8410812f000404b8a0a830b09cc3f1415b8036091c203893681bf176c18d404d88d6035c0ad8f99080a42ac857840921663bbc23490b50a3a061418d852d08ba42b406f8081009a14dc61a906e830b056c7cc90af08d6035c23490b5081242cc358851d080a42ac2ba85db0b3a117441c83092159056e0ad831b07ce3bba0adc46b010a3bbc0ad8071216a11ac06b80851dde) (q (ReplayFast.packedGroup 6 0xb8433a832f0cae18fc00c88450c220c5442e80a91aea078c61f401f853e004402e8021003a25fc366813705c2026404e88a50fa61fac10d873f003e04f427f850713161962010c0110232006c14f802108162d64014808d002201745af8367026e4b4a014c0110036008402e8683010e006400093c7093e0a9414f801102323d2c00d840b045a090400e8099013a006409e81e50fa606642568dfd02f5008e1338d790511007e00f8010803b0084008801b082900669aa80110032082c397801b054a0074046802108ea246c138805d08da058404a83c90ff6157c0c88d8080431914008401f80ea1de418387d280330064008401d8232004200cc97f00ba0042009c0e300230a9400886070022004c011832700220064382801d0f96362200ec0110026008c00082a5035d00665c78019053e004400f801300460004152952f061e0ae416c82b70ff200741018383134625942088b59004226cc093826d1aa5008600c829f2a5e2e3c18782b90ff2007c15b801d04060e0c4b2841116b2105463f824300460a941de80cf102237243a7401daa5e00645c7830f05721fe400f82d90022008c0008725251a372442380428033004c04b80118046004c01480a7091a011410e801f0f9201c417580230c2e008400c801d043600440148013050a4d6c05d82a51c820e441fa8d890dfe04d42f089a308d60d74992808505f6007c1af82a510022c22022c0290046004c14280450e0a192c3238649025a2aec0404045853e007c014802300260a1403e82d905ca4d6c02285690aca22bc1c186a700f61184307407d853e4d6c014801f008a15a42b288af070601ec28382bf12f901ee45184890102364a022c2471bb20d42014c8e1093a00a44708b8f003e008c74885bf0706268c0e2402991c22e3c158801f26b600a42df82db019e0e0c2b4858a80530ac4470864d070a0df4393807b058a12842c585cb1091007e4e78029003e004c01180451d22025c3268c97010e15a42b282f9024257ea022c029003e008c152829f026a071402283fb27be20c415b95d7192a195411d8ac3096e22ca022c09f0053007c009802300520c9c053862f0ce500a6009808700460c9c053862f1a7a1c9c2b48565037620a200fc01300460a940148005008a01f406480b5014e034405583e30876025400f80bb00e20a7c027814f04d5034600f800500e2013c1f191a6814f0004152817080fb00a400280a700fa008c19640a7814e011404380c90ad2033e5c791d71b2a231a064c029011902d6152890d0bc204b2053c029000a01f400980970c9a021c1218c7e812f008c0e040458052004c022809f011a008c0438001054a090c04b8de30c5210d41a7409f811a021c038801f05de2e3c0d040978c9a31fa046c00500fb0f9c18d40458026008c142402980460a9422782fd16be004c0008029008a0994382812d1be60a7c15b8b5906ad0116000895d0046225c0b0831d054a147c17e8b5f108a021c37e86ff0d5204b44ee83e909be20744058bdf003e35c404e86b9184100a617e8b5f010e00a437e86f30d4e51c2014cb5f05fa01f40098029008a04b40438ea7053e0d5c15b8dd901030fdc424824680fb141c15f829f2a95011604386ff083a172c2e995712a960afc6c9402985fa2d7c04380010052362414d87050dfe1c04132957114d500a601182a5089d004e009804500520ee432d9325053e0a9422e846b08d2074c90096d1088a025c040818f079206d403e84031276023409687510ea6581c40a878f0d5a220421184c481034284040918e812f4c94b6881d300460a943cf88830eae063c040c2312331011600983b907760a94303849d0002008c24f80292d2e0a7c234846b08ba042c123808100fa100c022809702fa238a04bc40312c204b4b2c827b052902061528361036a025433583c8805300a40098023000210240678081093e11cc0698405012e11a4235845d05d6074c1be83310f75025e06880cf129e000405382a50c0e008c24f803f01a6026420283b9027a19ec3e9834306fa0604104854f2b4e318a040c0cf01a2004c01f84090052034c04c8081043a253c01285e50bfa22f45c0804f062d020606780d3081217f445e874c8053004c0148409003e0a942018531004611a4738812d1d2100a6009802908d605b2014c087002611a424e845d08d60d4c17781748027020401482a5173a232c3648529016a16b4468867712ca027c203810712ce1ab432d80c9012e004c01180011416074c27d96870bde037c1f1877081bf42648c185270999020605a80810051032605a8029010202d401482a5173a101c29488d1006259644658677053e16b440f40138052004c5ce4081810e008c0008b9d002614a42ff809d01320d6404040b5805201f401182a5264a02d41af8b9d11964abc9fe83fa816b00a414f807d173a156405a8c3707c607c205ac59300460a9404a843b17c209345d64029973a00a405a80df07c603241d940df961a032614f821b1b32508c0818bb6816b2e740148023054a02544ad843b0862204403880bb013e27ec1e480b521323cac14f802d04462f840a787870f16254c90d883b1ac65164144874b17f902d61f180f880532e7414f96970046000415280c9048601c44fd802912b6081c04a843b102201540df8be1175a4f2420783f50712) (ReplayFast.packedGroup 6 0x2bc1f391cc815f3d3c1f08f74802300440888035060d0046088833d002200d400d80b906ea05ccaeb80af0a6214bc17f40b9806a047c08880b9017a0a4c19e8011003602fc086852f1c960bfa086c111006a07da05cc0351c1e14c405c40bd8222006c05e85e1048d02f6008801b2b4a0cf414e81d903a2030405e8171021a248420480a102e202f406081df02ea1cb418b4111806a0444008801b0d3e16b42da833d1186076c08f81510d92286a088c1bd08c206f419e8123023a046401a811f022204941d681770d9e1c9c2d680110b6a076c0a888c30036078c28081a1088e0ba40a08878834300d408f8239034200420f1c6f70b5a00d410c813d006a006c123821d0dee07920dec177006a006c367833d0b5a00442da81db023e054417741a1878604f20bbc5ad002216d40ed8035023e06641308289091a0d320a8c6cb0d8a098418040bf806a02b2018c0351195004601a811f006a04f4008801b277a4884994858315fe091a008c1510d921b441a18031006a05dc0d08011093e052421081e3017e06f418c41e393fe1f0a008c01b068600440d0c035068606842e9811e8343054436486cf068616d400d8457182a10aa0bbc1510d921b3c1a185b50b5a00d41bb811f0ba64ef40a988b9045505461a18177068a16d42d6801b02a2088c2d295fb1a9105de1a18035023e4ef40a984bb006a006c4e3811e806300d40d0852903c62344018817707fa19dc3428779023e18ac09e41e3834201c4126803509760b0a0d0c0350036091c11d932905120cfa0b4c48b265102d601a81a1067a0ebc24c816903c600d41a98351091602d20f1c3af06460d3c00d835f03c62e720b4c629087e05a20f1c0350a52357c1848407240d06860d081e3064600d446583851955068624c8497006a0d4c24581a086a7041c21f8c4083430d4405a81a1087e58f21a8caf5087e03e205ac85d0b0e35443ea8863016a027402f83a6816b10fc349810280bb02d402e843319b102d621f843101690d3e01a83328503180c3628280869b006c26b8246868b00d4062811e83ef07dc09e4343806a04f219fc42b02790cf601a81e685870b0c09e4319806a006cb4581e683ef00d42db96071431054601a86210d8a0a04161403b809a42a2010c9690161007e09f8414803b0c64435808b0076021c1af801d003e02a42c387d50eda04ac0fb871f2b6e0f9c0a8401f863221ac404808b0076021c24c80210cd20f6c9a3848f003d0c66045803b010e0d7c3ed801d0fba161c0108499015100ee0438319003900e6261803b00710006000874886470004191430d80020c32063c001018d0ce60008e888023004427540bf800202fa056c00101590cde000878083f700040fd43338002567a035c01100d50cb60008772864f000465041ff800207fa18bc01113390c3e0008e288613004428541578022055a079c01101e5044e0008112860f00042174179800205e2180c0110a090bee00884dc859b000416642f980021eb20a4c01102910b960008642805f000401742cb800217aa162c00112dd0436008810c80a7000402942c38002226215cc00109690ace00882c285630004a6742a980020f12153c00113750a9600082ca854700441cf429f800222d214cc0010f550a560008958851300042e8428580021c3a140c0110b0109fe00886f084f7000457d4275800238aa137c001072909b600883d484d7000432740278002009a134c001135904fe000813e84cb0004b1c424d802217fa11dc001128904260088108845b004468e422b80222722111c01112790876000897684370004a764219802215320fcc00103f108360008e8a81eb004407a420b80021e92104c0111cbd080e0088daa83e3004446341e7800238ca0f2c0111365078e0008c5c83bb004448041db80221c220e2c01113c907060008da2837f000437041bb800237ba0dac01116dd06be0088ddc8343000468740b1800202c20ccc0111271065e000865e832b00444824181800222320bec001126504a6000812882f70004302417780221a820bac0112de905c600888e482db0004b614169800259c20b3c0110d71058e0009576827b000454d413780022ef209ac00119ad04be00092c0825b00042d34127802220f2090c0110279028e00080a2823f0004153411980020832085c0011465041e0008a688207000453640f980022892012c011004903c60008a5e81c7000452c40df8002288a069c00114a503460008a5c819f000451440c98022144205dc001149502d60008a9e8157000451640a9800228da053c0011561027e0008a8e813b000453940998002295a04bc0011461022e0008a84810f000455c40818002288203ec001156901ee0008a8080bb000455b4045800228aa014c001152100860008ab2803f0004553401d80022a4a00cc001145d004e0008aaa8023022c000c0130022017400e800100420b841be8241003e006470f88c5065d0066008805d003a00844bf813705c20df414f81e7000200644228611010a0c5431f86750052241c6ba894d1406047c507402980220084000805d05c219d4197824112fe04dc00f81d727e2377400880210002017417086750c7e00644228611062a00a40228d7510b90116008802100ba0b843b0402980221c1400d8021053e007c0ed805d12fe1b1c2c883f70002)))) (q (q (ReplayFast.packedGroup 6 0x99c7f5912f05421164a1182b1131a4aa4198834120b213fc8ae853d0f0e1ec415782f105e643d439d81ab0951003e02d800f23c900ae22c803d02fa02f2007c05b001e1d0c8e4400f80b6003c82c803500820544208845902c602f2007c05b0a42175c01b853d282a0e1c3c7856f225e1d4c02d83ff1fd6063c049806329a9002602d80350bae06c403384050542090400490c723ca47a47b3800f0636053c6fb912e801f09c435b86308013016c0d8806704820a840078efb0e42434401a90d7080a00fc22c900d0056002418d86b7025207340ec817d02e64cfc6609337170a0c9a094d00d21a20c6c0c8803521ae1adc2028459025207446608157170a0b949b881fa82af0c9c22483c8825306cc1e482e517a500268398047042600d486b83a902a200fc22c8163029e420c4ef806f013606aca958049004a035400487f328b25c0c20b84a302f603b4866400f80b606c4033824102a2051c01a82a1007e11642eb81290aea003c7ba887b04e21e8418d823d2552508cafe8157054e418419881a122ca47e406d819a801f04a42ba805b00ce175c007831b04e20ed443d87211dc1003e094857500b606c4033824102a200d415084590bae1c840a7818b06fe550c19881bf001e05d20dfc267072e01bc373418b85c250541338175a042095c89f414f828e00fc17280752bfa055c1538279045a04ee042832e8253016c0d88067048200fc01a82a108b205d41728075047a508c0c1937120ce05cc0a781290275053e172831b1242053c0fd4175806a016c03382a101763dec01691f702a2116489e806f02ea0c6c13182f5063e087c3c388352436094c1f88331125e128ca1f91f082eb00d402d81b100ce054401f84590e42058c83389df0306026c0d5813b80b606c40338035007e2d9c0248469004a089406a9242817715bc2be95b880cf00d49a28175027606fc01981b100b600d42eb806723ca47a4417925b1a4647ac3c7856f0aee11bc3a9912f0542416412e818f1c4d019e09d817500b600d42eb82a116b209040da80cb0176071c290925b1a462b3443380910f0e13b42b8806700ca44dc872818b0f260724437812b2759071eb39913c837f016c01a80bf04e637a48f4413b80b606fc7f582a102762d6405f41bf806a4d120bac05b1f4a05d402d8efa82eb016c01a90d70362175c150841116b202fc84188650eaa2104a50846902e906c602d891b26a606c422c805b006a474485c81bf04e2099c18d91230542366439084d128463d44954905306620d048aa80db0336474c17081a0837f06c402d90b9006a2f640df88410f224fbc3909052837f016c01a91d117b2175ca509259224637a48e441bda7de414a0d8c0350362103a0dac05b006a175c7bd8a551e2d06c61508b59017e06c40da805b0e86246a0dac05b006a175c8e8912314aa42e20d8c2a10275068633f8c168337522c2e7415785a6576c19d95048277016c01a85d71ff23b1c7d2887b0aee15d43758fbc82033bec1398ec681ef11748f840bf80b600d450f40b7829a0402056c0bf0062004401a8f4b0a46047a041c521016d008e09d87711e560c8c0e980231b22020a011c0231dda1dc479583231e6e3cd42ed80ad0aea3cbc2028af10c6102b60118eed0ee23cac1918f371e6a176c28a859d10821e44440808388d23ce2011ceed0ee23cac19180831e72364479b8023015a3aea011c7711e560c8c0418f391b223cdc28e802301ee0ac417281d3030600dc51f815680473ccc3b88f2b06463cdc7848eed076614840cd8ebb0046074c2028f2f0342020c79c84651b221fc479841a18ee23cac19183b31dda3cdc78485771e6a176ca0a40238ee23cac19183b31dda3cdc7848577006e008c04189ed1e69008e77680370ee23cac1918f370a423c2479c8d910045066e77687711e560c8c79b8f090aee066c0418f391b224c620cdceed0ee23cac1918f371e1215dc79a85db1a45055e22e8f3081ef055c79c87711e560c8c79b80f71e5e3ccc0028eed076a09c40e983b108ca3cc20abc77108d23caa07bc0f703a604ee3b8846b1e5503de00280f70ee23cac1918f37080a3aec0db86c2820f0d4c0df8107086604ec61d415582ae006c0aa41578c5a1c9c0ab86d6821b00d40864179863a1ed20bbc543002105d62c98c08810709140414125824a5bf2003c007212505c601a85ec82cb00d4b844151806a5a820a3c0351749050601a96ac824b4d94008411d86e2066a08bc037060503ce01a80f282230e2c0b2410f852e0aaa086c5f5002103fe0c88aca818f16ec10140bd8562200a05cc5252bc902be08b826c815b148492d81c72631029693d843d0c15023637a82c0810b016c24c8329010a00440874085810a0d7c0fe88d4810b045c100808d06fe05cc0d882a1015a10140428cef0531021608b808d06fe08040b981b100220a840568405261e06d424d84692d820c944b480a50142134c04283150306051c024830f004a105c93780d50e2211741059505091e24ac29b80b9015e0a2c063820c815f00ac1f380ff0ebe1d8c90d878d13c2220486b80af21a102e608b800301723b8c76f828b0d62007205cc3e707da405c8339059186a4172057d0cd1546431a056c117040206c40508f4b00920b1a008c011006a04444654011822200d40bc8111006a004405680af07c6) (q (ReplayFast.packedGroup 6 0x27e0008732813b0004085409380022c2a048c001163d0236000809e810b000404e408380022bd203ec001197501ee0008b2680f30004581407380022b12037c00100f901a6000807a80cf0004630406380022cba02ec00119e9016e0008b1480b3000459e403580020172019c20524e100ae0008336804f3b7c77c8f6d04623de2007c18f0d62224a004cecb1efe09cc77f4001806a0a84004805b0bae0f841f3800f00023afc48d8dc50fda348c7a6857716b21a5a000c00f00b600040b2800907ce11641508027005600cc01a85d716b20fd42a087be806700d4208402b801e00aa013c00f00120f9c22c805b02a200d4150802707820014b3c82f4804f000402d815126c2003c16087110b8e09e40b280090bae0f6c1f38459006a0d7c013839d059610441fb803300460904042805915b22f8407181792dba2fdc5e483c3063e269c1dc80c880b310f419c80a480670c54394825b0375009e167800f80b600042e3827902ca00241f3845902a20a846b88287001e101401f8265198207740ec81d103be030c013819700b20dfc01992a9068213fc07a84532d51016602d81470542059c6ec8189010a0b4c4f1403386fe172414a813b0045009e00281b302de0c3417a400f8002016c2eb85c71ae200241f383e1006a0a8448d8dc5001e32ac0668d2101263c32007c0090bae0f8402d80351b8a246c1f382a1032e00e46908f0d04ce083c1cb400180120f6c1f3845900b600d40078731065a00047a58b6708d21bec7ad4001806600242eb83e700b6003c398845903f600141f08151006a0a84b7c81890e42016403183850706277c16980730002009c786891b070e3712031c09b014206940d5830f11de07a202ccb59255209d427f83cf03aa0082019c00f0e620604015c00907ce00d415083c10739003e02d81710b8a003c0c0802b059200241ed83e7006a0a8402d85d716ce1f8c76080831a463d5c2bb8b591e1d00ae2eb805b02e2003c0c092f500120f6c1f38151006a366405888891e9611a409f8b671e1e3d6c3f1899b1db215dc12b400f8b8a00241ed83e700b600d40078d9916c200ac1e7963700ae0082015ca4116cd003e02d85c300120f6c1f38035001e2d9c0c28ec0801f171401a83cf03720e72004c00f0012016c01581650542171c3d38151214606243f1891b1df6376402c86950af6199403c848f077611ac0f090d1201a03bc39b814d282d00ae00481892df2003c02d87e2801f003c02d803500c600ac7fc8033036a44f44338469044900ce01582ce801f00ac01a800f07d2103a015c03500b6018c033802b05ca00ca015c067006a018c02d913d00d211641c28383005601bc16d8067001e0fa402d803502a20004205406f80c6016c01a9067006e003c037857d23fa14243c3878f24361f9c1f8924d23a247dc25180f680570544015406980ce116401a805b00c6003c18d8069227a098c17e8331254e20d43c394470442500c8e8822508de419a034c009006a016c031831b00ce11645af82fd05ca04bc17382b703120a846ec83d680cf116402d803500c63a8c004919b001e0fa404d80a126e206241508f7b015e08a405d81f900ce0c6c034913d101e508c08d93d102e602340e881a7198247dc833814d282e04c415b811280d300b40378263043e1e1c41a921b254e21b41f78331066a02cc97683650f5e052c0e5406780b6018c01a80091ef600b400782a101760624050809b0306466c0d681a5035647dc83386e5011a0534012913d01aa01bca8180fd09d21d7c90d87f707de347c20b91f101da0b32031c00f0012016c2eb85210aea018c18d941504ce019c0348183013602840d681a50356062415086e5004a035404680912215023637280a10136203ca1184ff047e24b4159808d0549024678b9021029a540a034c0670bae003c2ba941504ce016c004806922160b949a9917e80d300d402d80090bae003c031831b0aea50540338459012201a41c183850542062413380b721f60adc6ec8b40816f0e0c172834126a64552048c98705ca4d4c7a8406980ce016c2eb800f0aea5054133852104b204fc81082e526a6414a033c5d7001e15d4a0a805b0012018c18d87ed0a4200d405f8fd30542019c7c6853d0f0e1e2c3d8883b0b3a1ab403488b7070a0e0c16d833105ee0abc17882f31f62376476383dd1fcd01a6290805b0bae003c3f680091fa6019c7c6853d0f1e1d940c180b71d8d019e00783e9006a08ca031c57504e25052007c05b0bae003c18d806304e2019c31886b723c9019e6f4805b001e0c6c03182710bae505431885770d6e44da031c05b001e0c6c01a91e9006a016c0318ff9080a00ca031c03500b637a489e826300d2229c0c991f6801f016c01a800f23d237a489e8063080a47dc05f8ff900d216e483380672b2a11bc1124067806a016c0658f7a80c700d402d800f00674d4c8e8400f80b6175c0078de900ce00cc12580bf00c60e5c2bb88411a461e44a238fe280c737a402d80628067019c6f4805b0bae101405f80910aee44dc7de8033105e11bc89f40918bae5052033cde90a42175c0338405017e0244049c5772829024605f805b226e40847de818f0122032c78b40679bd2016c2eb806704ce4d4c89140678a42018c1cb88410f22511c0de40638e86448a007c5210012016c8c5800f04e6) (ReplayFast.packedGroup 6 0x3baa02bc06306c609cc2538eb280430294040828f003a01fc01081d7039e015c03382e1063e165a010c49f00a20294040828f0522007412280932752027c37a8a3d004202ac25f815e81570b7c18f8923021d027e028814f00c62f6401283131206246c030946b05be30c43fd940d281e220203fc0a501020a3c148801d08f6120c240848b00fe294433e84711206068ca7d407f814a0a44012809f0cfa01fa049c05104aa024c09c40a98b32051c02f8086803b0094123815d014a12dc00a80630262008c4ad812f0b32017421f80510039029e0318206802b0094ad281530af60054a5f84bc8103029401280808147014402e409d957e016a04bc49900b901be9de80ae8077018c01d8fd904e6469a02ec0a700ba10f40374093840a0e0a048c06308290216195806680c700fc03140819b6602ba031c01100a2050426b801b0083091c012c06300a2009404080ac804b0204012804081030a34052403788d2016a012c001004a01c4052811b0526056c0008037081501ee1738066804b09040128079827e0162012c243048203b40778079035a25a402d80eb0142026c0124079827e090402d806300a20e141c182bf006e070498780011c59018e0528037244202ca02dc2eb00cd00de01b805b003600440288407080603cc02c811b01da010c03582bd03ca5be4031406b840a065202dc05b080a01ac1218dc50dd210145f68405123501ae02d840504864d4c48d405b8dd201061ce82430b2900de3748037002201ac1fc813f00b60c543c280a501da013c4a182090082039407480e702320424452404180d60fe401b8011027e02949de89d30082105201bc13f00a201ac1fc8037016a03b40e240378dd2016c01b9329092203d4039c493026100de01b806b81da1ba4b7c806300d601dc01e8209014501ae12196f90e9d018e008806b080608547a5405b84822a8202cc2ef00cd00ae01580592a320064219809080b3014402c80950032018c0408073040a04ec02d8d1706de1f543e888050f8a4bd424586f50dee01ec03381230836024c071933d012209249a4810b00f102060288059003202244ea805a808b0b7c55e4019803202a4028802a803302740228085012e0064040811d265d025e04e802b2a3210c4055408580ce027404280a901861a3434786910032033c9b08375015610d40918667012d030e02280df010a02a4052809d0186025c0fc8435089602ac25c93110031030e06180ab08620272061c2050246122c20d80e2810b18e409240838e4206b41744067820e038404280f901f6020c02f80c9026a030c028806706de025207dc4990185021604280e181c2217407cc4970185038621f80c30192040c24c80f929a2041a064c48b0185014639580510a864e7c0e781d1022601ac20a80c90916150c0358415081601dc089939f039a1cac22f86c7245a038430d8bc107ee06ba070c72b0226150c035840b273e073422f922d0c4a18d4070936500a209fca8388a4819303ec369406b82264fcc9cf80510e564d941a786c900d603240a4406b86fa1b242da85ad069e006c0e781cd014a01ac9de85d30c360664086894882274e7c0e680510e56122c089834f023e1a7c95792b50dae0a0414d411f81c60d3a089c48b0a861cac2058415049e1b649c4807701c61dfa028d39f039e01442d685b503e207449f984970262006c052811302ee2e72089d63f0486043414e40e3814a4ef499480bc80a3150c2058415273e0744028811f01c6189c31b811281c7544c071411f8a86102c20a872b26ca04fc0e080510c72047a028c72b25560ddc028411faa26323c36982eb02164b7a064c5d30149014e48c895f1911013e31580a4807f125c0084037a77a029201ac22704e22e5a00bc6b1006e129c27887148003005c20280a5244205942a18035007e058c23484090002013c064805325ea081424c86f30dee047c14788f502a1047e12080a50dde038c0ef811f188e0dfa08fc45d13e5014e12080a502c604b44ef86ff00a5032634383af06560512027c001080a029491081650a8600d42348409048e5be40a84001880a02949108469009e000200bc16508d2101400b846b092e0914094816c802f10140ab8016817f1adc35a8f7e816f05cc570401782ca126423581650a8605a4202803f08d2102424b848b023e00d40b78151079a0f2c00b84ff0a0205c409680b7063e000205bc2d1066202dc57083e70abe3be478a8f77037e3d9205bc26b0e260c540b983e70abe001406480bf016e11fa0b9c31b0d6a1adc8fe4171a5ea11240528241119105be176800082d311a40b4846b02d905460a88b6682db0bbc0004169880a0594721816782d2091a0b2c4050166055e91080a482a3266c35888548173419c86b91fd017247c20a7c2d32a0901469c6938900a1003e28e800e829709f405240a7887e10ec053400180020cca0a3c0010eb104f600082f8812b000404a413b800207d209ac001074d00be000802e82630004162412f80020ae2094c0010881047e00082a882370004144411380020a12085c00104f503f6000870c81ef000413740f5800209a2077c001047503b6000821c81c7000410d40d580022d52064c0011c89030e00081e6817f000432940bd800205b205dc0012c9102de00095808167000409e40af800204d2052c001023d))) (q (ReplayFast.packedGroup 6 0x1c407b8051006225ac017403f807a029400f803300e20bec2e9813c807b00cc00f80712aba00cc15b82bb014a007c0f9807105de00f4038849f096e01440918aff05fa00143a18d5b053d00f6036864d0546396a019c067014a007c0198329063e0cac16b801b000e03dc028802f0266001c07b8523051e067401e8483090207a427081a8807b067414785510352138402485968067019c01982dd014a091c11a801f2aba091c5ce8131007e009409881551c1a24a40994033814a007c1238235046e00cc7a5848f0af500ce01e8247004a0164021805915a218e407b86af00660d92021c025173a18cc5e6403d848e00943c1878f0eca001406b831b07ca31b4a4a83df01ba24248cf403b807a00ea020c1c30115007e02082d9003d010602082db00cd010602f80430082101c0154041a6a6012c020809500d227ec5ce87fb087e0a0a034cf5300c7176c7a840438086017e169806680bb3afc7a982511e19010e021841500af004402880308087010c0208057048e0044028813d01da046c03582bd03c9015e9a9805723a647447f1905306e6473202bcdc5173a30c42ed83e70cc6056475f40558932009a029c5db0129013e00f80588097002409e802b298a013a022c00d02ba029400393bd027900ae00480a5244204f2006c4970cb6003407b401f88d6002407b8051016a007a014c05f01a1009e00480f6804303d423b4015814a09f4a4b94ae801707bc0f6801880130294003c00700ce002402e824500e204fc177400980ce001c006865b004a04fc004800b048a12dc30f802500ce001c00a8009027e002c122800d0cb603540e080b1000218ac3a38021004e12640594027801a196c012802700a225446524027801a196c4fb81fe8043018c0118b0d07b21d12005c0070002002c062828f00fe122c059400b800e0054058800100c600940058db306d654cc14e400b800e0054096807509a2019c0128247065207040588001001a196c0058021093e01444c681e909c228f47a54021891604640f4834702862842005c07d0015005603380070002018c1ba8021048a026c050801512d2048402b807e802b001c01080a10136019c1698245027e0004031828f018200541b54021804a019c003802100120dd409f8001001a196c123805b01aa12dca8a802703be0bfc02a86150621009e0d5829d157e1bdcad292f5093d008600381ab00ce0dd409f800d0cb60ca403c80d500e20c8438b809c802b001c0128db302a623bc23d820a800f019c003824500e20054177846b01210056006865b000e12dc1228063004a005455080210a5a02ec063870702610056006865b000e12dc1228025051e284401382d908d6243c05380150052073c0988ca302d60112014c00d0cb600941858130802b001c2358245014e003432d84b7002a04c2013c00700e20914031819f0b3d001e01383e7004e0f8400380631ea63afc1398ef0804f001c031802680130b840c34007810201740318007298a1042003c05d010201040148067001a157c234831506be0ca418f82df0056001c031800900be02340258068800f1174900800d0aba09f40038053010a0f9c7664085904a1e1c3c687931086339404282730d623e2a042c063004a4064771405380c640ac7ff82731f09001e006855f005615740318053000e02148b0916306e63f0a042c3052bca045c7e280890119001e7ca8007211a05fc8474053801a157c015835f04fa036c04287b90f661edc3b287950f1a0414a2984c100be014c03440858be600342af802b0aba0d7c13e865b00c65534aa88331255602140c183830d5a014430e849f10a6216c23987930fee1e44a0c805328a63bda042c0db042e15742ad810524861d7c3c980531dfa3bdc77c81eb1de9014e2af805f295e0454046402980ba0104234808100c60bdc042806705be480401480932aa20cc4029409381b61ee43db87650f1a0414a2988f0810b018c6b690d88103018c2fd407f80c6054c1b540279b0a0f8c013407d89063d2a029d2ab00a501e6020806f8652019a02ec06300ba158c1f3827680bb0004031891b195609c41a54057a556102a029c0630821004e235805a801b004c24b800c8053018c12f4013814a004c01280b31b66174c05e8349001a00940148885048d00a629d800c8027004c012802880270034031878504ee0f9c0098562803b11a400e403d80c60632014c029030e01e2014c0850019004e03882450d0a02940098291074a0a8a010c063055900762358058801b025c006401385d2019a006c00d0146004c00e805f00520dbc043401d962e0dbc59f4013801a04bc05180a90026029413e8063004a43bc023801d063601c412290b3237645e42e787870f2608bc1788130803b0f9c006c0a30026029405785d3018a00140b0801d00460034012814700420dbc06c8d511062014a010c07d0b3232fa006c023000a0294031802504ee061c00680590dbe00f47bb8127017e014a00ec013015e0174002816100c609dc05280251b661c84910858f02e1004e052806f00ba0074010812f00a202a412280a500c602bc1f3843f262248845be8029010e004c1f4845d08d21d2c23580b8804f018c0808f7a80430074010802709160172013c00100c6117424f805108d211ac004815f2402009c169850300ae3bf475a8ecd001e) (q (ReplayFast.packedGroup 5 0x3c8684003800e00140018011030e009400985550d2a04fcabe829300f625a400583c88027004400980711e9500460038005000604fc02d4007800e015c00380450829001e00a8011000a091c00380230006005c34a9329046a12440394017802a0c8c7a54015802e00141238007002600941088787106a000c34a93530029005e0098f4a802b09f4146805c802711a400280030025001e0038057000e0014008832309160e02005c095005604f407b843f07d20fd402880f101a61d2c04c4007800e04fc20a846b000f001c002800300b601c40168187004a087c3c78765173a01843fd814d28dd001e0028003006d00169a9801b000e00147a9802d048a09045ec91d1002a43ca002d353002e1c84003800b00ce005c16f800505c63d54a518035048a018a005d35300ce005c17180030016020c003801b081601dc09b400b848a019c00b82df000e00ec17183e700163f8a00bd353002e019c0038019048a0b847a885db0036001c00280cd012900660018007002e3c7401c8c1d0f1a210c7aa85f323fe3d3a00bd353048a001c00480170482014c8788047000e000c8aa80db048243c401c8c1d0f0e1ec429080a504fa1bb427782b5066202f409e4017800e09148298039183a1e1c3c98241003a4052005c01b0db600b4033821f0f1620ec18f832b062a02dc27393190ae215cc06585dd0082021a003c067000e000c36a40078002001c03382e1008a006c16f800b1dc23dec7638f7d06e63dd2005c067000e0b84022801b05be4804284878f0eca000c0058ec91dc63c9406d94211eed002e0048052800f011400480070016019c170801b05be480428487870f6208941f390671ff247f406588672aa21e6c89e8331255647a2005c0070012005c03382e1008a006c16f92010a121e3c3a9822506be0ca41f380cb10ce4984a5c808f0032019400589130f1a210c3c387b10be62ec4a7e812b0bf2044200bc06700120b8416f804507ce3e347fd80171fe5001e0048006803b052ca57400780ce0b84022801b05be4804284878f0ea6001c022800307ce032c814920d22c9001e022800307ce3f1a001c067003e0004018801d05aa06dc00f8031003a0b5416b80a5063e0ca4195801b008a4f1c003809507924b240178003063603f42af8028803b007c018801c80072bac07f86b3000500860128020806300cc169803d05a6007c0228167006100f600f8045007a091a019c03305a6007c0228247004a00f424c849708ed00f601280f680670b4c00f804501ea091a018c04511c5007e018801f006601c4122804e806300240198245003e00cc038955d007a00fc23b801f0066) (ReplayFast.packedGroup 3 0xaa000c00d82450001000e0138051001a00240018023053e001c03884b715fe0012003c02307ce003a001c00d004204c41238045096e000c00984870af600540089300800b001c00286b1001500560a980a48027392c052400380062de2008c2b700cd003e00190a28017000c850400780064292002c003214d0006033832b00060014000891a800b000c48d84690006246c00189250006019c002804d00de0c7c00540058006019c16982df124a480400283e7000d002e36d800b001200ba005c0030d663572003c00324023bfc7668eb51dd6003c77c400580063e9480690d92122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36116 : (runProg 6 (evenMask 217) (s36116,get4 s36116 0) p36116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7041 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4700,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,(R Z5410 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6339,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R (R Z7198 u82 82) u110 110),(R u65 Z239 65)⟩,⟨Z1142,Z4835,Z1142,Z1142⟩,⟨(R u108 Z2223 108),Z5647,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),(R Z6659 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4140,Z7423,(R (R Z482 u26 26) u42 42)⟩,⟨Z1369,Z4987,Z1369,Z1369⟩,⟨(R u113 Z2531 113),Z5918,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6767 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z4404 u26 26),Z7650,Z669⟩,⟨(R Z1549 u96 96),(R Z5145 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2731 113),Z6130,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3464,(R Z6884 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z7079,(R u65 Z31 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4733,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2019,(R Z5462 u96 96),Z2019,Z2019⟩,⟨Z2992,Z6472,Z2992,Z2992⟩⟩,⟨⟨(R u102 Z291 102),(R Z3986 u86 86),(R (R Z7234 u82 82) u110 110),(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4889,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,(R Z5728 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6700 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4186,(R Z7449 u110 110),(R u106 Z503 106)⟩,⟨Z1423,Z5034,Z1423,Z1423⟩,⟨(R u49 Z2548 49),(R Z5990 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R (R Z6814 u68 68) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4456,Z7691,Z702⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2776 u38 38),(R Z6170 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3525,(R Z6911 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,Z7118,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4763,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2050 40),(R (R Z5539 u26 26) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3024 63),Z6547,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4038,(R Z7262 u82 82),(R u79 Z343 79)⟩,⟨Z1271,Z4916,Z1271,Z1271⟩,⟨(R (R Z2369 u38 38) u42 42),Z5823,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3202,(R Z6722 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),Z7488,(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5074 u26 26) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2609 49),(R Z6022 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,(R Z6833 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z729 15),(R Z4522 u96 96),Z7738,(R u15 Z729 15)⟩,⟨(R u36 Z1770 36),(R Z5340 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),(R (R Z6218 u82 82) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,Z6960,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z7167 u110 110),(R Z162 u20 20)⟩,⟨Z1075,(R Z4799 u26 26),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5585 u26 26),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3084,Z6590,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z423 1),(R Z4080 u96 96),Z7296,(R u1 Z423 1)⟩,⟨Z1327,(R Z4952 u26 26),Z1327,Z1327⟩,⟨(R u108 Z2499 108),Z5855,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3233 63),(R Z6745 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4338,(R Z7619 u110 110),(R Z612 u68 68)⟩,⟨Z1502,(R Z5110 u26 26),Z1502,Z1502⟩,⟨(R Z2669 u20 20),Z6072,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3415,(R Z6855 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z752 79),Z4630,Z7794,(R u79 Z752 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z5369 u86 86) u96 96),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2886,Z6270,Z2886,Z2886⟩,⟨Z3633,(R Z6997 u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R Z7047 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4708,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1969 102),(R Z5414 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z3895,(R Z7216 u82 82),Z261⟩,⟨(R Z1154 u24 24),(R Z4851 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨(R u108 Z3117 108),Z6667,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z488,(R Z4148 u96 96),(R Z7430 u110 110),Z488⟩,⟨Z1382,(R Z4991 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R Z5959 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z6781 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R Z4412 u26 26),Z7659,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3489,Z6891,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7104,(R u1 Z36 1)⟩,⟨Z917,Z4739,Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z5509 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3001 106),Z6492,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3996 u26 26),(R Z7238 u82 82),(R u15 Z309 15)⟩,⟨Z1235,Z4894,Z1235,Z1235⟩,⟨Z2319,(R Z5738 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6704,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R (R Z4258 u26 26) u86 86),Z7458,Z512⟩,⟨(R u84 Z1434 84),Z5045,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2568 113),(R Z5996 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R Z6818 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z709,Z4468,Z7696,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z6182 u82 82),Z2781,Z2781⟩,⟨Z3536,(R Z6916 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,Z7125,(R u1 Z92 1)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R Z5562 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6556 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4046,(R Z7271 u82 82),Z353⟩,⟨Z1282,Z4920,Z1282,Z1282⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨Z3212,(R Z6729 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z567,(R Z4302 u86 86),Z7576,Z567⟩,⟨Z1482,(R Z5082 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2623 113),(R Z6027 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z6838 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z737 15),(R Z4536 u96 96),Z7745,(R u15 Z737 15)⟩,⟨Z1811,(R Z5348 u86 86),Z1811,Z1811⟩,⟨(R u127 Z2841 127),(R Z6223 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,Z6970,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,Z7171,(R u1 Z200 1)⟩,⟨Z1084,(R (R Z4815 u26 26) u96 96),Z1084,Z1084⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5596,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),Z6600,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4108,Z7331,(R u65 Z440 65)⟩,⟨(R Z1336 u82 82),(R Z4966 u26 26),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u49 Z2511 49),Z5861,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4356,Z7630,(R u15 Z630 15)⟩,⟨Z1509,(R Z5114 u26 26),Z1509,Z1509⟩,⟨(R u84 Z2688 84),Z6090,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3432,(R Z6861 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),Z4640,Z7815,(R u79 Z757 79)⟩,⟨Z1871,(R Z5391 u86 86),Z1871,Z1871⟩,⟨(R u88 Z2900 88),Z6284,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3641,Z7007,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7052 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4716,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5427 u26 26),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨(R Z271 u38 38),Z3955,(R Z7224 u82 82),(R Z271 u38 38)⟩,⟨(R u88 Z1159 88),(R Z4857 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2274 108),(R Z5662 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),Z6672,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4169,Z7434,(R u106 Z495 106)⟩,⟨Z1392,(R Z5007 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z6785 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z690,(R Z4420 u26 26),Z7676,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5183,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,(R Z6155 u110 110),Z2750,Z2750⟩,⟨Z3496,Z6900,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z7108,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4747,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5519 u26 26),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3006,Z6524,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u96 96),(R Z7245 u82 82),(R u15 Z318 15)⟩,⟨(R Z1257 u26 26),Z4899,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2343 u110 110),(R Z5744 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,Z6712,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z4263 u86 86),Z7467,(R u15 Z531 15)⟩,⟨Z1447,Z5049,Z1447,Z1447⟩,⟨(R u113 Z2573 113),(R Z6008 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R Z6823 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4490,Z7720,(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5328 u26 26) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2791 102),(R Z6191 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3553,Z6929,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7133 u110 110),(R u65 Z126 65)⟩,⟨Z1046,(R Z4787 u86 86),Z1046,Z1046⟩,⟨(R u106 Z2112 106),(R Z5574 u26 26),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z6562,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4058 u86 86),(R (R Z7287 u82 82) u110 110),(R u88 Z393 88)⟩,⟨Z1287,(R (R Z4941 u86 86) u96 96),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5832,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,(R Z6735 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R Z590 u44 44),(R Z4308 u86 86),Z7587,(R Z590 u44 44)⟩,⟨Z1492,(R Z5086 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z6036 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z6845 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z744 79),(R Z4542 u96 96),Z7766,(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5352 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6228 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3614,(R Z6978 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,(R Z7179 u82 82),(R u65 Z221 65)⟩,⟨Z1094,(R Z4822 u26 26),Z1094,Z1094⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5605 u96 96),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3099,(R Z6616 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),Z4120,Z7359,(R u65 Z450 65)⟩,⟨Z1341,(R Z4974 u26 26),Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z5867,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4368,Z7634,(R u79 Z646 79)⟩,⟨Z1516,Z5126,Z1516,Z1516⟩,⟨(R u49 Z2701 49),Z6099,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3451,(R Z6872 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),Z4678,Z7840,(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5395 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),Z6302,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,Z7026,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,Z7066,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1978 40),Z5439,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6456,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z277 102),Z3974,(R Z7228 u82 82),(R u102 Z277 102)⟩,⟨Z1167,Z4879,Z1167,Z1167⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5702,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3151 127),(R Z6694 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z499,Z4176,Z7442,Z499⟩,⟨Z1401,(R Z5011 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z5980 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z6791 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,Z4438,(R Z7684 u110 110),Z694⟩,⟨(R Z1627 u24 24),Z5188,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2768,Z6164,Z2768,Z2768⟩,⟨Z3506,(R Z6906 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7114 u110 110),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z4752 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2040 40),(R Z5531 u26 26),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3010 106),Z6536,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4030,(R Z7254 u82 82),(R u79 Z334 79)⟩,⟨Z1264,Z4903,Z1264,Z1264⟩,⟨Z2351,(R Z5749 u96 96),Z2351,Z2351⟩,⟨Z3198,(R Z6718 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4271 u86 86) u96 96),(R Z7484 u110 110),(R u79 Z545 79)⟩,⟨Z1465,Z5053,Z1465,Z1465⟩,⟨(R u49 Z2595 49),(R (R Z6016 u68 68) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R Z6828 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z723 u110 110),Z4502,Z7731,(R Z723 u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5336 u26 26) u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2806,(R Z6200 u82 82),Z2806,Z2806⟩,⟨Z3560,Z6936,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,Z7149,(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z4795 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R Z5581 u26 26),Z2121,Z2121⟩,⟨Z3068,Z6567,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),(R Z4068 u26 26),(R Z7291 u82 82),(R u1 Z411 1)⟩,⟨Z1320,(R Z4948 u86 86),Z1320,Z1320⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5836,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u110 110),(R Z6739 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z603,Z4318,Z7602,Z603⟩,⟨Z1496,Z5098,Z1496,Z1496⟩,⟨Z2647,Z6058,Z2647,Z2647⟩,⟨Z3393,(R Z6850 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),(R Z4548 u96 96),Z7784,(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),(R Z5362 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u40 Z2862 40),Z6242,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3618,Z6982,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R Z7191 u82 82),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R Z4827 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2214 u44 44),Z5630,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z6624,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z460,Z4132,Z7412,Z460⟩,⟨Z1355,(R Z4978 u26 26),Z1355,Z1355⟩,⟨(R u113 Z2527 113),Z5871,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4390 u26 26),Z7641,(R u79 Z657 79)⟩,⟨Z1536,Z5136,Z1536,Z1536⟩,⟨(R u49 Z2712 49),Z6106,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,(R (R Z6880 u68 68) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z4692,(R Z7850 u110 110),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),(R Z5405 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2930 49),Z6310,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3701,Z7034,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7042 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4702,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1956 102),(R Z5411 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2947 113),Z6340,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z3884,(R Z7199 u82 82),Z244⟩,⟨(R Z1150 u24 24),Z4836,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2224 108),Z5648,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3113 108),(R Z6660 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4142,Z7424,(R (R Z483 u26 26) u42 42)⟩,⟨Z1370,Z4988,Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z5954 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6773 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R Z4406 u26 26),Z7651,Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5146 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2732 113),Z6131,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,Z6886,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7080,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4735 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2022,Z5495,Z2022,Z2022⟩,⟨Z2995,Z6484,Z2995,Z2995⟩⟩,⟨⟨(R Z294 u86 86),(R Z3988 u86 86),(R Z7235 u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),Z4890,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2300,(R Z5729 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6701,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4188,Z7450,(R u106 Z504 106)⟩,⟨Z1424,Z5035,Z1424,Z1424⟩,⟨(R u49 Z2549 49),(R Z5991 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z6815 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,Z4458,(R Z7693 u110 110),Z703⟩,⟨Z1659,(R (R Z5313 u26 26) u86 86),Z1659,Z1659⟩,⟨(R Z2777 u38 38),(R Z6172 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3527,(R (R Z6913 u82 82) u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3823,Z7119,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4764,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5540 u26 26) u96 96),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u63 Z3025 63),Z6548,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R Z7263 u82 82),(R u79 Z344 79)⟩,⟨Z1273,Z4917,Z1273,Z1273⟩,⟨(R (R Z2370 u38 38) u42 42),Z5824,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3203,(R Z6725 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z557 79),(R Z4296 u86 86),Z7567,(R u79 Z557 79)⟩,⟨Z1479,(R Z5075 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2610 49),(R Z6023 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R (R Z6835 u68 68) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R Z4524 u96 96),Z7739,(R u15 Z730 15)⟩,⟨Z1808,(R (R Z5341 u86 86) u96 96),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z6219 u82 82) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,Z6965,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7168 u110 110),Z194⟩,⟨Z1081,(R Z4802 u96 96),Z1081,Z1081⟩,⟨(R u106 Z2170 106),(R Z5586 u26 26),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,Z6591,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),Z4090,Z7299,(R u1 Z426 1)⟩,⟨Z1330,Z4953,Z1330,Z1330⟩,⟨(R (R Z2504 u104 104) u110 110),Z5856,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3234 63),(R Z6746 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4346,Z7621,Z618⟩,⟨Z1503,(R Z5111 u26 26),Z1503,Z1503⟩,⟨(R u84 Z2680 84),Z6079,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3417,(R Z6857 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),Z4634,Z7795,(R u79 Z753 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5370 u86 86) u96 96),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u88 Z2889 88),Z6272,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3635,Z6998,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R (R Z7049 u82 82) u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5415 u86 86),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z264,Z3903,(R Z7217 u82 82),Z264⟩,⟨Z1155,(R Z4854 u96 96),Z1155,Z1155⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5659 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3119,Z6668,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z489 106),Z4158,Z7431,(R u106 Z489 106)⟩,⟨Z1388,Z4999,Z1388,Z1388⟩,⟨(R u113 Z2536 113),(R Z5960 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z6782 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z686,(R Z4414 u26 26),Z7664,Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5169,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3491,(R Z6897 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7105,(R u1 Z37 1)⟩,⟨Z934,(R Z4740 u96 96),Z934,Z934⟩,⟨(R Z2028 u104 104),(R (R Z5510 u26 26) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,Z6494,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),Z3998,(R Z7240 u82 82),(R u15 Z314 15)⟩,⟨Z1247,Z4896,Z1247,Z1247⟩,⟨Z2339,(R Z5739 u96 96),Z2339,Z2339⟩,⟨Z3175,Z6706,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4259 u26 26) u86 86),Z7459,(R u15 Z518 15)⟩,⟨(R u84 Z1435 84),Z5046,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2569 113),(R Z5998 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R Z6819 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z711,(R Z4470 u96 96),Z7702,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5321 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2782 102),(R Z6184 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3538,Z6917,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,Z7126,(R u1 Z101 1)⟩,⟨Z1025,(R Z4784 u86 86),Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R Z5563 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z6558,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4048,(R (R Z7279 u82 82) u110 110),(R u40 Z366 40)⟩,⟨Z1283,(R (R Z4938 u26 26) u86 86),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5828,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,(R Z6730 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z573,(R Z4304 u86 86),Z7577,Z573⟩,⟨Z1483,(R Z5083 u86 86),Z1483,Z1483⟩,⟨(R u113 Z2624 113),(R Z6028 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R Z6839 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R Z4538 u96 96),(R Z7755 u110 110),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5349 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),(R Z6224 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3594,Z6971,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,Z7172,(R u1 Z201 1)⟩,⟨Z1085,(R Z4818 u26 26),Z1085,Z1085⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3095 u44 44),Z6607,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4112,Z7332,(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R Z4967 u26 26),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2512 49),Z5863,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3239 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4358,Z7631,(R u15 Z632 15)⟩,⟨Z1510,(R Z5116 u96 96),Z1510,Z1510⟩,⟨(R u84 Z2691 84),Z6091,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3433,(R Z6862 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z758,Z4644,Z7816,Z758⟩,⟨(R Z1892 u38 38),(R Z5392 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2903 88),Z6290,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3661,Z7013,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,Z7056,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5429 u26 26),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2976,Z6446,Z2976,Z2976⟩⟩,⟨⟨(R Z272 u38 38),Z3958,(R Z7225 u82 82),(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),(R Z4858 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2275 108),Z5681,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3137 63),(R Z6690 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z496,Z4170,Z7436,Z496⟩,⟨Z1393,(R Z5008 u96 96),Z1393,Z1393⟩,⟨Z2541,(R Z5968 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6787 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4422,Z7677,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z6156 u110 110),Z2753,Z2753⟩,⟨Z3498,(R Z6902 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7109,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4748,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R Z5521 u26 26) u96 96),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u106 Z3007 106),Z6532,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4018,(R Z7246 u82 82),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z4900,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2344 u110 110),(R Z5746 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3195,(R Z6713 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),(R Z4266 u86 86),Z7476,(R u79 Z539 79)⟩,⟨Z1452,Z5050,Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R (R Z6013 u68 68) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u96 96),(R (R Z6825 u68 68) u110 110),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z720 u110 110),Z4494,(R Z7727 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5329 u26 26) u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2793 102),(R Z6194 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3555,Z6933,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,Z7134,(R u65 Z127 65)⟩,⟨Z1048,(R (R Z4788 u86 86) u96 96),Z1048,Z1048⟩,⟨(R u106 Z2113 106),(R Z5577 u26 26),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z6563,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4059 u86 86),(R (R Z7288 u82 82) u110 110),(R (R Z401 u68 68) u104 104)⟩,⟨Z1315,(R Z4944 u86 86),Z1315,Z1315⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5833,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u110 110),(R Z6736 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z594,(R Z4310 u86 86),(R Z7593 u110 110),Z594⟩,⟨Z1493,(R Z5087 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z6043,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z6846 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),(R Z4543 u96 96),Z7767,(R u79 Z745 79)⟩,⟨Z1817,(R Z5359 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z6230 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3615,Z6979,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R Z7185 u82 82),(R u65 Z225 65)⟩,⟨Z1095,(R Z4823 u26 26),Z1095,Z1095⟩,⟨Z2189,(R Z5607 u96 96),Z2189,Z2189⟩,⟨(R u108 Z3100 108),Z6618,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4126 u86 86),Z7360,(R u65 Z452 65)⟩,⟨Z1343,(R Z4975 u26 26),Z1343,Z1343⟩,⟨(R u49 Z2524 49),Z5868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4374 u26 26),Z7637,(R u79 Z647 79)⟩,⟨Z1520,(R Z5127 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2705 49),Z6100,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3452,(R Z6873 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z4680,Z7841,(R u15 Z762 15)⟩,⟨Z1897,(R Z5396 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z6303,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3670,(R Z7031 u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7070,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4728,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1983 40),Z5441,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6460,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z282 102),Z3976,(R Z7229 u82 82),(R u102 Z282 102)⟩,⟨Z1171,Z4880,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5703,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6695 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4178,Z7443,(R u106 Z500 106)⟩,⟨Z1404,Z5030,Z1404,Z1404⟩,⟨(R u49 Z2545 49),(R Z5982 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z6792 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,Z4450,Z7685,Z695⟩,⟨(R Z1628 u24 24),Z5189,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2771,Z6166,Z2771,Z2771⟩,⟨Z3517,(R Z6907 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7115,(R u1 Z45 1)⟩,⟨(R u84 Z951 84),(R Z4754 u26 26),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5534 u26 26) u96 96),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u106 Z3011 106),Z6538,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4032,(R Z7255 u82 82),(R u79 Z335 79)⟩,⟨Z1265,(R Z4905 u86 86),Z1265,Z1265⟩,⟨Z2352,(R Z5750 u96 96),Z2352,Z2352⟩,⟨Z3199,(R Z6719 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4272 u86 86) u96 96),(R Z7485 u110 110),(R u79 Z550 79)⟩,⟨Z1468,Z5054,Z1468,Z1468⟩,⟨(R u49 Z2596 49),(R Z6018 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R Z6829 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4506,Z7732,(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5337 u26 26) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2814 63),(R Z6202 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,Z6937,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3849,Z7151,(R Z139 u68 68)⟩,⟨(R Z1071 u86 86),(R Z4796 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z5582 u26 26),Z2135,Z2135⟩,⟨Z3071,Z6568,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4072,(R Z7292 u82 82),(R u1 Z414 1)⟩,⟨Z1321,(R Z4949 u86 86),Z1321,Z1321⟩,⟨Z2454,Z5837,Z2454,Z2454⟩,⟨(R Z3228 u110 110),(R Z6740 u68 68),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u108 Z604 108),Z4322,Z7604,(R u108 Z604 108)⟩,⟨Z1497,Z5099,Z1497,Z1497⟩,⟨(R u36 Z2655 36),Z6062,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3395,(R (R Z6852 u68 68) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R Z4550 u96 96),Z7786,(R u79 Z749 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5365 u86 86) u96 96),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u40 Z2871 40),Z6250,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3619,(R Z6988 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R Z7192 u82 82),(R u65 Z233 65)⟩,⟨(R Z1102 u24 24),Z4832,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2217 108),Z5640,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,Z6627,Z3108,Z3108⟩⟩,⟨⟨Z470,(R Z4134 u26 26),Z7420,Z470⟩,⟨Z1356,Z4983,Z1356,Z1356⟩,⟨(R u113 Z2528 113),Z5872,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4392 u26 26),Z7642,(R u79 Z658 79)⟩,⟨Z1545,Z5137,Z1545,Z1545⟩,⟨(R u49 Z2717 49),Z6112,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,(R Z6881 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),Z4694,(R Z7851 u110 110),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R Z5407 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),Z6312,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7035,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7043 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4704,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z5412 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2952 113),Z6342,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z3885,(R Z7200 u82 82),Z247⟩,⟨(R Z1151 u24 24),Z4837,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2225 108),Z5649,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3114 108),Z6663,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4144,Z7425,(R (R Z484 u26 26) u42 42)⟩,⟨Z1371,Z4989,Z1371,Z1371⟩,⟨(R u113 Z2533 113),(R Z5956 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6778 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,(R Z4408 u26 26),Z7657,Z676⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5147 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2733 113),Z6132,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3467,Z6888,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7081,(R u65 Z34 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4737 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2024 u104 104),Z5503,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2997 106),Z6486,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,Z3990,(R Z7236 u82 82),Z300⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4892,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2312,(R Z5730 u96 96),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4254 u86 86),Z7451,(R u106 Z505 106)⟩,⟨(R u84 Z1428 84),Z5042,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2550 49),(R Z5992 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),(R Z6816 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z705,Z4464,Z7694,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u38 38),(R Z6174 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3528,(R Z6914 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7122,Z88⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4765,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,(R (R Z5541 u26 26) u96 96),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6554 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4042,(R Z7264 u82 82),(R u79 Z346 79)⟩,⟨Z1274,Z4918,Z1274,Z1274⟩,⟨(R (R Z2373 u38 38) u42 42),Z5825,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3208,(R (R Z6727 u68 68) u110 110),Z3208,Z3208⟩⟩,⟨⟨Z562,(R Z4298 u86 86),Z7572,Z562⟩,⟨Z1480,(R (R Z5077 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2621 113),(R Z6024 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R Z6836 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R Z4532 u96 96),Z7740,(R u15 Z732 15)⟩,⟨Z1809,(R Z5344 u86 86),Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R (R Z6220 u82 82) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z6967 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R Z7169 u110 110),(R u1 Z195 1)⟩,⟨Z1082,Z4811,Z1082,Z1082⟩,⟨(R u106 Z2171 106),(R Z5587 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3092 u44 44),Z6592,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4092,Z7304,(R u65 Z434 65)⟩,⟨Z1333,(R Z4955 u96 96),Z1333,Z1333⟩,⟨(R u49 Z2509 49),Z5857,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z6747 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R Z7627 u110 110),(R u15 Z621 15)⟩,⟨Z1504,(R Z5112 u26 26),Z1504,Z1504⟩,⟨(R u84 Z2682 84),Z6080,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3418,(R (R Z6859 u68 68) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),Z4636,(R Z7812 u110 110),(R u79 Z754 79)⟩,⟨(R u36 Z1834 36),(R (R Z5371 u86 86) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u88 Z2892 88),(R Z6278 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3637,Z6999,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7050 u82 82),(R u65 Z20 65)⟩,⟨(R Z810 u96 96),Z4712,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5416 u86 86),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z6436 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3915,(R Z7221 u82 82),(R Z269 u38 38)⟩,⟨(R u88 Z1156 88),(R Z4855 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5660 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3124,Z6670,Z3124,Z3124⟩⟩,⟨⟨Z491,Z4160,Z7432,Z491⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨(R u113 Z2537 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z6783 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R Z4416 u26 26),Z7666,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5178,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6147,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3493,Z6898,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z7106,(R u1 Z38 1)⟩,⟨Z935,Z4743,Z935,Z935⟩,⟨Z2029,(R Z5517 u26 26),Z2029,Z2029⟩,⟨(R u106 Z3003 106),Z6496,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4002,(R Z7242 u82 82),(R u15 Z315 15)⟩,⟨Z1248,Z4897,Z1248,Z1248⟩,⟨Z2341,(R Z5740 u96 96),Z2341,Z2341⟩,⟨Z3177,Z6708,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4260 u26 26) u86 86),Z7462,(R u15 Z519 15)⟩,⟨(R u84 Z1440 84),Z5047,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2570 113),(R Z6000 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),(R Z6820 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,(R Z4472 u96 96),Z7703,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2787 102),(R Z6186 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3540,Z6920,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,Z7127,(R u1 Z103 1)⟩,⟨Z1027,(R (R Z4785 u26 26) u86 86),Z1027,Z1027⟩,⟨(R Z2108 u42 42),(R Z5564 u26 26),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),Z6559,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4050,(R Z7280 u82 82),(R Z374 u24 24)⟩,⟨Z1285,(R Z4939 u86 86),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5829,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,(R (R Z6731 u68 68) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z579,(R Z4306 u86 86),(R Z7584 u110 110),Z579⟩,⟨Z1490,(R Z5084 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z6032,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z6840 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R Z4540 u96 96),(R Z7763 u110 110),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5350 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6226 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,Z6972,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,(R Z7173 u82 82),(R u1 Z207 1)⟩,⟨Z1086,(R Z4820 u26 26),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5603 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6614 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R Z7349 u110 110),(R u65 Z447 65)⟩,⟨(R Z1339 u82 82),(R (R Z4968 u26 26) u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u49 Z2514 49),Z5864,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4362,Z7632,(R u15 Z634 15)⟩,⟨Z1514,Z5123,Z1514,Z1514⟩,⟨(R Z2694 u100 100),Z6092,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3434,(R (R Z6870 u68 68) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4646,Z7817,(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5393 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2906 u104 104),Z6292,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3665,Z7015,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,Z7058,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5432 u96 96),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2986 u42 42),Z6448,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z273 u38 38),Z3959,(R Z7226 u82 82),(R Z273 u38 38)⟩,⟨(R u88 Z1162 88),Z4877,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2278 108),Z5694,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3139 63),(R Z6691 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z497,Z4172,(R Z7440 u110 110),Z497⟩,⟨Z1394,(R Z5009 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R Z5970 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R (R Z6789 u68 68) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,(R Z4426 u96 96),(R Z7682 u110 110),Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2762,Z6160,Z2762,Z2762⟩,⟨Z3500,(R Z6904 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7110,(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z4749,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2038 40),(R Z5529 u26 26),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3008 106),Z6534,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4026,(R Z7247 u82 82),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z4901,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2345 u110 110),(R Z5747 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,(R (R Z6714 u68 68) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z543 79),(R Z4267 u86 86),Z7477,(R u79 Z543 79)⟩,⟨Z1455,Z5051,Z1455,Z1455⟩,⟨(R Z2593 u82 82),(R (R Z6014 u68 68) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3317,(R Z6826 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z721 u110 110),Z4498,(R Z7728 u110 110),(R Z721 u110 110)⟩,⟨Z1712,(R (R Z5332 u26 26) u86 86),Z1712,Z1712⟩,⟨(R u102 Z2796 102),(R Z6195 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3557,Z6934,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,Z7136,(R u65 Z128 65)⟩,⟨Z1063,(R Z4791 u86 86),Z1063,Z1063⟩,⟨(R u106 Z2115 106),(R Z5578 u26 26),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),Z6564,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4060 u86 86),(R (R Z7289 u82 82) u110 110),Z406⟩,⟨Z1317,(R Z4946 u86 86),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,(R Z6737 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u108 Z595 108),(R Z4312 u86 86),Z7594,(R u108 Z595 108)⟩,⟨Z1494,Z5089,Z1494,Z1494⟩,⟨(R u113 Z2636 113),Z6052,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z6847 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),(R Z4544 u96 96),Z7768,(R u79 Z746 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5360 u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2855,(R Z6232 u82 82),Z2855,Z2855⟩,⟨Z3616,Z6980,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R Z7189 u82 82),(R u65 Z226 65)⟩,⟨Z1096,(R Z4824 u26 26),Z1096,Z1096⟩,⟨(R Z2211 u44 44),Z5628,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3101,Z6620,Z3101,Z3101⟩⟩,⟨⟨Z455,(R Z4128 u86 86),Z7374,Z455⟩,⟨Z1344,(R Z4976 u26 26),Z1344,Z1344⟩,⟨(R u113 Z2525 113),Z5869,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4378 u26 26) u96 96),(R Z7639 u110 110),(R u79 Z648 79)⟩,⟨Z1532,Z5134,Z1532,Z1532⟩,⟨(R u49 Z2706 49),(R Z6102 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,(R (R Z6878 u68 68) u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),Z4684,Z7842,(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5403 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2927 49),Z6304,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3692,(R Z7032 u110 110),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,Z7071,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4730,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R Z5460 u96 96),Z2015,Z2015⟩,⟨(R (R Z2990 u26 26) u42 42),Z6462,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z286 102),Z3978,(R Z7230 u82 82),(R u102 Z286 102)⟩,⟨Z1181,Z4881,Z1181,Z1181⟩,⟨(R u108 Z2287 108),Z5707,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),(R Z6696 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4182,Z7444,(R u106 Z501 106)⟩,⟨Z1413,Z5032,Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z5984 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z6808 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,Z4452,Z7687,Z696⟩,⟨Z1629,Z5190,Z1629,Z1629⟩,⟨(R Z2774 u38 38),Z6167,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3521,(R Z6908 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,Z7116,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4757 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z5536 u26 26) u96 96),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z3013,Z6540,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R Z7256 u82 82),(R u79 Z340 79)⟩,⟨Z1267,Z4908,Z1267,Z1267⟩,⟨Z2358,(R Z5751 u96 96),Z2358,Z2358⟩,⟨Z3200,(R Z6720 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),(R Z4282 u86 86),Z7486,(R u79 Z551 79)⟩,⟨Z1470,Z5055,Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6019 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z6830 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),Z4510,Z7733,(R u15 Z727 15)⟩,⟨(R u102 Z1757 102),(R (R Z5338 u26 26) u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2815 63),(R Z6210 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,Z6943,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3854,Z7160,(R u36 Z156 36)⟩,⟨(R Z1072 u86 86),(R Z4797 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5583 u26 26),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3075,Z6580,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z415 1),Z4074,Z7294,(R u1 Z415 1)⟩,⟨Z1324,(R Z4950 u86 86),Z1324,Z1324⟩,⟨(R u40 Z2469 40),Z5853,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R Z3229 u110 110),(R Z6742 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4326 u96 96),Z7609,(R u108 Z607 108)⟩,⟨Z1499,(R Z5103 u26 26),Z1499,Z1499⟩,⟨(R u36 Z2661 36),Z6064,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3397,(R Z6853 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),(R Z4552 u96 96),(R Z7791 u110 110),(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z5367 u86 86) u96 96),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u40 Z2873 40),Z6254,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3620,Z6989,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,(R Z7193 u82 82),(R u65 Z237 65)⟩,⟨Z1129,Z4833,Z1129,Z1129⟩,⟨(R u108 Z2218 108),Z5643,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),Z6628,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4136 u26 26),Z7421,(R Z480 u26 26)⟩,⟨Z1364,Z4985,Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z5890,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4400 u26 26),(R Z7648 u110 110),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5143 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),Z6121,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,(R Z6882 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),Z4696,Z7852,(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),(R Z5408 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R Z6336 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,(R Z7038 u82 82),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7045 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z4706,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1960 102),(R Z5413 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z6344,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z255,Z3886,(R Z7215 u82 82),Z255⟩,⟨(R Z1153 u24 24),Z4847,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,Z5650,Z2235,Z2235⟩,⟨(R u108 Z3116 108),Z6664,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4146 u96 96),Z7426,(R (R Z485 u26 26) u42 42)⟩,⟨Z1377,Z4990,Z1377,Z1377⟩,⟨(R u113 Z2534 113),(R Z5958 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z6780 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,(R Z4410 u26 26),Z7658,Z679⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6136,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3488,Z6889,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7095,Z35⟩,⟨(R Z889 u26 26),Z4738,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2025 u104 104),Z5504,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2998,Z6488,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u26 26),(R Z7237 u82 82),(R u15 Z308 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4893,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2318,(R Z5731 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6703,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z506,(R Z4255 u86 86),Z7453,Z506⟩,⟨(R u84 Z1429 84),Z5044,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2551 49),(R Z5994 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R Z6817 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,Z4466,Z7695,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2779 u38 38),(R Z6176 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3531,(R Z6915 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R Z7124 u110 110),(R u1 Z91 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4766,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2104 u42 42),(R Z5560 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6555 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4044,(R Z7269 u82 82),Z349⟩,⟨Z1277,Z4919,Z1277,Z1277⟩,⟨(R (R Z2374 u38 38) u42 42),Z5826,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3210,(R Z6728 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z565,(R Z4300 u86 86),(R Z7574 u110 110),Z565⟩,⟨Z1481,(R Z5080 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2622 113),(R Z6026 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R Z6837 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),(R Z4534 u96 96),(R Z7744 u110 110),(R u15 Z735 15)⟩,⟨Z1810,(R Z5346 u86 86),Z1810,Z1810⟩,⟨(R u127 Z2840 127),(R Z6222 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,Z6968,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,Z7170,(R u1 Z199 1)⟩,⟨Z1083,(R Z4813 u26 26),Z1083,Z1083⟩,⟨(R u106 Z2172 106),Z5594,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3093,Z6596,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4104,Z7305,(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),Z4964,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u49 Z2510 49),Z5860,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4354,(R Z7629 u110 110),(R u15 Z622 15)⟩,⟨Z1508,(R Z5113 u26 26),Z1508,Z1508⟩,⟨(R u84 Z2686 84),(R Z6088 u110 110),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3420,(R Z6860 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),Z4638,(R Z7814 u110 110),(R u79 Z755 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5372 u86 86) u96 96),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u88 Z2898 88),(R Z6280 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3639,Z7006,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7051 u82 82),(R u65 Z21 65)⟩,⟨Z811,Z4714,Z811,Z811⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5417 u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2961,Z6440,Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),Z3943,(R (R Z7223 u82 82) u110 110),(R Z270 u38 38)⟩,⟨(R u88 Z1158 88),(R Z4856 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5661 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3127 63),Z6671,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4168,Z7433,(R u106 Z492 106)⟩,⟨Z1390,(R Z5004 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z6784 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,(R Z4418 u26 26),(R Z7674 u110 110),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5179,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3495,Z6899,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z7107,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4746,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5518 u26 26),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z3004,(R Z6520 u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z317 15),(R Z4006 u96 96),(R (R Z7244 u82 82) u110 110),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),Z4898,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2342 u110 110),(R Z5743 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3191,Z6711,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z524 15),(R Z4262 u86 86),Z7465,(R u15 Z524 15)⟩,⟨(R Z1443 u96 96),Z5048,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2572 113),(R Z6007 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),(R Z6821 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z718,Z4482,Z7710,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5327 u26 26) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2790,(R Z6190 u82 82),Z2790,Z2790⟩,⟨Z3542,Z6921,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,Z7129,(R u1 Z104 1)⟩,⟨Z1038,(R Z4786 u86 86),Z1038,Z1038⟩,⟨(R u106 Z2110 106),(R Z5565 u26 26),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z6560,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4052,(R Z7282 u82 82),(R u88 Z382 88)⟩,⟨Z1286,(R Z4940 u86 86),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5831,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,(R Z6733 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R Z588 u44 44),(R Z4307 u86 86),Z7586,(R Z588 u44 44)⟩,⟨Z1491,(R Z5085 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R Z6034 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R Z6844 u68 68) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R Z4541 u96 96),(R Z7764 u110 110),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5351 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6227 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R Z7177 u82 82),(R u1 Z213 1)⟩,⟨Z1093,(R Z4821 u26 26),Z1093,Z1093⟩,⟨(R u106 Z2182 106),(R Z5604 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3097 u44 44),(R Z6615 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4118,Z7351,(R u65 Z449 65)⟩,⟨(R Z1340 u82 82),(R Z4971 u26 26),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4366,Z7633,(R u79 Z645 79)⟩,⟨Z1515,Z5125,Z1515,Z1515⟩,⟨Z2700,Z6095,Z2700,Z2700⟩,⟨Z3437,(R Z6871 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4648,(R Z7837 u110 110),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5394 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z6299,Z2912,Z2912⟩,⟨Z3666,Z7024,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,Z7065,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4724,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5438,Z1977,Z1977⟩,⟨(R Z2987 u26 26),Z6454,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z275,Z3971,(R Z7227 u82 82),Z275⟩,⟨(R u88 Z1165 88),Z4878,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5698,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6692 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4174,Z7441,(R u106 Z498 106)⟩,⟨Z1400,(R Z5010 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z5972 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z6790 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,(R Z4428 u96 96),(R Z7683 u110 110),Z693⟩,⟨Z1625,Z5187,Z1625,Z1625⟩,⟨Z2766,Z6163,Z2766,Z2766⟩,⟨Z3505,(R Z6905 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z7112,(R u1 Z43 1)⟩,⟨(R u84 Z949 84),Z4750,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z2039 40),(R Z5530 u26 26),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3009,Z6535,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7248 u82 82),(R u79 Z331 79)⟩,⟨Z1262,Z4902,Z1262,Z1262⟩,⟨Z2347,(R Z5748 u96 96),Z2347,Z2347⟩,⟨Z3197,(R Z6716 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4270 u86 86) u96 96),(R Z7483 u110 110),(R u79 Z544 79)⟩,⟨Z1464,Z5052,Z1464,Z1464⟩,⟨Z2594,(R (R Z6015 u68 68) u110 110),Z2594,Z2594⟩,⟨Z3318,(R Z6827 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z722 u110 110),Z4500,Z7730,(R Z722 u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5335 u26 26) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2801 u86 86),(R Z6196 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3559,Z6935,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,Z7144,(R u65 Z129 65)⟩,⟨Z1069,(R Z4794 u86 86),Z1069,Z1069⟩,⟨(R u106 Z2116 106),(R Z5579 u26 26),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),Z6566,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4062,(R Z7290 u82 82),(R u1 Z408 1)⟩,⟨Z1318,(R Z4947 u86 86),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5835,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3226 u110 110),(R Z6738 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4314 u26 26),Z7596,(R u108 Z601 108)⟩,⟨Z1495,(R Z5091 u96 96),Z1495,Z1495⟩,⟨Z2645,Z6056,Z2645,Z2645⟩,⟨Z3392,(R Z6848 u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),(R Z4546 u96 96),Z7773,(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),(R Z5361 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2859,Z6235,Z2859,Z2859⟩,⟨Z3617,Z6981,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R Z7190 u82 82),(R u65 Z227 65)⟩,⟨(R Z1097 u24 24),(R Z4825 u26 26),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2212 u44 44),Z5629,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),Z6623,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z459,Z4130,Z7411,Z459⟩,⟨Z1349,(R Z4977 u26 26),Z1349,Z1349⟩,⟨(R u113 Z2526 113),Z5870,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4380 u26 26) u96 96),Z7640,(R u79 Z656 79)⟩,⟨Z1533,Z5135,Z1533,Z1533⟩,⟨(R u49 Z2707 49),(R Z6104 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R (R Z6879 u68 68) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z764 15),Z4688,(R Z7849 u110 110),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),(R Z5404 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2929 49),Z6307,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3697,(R Z7033 u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,Z7074,(R u65 Z30 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4732,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2016,(R Z5461 u96 96),Z2016,Z2016⟩,⟨(R (R Z2991 u26 26) u42 42),Z6464,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,(R Z7232 u82 82),(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4882,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5726 u96 96),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6699 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z502,Z4184,Z7445,Z502⟩,⟨(R u84 Z1422 84),Z5033,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2547 49),(R Z5986 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R Z6812 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,Z4454,Z7688,Z697⟩,⟨(R Z1630 u24 24),Z5191,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2775,Z6168,Z2775,Z2775⟩,⟨Z3524,(R Z6909 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z7117,(R u65 Z68 65)⟩,⟨Z969,Z4760,Z969,Z969⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z5538 u26 26) u96 96),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R Z7257 u82 82),(R u79 Z341 79)⟩,⟨Z1268,(R Z4910 u96 96),Z1268,Z1268⟩,⟨Z2364,(R Z5752 u96 96),Z2364,Z2364⟩,⟨Z3201,(R Z6721 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4290 u86 86),Z7487,(R u79 Z555 79)⟩,⟨Z1471,Z5056,Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6020 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z6831 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4512,(R Z7737 u110 110),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5339 u26 26) u86 86),Z1765,Z1765⟩,⟨(R u63 Z2821 63),(R Z6212 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3575,Z6944,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,Z7162,(R u36 Z159 36)⟩,⟨(R Z1074 u86 86),(R Z4798 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5584 u26 26),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3082,(R Z6588 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z420 1),(R Z4078 u96 96),Z7295,(R u1 Z420 1)⟩,⟨Z1326,(R Z4951 u86 86),Z1326,Z1326⟩,⟨(R Z2477 u44 44),Z5854,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),(R (R Z6744 u68 68) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4328 u96 96),Z7611,(R u108 Z610 108)⟩,⟨Z1500,(R (R Z5104 u26 26) u96 96),Z1500,Z1500⟩,⟨(R u36 Z2664 36),Z6071,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3412,(R Z6854 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R Z7792 u110 110),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),(R (R Z5368 u86 86) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2881 u24 24),Z6256,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3632,Z6990,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3882,(R Z7194 u82 82),(R u65 Z238 65)⟩,⟨Z1141,Z4834,Z1141,Z1141⟩,⟨(R u108 Z2219 108),Z5644,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3110,(R Z6658 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R Z481 u42 42),Z4138,Z7422,(R Z481 u42 42)⟩,⟨Z1366,Z4986,Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z5915,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4402 u26 26),Z7649,(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5144 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2727 113),Z6122,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3463,(R Z6883 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z768 15),Z4698,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),(R Z5409 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),Z6338,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3706,(R Z7040 u82 82),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36116 ok36116)
