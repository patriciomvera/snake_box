import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 13959135280) (lf 57349)) (node (lf 1319069) (lf 6715371526736136437776) (lf 1319069) (lf 1319069)) (node (lf 6241689613) (lf 8265105209906579554348) (lf 6241689613) (lf 6241689613)) (node (lf 8389501035) (lf 828737101985349640) (lf 8389501035) (lf 8389501035))) (node (node (lf 756683911430455428) (lf 3457393) (lf 7305793459875714990136) (lf 756683911430455428)) (node (lf 1053944579064430763) (lf 1116985074618007576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416787) (lf 1008923970718318664) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513980628) (lf 747674507984289804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244966473436872716) (lf 136352529055768) (lf 1044949476047650886) (lf 10035244966473436872716)) (node (lf 7852236857) (lf 7895963154052764991516) (lf 7852236857) (lf 7852236857)) (node (lf 68725718605853) (lf 81370236190740) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 765693304540315668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 107214866874426) (lf 3959660571) (lf 3959660571)) (node (lf 2097336) (lf 8264925063722461151272) (lf 2097336) (lf 2097336)) (node (lf 7852630117) (lf 1062957271447273535) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 828753594659766310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1044946171204288560) (lf 1089541)) (node (lf 30239724216359) (lf 9150359758868735950864) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 9297978763947629002798) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 7231952413996934955016) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3416479) (lf 891820483057057852) (lf 13624369291)) (node (lf 11611234445) (lf 95662343831576) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 9150593980134220103758) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 114358604922892) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 9003074068540780544074) (lf 3422724115)) (node (lf 135801968418983) (lf 6715398554930970476572) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 114360350138406) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 7748434233061047418900) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259650) (lf 954855487496159272) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 115462680338514) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 909818389160493094) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3539287) (lf 936849889508655154) (lf 1613957)) (node (lf 57727649128487) (lf 8264979093723850162192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 9298167915131978907694) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242032) (lf 936856483759947784) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 95118293082253) (lf 878287698908119056) (lf 129756331606076) (lf 95118293082253)) (node (lf 26941189365801) (lf 1116994970222805016) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475983060) (lf 666607518017028104) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130745) (lf 990868890009960460) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704458261) (lf 954870334929666092) (lf 5704458261) (lf 5704458261)) (node (lf 66524279021593) (lf 963856087936204828) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 111057050353712) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 909808493555843092) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 1117015865977405536) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 783720897994670124) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 6272523563778688778248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 9003056034351061729318) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8560199075189475590194) (lf 1122313)) (node (lf 12416524425) (lf 756690501989793816) (lf 12416524425) (lf 12416524425)) (node (lf 8929206032956583854226) (lf 1116994970222919738) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 8560235080896750436360) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 92361661374488) (lf 9002920942854914785348) (lf 11745239183)) (node (lf 3691405331) (lf 1008926169741606936) (lf 3691405331) (lf 3691405331)) (node (lf 121510733373595) (lf 76972189679628) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 990906276626792460) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 5838921751) (lf 5838921751)) (node (lf 137451504287898) (lf 6420241649148895789096) (lf 137451504287898) (lf 137451504287898)) (node (lf 106994141370981130044981282) (lf 114361558097976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 936859783100186644) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1008885487810838544) (lf 1319063) (lf 1319063)) (node (lf 7181295691) (lf 837764096207568940) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 8707529810309797806088) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8707746001783609655338) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 134148203708464) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 8264898028930557345808) (lf 1843361) (lf 1843361)) (node (lf 1495254454881517580) (lf 9150566939844758159404) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 8389501029) (lf 114358336487432) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 3277173) (lf 8117450199120411656248) (lf 1138699)) (node (lf 1417261) (lf 837764092583575576) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 1117015860944044104) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147495) (lf 9002758782482003574796) (lf 8121147495) (lf 8121147495))) (node (node (lf 114908697059469) (lf 774704902311346204) (lf 9003002008747719229510) (lf 114908697059469)) (node (lf 1387172460931514388) (lf 9150341751067296202780) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 8389402717) (lf 114359142178836) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 828743699055116308) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 117660831105096) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 819747495990444072) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 114362497622086) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 990883183661023270) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 127557308317744) (lf 1409392645)) (node (lf 96218610196615) (lf 7822203192758487072784) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 954858784151896110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 8560117987306438590472) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957195) (lf 3539325) (lf 1044942872669356092) (lf 1140957195)) (node (lf 129753983303820) (lf 95665028186136) (lf 129753983303820) (lf 129753983303820)) (node (lf 16577650899) (lf 9298140914424935563348) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 1098955282677366796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 927848736896958504) (lf 1062970472298020956) (lf 10403094675)) (node (lf 1107986675685179542) (lf 783712104586002460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053717661) (lf 1062940778773078054) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 828743699323617300) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 1135023667417153620) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026937276495052932) (lf 963862686750916648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 134154378182751) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 936856485773213734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 1062947375842558002) (lf 4764803079)) (node (lf 31339370061833) (lf 1008885487811231760) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020455122562727954) (lf 837769591081353270) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 7453376393276635529224) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 878301992559493136) (lf 1062977062656868412) (lf 774698310208405636)) (node (lf 62125695688745) (lf 7516782616) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 882780300131205128) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 936856484028383244) (lf 16712114361) (lf 16712114361))) (node (node (lf 117108525670533) (lf 1008913530458210348) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622825) (lf 1116978477548503068) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 127550328922160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 1044916484390223892) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489084556) (lf 1135043458626453624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 9297942734051098345516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 936825697433911304) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457325) (lf 1062942977795948586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 1044949474705473586) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 85766739034136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 1008908578629353530) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131093) (lf 9003074032256896827400) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745222791) (lf 107214061027352) (lf 1098992671441977412) (lf 11745222791)) (node (lf 102266796662930) (lf 1117015860944044056) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 8707854071681992327180) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 954870335600754742) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 7600833269868454576168) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 107758515421244) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 990906277163663380) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 6198808649475800924176) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 1008900880974020652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 109412288176133265261412394) (lf 6789149491433807593480) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391803) (lf 9003074050948594499626) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 990899676335603760) (lf 1597573)) (node (lf 15369347241) (lf 6420241635954756255760) (lf 15369347241) (lf 15369347241)) (node (lf 61028197556295) (lf 1116987273641852972) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 801715504489578504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033517067) (lf 3424633) (lf 936857586492817464) (lf 5033517067)) (node (lf 33538124898317) (lf 963864884028997656) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416773) (lf 1135043453861691464) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817677) (lf 107212853280796) (lf 1044949476316086346) (lf 114909770817677)) (node (lf 93696104730989123407855638) (lf 774704902646890524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1062930883168428052) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 114359141793812) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 136352529055816) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 837761897184313384) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1062958370959122502) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 801731997163995174) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 1044956066809086000) (lf 10000343173)) (node (lf 819750800968704134) (lf 9297942718657935556624) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092016033906830) (lf 1135002771931070510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 891787497708158984) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020038157) (lf 3441023) (lf 1044943972181000252) (lf 3020038157)) (node (lf 91277957943850287122137102) (lf 954863182198259736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650839) (lf 9298167937122211463254) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 7231952416195958210572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 92366493253667) (lf 1099008065410072684) (lf 14161207443)) (node (lf 3825655833) (lf 819740898920677404) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232471708) (lf 909820589593149482) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105591) (lf 936849887495389204) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1117010368419266646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 43435608825863) (lf 1008898683024703528) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781927) (lf 1098993765584724050) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 936859784308146214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 936856486578520114) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 8265123208911926280208) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211795902611) (lf 1116992771199664182) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 954870333050617872) (lf 936857587298123844) (lf 1171471)) (node (lf 62125695672337) (lf 1117005965339246616) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626072694859) (lf 945830694914506760) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712016057) (lf 9002893890470824935436) (lf 16712016057) (lf 16712016057))) (node (node (lf 116558232961156) (lf 1135014320024813612) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064422427) (lf 8265105201110486532124) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345474257) (lf 1004410480989077554) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050849) (lf 7453367392674450538516) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 783705503086870544) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 7822239236948668891180) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 666607514862911496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 9002812842170206535722) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 9003001997752602951730) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 1134992876326060056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 981897974504865864) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 666609714691473420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 113262784528408) (lf 9003002007648207601732) (lf 1187857)) (node (lf 1089973376620322962) (lf 1135043453861691416) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 114358605307916) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 747678905225494548) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 107214598438966) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 8264916056523206393896) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 120952655151164) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 9002956945263654748180) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 6862891436130552741904) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 8265069181109560524844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 7748380183268449107976) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1044932977064558640) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 114362497417264) (lf 1204363)) (node (lf 125355869667460) (lf 7895981161854204739600) (lf 125355869667460) (lf 125355869667460)) (node (lf 114912858300615) (lf 8043600166933097791534) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554371817644) (lf 8560090965708674318344) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13624254603) (lf 3219847) (lf 1044949475108126776) (lf 13624254603)) (node (lf 59927477755949) (lf 1116987273641295896) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510330671253) (lf 8043744299713359953998) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 8707628891700623392780) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233932) (lf 981891931620196380) (lf 8560280153176907939914) (lf 936836693155233932)) (node (lf 101717107957911) (lf 8264916049926136627228) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 91265840939046) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606910172) (lf 801722101559345172) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 92366493515816) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 990902975072010314) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 9002812839971183280166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1099005860212703280) (lf 1155205)) (node (lf 1035927981531652230) (lf 819734304535265296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027440272) (lf 9298113871936450363438) (lf 14027440272) (lf 14027440272)) (node (lf 62129722695729) (lf 1044909887320457224) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95117487743115) (lf 107214597963811) (lf 1062960569982206012) (lf 95117487743115)) (node (lf 130853629149350) (lf 102259413696536) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711950551) (lf 1117015860944175200) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 882782497342455820) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 9003074085033454960744) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8264979100320919928860) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1062942977796333610) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 8707691946493453205524) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 119859854573658) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1134999473396514856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1062977062656868447) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 1062963872409681958) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8707746006181656166450) (lf 11208417415)) (node (lf 15637749927) (lf 9298167898639304491024) (lf 15637749927) (lf 15637749927)) (node (lf 133605092909203) (lf 1116992771199991862) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 990906276358357000) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 107212048302096) (lf 936859786321412164) (lf 5301723143)) (node (lf 91882494582086001678942224) (lf 116555749425176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439179) (lf 1098953083654496264) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 8560199054298754662412) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 954870335063883822) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 9298167905236374257692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 1098976173398417458) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105569) (lf 9002893894868871446548) (lf 2105569) (lf 2105569))) (node (node (lf 221199) (lf 927820693310210064) (lf 221199) (lf 221199)) (node (lf 1477237857281687560) (lf 9150404810258172526636) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117020816129425576) (lf 7231790284410349322248) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309873) (lf 114360618287146) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92918464454791) (lf 3260781) (lf 114361557811256) (lf 92918464454791)) (node (lf 129204361732267) (lf 92363808899096) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135043605) (lf 1008922871206674504) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 8707529812508821061644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26940249612301) (lf 123158389325848) (lf 936859786455629894) (lf 26940249612301)) (node (lf 4094058517) (lf 6862945485923151052828) (lf 4094058517) (lf 4094058517)) (node (lf 53332555816989) (lf 1062926485121916940) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 8560036929110215540756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 6715398561528040243240) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 114362363404356) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9003074038853966594068) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 9150287701274697891856) (lf 2214797329) (lf 2214797329)) (node (lf 7315628107) (lf 8043735273822407524396) (lf 7315628107) (lf 7315628107)) (node (lf 16846250155) (lf 9002758780282980319240) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 114361557778480) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 120952453562416) (lf 155653)) (node (lf 15100813469) (lf 6862945479326081286160) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 963864885774172204) (lf 7315431437) (lf 7315431437)) (node (lf 8389533805) (lf 74770817613832) (lf 8389533805) (lf 8389533805))) (node (node (lf 92368171745412) (lf 3482023) (lf 7453367412465659838520) (lf 92368171745412)) (node (lf 1053937981860438154) (lf 1134999473395925016) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916693) (lf 1008926169741606984) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982748884) (lf 936839991353720844) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10035244966473436872712) (lf 138551552344088) (lf 1098992671576195142) (lf 10035244966473436872712)) (node (lf 7852204053) (lf 8043537106642709839900) (lf 7852204053) (lf 7852204053)) (node (lf 6510321749) (lf 882786897200971796) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792886373586534460) (lf 8707628896098669903892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 1116999922454822970) (lf 6107144219) (lf 6107144219)) (node (lf 17181376672) (lf 783718701655769128) (lf 17181376672) (lf 17181376672)) (node (lf 7315693637) (lf 1062957271447494724) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 91263492030502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3440975) (lf 1062960569982206000) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9297933711458680799248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 8264979110216524578862) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 7305739390291907379208) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3441021) (lf 909834881834975292) (lf 13624500363)) (node (lf 15906218155) (lf 954858784151683096) (lf 15906218155) (lf 15906218155)) (node (lf 12618104422856248672278) (lf 1117005965339525198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 990868890009862156) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 878296496611885096) (lf 990907380701823058) (lf 5570207763)) (node (lf 828762948696850582) (lf 783712101901647900) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103053766813) (lf 945847187588923430) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 8560090972305744085012) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 1008922877850550356) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561454579844) (lf 9150539916047970631720) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040927463) (lf 120960238477404) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 114360349851686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9002839868166017318962) (lf 1105927)) (node (lf 31338833174537) (lf 837748703044780048) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834460741651) (lf 1116988373153480750) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323209264) (lf 8560172030501967134728) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 95118293049477) (lf 878294295977984016) (lf 134154378182716) (lf 95118293049477)) (node (lf 26941189365777) (lf 1135009369000722456) (lf 26941189365777) (lf 26941189365777)) (node (lf 16644751572) (lf 747672311309844488) (lf 16644751572) (lf 16644751572)) (node (lf 141303956283625) (lf 1044912086343712780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5704491029) (lf 981891932693938220) (lf 5704491029) (lf 5704491029)) (node (lf 12416639145) (lf 981870486714122268) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 13959422000) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 114359141892116) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 1135030264486920288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151111) (lf 8264925065921484406828) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 630578717843881992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 9003074048749571244070) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 8707773027779420438578) (lf 13745036271623)) (node (lf 15637881001) (lf 774704900767711256) (lf 15637881001) (lf 15637881001)) (node (lf 8929206034056095482002) (lf 1135009369000837178) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566579) (lf 8560280116893024223240) (lf 8389566579) (lf 8389566579))) (node (node (lf 13892722831) (lf 92363473354776) (lf 990906280384888900) (lf 13892722831)) (node (lf 102816619585683) (lf 1117012562409111576) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 801717705861644300) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1044949472155336716) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 137451504222362) (lf 6715389554328785485864) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892581) (lf 990893079467360312) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 8560199058696801173524) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 79172353589264) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 9150422824656682041388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 9002677715489687502856) (lf 7449960491) (lf 7449960491)) (node (lf 3506487) (lf 1062963872678117418) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 891820483057057840) (lf 1106053)) (node (lf 319523) (lf 756683909751963664) (lf 319523) (lf 319523)) (node (lf 1495254456089526284) (lf 1008900882047959084) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8389500973) (lf 1044909887320358920) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 3309941) (lf 8560172056890246201400) (lf 2885787659)) (node (lf 33538393350187) (lf 94562832187416) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832804037) (lf 1135030259721961544) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 765688905688498188) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059465) (lf 878297595318222876) (lf 8707908146763358076998) (lf 114908697059465)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 945837291984273428) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 81367887380500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 119859854393416) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 819747498674798632) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 945864779774967878) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1044926379994775590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 129756331606064) (lf 4630618117)) (node (lf 100616656707719) (lf 8264925050528321617936) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 1008901980485648430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 8707691939896383438856) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957189) (lf 3359103) (lf 1062957271447273532) (lf 1140957189)) (node (lf 1433647) (lf 1116988373152940056) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 9298167936022699835476) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 8707664920497642422284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 963877533915988008) (lf 1098999269317050460) (lf 12013707411)) (node (lf 1107986125593821334) (lf 9150368772665060474908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232520916) (lf 1098969576328912934) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974959) (lf 7231952420594004721684) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 9298122875837170237480) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 1098976173398392882) (lf 4765048839)) (node (lf 57728186064937) (lf 79172353982480) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 837769593765707830) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 936857583271591944) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907479523466) (lf 878304191582781456) (lf 1099005860212703292) (lf 774704907479523466)) (node (lf 62125695688721) (lf 136347495497752) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 891787499385962504) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 8117450174931155845132) (lf 17249018089) (lf 17249018089))) (node (node (lf 85771907383428) (lf 94565516541987) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 1134992876326420508) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 129749620613168) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 1062930883168141332) (lf 8658034785) (lf 8658034785))) (node (node (lf 990878240020267148) (lf 702640708586242064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 6863008545114027376684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 8559919828922833928200) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359023) (lf 1098971775351783466) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 1062963873214988338) (lf 40134926016521)) (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 9298167921729048674362) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 6272559594774731063308) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706439) (lf 107214597963800) (lf 8707809066472044118084) (lf 13892706439)) (node (lf 133053390700723) (lf 1135030259721961496) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675162) (lf 891789698409218060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 8707908114877520871436) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 7822194198753371848744) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 108858027065404) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1044949472692207636) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 6346382602065745772560) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 94565516771372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 747672308961034248) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 882803388063301680) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1044942872669356080) (lf 1138823)) (node (lf 15369314437) (lf 6715389541134645952528) (lf 15369314437) (lf 15369314437)) (node (lf 12322920488879339946054) (lf 1135001672419770412) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 138554371817700) (lf 7231925392399170682888) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9597722763) (lf 3449251) (lf 8560181064089500958776) (lf 9597722763)) (node (lf 59927477723179) (lf 981879282806915096) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295802005) (lf 8043735292514105196622) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 7305676342096147333132) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817673) (lf 927848736091652124) (lf 1062963874825601098) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 7600833263271384809500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 765703202493775910) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 1044916484390125588) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 138551552344136) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 9150422822457658785832) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 1098987168514957382) (lf 1941733) (lf 1941733)) (node (lf 3408153) (lf 7231925408891845099558) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122437) (lf 3293523) (lf 1062970465587003440) (lf 1122437)) (node (lf 1035927981531660455) (lf 6863008529720864587792) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 123709085573265) (lf 7896161322331974303790) (lf 123709085573265) (lf 123709085573265)) (node (lf 1076488969238724782) (lf 909801896486076424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3020136461) (lf 3473791) (lf 1062958370958917692) (lf 3020136461)) (node (lf 131403384971431) (lf 1008906378532012056) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1117010363386036310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7453313345080875483148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 92366493474856) (lf 9003056058540317540434) (lf 12013756563)) (node (lf 8120639543) (lf 819740901605031964) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 114360618573866) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 7748461254658811691028) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 9150593959243499175976) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1044956066809110620) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 8560199068592405823526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 7748515314347014651954) (lf 13355786375)) (node (lf 10920940896786848227336) (lf 9298140877041540218896) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 120410819158163) (lf 1135007169977581622) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 936859782294880264) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 62125695639569) (lf 963886874261880856) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033349713947) (lf 990866691188293640) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 936857583540027404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 878301994572759086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 8265123215508996046876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890896033) (lf 114361155444786) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105597) (lf 936856484565254164) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 819734300642705424) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 7896026213243641315372) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 6567707497755597504520) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211569) (lf 828755793951522858) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 9003056040948131495986) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 774711497837576216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 1008919572671742024) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175854093) (lf 116561319460888) (lf 8707908145663846449220) (lf 26939175854093)) (node (lf 4094107699) (lf 6346436651858344083484) (lf 4094107699) (lf 4094107699)) (node (lf 53332555817045) (lf 945832893937762316) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 6567788569145960087572) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84626873552489231146975240) (lf 1116999922186387510) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107757) (lf 774711502401011752) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 127550328922172) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8560280123490093989908) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 702640711539064848) (lf 2214830105) (lf 2214830105)) (node (lf 6241738821) (lf 927836088755142700) (lf 6241738821) (lf 6241738821)) (node (lf 16040943819) (lf 8117315064743311228936) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1098976173398310960) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1044943972181000240) (lf 1597579)) (node (lf 15302197380) (lf 8043555114444149587984) (lf 15302197380) (lf 15302197380)) (node (lf 131405666967755) (lf 8264961095818015064110) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598572) (lf 8707664918298619166728) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 3244411) (lf 1098992670636671032) (lf 11476787339)) (node (lf 59926672416781) (lf 1135001672419213336) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 8265105228598277226574) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 76969840869388) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233928) (lf 1008913529384468508) (lf 8707854105766852788298) (lf 936836693155233928)) (node (lf 135802102669491) (lf 774704905331245084) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 882796792805621798) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 7231925398996240449556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8043618171440365453450) (lf 113262784806990) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 1116985074618269736) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1044946171204460618) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 8560118003799113007142) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1099008059235991600) (lf 13221601413)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1384489) (lf 1384489)) (node (lf 123159329751184) (lf 8265123225404600696878) (lf 123159329751184) (lf 123159329751184)) (node (lf 70926084186161) (lf 1062924286098374664) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 95118293049483) (lf 117660831105059) (lf 1098989367538040892) (lf 95118293049483)) (node (lf 130853629149326) (lf 954865381221548056) (lf 130853629149326) (lf 130853629149326)) (node (lf 16711950549) (lf 1135030259722092640) (lf 16711950549) (lf 16711950549)) (node (lf 16712130805) (lf 891789696731414540) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 878301994438541356) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 837755300114546716) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 1098971775352168490) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 9002839851673342902292) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 1117012567442522202) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9298275998224501112872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1099005860212703327) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424553) (lf 8560280133385698639910) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 9002893911361545863218) (lf 13355901063)) (node (lf 101716168335497) (lf 1116971880479064080) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056162730178) (lf 1135007169977909302) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 1044949471886901256) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 8117477227315245695044) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 1117009263874179096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139091) (lf 666609717040283660) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 8707773006888699510796) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1116978477548830748) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 882806688410271800) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 936857584076898324) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 954842291477086224) (lf 188431) (lf 188431)) (node (lf 1477237857281671176) (lf 9297978762848117375020) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136355080093864) (lf 7305577260705321746440) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424565) (lf 1044928579018129450) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 1044936275599523896) (lf 92918464454789)) (node (lf 102815948431499) (lf 954855485616750616) (lf 102815948431499) (lf 102815948431499)) (node (lf 12544308438262509764628) (lf 1117009263874179144) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982863588) (lf 9002677717688710758412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26940249612297) (lf 7516479512) (lf 8560199086184591867974) (lf 26940249612297)) (node (lf 7852236851) (lf 756690504137375772) (lf 7852236851) (lf 7852236851)) (node (lf 6241869909) (lf 1098955282677751820) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419804) (lf 8707610881700160389140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 6862972514117985091624) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 945863680263340100) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 765703200144965670) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 9297861653864642740240) (lf 6509830169) (lf 6509830169)) (node (lf 6241738765) (lf 8265096202707324796972) (lf 6241738765) (lf 6241738765)) (node (lf 15772246187) (lf 765686707470549000) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1044936275599491120) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 127550328635440) (lf 90119)) (node (lf 1319057) (lf 756683907067609104) (lf 1319057) (lf 1319057)) (node (lf 7315628045) (lf 9150548925446248644652) (lf 7315628045) (lf 7315628045)) (node (lf 68727060930605) (lf 882780298319101960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92368641532038) (lf 3506545) (lf 936856486981173304) (lf 92368641532038)) (node (lf 1053944578930204810) (lf 783720896249823256) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 134705007206611) (lf 119854284357704) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 8560036924712169029644) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436856328) (lf 878294296783290396) (lf 8560235114981610897478) (lf 10035244966473436856328)) (node (lf 7852236821) (lf 8264898035527627112476) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057749) (lf 891794096455729172) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 9002776801278559600660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 1135014320964337722) (lf 3959644179) (lf 3959644179)) (node (lf 2097312) (lf 9150368779262130241576) (lf 2097312) (lf 2097312)) (node (lf 7852564549) (lf 1098986069003329604) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 882796790993518630) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 115462680231984) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 6715398548333900709904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 837765195719196718) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960495) (lf 7453313342881852227592) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 114362363183164) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 981880382318559256) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248573974) (lf 8265105231896812109908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1044912086343614476) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878301994170105896) (lf 1044950576230367314) (lf 5570453523)) (node (lf 1107986675685277862) (lf 7822203199355556839452) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103322218709) (lf 990883183862710310) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 8707664924895688933396) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 116561319690324) (lf 51131384569877) (lf 51131384569877)) (node (lf 125357547602052) (lf 9298113868637915480104) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 127557308317791) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 1044926379994873894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 114361155158066) (lf 1006706695)) (node (lf 57728185999399) (lf 9150422809263519252496) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 1135002771931398190) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991536) (lf 8707745983091911983112) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 6346382602072256233604) (lf 878296495001272336) (lf 1044956066809086012) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 116553870278680) (lf 62125695688749) (lf 62125695688749)) (node (lf 16644833494) (lf 765686709819359240) (lf 16644833494) (lf 16644833494)) (node (lf 17249018101) (lf 1062926485121630220) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 1008892084880998428) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922204) (lf 115455096930352) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067569) (lf 945837291111677972) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 136352529055856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 783720900679024684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129453998121) (lf 6789032397843495747592) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 93462515286058) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 9002920932959310135346) (lf 40133852209157)) (node (lf 15637749897) (lf 783712100156669976) (lf 15637749897) (lf 15637749897)) (node (lf 1744981) (lf 8265123232001670463546) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 8707908112678497615880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 107213658325016) (lf 1044949475913433156) (lf 11745222795)) (node (lf 133603213631667) (lf 1135026961187029016) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 828739303625916428) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 1062963870664851468) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 107214598111286) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 6862963506918730334248) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 1044936275599810616) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1116971880478343184) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 927836086473392172) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 6272640657369000624136) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 8707854088174666743850) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 909834881834975280) (lf 1138821)) (node (lf 352291) (lf 9150341744470226436112) (lf 352291) (lf 352291)) (node (lf 1495254456089477132) (lf 9150593961442522431532) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 110016824881924623630630956) (lf 1062924286098276360) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033271307) (lf 3252619) (lf 8707746009480191049784) (lf 5033271307)) (node (lf 26941055131661) (lf 927836086473162776) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443482325) (lf 136347495825480) (lf 16443482325) (lf 16443482325)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 878301993364799516) (lf 9003056051943247773766) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 990873288258060308) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 882786895388868628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 123158389325896) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 837761894499958824) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 990900776048754758) (lf 1908965) (lf 1908965)) (node (lf 3522833) (lf 1062940778772693030) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 134154378182704) (lf 4630683653)) (node (lf 127005875314855) (lf 783705507516235792) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 95665028399150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 9002839845076273135624) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3383707) (lf 1098986069003108412) (lf 24740957921293)) (node (lf 26941189349415) (lf 1135002771930857496) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 8265123247394833252438) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 9002812825677532119052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161191059) (lf 981891932425502760) (lf 1062977069367787624) (lf 14161191059)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 882798991828877354) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 7305739396888977145876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 8265123222106065813544) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1044950569250971730) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 8707745999584586399782) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 7305793456577180106802) (lf 9597689991)) (node (lf 57727649128457) (lf 1116971880478736400) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 1008906378532159542) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 8560181037701221892104) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 107212047974416) (lf 1099008059235991612) (lf 774704907278172292)) (node (lf 26941055115281) (lf 138546787188760) (lf 26941055115281) (lf 26941055115281)) (node (lf 67626206978131) (lf 909801897895477256) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956185273) (lf 8560172032700990390284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848892909928580) (lf 94565516730412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 8265096193911231774748) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 134148203995184) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969249) (lf 1098959680723976212) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489035404) (lf 756683904919994384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 819749695013699628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 8707493781512778776584) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 7231925411090868355114) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 1098992670234017842) (lf 40134926082057)) (node (lf 32438747504683) (lf 85769423388696) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 9298276008120105762874) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 666609713886167052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 107214866432024) (lf 8560280149878373056580) (lf 13892968591)) (node (lf 133053122240658) (lf 136347495825432) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029609626) (lf 909804096918732812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 9003056020057410568204) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 981891933365026870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064438813) (lf 7895981175048344272936) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 111057050353724) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 1062963871201722388) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 6420169578360718196752) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 1116987273641525292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 114361155076144) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1062957271447273520) (lf 1204359)) (node (lf 11544100996) (lf 6862963493724590800912) (lf 11544100996) (lf 11544100996)) (node (lf 12322920488879339945998) (lf 9298276000423524368428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598572) (lf 7305712368694143107080) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403029131) (lf 3506553) (lf 8560199078488010473528) (lf 10403029131)) (node (lf 59926403964941) (lf 1008900880973791256) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416725) (lf 8265096221399022469198) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 936842190377009164) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 954870333855924252) (lf 1098992671844630602) (lf 720655664502898824)) (node (lf 93696104730988573316399126) (lf 7822194192156302082076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 91265840840742) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975724) (lf 1098959680723877908) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 963862685005971496) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 114362766057546) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8560090982201348735014) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 1098999263142838320) (lf 13221568645)) (node (lf 1035923583082487942) (lf 819734301850910736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15034097870) (lf 8265096203806836424750) (lf 15034097870) (lf 15034097870)) (node (lf 62129856946225) (lf 114358336585736) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 990902974870536252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 100063074762776) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101255893) (lf 9150593986731289870426) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259417144) (lf 936849886958518284) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 107213658914856) (lf 9003056064037875679324) (lf 14161240211)) (node (lf 31339772715033) (lf 9297978754052024352796) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 945849386612178986) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8117396136133673811988) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 1008926169741606947) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 9298167911833444024360) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 1062970465587028060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 8707773021182350671910) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8117450195821876772914) (lf 11208351879)) (node (lf 12416524455) (lf 1008885488885170192) (lf 12416524455) (lf 12416524455)) (node (lf 133605361377491) (lf 8265123229802647207990) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 8560199052099731406856) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 8707755023276515573828) (lf 5301739535)) (node (lf 11215841098488869093392) (lf 981901273039798296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 67626072629275) (lf 1044909887320743944) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 936859782563315724) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747780) (lf 107214061240366) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665770) (lf 9298140883638609985564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821457) (lf 990889780932476978) (lf 17248821457) (lf 17248821457)) (node (lf 17249018081) (lf 8560172037099036901396) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 837748699420622864) (lf 778273) (lf 778273)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425576) (lf 6789068426640514777096) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 882798990016872490) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209030) (lf 3391851) (lf 9003074055346641010738) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 783718697226534936) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995510293) (lf 113257214492744) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028053) (lf 7453151215494289850380) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 117660831105048) (lf 9003056050843736145988) (lf 26939175854089)) (node (lf 3825623061) (lf 6420223628153316507676) (lf 3825623061) (lf 3825623061)) (node (lf 6510321755) (lf 990868890211549196) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 6789149498030877360148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107741) (lf 9150359772062875484200) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 9003001981259928535060) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 8264843985735028801552) (lf 2214830097) (lf 2214830097)) (node (lf 7315480645) (lf 9150512896649229615148) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 101159096746032) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 114362765885488) (lf 1597587)) (node (lf 15302230148) (lf 8264916043329066860560) (lf 15302230148) (lf 15302230148)) (node (lf 114912858300559) (lf 819750797209681966) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371768492) (lf 9002812823478508863496) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 13624270987) (lf 3375485) (lf 9002956965054864048184) (lf 13624270987)) (node (lf 59927477723149) (lf 819750793317302296) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 9150548944137946316878) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 882782497342357516) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155217544) (lf 107212853608476) (lf 8707908148962381332554) (lf 936836693155217544)) (node (lf 101717107859607) (lf 9150359765465805717532) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 891803992060379174) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 7305712375291212873748) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 1134999473396187176) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 1062960569982378058) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 882796790993616934) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3473751) (lf 828760191998033970) (lf 1220741)) (node (lf 31339370061863) (lf 9297978747454954586128) (lf 31339370061863) (lf 31339370061863)) (node (lf 123159329751184) (lf 1008901981559586862) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132323242088) (lf 1098953083654209544) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720901) (lf 136352529055779) (lf 120960238452796) (lf 86321394720901)) (node (lf 130853629116558) (lf 1008908577555300376) (lf 130853629116558) (lf 130853629116558)) (node (lf 136354475983060) (lf 1135043453861691504) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130793) (lf 909804095509331980) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946361877) (lf 878304193461829676) (lf 1946361877) (lf 1946361877)) (node (lf 8120639529) (lf 9150422815860589019164) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 107758515421232) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 882786895388966932) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 6715398563727063498796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1099008059235991647) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 8707854085975643488294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8560181060790966075442) (lf 13356032135)) (node (lf 128105521160359) (lf 1134986279256981520) (lf 128105521160359) (lf 128105521160359)) (node (lf 8043744303020015894674) (lf 1008908577555415098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 1062963870396416008) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 8560199085085080240196) (lf 9731956875)) (node (lf 1466419) (lf 1135023662652096536) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 747674510333100044) (lf 121510733439131) (lf 121510733439131)) (node (lf 114248065300118170422165562) (lf 9002920912068589207564) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3691175955) (lf 1008913530592428078) (lf 3691175955) (lf 3691175955)) (node (lf 102816283967642) (lf 1134992876326748188) (lf 102816283967642) (lf 102816283967642)) (node (lf 876647) (lf 891813887665029176) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 963849490866044944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 837764093523214380) (lf 1663051) (lf 1663051)) (node (lf 136355080077480) (lf 936830095480487944) (lf 136355080077480) (lf 136355080077480)) (node (lf 3359031) (lf 1062942977796046890) (lf 3359031) (lf 3359031)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 1062950674377441336) (lf 756683911430455428)) (node (lf 129205167038635) (lf 1008898681950502936) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804051) (lf 1135023662652096584) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863572) (lf 6272640659568023879692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035172900632860393480) (lf 7516741656) (lf 945870284245319750) (lf 10035172900632860393480)) (node (lf 7852154901) (lf 7600815248872875294748) (lf 7852154901) (lf 7852154901)) (node (lf 8389369947) (lf 747678908379611156) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 9002758786880050085908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345582600) (lf 981891933633462330) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 783718698971414568) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 990899676537126980) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 8707628905994274553894) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 6346436645261274316816) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 954857686519414828) (lf 7315480589) (lf 7315480589)) (node (lf 9224444023324234301610) (lf 8707628889501600137224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 1098979471933243440) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 129749620326448) (lf 155655)) (node (lf 15100813457) (lf 7895963147455695224848) (lf 15100813457) (lf 15100813457)) (node (lf 1495254456089526340) (lf 8265123224305089069100) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584194605) (lf 891787497708060680) (lf 7584194605) (lf 7584194605))) (node (node (lf 92368641532036) (lf 3539313) (lf 7748515317645549535288) (lf 92368641532036)) (node (lf 1053944579064422538) (lf 819749693805658136) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510330785941) (lf 123152819290184) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147507) (lf 8707610877302113878028) (lf 8121147507) (lf 8121147507))) (node (node (lf 79724190736521) (lf 774704900767768604) (lf 8560280150977884684358) (lf 79724190736521)) (node (lf 1387172460663029780) (lf 756690506821730332) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53332555767837) (lf 909808494965243924) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 801722100888240148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 113262784528456) (lf 6107389979) (lf 6107389979)) (node (lf 17181376672) (lf 9297942731852075089960) (lf 17181376672) (lf 17181376672)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 114360349753382) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 120960238452784) (lf 4630585349)) (node (lf 100617059377319) (lf 783705504831881232) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 9150422825756193669166) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 936849886690082824) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3506557) (lf 990899676335603772) (lf 1155085)) (node (lf 15906218125) (lf 1008901980485435416) (lf 15906218125) (lf 15906218125)) (node (lf 14430134471) (lf 8265123246295321624660) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 1062926485121531916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 878304193193394216) (lf 1044956073788506204) (lf 10134659219)) (node (lf 1107986675685277846) (lf 8264925057125391384604) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890928797) (lf 1044926379995160614) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 9002812830075578630164) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 8265105207707556298792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 129756331606111) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1062940778772791334) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 1044932977064640562) (lf 2617319431)) (node (lf 57727112241161) (lf 981863889644355600) (lf 57727112241161) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 9298276001523035996206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 878297594512916496) (lf 1062970465587003452) (lf 702640716170477700)) (node (lf 26941189333009) (lf 123151745351704) (lf 26941189333009) (lf 26941189333009)) (node (lf 16644833492) (lf 74773166424072) (lf 16644833492) (lf 16644833492)) (node (lf 16712114409) (lf 7453367388276404027404) (lf 16712114409) (lf 16712114409))) (node (node (lf 117108525670547) (lf 1008900880973979692) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 85769423749148) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585320401457348640) (lf 120952655151152) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067553) (lf 990873288056471572) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 138551552344176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 9150368781461153497132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500509225) (lf 630578718649188360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440941) (lf 114360618188842) (lf 3440941) (lf 3440941)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 990906279176929330) (lf 22541666230281)) (node (lf 128105521160329) (lf 837755296490422296) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 9150566947541339553850) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 9003056017858387312648) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 107213926793240) (lf 1062963874422947908) (lf 13892706443)) (node (lf 133603213598867) (lf 123152819290136) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 76972189777932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1098992667683880972) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 12282159239) (lf 12282159239)) (node (lf 4094124077) (lf 774711499716657192) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 1098979471933562936) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 1134986279256260624) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 981879282807144492) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 747672308155727880) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 8707908131370195288106) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 114362363183152) (lf 1204357)) (node (lf 11611218053) (lf 9297915697060171284496) (lf 11611218053) (lf 11611218053)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1098953083654111240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885902347) (lf 3375481) (lf 9002893914660080746552) (lf 2885902347)) (node (lf 59926672416811) (lf 954857684640038936) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832803989) (lf 138546787516488) (lf 14832803989) (lf 14832803989)) (node (lf 7986896951) (lf 765688906493804556) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697043081) (lf 878304192388087836) (lf 990906280787542090) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 6715389547731715719196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 1044916484390510612) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 891794094777827348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 13087146056) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 8264979106917989695528) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1044943972181205062) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1098969576328527910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 1062964968028782640) (lf 9463472261)) (node (lf 127005875364007) (lf 9150368766067990708240) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 1116988373153153070) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 882780298319200264) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946296333) (lf 3408255) (lf 114362497417276) (lf 1946296333)) (node (lf 91277957943850287122169870) (lf 100060390408216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430036119) (lf 1008923971792142422) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 828739301277106188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 1099005866386817128) (lf 12013723795)) (node (lf 3825655849) (lf 6863008536317934354460) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 891806191083634730) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 7453313349478921994260) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 117660831318102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 9298140890235679752232) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 1062964968028889170) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 9002893904764476096550) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 7453367409167124955186) (lf 10134560903)) (node (lf 57728185999369) (lf 1134986279256653840) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 100063074910262) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 8707754990291166740488) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523460) (lf 927848735286345744) (lf 7453376426261984362564) (lf 774704907479523460)) (node (lf 62125695672361) (lf 113257214492696) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398278171) (lf 114358336872456) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018041) (lf 8707745985290935238668) (lf 17249018041) (lf 17249018041))) (node (node (lf 116558702747794) (lf 107213927350316) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064487979) (lf 954848890426392604) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305041) (lf 882803389875388466) (lf 15101305041) (lf 15101305041)) (node (lf 17249050873) (lf 7305793440084505690132) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 774698303697911824) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 7600878308063751618604) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 6124985639985762959368) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506479) (lf 8707664936990316838954) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 9002956961756329164850) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1116978477548142616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 954876376337989704) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 6789068428839538032652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 13086818328) (lf 8707854102468317904964) (lf 7600842263877932630150)) (node (lf 133053390676114) (lf 138546787516440) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 114358605045772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 9003074034455920082956) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1008913531129298998) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 8043555127638289121320) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 13959422012) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 1098992668220751892) (lf 3383707) (lf 3383707))) (node (node (lf 999887088542466190) (lf 6715317483540607893520) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053962173196812426) (lf 1135001672419442732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 7453232278088559411208) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 990889780730806320) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1098986069003108400) (lf 1597575)) (node (lf 15302230184) (lf 774698305577123856) (lf 15302230184) (lf 15302230184)) (node (lf 12322920488879339913230) (lf 819750794525327406) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 130307833233580) (lf 936846588155150344) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476770955) (lf 3187075) (lf 8707773031077955321912) (lf 11476770955)) (node (lf 33538393350157) (lf 94565516541976) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206597) (lf 9150539936938691559502) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 8560054939110678544396) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674566190327676371080) (lf 963877533110681628) (lf 8560235117180634153034) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 105181121531399715726983196) (lf 801731999512805414) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609606975708) (lf 6789203541226405904404) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1008898681950765096) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 945866978798223434) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 8707664934791293583398) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 1062977062656868400) (lf 10000375941)) (node (lf 1035927981128999046) (lf 8264961079325340647440) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123159329751184) (lf 954858786031042606) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129856913457) (lf 990866690986704904) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321394720907) (lf 3539327) (lf 1044946171204288572) (lf 86321394720907)) (node (lf 96218677297294) (lf 1116992771199516696) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711868629) (lf 9298167939321234718810) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710125199416) (lf 8707691942095406694412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 1116999921246863400) (lf 9003074078436385194076) (lf 14161436819)) (node (lf 66524279136297) (lf 837755297430192156) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1044928579018416170) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1008926176385433690) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 1116985074618597416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 1098999263142862940) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1044949473900167206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 11342766217) (lf 9150593946049359642640) (lf 11342766217) (lf 11342766217)) (node (lf 120410953375891) (lf 1008906379606097974) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 8707773004689676255240) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 1008913528579162128) (lf 9002902928456405270596) (lf 5301723147)) (node (lf 11216124826914795126824) (lf 1008922871206674456) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 104576584825608357357895706) (lf 1062924286098661384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 8117477196528920117260) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 927848737299611694) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1008892085954936860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 1062947375842844722) (lf 15101206689) (lf 15101206689)) (node (lf 2105593) (lf 8707745989688981749780) (lf 2105593) (lf 2105593))) (node (node (lf 221207) (lf 79169669234704) (lf 221207) (lf 221207)) (node (lf 1477237857281687620) (lf 819749697698054188) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 128108541542568) (lf 666607515668217864) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260721) (lf 909820588183748650) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014209028) (lf 3178861) (lf 909828284765143096) (lf 79791760605869320014209028)) (node (lf 96218878664843) (lf 837761893560287256) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045589) (lf 981901273039798344) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 936830095748923404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175837705) (lf 119859854393368) (lf 9003074065242245660740) (lf 26939175837705)) (node (lf 7852204083) (lf 6715371533333206204444) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 1044912086343999500) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 747678906030800916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598996) (lf 927848738104918074) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570745373) (lf 9297933724652820332584) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 909834883244310596) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293449) (lf 9003056024455457079316) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 702640714223419408) (lf 6509830173) (lf 6509830173)) (node (lf 5033730061) (lf 7896161321232462676012) (lf 5033730061) (lf 5033730061)) (node (lf 16846250187) (lf 8707610875103090622472) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 882806686598234160) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 873778601320824964) (lf 3490125) (lf 990902974870536240) (lf 873778601320824964)) (node (lf 1368103) (lf 774698308261478416) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 9150404811357684154414) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 828737102253850632) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3391869) (lf 9003002001051137835064) (lf 11476885643)) (node (lf 11068532865974057410602) (lf 837765192095219736) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 9003002017000365523092) (lf 8265123242996786741326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 909804095509233676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 9003056054142271029322) (lf 1204243)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 909818390569893926) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 936846588960456724) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 963886881576763476) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8265096200508301541416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1098989367538212938) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 891803990382575654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7231952437086679138354) (lf 13221666949)) (node (lf 26940786663433) (lf 837748700360425488) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034097808) (lf 9150593962542034059310) (lf 15034097808) (lf 15034097808)) (node (lf 13577312605488510992432) (lf 7305793433487435923464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95117487743109) (lf 107212047581200) (lf 127557308317756) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 102262098051096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034138836) (lf 630578720997998600) (lf 15034138836) (lf 15034138836)) (node (lf 136905775456441) (lf 114358605021196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 927848737165393964) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 927827290380369948) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 108858027065392) (lf 1827031) (lf 1827031)) (node (lf 1153058960071049438) (lf 891794094777925652) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506840682637) (lf 123158389456992) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 6862972516317008347180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 6124949611188743929864) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195179) (lf 8707908129171172032550) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 9002902918560800620594) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 9298275985030361579536) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 102262098165818) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1098992667415445512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 107212852920344) (lf 8707773037675025088580) (lf 9731956871)) (node (lf 3959873587) (lf 117655261069336) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139083) (lf 765688908842614796) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 945870280353005580) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1116999921649516590) (lf 5838659603) (lf 5838659603)) (node (lf 137451504287914) (lf 9298275991627431346204) (lf 137451504287914) (lf 137451504287914)) (node (lf 942183) (lf 909828286174543928) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 981863889643962384) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 8264979109117012951084) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 936856486041649194) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79174032212100) (lf 3441009) (lf 1098979471933276216) (lf 79174032212100)) (node (lf 837765199746654346) (lf 92366493253656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916741) (lf 981902372551442504) (lf 14295916741) (lf 14295916741)) (node (lf 1117027414004498644) (lf 747674507178983436) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035244958226898321416) (lf 13087146008) (lf 990906280519106630) (lf 10035244958226898321416)) (node (lf 4094107669) (lf 7822176177757792567324) (lf 4094107669) (lf 4094107669)) (node (lf 6241869853) (lf 765693306889125908) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 6567806583544469602324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 1507488) (lf 7822203205952626606120) (lf 1507488) (lf 1507488)) (node (lf 7047258181) (lf 1044942872669577284) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 801731996492890150) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 6420223621556246741008) (lf 10805813393) (lf 10805813393)) (node (lf 7315628101) (lf 9150539918246993887276) (lf 7315628101) (lf 7315628101)) (node (lf 1941613) (lf 801715503818473480) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 107756703416368) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ce29f84b2879b0e541e643c9872a0f221e2c39507890f1e1ca83c687db0e5c1f643ef872e0fba230c39908c113be29e84ee89d714f427544e98a7a13a2276c53d09d942361cb908c8ab314ec2ac5243872a490a916c5932459495e2cb91e4a4ab08048f748178076205a24ec03f0939494e08d8055046949460bb924f90ae1e564498794846308c411b85ad057501f6070807ca49b00b41cf524b8ada19ea3ddc8930f7520fe42e883e8fc3224c3f05249831a070a923c48f029d49160cb9178a48701742d983cca48303a4072801e873f0e2c1cf523f802215a410c5145832a451291ec6e30a461c5a22fc39908bd48ee0c081aca473161c2ec523783ee217c0d687a58fe61e922a6c5330a990e9e01a83a6a46b215c448c893112148ce29981f70a0e15222eac5a90ba93b761fa84031db946862cc91a088bf197422f5231831602ec0e1445f826e117a917c0af13c948b601c82a7043148ae019805100f91f163f887c4a45304b423052278022005c03e5225802a01f2911c051046d16c62d885ad0e7d48861cc812d08bd487e372836087071d4c1c1521d8732117a90dc8710eef21443bb52198062020a90bc3950b4e0f2290ac0d30561484e3728362a42306340e4520f8bf6028c142520d8e86199c37f520b83fe030408c4e9b84020dfa747c59704393a2e7458e991d1e0a3c7624e99a2760a2c74c4e8b9d163a6c1498ea6a29b0a5c8a64ee98afe173276bc2b91d9718bc31585769d8f3b1c76b8ecb07ea3ba276bcec71dae0fcc767520987aa15fc1cf520784aa0c9c11c4ed787f23b1e76d8ed707fe3b1a902c03d02953a16126823f1d09480e6fb8e0d048239927c2cf85048e404a900c3fb07ee43ba8ffc64f0ca60d7a3fdc8510ff547f62cc8041043547ee2cb867aa3f300e410a51f7807208728fac48d0cf91e3e3f8878ea343010410c51538b66454a3e5c143035910b629d843301c610b23e0c75923411e263a987188d1f07f43a685330c460df4069834d10a6216445688830f4e1f2c455878911020abc158810102061904321826b0b3e011c04580230bc215ec13987c30f822144446876510ca1ed40048561044a057434781dd0e5a05fc36a8362a3e71d648f8c20907090abe311837d0596034c15751ef8ea60e128f6c5330e9a152a8f5c20507091c7606080bb0e3a015400f51e9a3921d3c39f46bf8d7e1b3439f51e7812209c28f2c03d0435478e2bb866f0c25478609b846286230dec18851df8ee61fda8eec58d0431476e15091d9807208628ebc09907d547560c7818b07d5474e29f861d003e06240f751d1915a1f2a8e7c5330a9606ac8e6c855239722843cf51c98dc21b7c2bb51c7840a038408d40cf8be618ca065c0cb001a033a8e2c09907d9470e81583f5203947063ab8345070d46e68e090e7237243628e0d1c107ee0fd477251c1a226100c76a51bf9c82394e72e83f51ca546f637185230e3146ee1ca82050236015c07183cc823b081408e51b987fa0fd476451b78c460b24321516b8a8203b48b551b581320fba8d9ce411cba100c6e451b1a362439c2008ee4a3630ffc2028ec8a35f3b84894840321c546b62c391ab8bde185a42dc85d10b546a6102811aa34f1b6c0c38356a34b14f4377873ea34719d438b51a184120e1a8cfc65d026e0bb28cec0e12337081408a41cd8c9a15dc34a867e8397072c0ef81cca333168402583bc8ee722643b95197821e02028cac839115a1e428c9c75d0fe946462b485630791463e08780c8a31b1a8c0b58326a317196c37782eea3131ae4361873ea30f056c345817b230b1ad48c1c79910ba22528c0c495029d45fe0f181e1057a1cec194517d86f6056434683130d6a45ee3ee88ad111d45e637184ea82ab163410b414f82aa003c0a74087812e0312042c087001602128bbc5d322eb1af4365873ea2e30e5c8b8425d8b52097418e8059046d45ce418814aa2e317ec05183eca2df41f412a8fa6a2db15dc319864f0e7d20c6094812703dd1ec641887b0a2d718c421651698c620af28a0c5410c6210c238ec1b5037602ec0f7812722811c6e38d872f0e394506063801f036a06ec8a047b98a8210b23b5c76b0f7120463db880790a2201a3ffc89710211d763ae87fe90df1ffc418c89710d92076441881c893b0e4c24e47bd912e1ef23b1c76310611d863b0886e90031d8440051678726124c1d143a5872616641d247b391321eca24ec5950939205e1c9858b0749127624e83a68ecf1d9c40b51658f6622643df516387260e9a8b0c8970f61457e1c983a4a2bb22343e0515b8b1a1664766515990b2455e44187888c3b05940b4801e8c3318742b2861882c7059c0b1801ea2ab1b8c0c784eaa2a7017411b489d84020e123b7c7e7115a22723b6c6230e9a14d406981fd0a96214c42c876f0eda210c3c4888109ae04041fe8640a2a304ac176514f80f201ec00f468384ee0aea33ec6830ace19f28a6c29b051a3f728a5c12b2137194c176509783c2079c0e4508d8316063c1f75083a11a425c2019082a11b0ff41fb908ca0f3100c8515041a0f2452c82082fb2135452e18082f320d941e6822907905ee430a8a4c1e303d207228a3c56d05ca08e28a2c72f04f60d8a8a1c72f031a0d828a0c05903dd44fe39a872f033213aa1d4c03b075144f601b8152a2770a7414c82931d15) (ReplayFast.packedGroup 6 0x1b5c633530d86860e1c398873325654c2e3d187ec9153060436c88a9035d4c260be92a301f922b63ca879e8e4f216439388ac8a9714342a5530786f21f9c3b4835702ae0b7419353058ec22182959c227057a07b4194513f83324acc89f42518f760942981c275242b03b490a530186624aaa97fc061043e16dc13446ed8dda09f41b152fda39e497297dc1e902354be62fd87b8a59f07dc09f92cf24654bde0c7851d0391470e8e1900ea5eb15942b8867ea5e7165c10b52e384f64b8a978c0330b260872977c83b10ad4bb60c6826b06c521164228854a5d7035408052b78b2e19fa946d28d04ea0e140ef81e3256d4ba60f18384a5cf20e4972c8530a994b8e171801ea5c316342ec52df84ea484a8e9c0bd23a54ad60c092b4a5bb06240c5801ea56b0dbc95a52db82b205ea96cc20523dd4b5e0c781c88f1b1714035863f0f1a0412900c5c500d6480296ac18d24254b4e0c48147038d4b462a692cfa49e05f2751c7310e6e1c6274fc619200d3a767518e9d07e63a7a966c2590ba94b2e12c9256a5931a6c39f52c787be189c20a46578cae1cfa962c20124214b0e01e821ca03f1ccc15e501180a601fa806d01108020fec8065011a0220fdc80f52c18dda0d8a95fc62310a621648e88881055e190413585ff0551221e0698623110d4af628692bb8e8e4972946c2750e5e1ccc1b181e925194ae642c888122ae214c8e882d301a6188c8db885d048e040a347c2cb0d1d4ade946873906c54ad636c8358a567467c1b0480d901a2162958c83b09494abe0348102a55b03440ec8644a55707f403492a98a9a493c0bd52a780760e8a952c2b7057a18ac14252a38f2a1e1a950d1cb10aa151a94fc069020a45642a6529d8db60f7c26b529b82c60ca294cc0db082d4a5e37784eea52b07dc16880ad24b649c442c81d922ae0402276c4ef09da11342985293801e0bb2948c037018d0d96374819105ce0d92947c0e1251b09d415d528b8f421e540bb48a98e021e963d288a8a513061c36d8358a50f0384905528580a208d2941c5a904694a062c883a0a4ff056c0bd527d8b26085a93dc621082949e62d983caa4e307dc9385263a4c61902322c35904d60aea31fc6450e4218fa93bc85b0a9949d607082baa4e700cc10d5271a4b647340d7526f830206ba936c099019949ae0d791cd24b949a631083ad082d499e0199196a4cb472c3c952638a9a498642d8884a4bf1e3408152158c620aea904c5a70bb1481e2c583a0a403040c3c68642a3cf1d8c3fc51e3a4ba1c048e7c88910a946be007921ca34700f48cbc58d043545f606981029d331da442948b784020e1a45ac04d009e07ba459c1dd10d1221e08086410f1b1e3444348b181aa040a457c0330429039607282b6915b220432047ef8fde217a455c1370cba0bba38ec0370e3922869038234913f163c8f1476d89ea1db244dc1f7239d226614b8e988a931d2c2a44897867245f2449d1b1235d22361fe92009107009c904485d86fa4852428c5e723cd209e01791968fe71d3c8d14273841a09ca138c20d04e10f8e1c783e2876f0e341db43bd871a0ef2189c37b0625089610582248447082c11142b186fa0ac218ac37b06290c3e1bd830e861b0dec186435586f20d52137c20d04dd0ee61c683b887770e341dd43bf871a0efa222c3910889112e1c8844a888f0e4422344d78a6a135a20ac53908291e9e3f987a68fdf1fcc3f747e58fe61f923cdc7f30f351e363f9878c83bb21740ee47a390ba1e8a40fc85d103d203e42e88268f1721743c547f190ba203a3ccc85d0f3100263f880088f071fc43c147798fe21de23b2c8510ec9213e428884e8f0321443c0483390a220ca440c883110120964418824901b220c40647cd91061f323e4c8830f911f6e44987da9077224c41d480b9126202a2f4c8a10bd12226450889e908b22844224837914220da40dc8a110351fa645087e890cb22b44324769915a1da2421c8ad108520e64568838904322b441047e7915a1f9a3eec8ad0fb921ee43d8888909b21ec42646dd911a1b72425c88d1095205644688148fab22343ea477d911a1df23e9c8990fa51ebe44b87ae8eb7225c3ad482b912e20aa396c8b30e5921d645b872c90d722bc3964869916a1cb2433c8b10e592196455872c8dbb226c36e45e990ea17a22b0c8670ac1218e432856090c3218c2b047af90c215823d6c86b0ac11eae434856083bb1eb40ee47a98f5607723d3c7af03b91e7e3d481dc8ed31e9c0ee40098ed200223b2c76500111d7e3af80088eb71d6c004454b83ee14cc2a5885511421e7c0c081ad113e1b6437f8853115a1f9c17e8356a2c700fc24c916286a70de41a9435786f20d5a1acc37906b1128e29b84a2894b14dc25244138a72104a20bc539082d11261c88448a4bb14cc2a445458a6615122a3c5330a8d491629e9244874f0e4c1d351798a7a45e2915c25724550ea61c983a8a4530e64914525b83fa47b28eac39723a9475e1cb91d6a3c319748f051b5872e46d28c8c0532321469e1bc91a6a38b0e5c8e25199871a466292cc03b22bd45562919154a2cf00fc8b344318a8210c2273c53d09cd0e8e1c983a287430e4c1d043f1872e0fc21f5c39707d50fa61cb83e88857150421544298a8210a2217c541085d116e1cc845a88c70e64231445d873211721e5c3950795)) (q (ReplayFast.packedGroup 6 0x53063a5935ca5cf1d2c0fd92e7203552fe1e7924ca97b194c33d54bb8b2e095410d54b984c2020aa5bc567043550a62cb9428a7df00949f754b58256054aa59c595075152c612b93a8a95f09548fe54ad8b324962911c25b244552ae8b08770a95315c42b3861aa94f083414582ad10a1529604b8282a9471de440453e5841a15ec9f245c9a60a1722a50c6f50cd950de1569436a93f00640a9549d8256052a912c031244a0542a4dc59f008e091c111540987aa5022a4cc5f1050920a64148414a92f22b40ba549580a2020aa49c5f10c2949869308640a923194ca47c12b05dd5236151947ca917098493948679122219aa44c04b0b420eeaa43d2350d6952160ad81fb0e8e520e928925ca80b158ca0254818b2249628b1c59122c50e9624583a081b301041d240d781ae03643ad547f8b2e47daa3ec03d1d1d51ee3a6925b28f34984321547781e210f2a3ac2ad044551ce2c991e483cb1cd40f28384a8e304ac90251e187324782a37c59324e550ae2e5942b00e151b62c992c2a8d717bc1f4546980a60f1a806c6ef03320d8a74ed00d1d39519e28486b128cb48d492e527980ba49e2a31d2350d61518612693e6a8bf012c11147e98fd20d5a9eed3dd0889517637184e6a8b717c430b54598bde0fb2a2bc5fb07dd51562a78434a8a714ac0c78530a8a3063c277544f898e1a5c25f544d8b3a0f4c02483baa8970c5c11b54498dca1c52a23c59f267d1eb63b587aca88b16741e985cca8871ecc3af5441862e0bb2a1fc0a101460d8aa1ec6a326c550ee2b2856308320f24a1cc01307d950de11182d9286b1f543da543380320332a18c4d9245150be44786b4a85b162432886c70cfd50ae1658222a8531b2433f54278ed61ff2a12c419273d507611e941ca847004c06453d7805e4f5aa10c00f0032031aa0fc5870ba5507615682d485af0ab416b541b883210e2a0cc0712436172aa0bc86d0b9550562ce85caa827014499554118ca24872a07c6c70ba5503624693bea3bf477c1cf540b804e0e7c8ef8070a813093c01387fd0fee1de43b0807306723ba2a03c67f0d4a3ba29fbc02327ed50162b5861aa80715ac309540182b64d749ffd18302ed4ff62f791c4a7f7163c388867888b7136422d53f9809201ca9fbc0f700e14fd62b8867aa7e71944096848924394fc6005801502a14fbe024817100e54fb608793eb8a9e10fa9f4c5fb01460a1a9f3c6390b954f962f087aea7c709548f253e18ad60fb29efd2770fc54f763b188048edb061c36d876ca7b716cc02e8238a7b317bc8da53d780fe4f5600980c6a7a700fc24c83a2a7a310648b843b78b3a0eda9e7c4d923694f3602983caa79716541d053c98a9e12fa9e1c59527854f1e24b83a0a78b194433c53c3892e0ea29e0c5ef0c25162e2c58034a77f153c26353bd80820e8a9ddc593054e47da9dcc54f0a614ede2c4867ea76b070489e53b387a616741dec04907790e9e2ca83a6a7630f3c2ce8ee8a75f04b40a853ad801e086a01ac03522bd4eae3289228a75300cc9d3c59704354cce3119332a74b0de436c886488b315b41e484590965195e32d8656a7471a3416f8333061d4e8636c8700a73f153c21b4683803e4904341476d85961db29cec0af03ea06ba9cdc6710cee3b2a9ccc1e30f714e5e345815b09494ca60fe80d526521532390c0d5107a20e44128853082e1c849c2539583321bbc275531f8e8e4c7a9c9c1fb00d24b429c8c0dd01be007a9c7c181271b1b641ab530f84124c3a9c5c74709ee49729c4c4f507be443a9c3c1f510a621643b49157033e03f2975c1fd25d54e160fe854ca7071a440b08312a70308149bcc34926f14dfe399889ca6fb0ddc1b78be0a037056c34584a28fd71f843f548a98a2a22a2809d01b07a2404a9bdd1cf0e054de63ab838691530dbc454537590ae2164448888126ea1ad29bbc7ef24b94dd6395863ca6e715349b493718fca217a9b7c48109654db604b80cca6d71a3419c86aea1b70ce486d5369867205643468312a6cf171c44b53658c0a1c0a9b1c16b09654d8636b91e2a6bf07ec0bd535d8d161ac288dc15902b62f4a86dc15926a504d6763888d21b6100c88d4131826a04c40f7535b8b8a0f629acc44d09892d56284850b09ea2d529abc03501054d56006801301054d4e3a592a983f64aa29a8c00b002603329a7c18d03dd4d360c68362a5b701a496d52f9850618a497c534b8c6203b4217531382c24c4a9a4c5f105054af60c6921e8e4f194c33f45dd8a2a180c3a281f7257a1c9c8f145db8bb6158c2ee534781aa07d495e9345a2b204029a1c18d25bd44fe397913e9d3314cc0ad8e990a9905ce0c0837903ea4d0c0d480f301ee1e7c3ca8172a6871e843ce87950ed203d40b9532da65a064c17453418b1e19ea99fc04704494c5e3189316a67b01a40bd532da33e4cb4175533b835a075c0b95339827a07cc0d6533783ee4af299ac6d70e014cce16586408d1f4ae434753318f321f8a997d28b03654cb632d84eaa65700c403f5329882a4c9e4128858a64b0b7c8d352bf85964afa991c12b05d14c8616982d116e94c7e92e931da39e1bfa8f1c74723c54c6e92082bca6330e641cb84e8a62f03b415e5315831a071a989c69106214ac600a814aa4cb49940d44823a562208a414c7a710514c460c981eea61f1d642ac4c678db2) (ReplayFast.packedGroup 6 0x531c90791b88f5b180431c894b129a38d47d190c31fb2011c2cf8663055a1eb4a6a47818b2e1e0474487390e661c5411d85650e66166412a82610426395c755918f0e7a3b6c14b951d1d0e3b3c6e682d1058a540a76dd52921553aae2cc823b0e664304a8e82d1058a439c72e95031f71395e13082550b3208ec19685650e66386c72b82970516547416882c51d56531c7438ecf2a063732755cf7d1fc2540c6fe4e578b3208ec2b28579215645bc71d952b2a32167c7ee82ad2a12546a70dd501298e542a3c0c7811d11378604b80c88ff7004c03f47818476159439c87330b32165c12a826104261c54a908efb1bc2386c8c7873d0f02391472b83f71b991e0610985990b2e095413095211df6378439c823b0e661c5470d873d0aca463c2b387fb21ee3b3c86f82fb060a008c07b808d20b23d5c8a8812b0616539c90287b7033a1e0405a47fb808e159c1ea8e6905f60c1476d83f71d5639e48a8812b0616539c0a887b708ca1fec4414edb8476159c2bc8edb20c63d9407b915128160d1c335866918293c0e0ef81e902293bbe8f9843a9cd343dc89083f71ddd1cf62b385650e721cf47cb80970506033406482b5031a0444a984e1b8aca15e48988e5d21ce011c1ea8e1b1dca047407b952f1445386ea968f969bc3159c7da80e51f7a37847818e1b07ee43dc17d830520b2523c7ab4e1b9dde0bec1828eab291e39e26f0ce6905f60c1470d948f1bc103962b285630836483c31980e507d93c0e2b38565298e545c7de8fc31fd20bec1828fcf291e3c0a7e1c2ad294e4594a4d4fbda2420bec1829063291e3d927dad13105f60c14835948f1ed93bee39c85670aca1cf47dc8fc31f5a3bec8c78fb507ee0fcc7438fbd1f2e025c14180cd056a06340df953186c24d3c18c812f05d93e5e1b1934d032a033277dc2fb060a3e5ca478efaaa43084c130859904760cb4855916f1c765484860552f8cd6502aa90c5652a423f74a95918f21720fdc762952d812e0a0c06482ab01e2540aa95d4c7241e54a676283f721715486156951b2a061ed407880f722ba3b1442880c9013242e2a84d50322c20b44a0b5503804e0f54a55c047293652ac038537d821e00bc064518f8e72106ca1f83eca09307fc0e14fafaa422dca744c7390e66165c38a8599209218e48c782992a46304c9be82410dee027c7d7840323f23a228c7d0490c721ce439985970e2a540c14d828f2a42090412695091f4637ac7408f7b0066025c8c75509aa1247e474555218c162ee2a81c6390b3215945b98241049a540c7ce8fa307ea100c7d095171d01540ea8a8597013e540c10a80331c7a375c17e8e10aa2f106c8e250498e721ccc2cb87152a424124a89d513059e5472a89c7332a3a1ccc44e9516a09354542cb85990af2430485590cd1e9654640168479073e1fd43fb91610ec2544c8248fa70b3e546c16285caa09354547a58597219a027ca8182fd2091548639c87330b2e1c54a909523049a16dca9488af240554a639c87330b2e1c54a919527813e541aa92c15b2551548e3998b7706ea22745795521a182166485595192a262d9aa8cc3d5079e546471d551f80a60f2204fc5670aca1ce4a84809f06c60c5c09982ecaa270934a89551d86e60dc444e8b5caa1f1ce439985970e2a543c609551ba936535471d804b2a3342cc20f9190aa1315942b19508aa2f0b441c28205141e0ddc4f45515807a0852a89c8af1c7554468f98b70aa1f0dd4a86c89d16354df644e937ca857011c3fa87fd0fee45843bc87612855542ea858299052e3b92a85cebf05364302a84c2b3046a004c141409f8e720d7c1b082b3013e0a0aa83c385113a4df4169820513d628541b78a22aa0b0b245f5537d96364df460955038ace158c18b944b002a0bc2a80d50105320a2c7f15501a1820a3c7ec52d183f64b4274cc1fb1d31221e1658886a53f07e494f478d85a61e32a50c581294151862bd9460a6c313dc9b053658e8a4d9296dc1f925b5152e1b5854aa9a307dca68534583fa4d12a5fc57f297d4b1e06d92c6a53b061c94e45498a661522a7ec29529f953de12f94f6a203059c88053638d464d8aa73c247288d4e3e1b7938ea5ef080c97b48838716220a428c20d10a14eae01994e6891312249d551558a7a4552a7fc63916e553f604585e104e153ee26c83eea9f300c40a854f78b121b1c2ea54f58b46169439f54ed8a4253b2a79c68d062153c62c68268a9df025c04982baa9db1134a7254eb8e9a180c9bd9336a9d300640078111037e031aa73c26523b953960c784eaa9c701b419a935ea9c315bc2b485d2a9bf016c1e34459802a059422c54dd8b560f22a6cc05703dd440611583289c9707fc06f81ee9c7f38fc725910107a64392725ce4b1c8138fea6c8e3ea9b709840424e3f9c9638faa6cd10121a1535e88183cf225d53562cf8222a2030f541e891009c97396c1e78e4aa4cf099493354d38cae0bba2a0c54101c607ba9b1c48126c5534627c925c91eb23d42bb50a3a1460ffc1fa90b4a147429c1fc90a2a99f17ec051852307dd53363148576a68b0b2c069934524b5532e06a8621082d532605084e107dd531e04b8284a34f06041b4874b03ee13e492e885710a6215444887e723961adc8d382fd03594c4629e93108c8b05fc0f48644a98b07dc0d6538b83fa4e2aa61c1f7035d))) (q (q (ReplayFast.packedGroup 6 0xfcc764559183fe1502ac7c2dd243d46560ad9589232a05ea9a9c6ab26a5535ea6b90e8ab13056cac4558d83ae226a937c15929e51d7e03887730ebd0db60fb836d24dd562e3a59586ab130eb434584a4ab0f07ec9b955858e9a1532ac1c15902ed49960f9926502ed56061d68f4eaaff076c20b48978b82225aabcc5c12af155f60248fcf282955ee34683390d6955e63a68e1b0a994da62a6885710a61f84410841726d22fd2456c8ad02ed420e8c1817a9d6705643a692a89d63420c75b8eb107ea3aca9acd359098d55de2d083beaaeb0ab44285573833206442305571865a2fa49c0834315162fb4a908bccaadf1d2cab6c17b23061ac2997d32f01f955ae8f98c0aaad305ac1944e939b823a4c1e98e96aacf495433e5369a6d22f3aab2c7330701558e3e0843eaac347cc21f48978e92225aaafc3d5142d557600a807eaab70b7c50a510b9cca43cc1e8910aaab33f9c6fe83d51fc1555e0fe854d22b3456407e545f8b42517aaaac18d05da0d8216dc2db0445554e3ee8312aaa31ccc1c25513822a544c08e41b38e6647aa0d8c1b1039e06ca357c6670e8a1e843d18891114e483438187250d5d54063c887dd27065402aa7c13d25a105f60be81d102f155360eb81acaa97143499b91cd03651abe31c86aeaa93199c09e8f4caa5b2d9c1688a048e7b54b4167873caa5b27a41688af296c354b45b08b73143e0b1c5e2454b8e8e152aaa3c3c901d20adaaa2d46300ba18c4a6e5543aa720b447cd554189421312a9fc4c7098a11f4259553d8322453aa9dcc430586296aa9cd539067e0ccc4e9553994760cc44f25537941a0b445db5435867e2eda7cdcf9b067e0ccc55a4f9b98b20cc45764de99f3638a41208de89f37093411f8f9a85b750d416d43a389160e8aa9ac099019154ce02784b2aa5b54b416882c5059e27faa98c261115d0b06a988b99058230b2a98c2c5059e2df2a97c60b191d518e02e8234a30b1a348c292da8f63167ca4d87b10b953f0e39c87331f85399e33394630a993946333935c9c8f394473383cf1c8d54b6a968a0b058228b2a96c2c3059a2e0aa95c05b095e0f2aa94cb99059a292aa93cb332a4307eca90552382b24c02a90c68d02b21d2c2a688572a3b1e543f088912a3952ae01294aaaa3b53cc0bb82fd0d61546e31c90e6aa333db431c8f6aaa27081c21a550f8e86199c35848b38d1a0564459550b80a2013c19555098e96541e0fd854caa0312e46014b6196c20b241698a10863b0d2c18e81eea98f099c3d654a7950a0b24539543f82b24aa28b2d16504454f7e3db880723314c869908222a6d7180c5f74b6193fa0b2c5b0532f87fa1052990c7b50faa0b52982c48b254d4be620f805d07914a4e4e782cb1509483e5de82cb14251fee00687fa9f6b3ed450b520396ce0b4c50b480d901a15328c7c74b1dd945be4e782d314e544c619c834116c542ee09e90ada4a21532835d3211441418e0bb81d703513fa619f8a969fbb07b408a4fd787a60f5486a4fcfa43601c27e1c5250e253f0625d843c9f7b08141c34fb585962f027cbca2110c70b2c5e346dd8dba218a77dcbc90596288a072c1f3265d025e1269202810f1ccc0728087012e0e02776d4870a993af60b58eab844e0ca204bc597012d395e0a08b148e7b0b4c4f5463b891a131a109c68d0d69027e8f98385040a10fa04bc7390e661c542b385650b1a027c109829b05320a3c76180971fb5084e39c87330e2a027c19682132a1e18ec39e86f705f60d248f983850686305454d8c0f03e22f6c0ac93df29e51cf631d809f0e661cf41a491f3070a0d0c60a8a9b181e07c45ed936b0f0348d42a6473d813e09842c68e6704261ccc1c2889d040a032c77680f71cad084e04f821304c209542c68733219638e41a4838503c6081439e8c130cce304239ed0bf0c06288c16580f717923b0c15b85650e7a531a04fc58d013e0a6c14c91f91d8518f63018b76813f16343998385040a1e04a919507013e08540198e890dee18f46094e899f8208fc73347818e662274a8a858d1e921e0458d813d152d1e063998385040a180c31ecb7705a6288a043c7330b2e021c1c04097812e531c39c8733070a22741a181df040a031494983608b931d2431e408781ca172404387808c7b1a3431e86b51c67224443f40878e721ccc38a858d042638cc14b828b1dd63f9c1c2889d040a021a719c58d04c2399410982550e660e1444e82051c66021c77580f71446395e1ba89ea9c67078c0ef8fbf0e720adc7f38363055a2efc1b58bc88f031ce4399871501ca1724a8980e50f02172270dc859110218f23d6c6d10bb51e0639c87330e2a1634a9187811f7e08fc4578e648f03548c39995268b93163486440e58e6603941c0442796e62dd42e08b6681cb1e04744842705320a6c2b287390b320954130821301ca17248c7873d0cc73af41fa8eb88b93542c7cb80970192033414180e103fe046a072c28f05320a6c2b285c91c3603941fa8ebd298e3f5a2e4cfd5298e3ae2213c6391296253411d85650af21ce439985990b2e0954130950f0e2a304c30085c91c66198ca1f918f07da1eb4318842725f1198e2bc8639129a252c39c87330e2a304c30085c91c66039472b45c9a15a3e7433186670b3e1722719c60107ea3e8471990bb0b3e0f54331930528c1395e2b285790f5a) (ReplayFast.packedGroup 6 0x7e460895dd10a6208420b83ab2c1e2fac03495c4874347cc1d04945865a1f021d0c045152e021c0228a1f181607f43188bfd17e60354315861f17d610f403486170742140c1ce8547265e439a44bd24f02e90ece0b583b3287920e61049378808b47cc02247f1a7363f0a3ecc8392b111ade44886b70cc24d72227c1410cd257921d9c65d06550b960ac81fb066242ea032c22705ca05aca8f832b00ca50f2172c0e1044e47dc10e8115001a078495282e506550ec633086b085c352ac10940d785ba0d82032c3990cba15da022d60b047618ac3178631010e187c39d8be7008a0ec454a8bf117aa252429c837b02b201949c09379143a07c40f0820100d20354a658b19219e12cc227845517f6301c09f8183292d019654a8bd502b225144a382ab181a57042e08749112e084c44a888f0f321fc440787dd25b653cc16a87d122c2517c170841707b2019406b43b1ac160ecc1d843b58662284a1d8c4c50c5e021c022874d2c162f9c399823b0c5618c4155861f0e76128c19683b5151a2a6454385c10d1a084c7768895111e074c0e881fd101e1f7420b831307620ebc99044a3870e0784a6584b30732131c2278576876b174c5f3832d076a47ac510952114250ed619680f100d210f4acb85c129b6396a022c0452c160ece39995d6808b2fa45e786312c162f9c399823b0556187c299874d008a301454c8bf517b2056c0fd837b0d22153442b885310761f8443284a3094a11041da83b30fb228849908fbd065a4e0a3ecc5330e72187c06a93290ed20f7426a817f09de3022022c74d179e18c4b058be70e6608ec315862f0556021c30f8a9301e23ef416a832d0fa21f648b08777008a2a3454396131522580c33086670d6e2a6c42b92552b0a07dc531404583f6446c95490ad004a01c40228049008e4da2549c74d179e18c4b058be717a614cc39c861f151a2a1c4e78a9106f6058434681fd01aa1534994885710a60f7441d88650ed2128c26a817f088213bc5494bd3979e1ccc1c0960b17ce1ccc19695210e9a07ec88d90ad0a9a215c4488bd326ba0c14ade4be786864c34113917e979f18c4b05862b0c5e021c39d8ebd179e4e049bc81f103c20804a658be90e9a2f9aa65c3c9001608725f3c53309660e642a68be515162f3450b8b1110a615dc1bd815901aa11543b4818317cd2f3e5f68be92b2a1cecb058ebd0e6618c454595710e9207ec2a6885710a622444108bcf29960ce497fd58721b64bfc10954cb979e0cb4a904bcf9426532c5e7559597d21284155960b04764f7c3a4873b1d7a56545455571aae23ef2b09c8e70aed25264a485769d7b0d0c75e561183720332ae1c02f01051ade34881610e721cec41d87e10d6d50be0fd95dd2b86215a41cc68b107250bab07d43d0732113c765560d889e131ab05c087042d58262e085c716e5581e72b8a8f0286298a35bc4a32626110416e865e8d671adc38f86b2ac0b021c30b506ba0d63042867c8231801392672490fb07aa433ab00c7472c01580e3a5868d0d622254447885b101e1f742a681d303a2105ca2f8312ac0314242a255ff8cd2199c5d255fd8e96199c2a2885710aa224444486b10e4a4832afdc09b050531f6648866918f957e69988310abef13bc0f384b2abeb050457f55f382b2538aaf8c1fb02b24942411c16110451e9637f87a503594bf697e93a0ab57199cad54823875a1a44411447b8a1e0e740a0866b08f605da929c4c524a6131aaf7c1592bdb1d1c9545091a13242441e79084abd711fc25955e98e8614240fd95e7a63e1c94a335253889a50f241bd28524a51e4e2cc859721ed1036287839d081911ee23d88370f2546560349194abcb4ffc35855e1867e07eca9095e113dd578e19683430d621a344e955e18166577e285958ca4cb4c241b8813d03b2076c93255c9827a5722984c1f9015a04f498455dd8e961532aedc0af162157668f98a94abaf0d241c040ef8032005407755d5865a0e02950c1d7254206aa928d2510a8d552e09e81f906ea552c07b95ceab1b04f419f874b2b1a42b2ae9c1f9027a02bcae455d182d60caaae7c13d06ea4cdc286885710aa1e548e5817503ae5312ae6c4ef08fa14c2997c85310b220848ab932eab930dd4aa5537b8e96199c9bd54a7a94e0b3c1628a74a2df57248b755cb9542172454e537b8a1a4cdc1ba937aab930b3c16889ccab6f56dc58355c797720b3452e4b4f827a05045a74e57827a395aae2cbd721b63042ae1c1590f2a22440bd824d04255706606833917a952aea5590acab7f1d2ca908b3306e256eaaded521142656ec44e8b0eab7707ec2a68855239604f485692d103ae03dc0d45237a46e4972a9dd53b18215696ad28c0aab730d1436955b796360b344fb55b594120b445b855b383f607e45045537a0d60b3ca9b55b18e962edaad7c049276656b6a518070ab571bf439286b0ab532edc1668a5aab4f0d0c1c055a594aa0b0c61e55a38cce1c0aad0c74b2a9d17262e085c8aa5b372477183d51d91480e90182cf2a59567e09e8176810f164c043559d8e661cec1a486d29f2f3e5c16282d1145d483e90782c505a228927dacfb5058a0b44513559bab360b441658bc2ab3728ac1628a1ca7bf4f7ca2f4eb39d662f62433c6d710cd566692a8618ab2f28846068bd900d23acaacad5871799208e4118416ab27)) (q (ReplayFast.packedGroup 6 0xa0a935c2df26253026604854ca4cb06d4066516f83be4bea1d7c1b3075d3e5e096814a996707ec19f8e3289ab0ce426a45bb8e86142492e43af808a16ec1d782c3058a278a1d7c3af0b76274402282d115512b3e3b793a08b7716ec1d7953b23e62b3a56fc13d03e61d0c33390ba959f2b7c0228acf058616ec1d792d92b4a1d2c92a89f703e62d8404387332b4e4bfa56fcadf0b760ebc39991eb2b492b7e56f8acf0b7632ca719c6670e96579a659c73323d601141618733113a27da56fcacf03662b7a651c0a71e052b7e02282c30b761d2c0fd8a5d067e252a567c5bb075e30f456792550b760ebc56f8b2898b3142c9354adf867e01143a58371027a142c4a64acf867e16ec1d78733159e22745944acf987a301462248fd84020d0c1c348fb9c661aca2ddc3af0e6647ac7cb85bb23e6566a2ddcb610e6616ea411c85503ae472c0d547f182b61a2c36ec33f089d179604387208b7f1a2c0ad93ff0d69105e19c85c8875f1ccc8f58417075e16fc8f98ae68b7f105c1d7804505a247cc4f04417875e105c2df91f3197116fe39991eb008a0b4420b83af23e6295a20bd37f23e60ebc20b8b57008a0cfc0d98c8714aa01a4056926489ab1d0c0f9813f0947199485d44178e6647ac399889d075e128c8f9804505a228dc19c8416894701141678be723e656d220bc749008a0b440438a3713ea07cc09e90bb0cc2199c3f88a58875f1ccc8f58c59008a0ebc57682d113c90ebe318854318b2021c299862b0c5e0114399861f0e761d2c65188ff13c62b2447e8acf11f63b2c16681fd01aa191c53f854d26522f9c42b885310be2ad43f0889110420dec3468823082e219456f83ab075e17942519369065a055c10994f30d621e9c2df82df0cce135436e4ca38e9618c42a18c59010e18ac31780450e66187c39d82d122de275c5f385c113a61a3426284a3065a1724776860503ee4a9262cd32125ca150c39991eb0c62328c64680870c5618bc02287330c3e1cecad48a5b17ce01a406a8c59104632cc251832d113a4c245ad5369ac1a12ca972c73323d64c849b48be7008a0b4439992e514754da6022873323d61e92990c1b3008a1ccc990960b17ce550ca908a39113a56fa990c04505a2582c5f381fb2bba1d2ca9c9521264228f492a95e085c307ecaee885711221d2c0ac937305c2436a8a6d14d1d154cbe3a682e4a6432154444885711220dcc30295aaa5ff28e419c813d25fe42ea75ec3391d794bfe33086670fe2297297cc1590d1a5472972c74d05ca22744fc52a593ce49544e55293abba1a2ca43520f91920ce445f519589e2127a88dc8c305a224d239ec73d2b6d1e96a9b95a885b3571c16782d1141d05e61a28380808b1e948ca9381232a0b645f58179152e01145e287a50e662dcc7de832d068a2f5c0ac8221097612dc6058c0329c64cc49c1417985b22a5c5fe817923291c7e2d592f882f3011416c8bc50f4a1ccc7de9381065a0d145b98bd7044205040ac871f18162fac036950102f11c7e0ac814103f605dc3c887950fba215c189871f223546563d280450e66575c5b0517ba2f6084a8bfc7110c35446e919950ca19f15b42b886328f4b47cc3d250bb82b21a34af24167864e0c940b382348f4b06cc3d24bf58e8e2fd25e9c747027a2f4a7e1c1ed02353af60fd95dd246a3af23d2c7a505b230427dac36902e51e963d282d918151e963d295649d7b1d2c97f47a5a6fe1e9475e4efb83be0e1275ec2d9152d1e9616c8b1b065a1d2c09e87a50686142c0fd925d10ae21543ca91cb02fa05dc0eb8159035603dc50947a5808a2d82289c5130f4930163a18c0498130b7c42b88530fc21f9c9d182ad06a530160fb894a8f9706041b487ca97eb07ec0a0850529052fce927925c85b306cc16c4bd38a1a25325e7c03702952a4e2f58614952348d435947f18e721ccc3f8494b86ea252a4a6c1f324ba215c42a8795239655340bb494b8a1a199caf3494783f604f40d681d724a1251679a854f1e6120f62d185d28fe31c54390c5eb0c2d1ade1a18fbc85b301143998b612bae01147cb86b7008a2d84949861f0f820cb41a1920f0e420b6492a8efb1f6a180c2e4472196c21f0409e81f30686483c0ac832d0e9205dc3cc8895042617047da46b7808a3e5c3998b612526566c2ddc4132b4e483a209c3392a410e8631694cc85b32c3416589ea80cb0b2c50a4045810e0aacb05823b008a0e8407882d90fa21f4c8b08721270201921f0c4bb181501964a78ecb0c8e18c45f9862b0c3e30440328c0b17d6185c3f88c130e8612d46018a97075a25344a589452b121f6441e85bf0b76209443083e10825019654b8c110e96253c76581fb00ca300c5f38bd706721adc42b95dc80cb07ec608874b129e3b2c318862b0c5e0aac39d80648e43582c1d093810986011454b80452c1608ec15583a101e20b643e89161010e253c765862b0c5e18c439d956b18220aac0fd874b00cb01945eb937321b60ce4346949b1dd90e8602280872c160e8454b87211816251c25d8c10928f1c846058a1f0c622fcc4a284b51806251c5f54a8d89aa10524a3c1f923291c8650f81f90c622fcc30f8947096e300c0ad8beb01aa0eb43908417094a208438f92e4928f287c0fc894f1d9630443a595dd10ae251c6018be717ae0ce435b49478c622fcc50f80d50c3e) (q (ReplayFast.packedGroup 6 0x3d6e7ad8f6a901f203c97f562b8ada174ab14c62310c9589e2e086b4ac4b15b4984562381020134029842eac43014c040561f8bee0fa2b0ec5ed0c29586e294871aa98b1d24a625619814e0aa2b0bc5d10b9e4722ad3c0490c7215ec126859d07a65062ac7c1230242414a94cc5a3281d3d6e7a983cf1eb518fe2e2863ea4df1d44ad34793867249ba1d9c6a307651a6e2c987928c4f189c94c44598d361162ab4c6a32ad1518e2d99462aa2f17cca8b48298a7220a2a33c74328cd54ce0299532aa8b563cac245ad8b5a5512b0ac41f29b932166438c8509f22d1a2acc2070ab1225e0fd8896abd7003c00a8082abc7161c30b55df8b2200d2aeec3f31da957562c98218a9071004807526181c2045206dc0db11593fee3a692609f0304747818fdd2905386e3a68e1b24b938067008ffb048e3e02ae5c5a32b8f16342eb55bb96c62dc453990db16e949460fd92509fef3fec7fb83d51c0144361ea83d1221956de2e385c515d949169229458aa070ab484e4f339e563cec2368f32a13b091ca815087a10e11e4237909ca10f423c2389086a867003ca19513ba01e44ec70455b58b46161c2eb5013a87a1312805ce0920520f548074e07a016382c70383cf1c09402e80983d307aa402aad4c629236a532a84cd0851c4e0f5484c55a78a4a1562acdce35217e0f5485240cf8846033a32ec65d2b8d44ee1e890189f8b3f1414a90069f930a4489d8fc8ab1f1d34a3c554f898e57ac262553b827e07cca93c33921753f8e77290c105223f8aa62d5850b8251e29d0c5c10c854cbe0c184f929894a8625984c4861f1a3418752638e9a498a930d2610a8d420e263845109893b1e13a934c8fdf4cdc3f792b49ccf1a341998c598e96399a625c66718131d2c3c094c096af17cc20d83e895cf53cc0eb8356959f147c389488d83fa2b3a09acec7026a2234202840121bd2b3e0578c5894db0b7c0ee87ed271d28ee455943c9467012c11240e58e662274072494b80d205f24a3c0691047056c841935c8fd3123c26340e58e66569c0724729867e2f4a1d8c13d02b20ce416f81811f6a49bc39487e90fbd07c630193a083672b3c95a40e5a3e61cccaea882303e206cc39983b115ce0e140fc81df01c90ec641181f1128e1ccc1c281df03fa1d2c1d7873907620a8c1b1894b155229b455a8a33157d252e2ff861f0596572a1d8c1fd12960b2c5368ab50d1a1d2c2a68c0510ae0ec4577494b953a2994346874b0a9a301442b8aad076322441d895a4928f07c44118733070a077c3a583af0e72251c15183632a42553c165952718960da4add494783fa577442b87950e725484aa782cb2a4e04f4602817d02ee316c07b878909e24a82411c73307020cb441141f183661ccca9c8a3b03e22b9c4fa838503e6077c99741f18e6606cc1d7953914760e140ef81f10e961ce44a389d3139627444a582a306c62754519c18106d230224a5c733070a07c41c081b30e961534602885713ce2244ad286612bc5251e399838503be07c439c95dd10aa472c4a582a306c654844f78a3306d2142c4a3494b8e660e140f895dd10aa472c42b87db0f2a077c39c952113de04f44a581772b4a1e240eb866109e25314183836905ba487c5194a3b836628ea072cae701ca0b2ca9d8b5681cb2c9c07295b6aa7754ec072c0af01c9553e3a595df164203dcaa7532f946e05644fa813d2b5205dc3c887dd24de0b7416f921f1481208e0d9959b147656d4411932f015e2d6a635c37518d51c8e1d5943c81cb58545ab8c57027a056407281770e461e447da87dd18d2563c93756158e920b2c5938c1b01cb056409e87390e6642ec0bb86610f221c5c3ee84f124de0bec0725613911e543ab08c5eb0c25583e0fe95dcac1b1ce439982a70e29577ea9081fd2bbe2c82b05c60326f5252e0fd874b1296548451e56038c2215daafbc8890df5208e39983810686150c9978b5b027a142c0fd8547104649428acd15924b94a4e3a59292abcf50845e755e18cce1acaae3c13708c1571628d8712a20743a488183d11cbd55de0259576ab830ab49ef55bf805e01faadec1fd231d4cbe1658c3f16564cbc60f405f8786017a831c1f3027a418aa9dd53b059656de5938c1b15be3102adacc3f059632e2aabcc8d059630ba955c74b00d24aac0ed9556ab5329644f08a3715be27d2ad2c7390e661c5251dd59b14b627e452b932f1475566e5768aab05962792573caa715ce0b2c4f04aa193ae2b241658aa0ab2f0dac59b5595870e078419453d580164f524fdc1a713f555fe0e4848f038555e639c873b2bed50561e79414aae3152c560556f88023b62ab2d2d90c25553624f84c6a5fb143497e553d8b1e184aa9dcb5719762b7c62b40a584f60292a9bc1952a792036130825706510f6640683d8aa53180cabc551d83f655baa86c12d029954068608639217d538e1fb8f56a6c3180c9b054cd8c06478aa65c0e3085552ae2ce9460a92f0cfc60245f58bea0a1aa41c54108694ffe0ff80c1022941fe2d583c49fbb07847ee503d85f2410a794d07f1e520bf481e53a38cd2199c56e53838e721ccc33887149f8707847e1483d8b0e20f29b9c5f307d94da62e08e63220e0f4487653218ca647ea989c095012607ba901d2032a514c2602b83c8a5ff1a2c1d6957f09494bee04a9610a5cb4b6430d52a58bea) (ReplayFast.packedGroup 6 0x2aec0c0836929851f1e32096a08f1b1f1c56d88a515ae08249bc8a7b03a2276c3208a6b015a07d4303878c914b07444ed864114d6142c451c37125291e363c68ac48f93090c12386b48f8f1c0c3b7d1f315ad1c0e3528543098d0c4e372878886131904535818123e62b5c0e8888d13b50746102837f03a20c2454792d915ba1abc56d864114d60d0c558837515ce2aec1898ad883a32b6453d81d115460b243578adb25b22b743208a6b27460dd433e900886130c240e8c20503a209ac070955105750c2696c864114d60dc45518ad9058a1abc56d867d274640220f8c74503e107461848aa325b22b740e882050c8229ac56c91c106fe2b6c1a1867d0cce29ec1ba82c920110c2696c8add06120744102864114d62f9c8e08a7b06ea2b6c33e86670ede2aec94690cb151d0a7e8f984c683a3074496c8adc83a308143208a6b15b20744547829f06de0e1455d875706250a7e14f86af8eae47aa14fcad903a22a3c14f83090e8a0c4c0f88aba862747cc56b8adb0c8229ac1898853266d0c4e8f98ad70a664a345518623040a0e14558868d0e8a1bc41bd864110ca1b5c56a8531227d0a7e3208a6b114e216c8f9933715ad07461848ad90e8a2ac4102864114d623cc14483770c0a0a7c16782c514f62a8c9c080e115b60ebc346833325da199c15e8abb043e1abc38188a30fc20c4c0e881d715a606bca9b8ca28613190428a8a6a853f2ac456c86050c8229ac1bb8205053e1f1c3e487db114a0c24754c75707090c2656d860506ee1bc41998667061219f49b2903b03464eec75456a3808e51ee2bf83d528152b4e0ab816115a607ba320c64115b649863ab889ca19b158c2b686808c83190454786a524aa2b7433e866706e62b6430286192199432e80482cf15b119068f9820124aa2b7432089db23d603041bf90cb06862ac49768abb031a450c0e1812b041e0542865c20115b219044ed90cb15460dfc8f5925514f60b2406086a515ba19f4333834b20120dac55d818d2286070c171803d02a1432e100837f23d61ccc0608ad90d4a495456e80e124c24a3415e867d0cce2aec12d836b14f6176c2e190ca8c832b64352925515ba19049468abb28f629ec169867d0cce0dac804547b97ce2ac4976c36b15cd190656b889d0e5e08041bf8ad90d4a495456e8aa306fa188c165947b068619f43338ab120121a341b5864115764bb4157547b95b22a8c165862315ae495456e8a7b0b861424a3d56798eae59e2569c53f15a55a862858a6aa6cf0b2c31190878e9a51e403b42218e860882799d0871e6508861109366ad3f0e4cb4c9552ad3b4394201912cad3717bc1f751398b0615fc2c29138ad3315cc2b48612ad2f15ac2b285d2ad2b1a641935553a372153c09a5443a886088a776c019001a052a109c74b0b8e0cdc11082131dda223c0e89552abab0a8caea5693841a022c3ad569181ee569a837c6c7098d112609184710c921122790d06f1e4e11b4790506f88f211bc837568f8b224f028b2d16504e115762ae87bd04e1584e53f813d160d2b9e19982df0d1a1b64b0987dd0fce2b9ab46d46301da4e7298fc50d03ee4c7ab45c18f040614740e3568983c20e1ab43c14103f605da0cbc1ff018207220c9c197032559160179644ad0b1b1cb41c5a70ba55a06102837eacff0cfc56f47558eaa1d4433e567d968a04f45634425885210943dc567b891a329ab3cc345116d59de327865129c91bbe0cc86ef06c159d66d7846f1b0559ce2c48678ace318b41e0842eacbb0e5c2c7965c8327064c00f442583d21094277518586724612b37c035023959b6214842b0e7659ae0f684b2acd307a427756678dc613ba94bc199252d1b9e37386eb0aed5996071842ea3cf16148f3566381420fba649c5390a6a14cc64f84b51925482e071920aacc314cc63c549f801a527ab2fd4611a7959762f78576812314e429a80910bce0f8ab2dc56b0c2d59666ad83011ad1595e1818d5aa97300cca5c5655894e365ab29c015029959460958150a453121c914564f890e50c28f3c46d073e479cb26c5350a6e1924222564b860a35a2b24c6f71ad1591e0e09246ac8b026400f43b78a7214dc1db5643a3ce590629a85370246111ab1fc75d276558f602483b88233081408c41858f7a023c13981850eb550263a98380a6930a8c9a452ef804601c2942c59f008e1fd4a049161267d21f6020859904391296ac292ef0949183637b85810c191f36939856325091cb634c873e8c831d3429987cf23a21f3442d887d0e5a496c3798640a8af028ca2b539d80ba4e72b1dc6970da5576e05895daa73b16cc1e445d98ad615942ec530b8cae0baa63ec181256a4c2c9ce4c7b98fa19ac3338c7a934f269c4d486691391269e3358667134d195632c86550e7d58e613181548edf1d0c36c92b50ede1bfa904c6d124111936327864d0e7d58de2cb8680a63b1d1c282866b0db24c742a246938d2a1a4c2bb56038c1e580ab1ac7571f794cf63e084c48e2707e499e40778e9a4e1203ac74f0e25000603b800100e958ce2f783f0ac630f1483f962f8b5e1cfab16d4f50ba557fe3ac889c974757fc5d153a1a4f20af4318907ea26b007c920805105792e8e5d1866b177523ee2e088fb25fd015e02b83c6a267447c89a84cb22654bfe3a493a0901f18843a485c10c8621fc442883b101d))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c709825726a910de20180d920a2101482a854f07fa413c366809d0142004c6a8841914f610dc1e38f930eca12bc02381ef0226384a3dfc40301b209743b2904d08c63faa3b2c40301b241441fe904f0d9a028c7e6825d14f63e4c3d98fea8d9b03642018feb0eca3e4c1fe904f080a41542ea825d20a214fc7e685fb22e2532420e86cc8a7f090431c829b0a7e1efc3e982d68f67090429f82ad0f7e1ecca6a476584ba0ff420180d9209e414453d904d1fd6118c70986b984ae154e019949488c7008cb48425d81b2100c1fe904f20a2118c7c9840520aa415c35c85a904b2097400980a3046a572c15d425d8806036482b84631f260ff4827905104b2101482a86b91aa2029c12e80510eca04542a98a6b0bb645d42eac5f709be0fba12ec40301b2415c2318f9307fa413c8288a7b04b2101482a86b90b5235440538235046e29bc26c84df09c21d94a1e8ab104ba07bc2a98a6b0b1a1afc2ea4ab1872e3544558811303de00cc0b14ab1822a3f742a99695098929ee20c939c94df515c90a83ea914b15942eb476588060364202905527d6414235cc41d273e01542d480e104b208d2231c0d908061ae478d802920a2101482a83fd209e082c231809d083a21141f6917109b215ac7e6958f20a64c240458391209a012c3b287c31561118e20180d9043e29bc2318fcd07fa413c20290550bf6515c26f94c90d9b45a453d44638116100c06c905107fa413c537841b081e2294826804b0b420e3410586b91e3600a482b8d51080a41547f5853f055a1f0c3df88070eca1ecc1df811f2b1e517c25084d9047608f423185db207e1b3432a4a6f8806036482888a5209a10e41fe904f22e23f34045804b071a082c35c8f1b0052415c6a8840520aa029c7f595130a7e0ab413287c30f7e176c3b287b32b1e517c26c823d16ae587c35f903e914b0364201905720a23544202905507fa413c20c92170026016c1f584e103de154c53746b98806036482b88a50d71211604e841d07d51ae642286b8956314fc7f5484581b2100c82884050a9e415235cc0d908063e4c8288d51080a41541fe904f0d72137c5359175108929ee1b093e894df100c06c843520a129ae20d8434947715b42b385d28d731ae4422c845098d1ae6202840301b24154422852b0bfe1d3c51d87370d721c5251dc40301b20ff4827840520aa3544422905116ae14ac3a78a3b20a60e44a2b8fcd0bc2022c14a852d033a082c1cb873f0bee1c1cb0f83ef20b6106400985810c924134b0b85a1087e1ebc07892190ef6384c01180b494771954a1848a5880603644239056910f137cb0f48478b520964ae3484588060364202848f20a92096a1d841922be002c00693e107911f8620c83c88f97122c9de47c78ca2136423047358d16589a380c1f5015e221a37fc3752b45193651d918c8c8b15942b886808a7f0ab4a7e453d8b0e184a1aac2ad29350c7626c8488862b15c423040d7862a2bb406b89e505a22a6492a928d14de2b048f9922f03020da4574850b24e10c5696c80d6859f079432641d38a7e4b2206bd1f301ae2bc4b008ae881af0d544f281d301c20af410291f315d22bc442b885310aa1f843f38889062a29bc06b82cf15324a3c8f593ff15820dfc39a836b0c8a096c18e42cf95e21d1c1b9860b0a121c0206bc6d50db22b04763818d1532035c167431590aa222442987e710ae1f840e9835513ca038415d826b15e247cc57487470a1a4ad41ba8ac1251a2a6430593350e022b8c0cc86ff059f074c07082bd043e081439286d715c614f40f78157062a2adc9868a81059e2bb237fcaf103a60d544f280e1057609ac42987e7256a2b049468a9906ea47cc574850d10aa472c37f80b303611bfe42a888905fa4d94576435595e247cc574874703fa0d549468ac10db21f1c42988550fce472c44487cb14de14341b78181271e06b417e86fe8f974a3456086d903a63a6c576832d05a60dac5408be7156e0c3616f830c8f8f2bc48f98ae915da0d5e284925a86ab2a641688aec861b215c42987e10fce0d5c1aa81d704d60c3410f82b88f1b195c178462b8a221f2a26bc5670c250d4e2c7861683a7074c8f98ae883a7074c578850903a62bc41a98aed0e9a1ccc30f84d71ff649742ff860510b22a648ab81d315e20d4c3188ad10e6622748f58a6f13ca1e34b0c92ea89af07dc44e8a6e83a70d4c576861f108a074c2ff8ffb03fa4b644f241d38f8e29bc422835315da18c4568874d0c561ccc30f91bd15c60fa41ef81d315824d0c54c86072045074e1ef86db030e4a7426b884703a6209420a48458f8e29bc39c8733120213c438c87170b1e4e6c7658adb2cee13cc57147c78a161f1c54c81f706a62bb430f86071ff51f1e57681f70e9a142c92e885523960d4c30f8ffb0bfe24049468ac12b4a4e6c3e58ada86a7150c3e38af106a649542858a6e8f8f4dfc53783af251a55c23c6c26b04ea1fbc560476f84d60d521a9cae906a649545374353875e2bb496c89e5251a2b040c08369245e49c2082c18106a503fe07f81d3020919061bd81590f4d135e92e884509ad07460e88ad886131d5caeb41d18ede1e34547864114d607444ed81f50e9a1f1c45291ed014e4afc551928d1576190453583690e9a0c22452c1d113b61e34547864114d607d43e391ed268a215455191cb251a) (ReplayFast.packedGroup 6 0x12cc469476d8e9a13c40c388c103ee2654467925d10b6188429c839507321db44658379101e21a4346868b11872324a1e88d2901f0e5c1cc86d50db21b6c46e88d50ea63bec277436d81660db23b6c18711824a344628399072e4a5c46a81830e9a13c40fb925d10aa472c27883710b9302cca614187932a233c29c84f10aea00740c388c906f6498446d874b0d1a2364310876d10a6219436a85c92aaa232a3b6c74b0a8917261cb83990daa1b6ca2888d4830f08040c391c111b5061e1ca8399287a234c345874b17ce230c19e88d90b86521c2a24081830e0202279d1f3098902064ca88cf11b2188429c801700220e54466808111b653843a485c109e6234437984b511a622fc03f85c9101e0eb43ec8e4d17ce092446146f3919a005c1c98011072a10f4302c07f1c7d13ce46c88cd0b82233c3108539072a0e6427983ad11a650f42e4c8c90d1a0dec46685c10e92005c1c98011072a0e5c1cc920f117e01fc2e4957b02b24da444787dd10ca53cc36a86f305ba139c46e89a311aa1b6c46544f387260e541cc910721a6119c8824081919a23644ca88cf0ad215bc1ca808109e6082425c937911a6489c45f88c30bae0eb403685c51c9913ce46888cd11ae10f4302850709e623044a088d48c0b0e4c1ca839921c6448c87f83cf08da449c837912a8103265446788cd072a0e5c1cc84b711a60eb404088c11f824c3c87f90f921fa235c265850d11aa517446e4081932a005c2b483930ade00441ca820109764de421e80810bae38fa0c3c76d24aa061a215c42b13821d344e2442b8e921d2c4df42d9a5da23aa0c3c18704024de474d842b07260e642ba85690cf6127c1c28733059a0b6415093e322920af216cd3e305710b362b480110439061e4a08995072a0e64166889d251a47cc3a087310eae0b644948935127224b4493892f126e14e406a862127161b5c1bc818703fa214c42d88690ed21a2c0ab84b312550b664a083972d3210ec16c86051372266c9c489be8c0b0b4c301902a85b30e5c4ce89bd2712270a166c5690ae618541668951138e0b6430388f2859b25043028393072e3ed44a782cd216a3a727dac9410c0a15a42b9861505a6180c479c393072e408c81983f3202918162b485730c2a0e5c1cc8935127224b4491911b0c0a408c81784cb20650e0e10083829167271c4c2899d137a272448189750c421d241bc81870a72035436d81f9116510ae92a819d085647cc4a0899507260e5cb4c843b11e644a48718f0787ea443a3b6c01b0022031c3b64ec192c623b44c18adf13093986486943d122d244e39783848edb1db44ca8393072e5a644d491f30876244c0578ed52b263b824d4c397073251724d2c2df1242007400889030296056409e83311f6a3c1a489c3971226246c9c4891893471d4c77d921e8a27050c33585129343132c730499f83fa040c8ab885900ed26563188395072e03b4218495984ca495a4a0c18f263123ce28784fb137910ae48a8941134610ac47981f911a21e7e3ac91ea885710ac4ac879f25b223423cfc94113464cd40bf818d12f20de40c789a10a6a10ac0e581e922821e7c4cf88f28f3f04ec3cf87950f820cb40bb88f292b35a643b6494188564cd40c789a1031a25e492a89a906d63b023b6c393072e04d2215d33503d247cc4d1818f13420e541cb876d08564e244ca476d934a4cd40f4894111a247cc4d1818d12f2063c4d08395072e10ec3b68958928347cc4d19335031e26840c68569003615cc06089a51282185c142860709ea431c7f2828b206545061ca839701a603548a0499f872a0e640ac815b133d4d0e8a1889ca16b006c00880c89d830e4c1cb84f71d82429c1fb90b4933f25a4a1e899ea28326544acd14112b14cd600e801102a208040e34ffb8c063fea993d153262d4c36b4682baa5931cfc2719270a57f1c3c384873e83670dbc0d95295840a4702513c2c9144d4a3e20c945895e32bc45db52718caa1182835d06b176149a65cc82cb16f948be23284c6a433152c5a342138d1a084a052c19501490f663a685c107b146f657d854b171913b6276852ea2d314340fb91e2a27f044c1c245af8b5e1a5c9e650cb80a600cc041506b94120b2c5c050558bd617b439f505382b20ce49af504fa5b2186281fca7505962732562cac5070940ee2b194028f4b1e9483543878e620e1a7e6cecb0aee17c415d4fc98e5e197a7c9c5eb0be249d2339d31726e619ca78dc56527e93b1e0f18733057519ce8b882b88cdf19bc33985769973078c15d4c69aa36439262bccb918ae32ec9768c689aa30cc460f4ca3a62e45c2578cb8505962832571c69715bb1a8c1a54adb8ea6512256cc2a1050509c614782ad0bc25354002827095af55d47ef4ad584c24ea2569d69d1dc52b4615e808715250a062f8828084f315c413c4ac583c60af2560c6512cb92aee15094a4956f095c9164281a9320a0404d82bc95631c44a9e4a6b81c20af244cc03300fd1f4e06a9269264e01da3e3d58510ae202c9ad47bf9d1622647e4406b8f7e01ac4fe806d139d01ae035806914e51efe5b38a1700ce2a2a3d9c6a32ba11d9626c865c84f309e476b46cda7ba4eca242d5db142d10de24287c684bb100c06c83fd209e097436680a31f9a10dc3df8e1326aa3fac3d982571f2510de06c8403086e4134366804b0092)) (q (ReplayFast.packedGroup 6 0x2b7ca00896f096a25aa463d1f3138121a679d87c10cce270241fc39707320cb441f89010f823a6c4e0891f0e8e07ec1ba850d027a497442a91cb265e2494434483f865a199c19f87c111f23a6c46f8375263e1b64366c6d70d990316062808111d20cfc4af40c5924e020447486670e860e541cb8955122a257425a895b02b64d7444a883f0f3256243898957018a231a48ac08111d2150c26284a12a422452493c08112bd23461ca839729962344493493f8aea15a42b9856f072a0e64345868d11ea50f4475493d86760cf448045bb83f616ea49dc5c5236d24e61699200926f14844a04411872a0e64345868d0821105e4df89c1131a23244e188f9072a0e643018417098a50f44b749358e8a1d0c4e2492f8a6e14d44d5492d8b824612394c37d0e5124ae2ba85690ae60e4c2b78395073223d44d888d3135e26ac03485c113424da2494c393072a0e5c7244927872e5a7a462c0d501a62312366c39707321b32492c36f2475230e1ca8399118522ee1c488bb12f626bc3478914924751349cb491d8a861312142c3950732056c0ac8284922f1a341424915872a0e644a9943d12b5244648f890b12322474479837d0dae58a2487c395073224aca1e892491e70e541cc868b0d1a3982476c3950732500485d89ab287a25b2473d5f710a92376372871691a3006c0088527018d233e071843091970df4040895c9193188431188c5933226544ae48b3815e4d123efc8890fbd21a64c19297137507ae0f5873e901f06341ae47a38a6e14d4225472981022552289c7570701113e12c8236861b58fc3fa4187830e26da178c5a114650b6636987370e290a164ba943d1365061e1cb83992ccd058614382a8818b10cca654081810203140b0801d00220e541cc8205059a4a340a591f3070a0dfc3ab832d050a247c46f89211236061c33381fb287a302448b4285840a0e14399927504d615d42b487570cf61d048f9928d05b20a144e189c12a9223e216cc37506d22612142d28d050a26144c1872911d90a160fb85750ad219ec1c9839903021fbc4e48903050a04f48ca9236850b269c2ba85690cf64a341ca8399050a26144bc88ed0e86050c19f81f328023b04a1e897a850b15d400e928d05de203c14282d912050a160c081f3027a3c9c16f896912ea1b643a185128363472c99c4187921e2484976890c82c34b6404040c5810215a400882f10aea007400d85730ade0bb40629343050a4dfc93a40c581c247ac9ff8e9b0e66488c15e4081810203140b0844f0616061c2788995072e0e64aff81b1251a3a6c92a889d065a1cbc399875728a222cc3d189c51382260c633925b06d60c323d1d2ed11da54844bf41b18ad20044aff8995003615cc21d8617019206c23cece9b113a1d5c1a5444f8eda061c48e801b00220e5c3ce832d0692247c46f868d0e9207e40ac8413089e246c48a8525018e5a7a3cec187123a1f0448d874d0f82246c46f8159260224420b0c0c502c202020d8c393072e46e20b0c18709e205840d888df1d3615a4008821d04024a341c287572bfe23e40fe87a30f3a25c23d1c1fd24b62154444879d12ea258c4b986d906d648323cec32d0aea15a42b9856f072a0e64a1e88f51206312c48041b182c2495446f416182c206c43b6436da4aa247a0b0c161030e07e4278839507320db4a1e8be724aa245c482833f02b6019c0bd879510ae15248f9891a86db495448641b197ce24344b981ad84024de20b0c2cd0ad24a34278816100220bc20b0c90d12ea258c10095ff113a0dac1bf896f0eae0cb4afe8972818b02040c384f1132a0e541cc81f506da03149468161036221a4407896712c614e406a836b027a0de40c086d9035a1e743d18769114e055c0ad920d12d625cc34b84b290d315a4008897505e32f9c10d41b182c203149468187132a00742ba830b05e206740d8899d130a14e44d241b182b207d42788375027a0cc494580af036105860c3899502c203544784161818a061c0b088eb101f2f9c3b6c5690022086a0b0c9950eda4a340b0818111d91db629c88f082c34a341bd81f5120623b41b78a6d0aea15a42b9856f072a0e640ab816111ea12cc34b8ae7120103160c381f5132a15d42b485730ade031449f89510a7203543b68be7127647cc4a4933710be203c32088e6901f0e5c1cc81830302250c94b893c8edb061c06280af12461db4169894e8edb265449f89510aea15a42b9856f268e47cc4a446cd91ee4a5c47640c5830e02b40ce801b0022031427889950ad215cc30a923f17ce1b3416886071d4d1b3605683970732266c4e3897106ee1b344dc929723e626044df86d9268e45a414787ee8d9b0dec06a853903ea060c0d7879d0ed2056447f436d859a067400d8011018e0db404045c9872a0e640ac815b082325bca1e89ac86db1d4c1c281df251a47cc0c384f1132a0e4c1ca8397073210ec05791b91d7e3b4c6778ec91daa3b7c2ff87110e123b9c277864908da0db41b4897686db02bc0fa80d507be10444dc89b712fa23dc3a691591c36060474c86cc830f061c8f988d6830f23640c388c103ee265446784f10c421d3492e885510b6472c3b688db101e23141b688cb06e20e641cb929711aa060c27885c886db13c41b6480f8eae26544678539072a0e6494688cb06f2203c434868502f20e1446481e10d22) (ReplayFast.packedGroup 6 0x7ccae4476987a656ba394c50929d51bce145941c8db70ce496d46cd84024b5a35dc7470a9918ae9b8926a8c4f1ccc9744325895a0f2a191c32506461cc4b44460586ba077c489835e8b9318c49b94575894e49e22b9c18d101e0d8c32d872f11fa0bb22b7c6bb0d8a1cfa2b4c1c101324a42293c28f286d14066458b450a02320a274d01d204e0fcc80744d389de13a4371853089a305ac351953e899f133c71783d32151133e1e883cf1c7110ae2c2839e882f1d3420843898b8a01b46ef40118eda00441a4838887bf0f4c8404399869250221cbce23079e38a21cac3d107aa424a1c9c7390e2d0e26289801086f71a64194436d83f6549a008c011053d0c36196940885c31cdc38b42cd9d365a0406342859cd23b7487083fd1da1061e85190b921560fcc86340c5a39618aa040c369111900763a4892c80374ca41fe92ea8023006c0c38011137614d4480828511b607e4040895f06fa034c00e89c1096a26444d8806902b6271416581030f0e1e143ca876902f6060c1968383123d0076008828511b6007403b89c4803b004414288db003621648ab801d015e0db200ec011050a236c040895f01a624040fc80fd00d2264200bc13d265d00461ca8399071250f4186801d018a006c0c3839729c20b34b36801101e21d2c0c380172a12151427a88f6802f1d2c299818707260e541cb839910ae214c3ca80171c7e018417088f711d624fc47f88f106f6170431091252222134443242e1830e0e5c829896d12e20f7c4b3401790a6208442b88910e9623bc4b2898702b20ce434695872af6436c20887c9004a0b84ad7862680231d2c2998017072600441ca807f082e1bcc71f885303fa23bc4c7898b0e5225944c3882102b21a3431080d50ed22a344324417aa12583c45f441183f642b2166c30d05990f7ea84885310424e241ef927b091a44440ed935322290e26262830d8ae615bc062801b0ad215d429284b511ea26240c389ab135e53842e0830d24de0e2400b839300220e5c03f8433021e265c1ef91192ade43721c4c01b0a4a12d44c494e1061a49bc0c389ab07260e5c1c48433132e0f7c4948e5507a243721c4c39711a624ac0348e54861b005c1c98011072a081c2ab8604803b031400d8395073210444d6943d12de23e419c842b137e232400e891b061a1e6444a86b50b822632186c8f903e60e541cc943d12de0564acf401d92de061c4db8535119610442ba801d05da4af44bf86db05be21d43f28792859b10fc142d2d9003507769278548830f147c4d441618ea63ef206dc32d07050316062925500350316062801b01b600741c980110732052c46f849f0cc205848f988f882c326a447b81830e96534427c8857112253043a9893d0666239447586b7117e223405782ff1135036e250801b0a4a1312062c01b24aa004400e814b00361d4c96c80c502c204f446080db25ce020409e890b01a60df40ad833f0a6e0e4c1cc8187093e26a433089192982225442d81dd099e15220c3c74b010204f448580d306fa056c19f83970a3e2464a9092a918123a644868067060a134c482834320ed058696c80c5002200740a5815b067e14dc1c9839902ee1e543cc8857112a47cc0b08549298213c4330849e82c34b6406281611196235c46288ad02fe060c0c341618ea6036e8f8891a818b07cc0fc88c0803715d42b4867b018a27244818285067e02044b0837d059a26cc29b801b061a05844e185270a9e146449089bd027a23440c180db13390c3606289c912060b3448e401b92060b344d98081003a0e4c0088399093e052c100801a859b0cfc1ca8399287a12d44ba95211385006e4e38749126e26f419f801b111e1cd44c9401b92c2271c31187490a6a0b341be801b0ae6219436a86db130a484456c934c859b0e541cc868b122d05860fd81f31386149c49040c5818a0df42ba85690ae615bc41f8161120224fc3a1950f111e0b3447c84b511ea14dc1868865274a1b32186c62311fd0b3649f950f112a216c3a18c0511be24dc47b81d589ee15120b0c2cd107e03142ba85690cf611941c98395073221a445e87430cce07540fd8417126e058424f813b11da500427b925d221243c442b8795112205f4359830d110505860fd86670e860aac1448389072a0e64278848f1c664974b4c836b10ae224497c94c102c2230c45d943d117225c4347896282c3080400d8573018249240b044178e8600741c980110732052c479849f2a1e13c4a3241d5859a031443488bd0e8620fc15585750ad219ec00e839300220e640ea814b11e6246c24f950f096a1464447892f1221075616680c510d222f43338743107e0df42ba85690cf624dc4638623082e17240ea81f9119a10444db88672a1d233649b839707321d648f594e1119a23542e09132918f005c1c98011072a26fc3ac91eb29c2263c03f88d900d2391a2e4c2cd018a21a445e86670e8620fc2ba85690cf60e4c1cc8623082e127c2e4813b0592500485d8e9b2bfe243c1a1896e882f149c20b45c987260e6424f813b2802231c20885c92bc9231e25a88fb131122f648f8201126a271445e95ff138122f649b89bb117a0a241c481fb09ee4974463836b13060634347957f0182236a463c93726c226ea434c5750ad219ec008801d033a052c41f876d06ea2f4c09e81f310d20d0c46387430cce))) (q (q (ReplayFast.packedGroup 6 0x17967778fa3217e42941628e34856b0ad471782b505a21794546822707025a0456745e58bca096415a8e2e8bcb0ad414483af875e50244de42b5852e0a64168828910fa098c12a8261056a3b3c77589a907aa373215ac2890b260874005826104aa098c14b828b05a226644d8931729ba3a4c15a85e493630a242c9825528b60ae24ccc28910fa0b44131825504c227044d88ad885a30b444cc968105a30a248fb85651cfa52942c693bb10fa09541308dfd05a2386c625828f058a37ea6fec28b053255646fe4e7d851247dc043803929de032414491f7010e29ac12a9680853742cc14d8eba9cd342ac14d8eb8934350144d0428d9d720a347ea4e3b9d860a347ed428f9bf6386c71d83d5051d398685290bf079e42ba727c61d29bd39368858fd71c8a0f3c7274e4b804e15fcabe46df8c361b7c2bb4e499c760a6c76183d51d7138ee86483d5215538ce84192a09c631a4c3694cb9816602c44f949bd86fe2b6465c44cf899e26f48504e2f86fe0e040f1901e851f0a3c7ed4e298b6a232a711cf032091319e4d48dc717a6319c14d90c9058a42aa168cfdb051e4322161c2d11c460b0c62283771651388e4fb837714b937f614582991efa3f9c6fe82c51fc137ee71d828f1bf5386e7ea828f2155371e71d829b1b8d33be8b891b898cf3b0c1628eb893830a2c14b8e7d1d2e37041628e9093530a6414b8dcd1dd63a1c76782c593820b144d44c4b9ef60a3c7d34bd39d020a6c7d34ae781425162317cf7b051a3a021d7c62f075d2b7e6fd828d1b8d2b662c99492846f158c11b4ad187022b3e3ab954295270a6c07b8e3a91430bbc4504a8d951a0a6414b8eb6946728cc14582971d190b4616882c513da0ddc5184a8d9d5e0a6c83e4a6d9db60a6c3314a339d5e0a347e944d389a614b24e4c74f0e29271e0b181ee938b06fc0dc81ee937703847c989ba875f1cec3998087075e17ac549866f0da517962f282bc938747cc21a45d78b0e175a4e0c9a905a242724dfc58f22fd26f685883d51c6126eeb0282bc85cf0b9c2bb49b9a15e38d41e890a4936f1a4c46649b193621d4c1a483af158926ce38582ce93630dfca0481e315a126be25783c69353011c2cf824d004e15fc4d449ad801e195a4d5d599019526a63d885cb05863f3a4d3c0470b3e50622ecc9630bb126961c087570ba526863ab941e933b17b44a7499b92ba03224ccc2891d36032a4cbc12b003d26463738990932b18742594993832613aa273c6e709cd0ca61bd83290b4a174a097c12f03dd195e32b82ec932317dc1f84195832a064400f498f8b0e4f024abc95726a12636a4085912cdd045e46a8116931707ec03687c693135994b1146eb87ca1bacb348430836306c442a40598832490a02ac05900aa07ba4c3c1e923aa4234314842e930b0a84a3f49838b0a49324c0c24d0b3e50aa2d6c5ad261a518a4bfc01902a125f60da81ee92f7126c9da4979a8c64f6c1a3918c92ef1a64adc49398b860d0435940d581aa188449c4975840249224b9c97326d62faa4b9c6072a5d17d61f683eb0bee13aa159c2b30be925c60868107129207ba481d62b0cf107960f2890291e30794478456f83ca15ba4b7c1e5261525b60f2917292d7079482a496983ca4b224b3c1e524e125960f292be92c707948ba478d83ca1e324b0c1e529a5257e0f2962c92bb0794989465583ca19524adc1e52c611cb60f2872c92af0794725495583ca53d232bc1e50cad254e0f2934e8263079409848b583ca22d22d8c1e50b611c760f2871c8d7f079435f48cd83ca23324a8c1e52311253e0f2917691930794464483183ca20c239fc1e50e7d07be0f281ee929307940da91729287079448183c892830a84a52856523ed24fe15091f8927b19249f249378ada19fa49aca9708262f5a497c24107aa24b6a158882925703dc5084929891a14aa493c00b25612496005823492431b1c393491f891e53e22d4c58d04b24792227c5a9089d247618b834a923717042e28b089233056c208491783f60cfc60449158b22185a489cbb50cce2eca2acc00b284514ee29d87510dca23c228dc51b0ab124460fd813d0a1a4cea47ec58d11f9243e23f9206921b10fc217490b83fa0402459c50b1165241642d80769207016ca6c4901814617ec14148ff81d6007a47ec26323c923ee371871491f30254932464d8c9a4e74ab448f78a123fea47ac1f900d223ce92f92fe8baf16a412f85d691e316acb1748118b42012c15683bf1022517a008c0111f9919be008866e91df0044b0148ed80224c6a13cc01104f123ae00896448dcf004437341938022064a474c0112269239600891d291bf004496e469380221a4a46dc0112535236600892e2874300441d048d780224e6a341c0110d052356008939091a7004476548d180223b5a38ec0110e39233600891e8913f004444f41cd80220732465c01123912326008916c82c700440b1461d80221872463c011229d007e008801e8aef00442bb48c586d64c92447c1f7111d20fe3a5883e8e6b1d2439a48c384864a12460c6e3159d22fe2c4929882f31d5c0bc48bd89224f2a3e6c2570f9922ee008924091731d0cad5489b83fa45621d8c3690761223e3a392fc90eb0ccc97c486983ee573a433c1fb2b1920fe19c942e901f07eca3347e5ab5259923c3c28924051e161ba8bd28edb) (ReplayFast.packedGroup 6 0x246c5ad85c7160d2bc67778af096f30b2c5bc4a5d94ba0b241698a3094bb29741638c44911f2c1c5dc8bb1111e2e42777ceef05920b4c5174eef98860b1c52d4eeb874210ba76fd4b9098a1a8ca854edd8f66130276bc5632cb50a6614c88da89af15c426b4ed5868a5652725c3cf1c95128e3a184a285af01f416b4219867e086213cc56504f131f628a8c7c85ab01f416a4e97807a3a5a546c749151914ee150853a8dd718a437548dd8ea6237228dc7510a353b4e3a592329da3082ca2144a38672128a765c74926e9061610681849d870ceca1a46ff8e861bfa760c36b263931f61b78c7c8f63091c3d8404580fa011275dcfb104824442173d00f203a0fdc750419183220b9a75cd0c3214a11e47a14e758ca639d275bc6d10f813abe0c093389d4f0ffc8134e9d82c60c9a74cd10f1dc20fdc8714e97a96e523a575cea1201e2ba6201902a957b004c90b4ab395d22af45598aea85cf0b9c1b14295852a3ee24d6c9ad0435387e83d8ff5049a387a293c0470b3e149a700ce21080638aa0cdd3552bd6020c26288b52a664d640cd4de99bd2380259bcb3716911166174845905d53a566208c1b187e4bb461145d98bb2322a749cbb506ea2c12173c27d05ce0d82043c193003e14bc0434b37966e2d2c9768b30992332445a4854b18c13a46ae6852e91cf1d1c473925c9d1b0fd48714e8b9d7a2f32743c113021607ba740d2f104d117e62fc873e911f0dbc4474e7d95162fb45e6841317d139e628585469ceb194409c4e7381420faa11ac055046939ae05b80bd003d08866068a9517aa303c5f482211785084e1098a992bde3052734cbc90e8e2f0c5de8a85178201b4a1f4e498dc61cfa71dc4c50d46553a717c4df0a55386e3d99463287937f64db92389bf713d42858b02989714246254de18b1e19e26edc1932cc5373657d8a79173a1e145cb4dc7906205326e0c50b0a062bfa6a8cbad09fe2c12625c51516091a7e34f85b4934f3c4417e8fec924b13442624217848e269a10ac217042a158c492429d8142064c1f842959f520fd47d84293852a0a741498e94852b3afc14a8fd88cc7312c3314c678b2a457a4d7c1e5135e07ba625c3fd20f12f4e541833f17752b7e8028e0307aa3ffa56cd0051c06091c7c147bf8f7e01f47e28e8a8a032d542804ab3a5da2aca4fac1f913e92b464f4806915f52b3e50680691735130e2618a48956b10fc9a549b193620cfc6a849b193622aaa4ddc58713752a4e35e88cc8d6b1d2435a4a8d8e961d0c65d4a6d840a3e02519c565129d27062c692c291f300dc47c49bd924e4caa4ddc96b0c29239605b88e493630ccc54e465792ba0332140c0130501176662e85d918990c6e18d865692ef1d5c4bb49a995de2bb455f92ed1569269647883250e7d0c6e190831b04d126868cf90ea933317d409a48a188fe4ef244bc111021207ba3c3c5310a5e11f494b472d8e9e1cb211bc215042e002c11b46a1a8662f3a34ec1f703ea2822317c5ed0dd215da2f2cc8b0bca32422fcc1d30d3e15da2f2cacd0826314a2ecd2ed1911154e55c92ed155d130e4f98a4f13ae525c52644b18986155c25881ee8a7700e46f043af890250a2168c13124390b16a718f64858739cc73c83f51ce90b06160847508ee423a160d08908f2427a15ec4731e690ad647883c885370a6c7aa8ddf07a23d7214dc29b07aa0f3c6ed429b9bb20f4c7a742998d421a742bb42978bee1cfa147c8972a0d0a36841813885171d243a58c868507127c2604281803205b210cc14102f9021e098849e80fb0a24140828b00fa021c2c691dd23b200348a692a5050617e42ec408785120a04457807d051a0a2c14482812342021c14782190569021e043807d051a0a2c1448281234237f414b8219957615948ec4087850201f414694630f9a0a2c14482812342133c14c8e4c80fb0a24140815505120a0410c807d05360a2c04342198502154c14d828b05120a04043d1a1058247e415a407d8066086404388ed057a005403e429b85020a24457829b05830a04144878723f222bc8ce429b85160a2414091a123f20a5a146c28105810a2e140828924f90a0614482d105164534140828d0b1a087400682830ad6098c4d2428d85120a04168828b229a0a6c146828b05a20a2443e8297056b39246e3429785320a5c7678dcd07aa3baa146c28905020b44145914d051a0a6e0198261043a159414196810ff50a3614582d1051a095414d828905024534480887d14d90a6e1408e9b28125a04161428d85160b44144887d18cd0a2e1458263051250244d0838085170a2c16882810512164c10e800d269221f41468e3b00662b7c1ea82c50c5e0954007800b28120dfc1c0961d0c2a50140ef81e10e620d8c2b888a085170a041448593043a00349a4803328da0b4443e828b052e37047488e971cd60f544e0825505fe28ca140c2d1051221f411d82ab056a0a0473483af0b1a4eac12c8263043a4b0c6e3931717a62a340058021242e011c14d83d128be1edc3bb93ef00e22a4c73843af875e14ec12b8e2e8a770a0416883af151a09a4113919d15a10ebe14082b505a20a2443e825504c24c5c6e38e490bca0384a894281875e09641408e2e875f0a241d7828184aa4c5c13182890b260874019800b056a21f44dd85e5099e566ca6e83c9087a0ae4140853b2809)) (q (ReplayFast.packedGroup 6 0xb861708753087e1314714d09f213a066a70bd53f1c51384674182e704823b8a496c59f1f8a161470882fd005a24b470b4e119cee0fdc7b04b7996f22e2a4c0c2fd085616147c8904713023842520ca57146f296451b92ed1481274e4e989e513aa4bb44f3462f8546164c317860503220bb2770d0271dc203dc72c50cf96520b1c58346b18e961ac2864c2d3058e30f2459c8b31709423e58480af141941de8479076a18f135c81d858f2cba58442184bcf806e2f3ca4e812906b9021e0888087112d43165e78127abce049c09488969cd31c242c98e6912c942ee90a939d11a2589415b50b9807a594278fd0b91e3e0c1483650b985f20bec7b750b58a52072a859d02729063a82858d42729cd42bea389205024e0caa856c1e903c6070a853d0451e860bf486150a391760aea850c09d28b1318e4bf815102c604ac1954b4ba3fe4d0247fc8ff2b2e2d2a47fc37506d2318a073c0e711fd397e89790e907aa397a84fc3930e2e17ccb3883c101ce5a6c21443938e660e4a6a8cdfb1aa116d639985b485c31cc4170506fa0de27a284ed24528d51a7e1e0869e91df16c44774f7ba9923dea849d06507ee3ab2847c1bd036e07ba5cdc345098d18ce384896511e218ca4bfc00d12fd1c065028b9915f62e6c3808b7c8b4b16944b247178c22232c38b465ba646454432d934c9c531844714508982c60caa714c7170e7238a200ac0152895420e32a92209c6f38dc85383d521894206288850f161541f68c594e48cb31cc481f435fa01a19741af835d0cb255ca83dd123225611b487150798b863b2a83bc00b2ca541be507836f1405415605780fea0a739c41fb8f40a09319c438288f111dd2ce65ac836b167140fe39b873b0bf140ce1fb8403223940be2fb91c4933706ec4cd4e019c020cc419f8bd8a0470c0c723ce47221a435c1e990f4a03f1b9c277478189521cfa356c74b0f021d2c3564f19a03e0c0c17b8f18a03f3d3417a904aa03b12549db4fd9805a009c6eb4fc191961c5204dc1e503de026c00f4cb98072163410e43df878a0f1c2b59438872f12e41e3439587be0e541cb4485997212127bdc41d03dd017e0b4805e9c032a1c1998a988583028c7bd40eb855a1ec202fc0eb00bd0af61608f2b057a3cea6e2ce011b893ee628488e687bf422c1ef8e209e2f0bec1828f169f5f051c0da81e5003d3d460fa89e09d7707f40fb89ca9d3329a42f2854b1571236e33886770aed030e06180bb11b53a3601c91969c771714608463d8c7a2dca097c12f05d9373639f89550c6531b64aa8576988b18c407682be95bb103ca3b406f804e01ba4c4c027005a37524c3cac90b862b2a474c595278d0cbe474832f06762aba4b8c62324c5254e7ec833b067a2a62474ca7906622e223f2c7e506760cbc54347e594e60cc45b146ef82660d8a280c12f05dd13a63038fae89bb4e548cf86ee870f0da41ba8c6c866b1234298428383de04c426e42138c0618fa0cdce9903363f020dcc96b0a79066e20095dc82330464ae1804f010a00bc4b88085023204347548119010a043c0cd81b9260a4c3a0dcc1192b86013c0298085021a553c71d8386833747cc0429681010a06e408c80c109d2176c08695c3116a013c029810f005e13142638add2a7e066c259848104263984a6b83051eb5084e04281192b86014c08781990fca39cc0179495065a4b640608501245a373475d8e8d1ea106e6274807d010a176c08c95c300a6043c01794952bd64d54030804511d23ee462284c503724244ab483352b7506e608c80852b8613a408688b5037204649a895c283730cb408c80852b86014caf59355005e011447484c7098a013c083810d292a01840dc895324aa227439882132a164d8c14144e9a3e6021408c89870182570c029810f021a22d4027802f23d61cc4399953f0336262427481991ce5261e08c95c300a60214087810d116a00bc9aa92fb019a261c2745005a00240b417d8fec9ff7158c92548ab9d36031a1d9c73107010a0e17788ab07660a0a7f3c2ef219e258219ad131066a2f627dcc07d294e2a5a7a8cfb9048244b277dc83102a12d9e1b58b8e823304645b3808526ae013c86596350f823bea08cd1f3023202140898ea916ce38ee9ab804f219638ec1a549458802251276fc7d505a92d9e5b380852c6a02147f38b6796ce5a040424b6782320214089834b26aa57ac457946f24e652e42b28567116a0d6c76f843307da554a162cb6717da170c5f542c385860b141fe84031ea10d6e177835b05513f9e367913f02313f962f79564825f04cc0974fdb852e0fba7eccb75067e29ca7ebc74f0da5263ea04898e9c9340fc53f45f38ea6392214bc5f3052d05f609e817c88bb136422e4119810a57ac01981189fa71b248fa4fcf8d923f3678d953c9f8b44541fb8ee69f833b241fd90d897e705f40fd8bf29dc7439477191109f6b1914a9e4ed58eae1a6476a4fb186760742718c6111c613e4e452853c9f071d3c7184f7d88324f84a8f4f7b8ce63d3a771c3f71dc53d96993934a9d073ea474183f71f611c063a487009df73bec7de44dd89ba1182452c56b11493d7602996149e9f515c37793e89df71cc4aa74eef8d1a0564a8e411991aa0462734c65f0741084e622807d042656ea110c86f2761084e1108e6904260b245eb4c4580fa2f04a828b669237) (q (ReplayFast.packedGroup 6 0x196632c84b29bef39941208df69d8f44e476390f50b0243ca763c57b0afa43da75dc2fb1c31109e2138f569d7340dc732823f1f7d3a661828f629c773c4c1ea8dd0884f0c1487b406f80de009c8ef42c5884e0b14b048e3a9d2744bc83482fb217d39ce2708e728ddf40cc1fe90dc857f49e415f8c4520fd198e3318eda8b33166401a412f825e57ec3774e83a02e0bec7f54e7f9efe0bec7c74e6983e63d42731d003206a0bec7f74b7b97222dec1658a029c730704af34e318a42072a714c0390435385612390389c072dbc5b884f716ed0a4e1498fe29be713941f54dc39dca3db40d090c09937380c70782fb1bfd312e85e912b05f6419a51bca37049a09046f94b59844e4c5a431c07d10c6304257cc2fb060a3bca4cdc0cb006e266a26dc4db0f010d9e1b8836715f12d566e182471cfd2d4e29985370a72326a0c8c01903220a1a2dac7310b691bee3a186fa925f15fc4974b0b989638a45854a599c7208fc7d244ff89fe2d545ac84fd16a5294670a8a5109fa2962714c50b17691c760a3871c9c2f0e1c211850b078d385628484f514a5384630789b69bfb027477549f98e223ed2171c2e313f137e6a4f950d22f25a6a6eed0531e7923be33887050e1623ba654c4f50a1232a2281c50309f6143c65b49578c1e1c3c7184527847e149a2acc9570ab124be013892e84e30904138488fa7aa223a27fc50b09fd328e363901c92771d3449d469f8c5a1a7a347c74d0d1d3246ada8dfc86371cc418d44b18962513a488c3751221149e31c852692071624481494983be2522497c59f125d2ce68a48efb03952a6e59c8a9a98d70e04763837e97930e041bf873327312e6e5468548970f0b2c6054b5f951a15325a5c07d1792288c1658c12967b0da45b24b39982a2f6c2098c0e966b05240a3801e8ddf0bb437782ea965f01f458682cb16352b964d88f9b059654e2546c1fb1d75234e6518900917722ec46982ba94db13d45724a6794da299a538cf191e5129b65368f1505fe4022536c30106063c2a533cff51ffa0c1478444ff8a2a13fa52bc2471de128f681686f9204d27e68a2801e8d0708a4341400f801e51042b6944a93e3120c809492d801e5572217c0e7085d249634681592ad9064e0c9901e91ff09dc31748eba4aa4f5a008c01111a3098408c488fa84223aa3c3c70b20911c0625784c480230a9c00846cf80be1312008c01107b347cc53643c7924a0dac5338413165d0f0e07693da86cb0f3c70a419b94ba2e1c5dc82cb141d004600887ad04c600468f9801081db485449640e9a74203a407683c6831723441b2862e80230f6493082a707b24954008843f2b36062ca3981cb23ea295a0c5c2a307b22274397934d002210fc10092552b3638fc1a1820f098e1314abf94ed0316062446f82e9078658cc7e78f1f0fd2066a1ecc011087e566c1ec86c90692295a1ecc011087e402c15189f90d9e0f64578959b0bfe0cb44478b4b14ad0f66008843f2b360a8c367832d06860a9c1078787147a38fc1d5900b2a5a23fc1c384231dc207f407b81a707b21c0449247878b260d0c9e092470c76135c3c382eb1e3d1b3e21f82a30c2227c436786c906920d141c281df242651cc7c849f1802210fcacd8e3f13e21d4c263904914af397c1829473148b3d4c7b583d51bb927c6008843f1c7e402c15189f901ca1d4c15384c7098a412425384ad12ca38a2447c88f14ba0dac1ba82e713e128f65a58605233e5274aa64a379cc608fc7dd49f9a42a10f471f892da1764e742b19546911f2a34749906f270a223c2e08eca8c4f06ec7d742b7856e189c15c44ff89fe32da47fc8ff125a295a4f7c2630f59004600887ad04c600424d6c5870e0a1c2c4af49818016465a008d1f3002125be5ce91bd172d25862f28b370bb23a64a4b8c90925b27e452f854b148924965388413166923fe4e98a37082627bca4b8a3c8e03301462c868d166518ce23c900e8c5f22ec15b44259f0e40a41238e08870f0e1c5af836b1679108e59c836918d50b9e16990ce85c309041268df8846307dc2a6402197762ecc2868b08802300441538a6c802308c47e7823109ae40ec21f82e102f21d5c1a4889d070a078ca3985930c5e086cb0889ad002223fc0108233200242948618eb90c650b86118903b087e0b8426284c7054e164c30993c12c2217b4173834b0436002c21184a70792127c3dc8425215a14ba211c92503350b9e11882e10b264f0415384c708ca135c81d843f04760d0c12a862f1d060b9c77182eb125a3c7c85242e1846210fc3f482a70b264f040cd42318c22183c3a9838503c208c436484c5098e40fc824936e84631d4c1c281df0546484c211817906921d4c1c281e305c20a8c308821b001608c4010800f087e2e6c23282e91e3e400485290c30c6726047a144238ea60e140ef84230546484a211c4c70ea61844262838503c6078492a843f0bfe0a9c151863304360d2c006800f12de1ecc15b8e1712c21c047f384231c2125be308843f12de494c492969b033525be85d94628c670a8c15387530c1e1844262903f05c20e140f181e1087e0d0c12a82b71c2e18cc4b78459084603941734e178c1e1844262903f1c2d18ce253849f1cd218ca5cdc2e10c2210fc2638b9b06923e4610d800f05d23d8678f90a685c34954af3814f248e120c170834928e5) (ReplayFast.packedGroup 6 0x564198968682d32c34597917c82c3057406acb1113d6019c8f98b1903f62c6c3a680770f8e4ae406a83ab161a2ad4589415da3e6131c58891f316322c6c3a6938115e6395c036833b25a1052e0ad87128293034c31182cb11e9006e58d8a63029627ac022801b163a187c58892ff110a1e2c03481f911ea22c406981488297011400d8b1d0c3e2c4497f887f112217043a48a632af62c3c3dd87330d6e2bcc036834104a5006e00d8b191d6e298c0a586291626006c58c8b11008a1ce439984b909762c5c4ad815c8297052c3168b130e661ce44788a6300362c645888045097212ec58b815d9cae053c1d68f0e8297052c531801b163212ec58a815d0cde2c7c72b814f0a1e2c6c00d8b1916223dcc7b485c50aae4de4579415d94c6006c58c84bb16362c4472b814f2b3a2bcc08c83888297006c58c84bb0a9e298c0228e57029e3c4200dc54314c62c640ae8b1b0296006c4f5415d96322c6c0fd80450c3e5314588414b82962bcc58d874d008a187c58895070b8a51e20a5c14b27022c720a5c73302523ef200dc1fb0e9a011430f8909120e01dc931885310b2217c8e891571102190c0a58103161a18c400d8b12820715ec0fd853306fa034c42e82af1216040c023859f0bc2008c04580690b9a21b48b0875b030a4cfc0ae87a6829721648ab804500ce4ae44588149961a18c4589406380c604a475e8b0f17ce2cbcb4089ea80c72c6c53181291d7a07ec094823b161e2f9c586806312e227ac3018161163d04a61a18a6308262c3a031d50910b2455c0fd80d30206018c4858b0f1102214c41091d110ae20ec3a593330c464d9c1fe8415056216e410f82252ad21edc58b88071245045e069810300d22c4206fc5ef06a503460688117029204ec102832d14f22e643a680df12322e540948701021205a4472896c825304a408c919c8253045c53c80d117321d3409d832d12322e540a48129029e052ca4e812d096e386c1a541298a82052410289991671037e068811717321d3453c814902760814196812901ba037c46a8997025a0e143ab891906962e540708e1a8253081408d40d1a3e608140688ea91765034608c85410292081419686a5069603444e392552ca24fc40a8897f174619f49a188df10622e3c0cb80e116e209fc5c0807d04da3f2a068cbb10e921a9453e813b040a052c4b6949d160a04a409680d101c2038c70d81f317022d4c5d3837d02b650044568913030645e45d6411b8232046a52cca590e9a56c252ccbb10e922eca0eec1fb03ba05da2a0c2050a82052452c8205068a123cb2881511062038470d91f309812cd60e090c493e3046408e47b389064eba08bc79f0d5e045c08c8149098a131c1a589f102d61c048ce94630f662664a4e47018212252444b41178232471c35785db098a131c2498e3f0e02518c0a4820506961ecc095949d11aa25f408b4999823208144e385419d520d2a0a4c149166a00c401b8f03040a3f742a0814f248e00fc01b800d0906266259ac03f0022413a0a4c14924c20a7a4e3c1470292081446a8115129202dc4e34abba3021254ab34a89abbe004252cc487275d28ce14b8dcc936f178413949958d2e2652133c11904ce5a024c6c5a1009611424b2c5a112c925ce87390d907f2438a4aec3ff1e0d250e196963491f3161c4db941e8db7169c3f046a19ff6507a32ec6c71205016e257805a8caf1b6c99887928c7b1a7c37344e989d218f204bc0971d7117de52c824d048237aa2d5d381010d1566038921b288913ce3988fc888a71d2c22944ed8ad628ca103c20724dd021e10280871de50336292871a810f021c47e84ed019a413a276c4ed010e033435081c10e3602dc0ff88f9006e3f0c08d85590a82235459a812d254e17d410e8563128638fc4b98c7b0d3644dc1f99120819b021c060814f08ca00dca4e84ed04aa03641508bcf23e60d0c96c9005019a385c9238c4a89db021c01b8109022243144a481ef016e1874279408784c6021a229c74d18211146a3a82ad1dbe1ed2146c72b231d0a062fb84e32369079e4c6801082db164400840cf8b56033a02dc05b02d904e625a865c825f2f345f68be92b162a2a043c3d92776021a066d0bf214a3e8c4978e34810f0f6401c825504762fbc1029379068647cc96c83850e5e1ccc535808710fa08742b185650ace2aec0978605019a45bc7e1811b12ba150446a813908a611441f891bb1c7e39f403e91c2819b119407880cd03ce01f47a841e795360dac5448bdf1796104c5f140cd82120334262843500be2392066c657019a079c04c828109da061a043c20526f200e410882a1010e45bc7e1811b0a82235410283850e5e45bc1b18fc323e60a3422c84c4810f4b648f980869ea33a0c7728e7f2d46326a786c6031559021e92c81090172030421a84c50c3a017c04346cf8d9e10d25f7c20526f20a7a5eecbef179a4bb45ee42d189560b4271dce3b1e191d7e0d08ece871b0e34024875e92cb0ab40259164914b0e34156804b1da11a4e2ed88a50b0e56d47c9869312c93ca636495669e3f54048004f19808e01ba789d2350d69255e388895694af3c4c52b8dd09de747cc7c04eeb92362bec5a485c3168d3b9681c82fb1fe13b8e2e086b29dc31c3438381ea967b017400f436786ce2cf45794edb8b26185a49bc563126d399614d82ff099d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d04397873309e608d42bb85fd07ba17d407381ef02ae1c6c2058a5108222acc74a854503f2034c08092a302ed1046208850914d9151674a82cb18ad102e38d8e630816140e74a8c5705962902205d2510a8a274c42a881b0816140c5778abf15da0dacafe450385963c32277c16306570c2414f42358dce13bc2b484ea830f06ec0e080370e3a4b4c317416382c61e74af3416796f228020b1c1672bce0a8401b80bb113a058c398872f06564d3474b4167854238a42b1816702f247f48d19257054e00dc48e95e7038206d40dd80bb0e3a227492a8055046a4ebc3978993242a29bc2818871030d140e8f9843b0a06312c6548caa8a07140c83d4871a3e610ec3028119147a21c4287907a90e310ec6258e93237e32a41268b6682cf3a6c1c08c6b28e21cc40b348298e621cdc39d82ae829b123c0a6480781323df23e3d089065602fc7ee47bb807a126cb28478b925a56fc263913d009e0134101897c8cb7161ca02878b0ba5046e070811a89eb13d427e8bb486bb063432d835c8f4f03a49a5478b8d961af44dd475f8ebe3d5a39ec5ef12291ce60ca92128e2704f4afa470189e21bea36fc3a500211ade388848d137e52a4a0285eb27f6163c2b785ed0dbd178e1319680882b196ca3843c388f2260a1ddc14f018249547da82a8876b1624a074323809a013c83b425f80623e5a12dc04907a24bba0afc25f02a70144ae140f98bb602ae368851281530ed44e7404b8096096c8218ff300fa0dfc289838103c21cc41938e008097096c821804b1d5a0a847f98fd1015241cc74682591f320ab42898c6b064626c2054c25b2086012c7568ff3277641d431c837f0a260e040f08731064e3e6a025c2892096356405381531c3a499c839841501e20f0c11d821104ae3fcc7cc80f901e6167c836825d015602a401a907520b60a8c1fb909308023f4483882ad0d6e19bc82f945f00964f7c4b288a50f6e1ed40af85e3100e45741dd826f06a220a235bc3cf284a417a337c053113110560a98e1d24ce41cc12d9043082a092c7f9441582a6387493390730cde1adc12b8ff31f32167c22884151fa11ade0a98e1d078751bc1e1466f8086054c70e825b0c7f5a0444c441585460f0e12e907482a70a24825825b2086097483a82a31fe63f4407b8249011618fc107855d1f320964839841502a6012482f9279231a0f0a0a9c08b00464bbc3b887750ef21df43fe80b5033a069c0d090711e4e458c82d838b11065a4c232811f02a5157612480470de60ab4228855d0fa118fe2c9825b2086479417f8f268ba3260494145b984960d4a12dc0d90b723fcc12d8e1d0ba241cc9dd8ead01ee01f482d83d50c520dec0088a168c53004493e45d18b72098c0aa85cfa3fa00422dcc8d11c3a173c2e8907304c647f482d83d10b7117462e788d11c3a10561ea84148b9f234470e90750b9e23f4839857b0ba2416c8fe94af10fa08ec7f98f990c72167c02387b128c20ab44388fd10eee0a849fb8eac8ba341d42e7825d07fe3ab48368b3520e1173e4688e1d20ea173c01c861f20e615ec2e8905b295e21f47f98f99054218e40758fd08c3f098c8cb45d18b9e3c9c4688e1d20ea17442d591f901823fcc12686392c25174683a85830b9e234470e85d104aa3e647f986390f6214ec1568fd08ba300e471485651fe6093431c83ff07ea41c48328099279e46d40638f210a422e822e7d07504ba3ab22dcc4d120bd150626c945689a316341319208882b036482d425ba9b641b413390731fe6046412d8f9900f2043caef8a8920b601145358415079e417c8498ed70fc1105603e8bc121260ab44808fd087b7249c1c4c04d001625240dd88b486f709842d5435380fa53fa170c2e11d1105a62c486c7091a05a4b3942b1805a00ac73d42af8e7e15bc97a81cc84ff0b3c95b426d892a53e2129cf17207a3cea0cbc97f2461030e34c80c3212e0dea0c2c74f0b9e17447e04183952254220b4c70d0e0e0b3c636416185a207ba0aec6c90e4d00562b38563002a5102094c26700660994b104117a33e4e5499640ff872224f206aca6316222c6c8f98b1900362c7c3a3950710ae1e5444880d501fe2bccaf98b0f252a2c74333893882071a6495940ff81aa47cc58c801b163e1d1c58d950710ae22449c08b1d0b820cfcaf040d581aa47cc58c81fb13d6006c58f87472a0e21648ab806902ba05a206ac0d515e5018e03383412bd9006e00d8af3162201b48f98b1903f62c6c2e2958510ae21643ca880b22ae2204af983db161e018c58e83452c6a27ac39e863f080603fa031d1f3163207ec00d8af32b0a2c4442b87952be62c3c448898b07561a941a0806320f23b8c58b85ff0cc2134438d406380362bcc1a091f3163207ec94985c31635006e00d80631639006e00d810323e62c649c0867513d625dc58d8b0f0e9a548c5884063a3e6018c58c401b8ea647cc58c81fb0b6e04a400d8b1d0e96542442b88591122455cabd8b0f0d6e2f9c4f581171619006e00d85d10b9e2a4a094d1f3163204a458e938113d62c6c5978b110e9a05765f39523161d04a63a991f3163204a42098fbd161e27ac5f38b2e82070584579815d13d647cc58c8909120e2c6c3a6807710a6216442f91d122ae22040c18b0f17ce2c34597862326664d9c0318102830747cc58c815d13d62c5403b88570f2a) (ReplayFast.packedGroup 6 0x3dc4f78ec721ee00f487982551f5a167c023820b047642ac6c18d810d4e1aa43d990b921d6123c1c8864921de41f437c85cb14a61edc3d584cd0996526c31285e910d50d1e01e901500fa09847228255215627bc961947d0ace1a6c1bd805b1d9e03dc17d905922a204ac18d8347215e288463186672c36288a2e8c0f708a1172e011877700e239348d893d1026916d61e8823f2912096ea51825a8b5f49544f945ad81ee02d21f5c0990832031c21a968b07d5169620c91c48ab335bc6b884111ad9139e01c82a126d9130602485a1047e51d218ac47d0861049e0938315059228ac41f8a24862b28e441f8a54824f432416382d3024d06260c484e5062a423223fc3d3009215621d2c6f913f50a0e13192e08387036479e412797063074a84885711221d2cac5868d0f92436a080c5910e7a11fc27340bd860e04ec0e140b784863bc2037c577119625ac38c404d821e15e2000c00107ea0fe402680d921d9013600083fd07ea013476690e5007201bc0938f5480df00041fa90a900de0bfc845406fa1520c1417c90f500de415a026c00107fa0fd4982915b074900060008ed90bfe0364377400181b243741ff9119216e00048888b351ec602dc88f848d009a11bc88b865105fe50a484a404da232013472a9119222212342a781d10506131a05bc0d921ba0ffc88c9111216e2cd474c400181b2437488883ff22322cd47b1810f0222042472a902100fa040400080c1016e02f44e2854f216e18742608305223d13062468a8f09820a0e0b886c921290406232847908de447c88b865102020a0a000d111021e395406c90dd07fe446459a8f630a9e00041e8945521f6107c88c814d223e0c1485b4531829a14c429684c70e9e23ea0a6c48d066a1c34383944f0e7d00067b18583005a0e7c3fe8779223244440878e55000205c484a90b7060a0be488f906100df12342cb815c8003043c72a80f11e3201bc0008fb3009208ec87d893f0b59049e0e08127029915e61ed932a8237046c41b44f38ea213ca277c50509dd15a60fb8e688abb02846f9435b83fa1a3a18dc73b063507fe0ff88e4826704cc1ad42e784760b9a2a2c7170e3501d633a807489e71b8cae244ef83f64aea1f4c3ef1bfa0fa209cc13923c10bb696c82ed0c311186008968085db5a0496c85f102db05b4309422da28e15dc11682ec8853184436f8956878318b43dc81e308520f0475483850eb2131222eca4b185a0b1c5cc444384c61742218d3cf09b215c4422846129d204c201acf6f01b23d6401a8f790b06100c1fa83ff1cf63d9c7ba95170132153c9f685d51bc610447af804908620f447bb896327d6176c078823b245e502a218c0351ef203647ac82b11e29104620c94548563009c31c95a715ba0ac21ecc8cb129d0e3608789aa806b4eec06c838d002200d46f18f1500fa3d6473d80f70822098c1ec955f1eed104606c8629071b10c41c68f3b006a378c2c980d91eb20fdc2008f671eea4f048d685ef0e121c3c208895519210e3601a8de31e2a3cec12480d91eb2009c7bb83d509de0a9c1518e7b1e0a03dc106808b2a063dbc77e83f708023d9c7ba8a7b1ebe01243b4838d28f6128408f844308ca11747b844ef8b2603647ac93bb1cf60fdc30b85ef1ecd0b46168861888634eec73d42b18afe0934a26886f282900d608c8261056210c410880351ebe014c31f4035a4ce3ddc1e780351eb110c6457825704c23cec78a807d086213bc54b8ed506622f5a277c26124ce10c41588f151eee18e47bc95df1eb20f3c7af85af1fae1862218c25704c23c549338f7708623cec78a807d152e304419c8bd72ad24cf2158cf15056201f45f582b11e2a499c7bb84318c724bc47bc42b182320984b408f150232098411d82571dfa10c47bc82a31e0a0ab41538e7b0116499c7bb859f006603647ac866f05623d7c452898d023e02bc3178e9b164510c69338f770b3e15ec31c85cb10da1ef48b082711e0a0a8473d84030b323d6220ac41927f9104614482a70546096478a8e7b1e0a3bf47a680f701161572205c5ef09b253ec5ab801908c2259c2b3870f27810f2eabc945108621cdcb35435d8c7a17e2027c587107a174c2d2903a809b56fc9eb804d009e2712168d25509090afe55e8990846b0a8c63541d38b1e01742d983cb095a0f24362896b0aee193c32981d30c6225e20c3c4951e52053a080c65105a1015e93c8c4500ae0afa02dc53b020247e4af3805b00cb098474d405b806e04048fc95e7076651f49dd81c103764b0c2b385790476270443e813b29e206b40ab91f3070a0cb48a88741098e119402d8c9b046a39fc7728e83008e167c1ea88832816009c3fa87fd0fee45843bc8761044a01cc2e6868d02b207e40bb95e50f221f7417d879280b7579c01b810123f2055c1ae840b28fa4eec0e0871b00fa2d2c02d836b177e01945f0405b80fa579c0e081bb020247e40d691f3098e4b4c01b815706ba51f49dd871b036a270443e818703de016c2678bdd17d9102e15b83b384aa3a6a11ad0071ffe0ffc8014187820207b44cd4101806e38e43d9803702c6055c1848abb0201055e1a18e9b1dda51c40ab410185421054080415786860ecc74e41018542181415384ef02c60c248f98211006e029c09d95e7036a06ec05d8e9b030e4b4c313889d0e3a0cb447e83430b6a)) (q (ReplayFast.packedGroup 6 0x8ec1128de923fa085c3149036842f074411d91fd08063e120e1c1d1047647f47c282470386295ca398f8d042e08ec0e18a5724ae0744a8a8247013639fc56c41c3848a088c0e1424583a208ec1128de923fa3e1412385971c522d5456c82f91efe10040908f88848719441d74225849e090c7c541d19c1608ec6f382451bd2074470792f323fa08940088e0c844b382c11d81d11c1e4e9c01c8b55047647f42018e0483a319840e88a5704470c1456c41d18476382c8fe8e0528e638340e8821788062d520e8d5150136326a0e1ce0f1c2a3e3a0cac255002a086a061c187210a030c85281c324ae51f401e85970ca6523c0a1914a8187429484280c30385055e01e81568187495ca3e803d0b2e194c8a5812b0f7622ec0618013220208ac14c869923f6183c75140c38f7604ac8a58653291e495ca3e803d0b2e065439c92c1264208b4061947082872364115814283870bcc82841bb825625ea0a8c95d22260fcc89440dd806e016c06e8151029e06ec418405980b2070a0dec86d036f1ef48b08270832315dc14386e9032101ee98b80e9097210f202cc059036e3d2c7a183ff0379016606c8f3d01e206dc7a580591e923c2c31c807b1bae093411140598d5e099c6eb858d00b200d40db8f4b01b23cf42c180f1259a074477b80471e1608fc201940b1e860ffc1fa8e7108ca11b47a38f4108623d1202cc6af00b23d242f185da83a3099c6eb80d91e7a0f442e985a71e7d016606c8f3d03a203c40db8f4b044a375c7ec82171ce202fc05c82a11e163c04ad3852707ea3cfc77b8f411e862cf402c841923ae0424088861d2621089656a96808447392c79f82231e85085e0db8f4b01b2100c79e41d19e1603c40db8f4b00f6375c7a180d91e7a0ffc1fa84031e8e3d04738809900724bec44b861d03a2009c0db8f4b0b0618e41ea95a7042e3cfc02c8ef680f7046403d8f43036e3d2c0878e710806101479e83a31e8d088e0db8f4b04463cf44128f4107fa0fe473893051e8d088e0db8f4b07fe0fd47a384111e8107467a496392d010476133811c836f06dc6eb95df03a2088c0089408844706dc6eb95df1e860e346ee81ed8bde3b6a0e8c1d1054e18620e8c593036e375caef93c11bb906de06c81b70b264eec8d58ddc837b4fac7a341b79e7a01841538e711bba10047a18f470a9e515420e919b087d062e13a818a82df0cfc728414384fa09ec14c406d80da4b42071c1e301c600e406e88d503da07a473a814282370d2408d41438d92046e8f791fa81c700e408385ab0436158c46a80e303da4c2435791eb23e61cc471940dd83c60dfc0c3803911aa04ac083810901ba078c2d595150436158c08d81338d5e47ac1a587310f8d045e814859d203103fe0e8814314c103ee34686b081eb153c24684bf28aa107c208854f091a129c25784ad01ea134cac8843e81eb3b84a2940a590f221ec43b857d0c9203fc2de866c811f47f4314408d811a023c05290f70d364bcc71482a8814b02947ab83052155029604791e50d36545404690ab05f64164154809b82c60304a38408d811e42ac4f790f3127e3b3c04690df0146026c72280a5007a47942b3869b202a093407b82fb20b200548a889971f5a0c2c021859f044a1edc85c848f022d02967ab808d21be17ec051808f127e42ac18282f9084e1a6c82c92f30d92194c0ae8121297a1204099917907dd026e0478118811b023c49f8ecf011a2344047893f1d9e42ac4f790f301363d5ca8a91e505121a6c052819d034e491c87740a59c8a3b3c80a80f7049a159c01180b50ef6458417d9059002a45447d6830b288d026e047893f1d9e42ac0d0813b011e27bc879830505f2109c34d90590d920574a5e90b51dd5023e4f790f30476095413090151f5a3914023859f0136009404780f51fc203ec155822305b61edc634877700e2393407484a721d60e440918ed127a2437c0468ecf130a0dec05241178b9643ba07dc0f51fc2023c1308e450136009409d89ef21e609547d6859f008e405403e823b21562504767875f01f601c43b8877522c21df499f80b50616023486f88d30582515c1088117060a43dc090c48d02b903ee09d90ab0ebe3b3c722802521e6167c023820b1c9a439c07d877b22c24cfc18593d121be0e3c046875b0242048c4d0905881f702d404693d121bd03d604782611c8a27bc87982551f5a167c023901504761142047c09b027642ac0478426814b3eb415582230f6a4574052853b1fc10296155901500fa09ac42882b92a2e437a047c2611c8a405407b8ecf0072439c07a80fb01e2026c09d82551f5a011c03e823b2156360c6c089ef21e626147f082ad06aa1edc3da877722ba214486f816f014a0d44047826e82df0fac72640a5804a01cc0b787a9103a102204dcf57030e3d5c1308e45202a42ac87b837b00b63b3c07b809b248e43bc38d83a4813709847228f5706f6016c7678023202a03dc1a382a9007a09547d68047041601f40ce809b0e36586ca6790df071e023405a877b0eb6047c0a8409b9eae43dc855809b05f6416204dc2611c8a0dec02d8ecf0046405407b8347055227bc76390f7007a43cc11d90ab099611fc86a90b90256133437c90ef037a06dc29081e50136515c4cb81ed0632029417444cd8692297a265c12b068e0dec02d82a904d6098472290151d9e) (ReplayFast.packedGroup 6 0x206440987c5100221441568cdd0aea33ac1db83df19ee175c65f429d85da10fa106c46d08c24fac6d08535073a0fdc6ca85ef29f613643fd8a4701ee333a05ad3bb016a338406c8d3d1a8610049f58d4683cb0f3c2158129a3260eda05ad3bb19c202d46a080d907ee34f205ac5931fc9020e23984791a19010e1e783b68013010c6de80090105004e17682a5135500260f28d9f008636f46d480d91b0a10046db80091b264a3c20c8013086a221c2a882b4801303646c284011b6e0e2c0f28d9f0252336401180431b7a01241e883df10121e0c15f8d3b041a022c004832905120a746a68db101ee048c09280b5006a012c0ce94708653010c0f68dbc857f164c2f782ed05461214a67861a853b010c6de8da908fa102a0f2c3f707d5062e9478419013a02840f241298316014c6d480431b7a00cc0948d9f0bde4a3c20c8ddb013a079616d84348317010c6de8d930b26522c6b381291b3e1ae46a680431b7a14e429b8d2b047a204469d82a311a504a60218dbd2bbe36141fb8083a77633ea021cd4d008636a40c58d9f0832020c29c81e519b204a46dd863918e907966d480430316367c4128d85077236a4021818b1b3e20946c293d103c9062e1fa83ea8107010c6d480830316361440b882519f60ff46cf418b8086020c2c68da909a2211c6a6807d03160fd46cf418b8b4e174c35e86cb2a560ca429c853308321b6c14b83c5057e002c2bb84a7097228cc32f8bf103161162041c0431b5236ec0418039295a36141ea8cd9021e4042041cdbb19f6020c66c83d507d5020e6dd80431b5200cc029808304ae3534695853f1a760ff46cf8419014617ec727829d1d0e2262021cd9300860e946dd83cf07a636142cc8cd8874b364c02185390a6e16341d28cfb24b235346c283d119b24eac0af948b054234ac6b38d3b047a20421d2cd9300860e9466c83d107d50e962c583cc80870e9466c80430b1636141d783b9880633ea021c3a519b2010c3ae886d077234ac2d08dbb1a9a10262bd808f27cd0ee61d286b919b1010e01985390a6e0ee48cc83b7008634ac6dd825901050ebe1d28cd91b5214e429b810f00b600d41d787f50eba0ee48cc83b7008634ac6dd8259104d0ebe01685831b520e7c1fa83ff08ca11bc6cf8db7086236c21d2c40919f600e4212858307ea367c1ff83af1b6e0e949364425881233ec29c853700920ee43ae886d1b0a205c6dd859d28c23532204c40307d703646c243df8a7214dc02483d107710f362018d84875f02646d482a107fe36dc0f28cd91efa043c6c9805b006a0c546d8846f2c821d8c3fc94bf24ce36ea0f2cda91a9a0ffc6db8d3b0072160c04c9517074a031c078927502220ebc6c984190b4a39cc2b5889703ca18741e643af804e14e429b804907a2569c1dc8dbb10121dac3bc84c100e234ac12484431acd0e960138da9038200d418a8db108de59043b187f908220e7c1e88d9287470d3c12e429984ce161c2f793c1087210fc20d87510ff623e414c969a868f0004896430f861e1d0c8bd4213853e1d5c44e8b25042630e41ba814f05822a8a109c347053e084c514940906922dfc1698c368427084c1958fb116fd084e1a38c29042630d45148aa302f601dc61b417b80d207e442b88590f2a455c0bd81db04f9084e551834714520a7c6148069041212e4619814b0f2e455c4409055164a495461c9379186e084c5bf438f8e561ad21c6c32d1d350d462db808e868f0814754829e86331d1445441159df600c401b811485df099c2d585da85d30da475742e1a89a0124ad642db8aae26ba160c13d00b10a66371895481a304640688e22851b2a642e08a96850f01f45e08a1705962faa13ec1f9255d02de13e80b71ba109f6124823d1b9d09d617c82fb006909c60f9958284df53142e0828c84830034120424782fa03dc122c36920c5090600c88fe844b4e744238e3e84471a0c476421b8bb6023a10bc343281107ae2e0818283a34cac71641c3a39e1bf2099d2550a590376a8b8419014a10d481789af095a15540f540a588320f7a04dc23b08ba0b4c513408f847604640474097a5da2d6a047c1c3014a026c0478403012d023e0e1808f049637a4052839b047618a2047c0dd013602940e1823b1bea08f46f48403011e37da06ec0a50136070c1248de902660b84126823f073608ec06e801125e504ce0e1824d047e029404d81331df20c142fb4133847651cc06ec4031f7d026e05281c30476026c0e880dd048204cc6df847900724e9c17040dd83a2029404d8465038608ec6e58039274e0b8406e84791bbd07460e880a5838608ec052824d047e47f47d540a5838608ec052824123fa37b2052c23b23fa390a04dc1c3047607442fb80a50266372c6ef925705c2545404d8eba8267070c11d824b048237a46df8dcf2a2a058c04d80b9026502960e881c300fa08ec10b82411b7e48b401c893f1c52025c9d38de50aca18e41fa83ff05c217843068def146e1bdc052809929f637c210bc1d1038608ec6e58039274e0c1417041d1838608ec742824d047e48b401c8fa51f7e086c9d3893f0aca159c17082fb1f2a3edc00083ff238a46d41118a36838708ec0e891fd1f0a070c10b8ea5277624fc01c8e29206e2b649d385650ace3b9400083ff238a46d4818842504471074806850129d20bba10bc1c303a2))) (q (q (ReplayFast.packedGroup 6 0x17540988cc107a23412098c0552a2e153c004853508f204c415f83cf07a233546688963089220b4400858d05da4b3466142bf80aa104400483051ad5097605a800904ba0fd468383051ad90976110805502ca51542a78029001214d46888d9d19ae0f441ea8d911b72108420f85a72a562714298847d1b5e112441788150122139c69c4221a7da01520b2c05527da01542a78029001214dc299816523ce0afc12e84111902088425383f51b5d0afe004816523ce01542a782bf069e0c54685434f88f20f0c098834f0fe90afe004816523ce01542a78029057e11e41e196610fea11f41a7c75d07be334215fcd1107ea341a12ec0550a9e00a40048d051b16364423c813107ea361a0b2c027005a330205ac02b19d202d466d802b005233e4016800908f20fd467680550a6a153c2088ceb03ca33dc0988cf30892479c41683d1100232fc176826724563372098c5350a6611f426c8ca6816b00ac05a8cf30056339c004846d2c9a1d8c3fc802b06020bec6728ce311fa04ac67b8883123e32fa05ac02b026202d467641318056339c24380550a6a14cc26c85410eca593c5ab8cdf06be338c32a834f0aa2319205ac02b00520fd467c4055816a00ac678800900aa591c684410d87ea365404c888f020e043408c8131118d02d60148da71b4602d41ff8d78816b00aca568cf080ab0c146b7402b805600a46d384031af210143e58da2805700ac20180d902ca02d4004802b0b0214d429b85331aee09746bd83910c92593441a882d0ec61f1440082bf086a10646ba82ed1a360154a2b89b5195a34b4a1e85e129fa1584155859b0b3a08cc12c8d7e80ab05946bb82bf001200ac12e84350832106c20e80b5080a35f401484e10dd60f9c02a851f22aa14c202ac4051afa14dc299839300aa32c43018cae80ab35d46bd964d105a200429b943d096e01540f08659091e16346818d7f06064ecc6ad8cc904c20d2a02ac2ed1a3614dc02a81ef089e18746bf8033276633221c9c5332c9232aa15fc02b080a153c6be425d805609742028d7c84bb05946bb80b50a6a14cc26c854f08fa329a0b2c3fd005502d62328009005607b415f80b5072609746bd84711a0600ac2a7843504ba00a4148841108364f243f4944f0a6212cc0b283a301460ee21d1cd69287a0a4429a85331a5a0e8c65b83e7077300f44ca43a38a6a14cc3a7852325aa1e341d18c6484bb153c29a8533052213643b285410a5614b412e92bd1a5a31941a78d68874b01f469e4393880600aa176c5390a6e55da05ac1ed016a00ac2018d7c857f19ac004429187fa100c6bb41ed88ca4ef205ac405005700a401580d91b0500ae014802b1b220fdc6ce8411041900ae01481ed1b7200ac1e88cd704ce10049f58db4805700a4015800907ee479c6ce8daf016a08362008db4816b14d429980b483db00ac00480290a6a14cc1e781e507ee479c2398d9d1b5e36d405ac54f09b2320a027c48f0caa420c26d9228805303640278d79016a07b49dd8ce90052340c15f854f0a6a14cc106843f1ad2301c17682911a590afe1fd8d7c84b735fc1e98cc8809f07b41fb804e841b083430c923d248d013e0f68029016a4eec0048cdb057e11cc67a804f277633c400480b503da00a466d82bf08e633d42a7846d19e604b42998cf7123e32fc1ea825b17d10afe678853307e633d42a7848f17f6096e03e8ce0841b1c3c30c41ed805203640f680b5277600246768d771a0e08346c38d9508023664015854f28aa123c210825b1b3608841ea8ccd00a64cac0898114844314dc29991e72caa3202106c1ed1b2a02d49dd8ced01b235dc2008d990a66153c6b6825b1b360f3c5f480b1052229241768d30805303640f680b5277600241068221057e00a41c98d7708f207946c383a5075f10046cc43a589e204ec2a7855903420e9403e8d40874b14d42998c0717f638c406a4393801203649dd82bf07ee592a15fc30519cd0886110825b19ed08861108d9b04b7161caf18ed70e422672027c587009e196c35e8ed70e422332110c3f71afe161caf187210bda5a5c35f9656841b33c46ca83f71af107b60f680b581b202d400480111ac20c046b740b58022002415f839307ee02d46af83011ad902d605a8393057e002410683f7080200ac12d8011074a08846b981e50ab235aa1d2cd6503ca0e92110c301001102d61c982bf016a002410683f70802096c0088db31ac6366412586ab0bde08846c684190b260ebc7c18612875f14e429b8533193a325c25a8ca0874b10446ae439380120044b2c425b80220024b2c80b5057e004412d8513009d096e1fb84010b0e358c6cc93c105320e4c1ec8cd30b4e096c6c642bf857e0e942f585ed09d90e9615f801106531f042c39565087d0afe9dd801119ca33a410680b50512002467b824b0d56088467582bf0bde17c46768cdf012220643ff87c50fea214444182ad197e337412b90ca857f164c00894090c2508861e78221076d0a966788da3080235e2106c01100124eec05a820d08ca0a94a048d791d364ee2152c009277602d41068d7d19d20fec6bb80110b2650249e0420d88e6083467a847308da36ac04184651b460fdc6cc829d1b1a04b40088d6304b653e4669425b849203dc12d83de853b129c052420d88da1194144820d19e233cc2a7840b19da0e7414e8cdf0122) (ReplayFast.packedGroup 6 0x14e429a813124aa080c0e281e9031e31c48638112826301c429a85331906063c10081c481b7002445e8d7880e3002406d8029026200ac03841318052002424e8131005206960898d7c826304c4004858f00e212746be83fb1aee106494793c115ce00343c38161a4aa37e2098c00900e2127429c8533074a2fa45f28419083e10b41684113880a360a038c00900e212746ba4071801201c406dc49d1af101c603880da821717bc9e08ab10e0a1c2c4aa8ac12cba427420d89b280e30024098807112b23322038c1310012008c024802710121de469e80f700e208ec92b40db826235fc2ce83b70eba21b406d8d8302c2597c66440db826235fc1db8805109a20243bc810b1aee036c66480490012495c11d93f71a79042e0048803102a0244a468d2c81b717bc01880090b1e14d429b85330c2e4f0455880110de21c143858d7d1ab635a40d3851708ca0594085811301b6371a0b2c43924aa106c2fc8b4082c335fc1db875d10da16746bf80092962102469e4131893a0022026c3b7004e3352014c0090052336c026849d19d1049632581250f4501360048cf1009a33e41ff8cf50a9e0fd4676802919b6061ca2a87e908361b1445b814c809b00240148cdb092a3ed402680090b1e00a466d84950e221c143858cf507e6119c6768cf30bde2b049f985f90c5a0fb492a949e809b00242c7802919b6125467885390a6601349f98651095204c438887050e1633d439f83f3074233b48508c950aba155c0b041318052336c00493f3094e33ac24a85330cba4f1467b84b9079e31e2026c0090b1e00a466d849519e2013467680dd02521c14385909d08360aba094c0090b1e4f0206ec9f900110136004802919b612541f989f919e900a60148465001212046799641105e212c0268cf50a6a14cc67381a50a2e1bc417c82ff19c633943649320814317bc4d6853c809b00a42468008805300240148cf5009a33dc32e86c7135a33e41ff80a0809b00a467a804d19d6027467484750169027645e8008809b00a467a8009009a11ac23a8cf319d2194425391af18cd013604e8cbf005233d4004804d014322f4674404d87aa013204ec02919ea00241d38ce908ea002467883a719d214e429983f319da3df420c809d01420b6c64a404d99e214e463783f3083233b2014c009005223a46744029805211bc0268cf280ab1c1c386895e809b33c42a780090ca227e467c83f519da10dc26c845b003214ac016c4a90e1a3f6a014c009005233a40168ceb00aa33e4388804d19ee02d61e78082809b163cb08804c810704a4a5f405587ea33b467880090a6a14cc2a79455194e137c31d841b0add0136481853d0bda2542016ccf1005703d4004402991d2002606c8008804f14e429b963c801300ac00480b501ba009c0148ce91afa11dc02d8d028053009c06e80b500560024239808300b633d2013c0dd016a0134110805b016a013401680090262009c12e882b02ca593402a8029036a0ffc6d7829d07e636720dac055005236d46d583f5053a3662013c0b5009a00b401380090b0a037402a80290fea0e7c1e88165036a36d41fa941b1b3106d602680dd00aa00a41ff83f3283636720b2c0291b1a0ffc6c84131805204560988d0c809b037405a802b0052002429a853319d2360c6be86f507f235dc04c804d10920452026c02b19d200240148d83016a35f41fc8d7701321bd406e85350a66013408ac517033a00e4063404d805633a406e884f1116016c004882b2c9a35ec3ae80550052360c05a8d7d07f235dc0168d03009a0a746ba404d8a7214dc024944d077e35fc2cd855f29420c0c35282831ab500b606e80b500aa00ac01480090a6a14cc0168ce91b0635f466486f5009a0fe46bb80991efa223c6ba819d0a2e21243ae82ed2456346a026c02d199202d46be802b19d20374004847708d2340c0268d7a805b037405a8009022a00b4239846d0106334c6d5804da6560e2412f402d822a037405a804d19a600b402d8d0c805b00a405a8db500aa002401683f51b3202647be8d8d03ca499c6d9404d822a00a402683ff19ae00a41ff80dd02ca499c6dc4165805e002401683ff005207948088d90809b013408a413187fe3442026c05500520ffc688804d19ad045605a822081bb02d40988165016a00ac01480dd19d2360c6be8d03006e04540da87b31af506d600486f500aa14d4299964d105e212c28b819d2189045605a816501ba01540158ce91a0604240888465022903760158009036a0374239846d010633d46d580370f6503760138055001208841fa811102120ffc6cc80dd1b1a0f441ef9193085506d60148d11005201540158cf91a9601f40048db508e600dc084811100c214d429b82bf1b5e3e5c24181b527fe05845fc845517ed0afe0048029005633e401391e707a20afa0b2c0090606059403080b50052002418a8d831afa356c23b85ab1a7a0d3c6bf82ef8da20bba1a7c5370a6618e41268bb1174212d45d4431580aa002411081110212097415f83f507fe366406e8d8c857f01540148db51b220fcc06e8d9c84bb0f441ef91930785059605a813180aa00a40988221021e0592110c02b005233e41ff8cf482cb334c1ff8cd6826301540158ce9021e332205ac13100aa02d459a8d032c960022098c0b500aa2cd405a805502ca088412e80990822)) (q (ReplayFast.packedGroup 6 0xf4400483350e223444a308d00823f1bac0df83cb1ef6026430e410b9a12153c0854115804600dc08a8b352ca2355208ac0230012354c0dd8da281bf008c06f8037022a2cd40e094b51aa504560048db31aaa162449040df801234246878d0d0d8e4efa038c0710046037c68493ed1a19037e011802f01be59446a940df8046043c49680de80e3008c6678cc1166a334a001c0030fea1d7441596410169000e00485350a6e01c4b208447088a000c08f855b0c8e0e7c1e783d1022a33046518cd4822b008c06f8d091a1e00a49f6811481bf09b40044071905a200403880b580860bb40118009016a037c36394f704ce33f424a878a81bf008c6878da51a4e03760879412816b0bb41ef8cc3198202d466a83cf009902d6965800880e320b440082ed07be002405a807119aa330c050c5890d8e4b32038c0b5105a2004176800900e2020e69094f71b4901c605a882d10020bb4011810f00e248ac693407185da008c0af80291a520ffc9f681308053044c0044023814201c42a780290046100404140db8b125a12041c0df01ba036c050802300523434041814d1b1a02d46d98299080636d20a6c0a100e2155406e80090832014cb0a946923220e5c15a82cf096a324c37186788107036c68680df01ba028401180290012334c04182431b565904416880107be100c6c6818b1b69020e66980db1a1a037c06e80a10046358c0a68db307aa220c04188c31b1a29ec692414d8012334c2cb8023005214e436385db04b2174c6928d470b4e03dc2da8d8c81bf008c06f847508de36ac004807104861f02098c00907be0bb466994f71a49037e06d80230052100468640dd81be0372089c6c7135a1a8206fc11300e3008c29a853300e2320c1ce85350a6601c465385350a6601c464180230052100406f80a10a6a14cc29c8071193e10640118009091a14d42998537195a00249b18c551b1a0f3c1e88db319a612dca638cb515c20ce46b140df80e2058406e4071814210d403881650142002406f841b0299037e014802308060fdc0b280091b3a1c4419a407180e20a2400480dd01be0692038c1650142008c00485370a6604c40d08b51168a035406e81a5073a0f9420d80710b1e2d34094953d11de0d720d0c1a1004600a42008d708343036c01481a1034e34320b2c0db039600240b28711125200240b2852113f1059609881610a42148c0b241b5879e36e20b2c0db0142008c1cd8029001214cc1fb84031b3a344420c84d91b2259d463c83cf0cba36e20b0c023001214d42998c83073a59ea098c4350141036e0b280db01ba0024014802307ee100c4fc8d9c81bb008c01483f7075d036e06d81a50012125400480a10bde04a42c780db01ba1944910848909c613942fc841b26e65844006816081bb00242f780dd0253163c385861281bb008c050800901b604c420d80dd021617bc2c781290e0a17e2085c5370a66042c64041318bde163c84e861281bb17bc004858f2a7a1d4438281cd0e7d036e004849b01ba0024050813108320c7406d80230052100c6c88daf1aae0494416880107be0bb466b86b91a5104c605084350227153c050410b8a6e14cc1ce8ca481b70284004914b0262059406d945500120c7429a85370a661064a1e8c7f190214740a740db814200248a594910262059429a85372ca2003408593950226036c63f410b8012059408541a5804600a4201820c82cb1254004413180121254098800900460e6c05094910ca6452cb28800b001a00c40b28699034a1a04372874f0e5a0a5c20d83ec834b00242c785891b720f5466b41658ca61c9c9db89370b1e1f8472641318046100c0144113801214e429a85370a660fc464f8c9909724bd2085c10b001a5942085c4890ca604ac8a592210d46042c20d89690aaa1b149ac410b886a0fb43aa829681b71064a1e40a18052008c00484031b4e163c050871107ee4f046ca40a180460e6c1524023801222f401140718b1217bc05093c10d86227c3828954804700240118d7f0b12036c6be8d79005201c4202810b1b0501c601480db036a35f2011c0db1afa35e4014800900e2044c6c1858f02621dfc3eb880507f635dc2f78d3d0c2e0a8c6b48d2d034e022c0118cc92916356c0b280f12456346c176818b1ae90596004858f0bde185c3798d1b11de4f02011c07d004616b2098cd7d0ec6002424a84811a0605946bd41138bfe04c2038c02901b635f408980db1afa35e40388029034a33241e98d75031606d20d2c00901b635f401481a51aea34f41fd8d7701be00446ad824b038a52c468d41c58a7214dc40882a31a5906960048d7900a63d747da81a38e161c144d2416588d65902098c029034a036e00480db1b06163c38884d7156258442f68711091a15bc6f040db81b651546bc40db8052036c1488d790866002420d848d0c7615bc3838e2e81b74fac6bc407180e2027468180db0052002429c85350a6e14cc09881c51afa068c59f8b45168610cc1fd84051aee360c1f2858f27821c2c3718164838b036c2a781310a6602740388d0300522d140d08d68826301c404e8d0301b614d429981310a9e320c2908c790a6605045634131813a036c01485390a6635f409881c503ca31ca0e2c09d1afa036c03880290a7214d410181c5031e31c40f2c419036b0fec6bb4131813a35f403880290012) (q (ReplayFast.packedGroup 6 0x27469e8d2d1b0618e415685270af601a43d8403b8046496468d4005805e008c00480392976165c29a8537000a119401d8007048650a40ae86470086048c22588350ed6013468b82f91a3101360118009130a00e49d3823b008e167c04e8d3d28ea34b2021c02324b235ea01dc005005e002423780430076090c6d64043804600e400494bb0486348a01dc3d50afe11bc1cd838b08ca009401193bb0012261401c93a70476165c10580470b3e01cc3bc877310e601c4323865110c259d42f08d34805f008c9dd8009130a00e4a5d802f000600b46878cfd1a0233fc688857f07aa18e40754005804600e400494bb000a00bc001802d1a1e33f44978d00805f00240c38d08805b00242cb80230006496468140058012165c0118039043a0a249dd8985274e52ec0028007013a008c0048985007252ec68d8d3d1a5a090c1aa8d7b0f6e20ccb204007804649646bf40058476000400283d51b1e36946dc83f50656366c20c80a5096a10d2002c025000a1ff4441839f0b0636e2002c0250f1e1f143bc8073000a001c02381451a2634646948369136d009e0118009007252ec4c293bb1986331c66281b719ad004e08780532b7d000e01180370012016ca3e8111021203044b64001801200b40098003090200ec000802707a200bc02183f5199900be0118009005e043c3fd804d018d009e01d809d1aee00b400080291b06002400184810cba1b1c2c4802707f235f2013c009090219442a794550e0e1c3405a84bc8003004c01680230122043c3fd8001004e0a9c9be4027813a0152000c02d0046004c048810f007602740008d7701ba200c40a80268003004c01d83cf000100ee00180130076020c048c091079e0f4466a4091813a096a041c009090250b2021c013013a010c6c18cc900520f4c6bf404380260f3c1e88cd50052335a01dc023005a0024001848100260274087888f009a00ec0218055836a360a021c02300121204087888f0312545c9ec85ef27fa138c094841d0ade12c439f403b804600b404c800300121204087888f009a027429c85370076020c69e80431a3619cc1768811101234b43b582f11e9e0c2c09b909a8087008c087922a8077008c016800900061204087888f009a0f7400983cf07fe0152001c013005a027400180231af60f3c1e88dad19a200a46d793ed07fe36aa009c0030026351403e809d1af600b41d58023001200e42cb803b1b2e0264a8b80431b5e0ffc6d5854f0baa15bc04882a11a6a4fb466883df10121d743b5886d098252ac69192cd1b59024601185390a6a14dc299926d180e2fc408f8c008087008c00485970bde0a9c30b403b8006004c04e8d7b004600241fa8daf054e1adc1f98daa804f008c048853b1a59004e04e803b005a010c664802710121dac40188150026360c3ae886d0012120432885370a6634f4a558d7f0b1219740508d7707f235f42a794550e0e1c3464080b587421e02050c02305020024240802d013a00ec0218cc9004e200c40a80232a2e1d7443688090ed6004c6c18d3d295635fc328856f276d004e04e80090ca2008c69e80131a5a13040488d1b1aee4f642f7965d09c604a42d84043807600b404e8023021e1fec01780c72bfe010c011802f021e1fec0638009090214d429b853318f2322c64084351906143c25584571afa039c4e24043804600bc08787fb24aa031a01dc009090200b4011803b005e043c3fd80c70086013692a865c8087010c01d802d0046043c04180230a6e48ac29d8d271a6e57046a4403b808600ec00484810ca2008c33f86c90d8e35940268cd510121de405093ef1a1e00dc9d740a1804608ec71440438076002424086510afe1674021875d10da01c601180090cfe38a4352823b0b9901560118d9b086236ca01dc597001100b604e8003004600246bc8da1005a15942c78da707ea36541ff93cf1b4500b60018da1013a35e402a8ccf005a0f3c0388da4805b0154667803b0eba21b4011802f0012000c6d08481013a35e41d585350a6601c46d2859d01063ba435293c5005a31e463b851b11d5020e11d8153011d00b600484810ca2008c9e2802d1b4e4fec6d183f308ea3654684809928b204b41d0842e805b0024240865100460fd401640718012120401186c7278a26b46d392550219015600480031b42120404e8d7900e2369436393c5135a369c1ff80551b4501c604e8d7907be1d7443683d10012000c6d084810ca21674a038009049e090c6b0403b813a35e400482ed0086020a016cd9507fe02646d184d9005a116a001c023000600ec63380088007000c00480711a06125405a407180e2000c6bc80230a725904416880105da346c05080df1afe043ca268cc881bf0bb468d80dd0143028400440dd85da346c29c8d7f289a48ac66440718006002423280b500e235a406e8d4f0ca6002417f94291ab503760018465016a01c417c8d68816b000c6bc84410756008c59a80b5024a20b440082ed1a36037c06e8cc881bf002429c853700924ecc1df8d7f0b360ed205ac023006e002429a85370a66353c8a59491296a50f49ca95ff195901c601180092966340a001c00308ce11bc232844100e204944168801016901c6011807101be045468680391a12153c1e883ab0046042c098814d023e51520a6c5350a66320a098cd090a9e0f7c3ae859d10da) (ReplayFast.packedGroup 6 0x1a4406a967916c5005e03e8005002a1d5c0228697234a17cc5b28b77096e3b045b54005800a03245b0804500fa005c5b2802d16ee1b94013402d813a01f400280a5019227f48f98b7100ee215c44881fd0f4a1bc43338953005a301435980d506a62274473872f0a0a380ca768b6a813b01f4002801716ca03248f98b7113fa07f43d28b61008a1c9436a802716ee254c62c40278ea6268c39f8ac528120c841a54017814a032403e800513fa47cc5b887a50e92009c00b86d916ee495406a81811119005e00b802706f20294064807d000a27f48f98b7100ee214c3f381fd0f4a1d245b080230c6a18dc31086ad1d962da417b876f2429005e01380a5019201f400289fd23e62dc403b88530fce215c44881fd0f4a2d840228725255a005c0c080d524aa2ddc333809d06a6254c3594027869a001403e836706d602d200bc00500fa029406487a50d1a2d8c392868513fa47cc5b8807710aa222442b889110a607f43a48045002e49545bb866706d61bf40138353065a1aca00bc34d10aa472c06a83670a962ddc2f98a73002e2dba002c0c900fa029416989cf014a03243d2833d23e601f41698a1d0b861d2402281fb000a284c05b8a2324aa1d4c06a813d0b7e2864351873f0be61b9450d91a7142902de06491f300fa02941698a1d0f4a0cf405b40c9840a0dfc08c8045019249d449f919c81930cb48f980a500fa529c10a821b16ea2dc40fd92d900fa2ddc33384e91f721c9440740b78b8602aa05ad25516ed029603e8b73002a01f40528c11016a2f5c19b80b7182603249a180d500fa47cc6028c0a819301f405b8c13002a304405a8bd7066e0b742ed82c5011e087c18740b780fa029405a8bd723e6302c00a8c1113464b6416e8a97000a195c5f540b5802a176c00a807d014a304419e91f3011e02d4a048e9b0232304c06a83751c3d02d603e8c0b062e268c9a18c13180a0352055c6670305029603e80a501aa2f84055925500fa304c00a8c110cce01f454b832d24aa304c608836b2bd255aa055c07d014a3a6c06a40a580fa2a5c03e80a5143e00543d2834100ce47ccad08c0a814b01f4ab580a5002a176c10a808e814b01f45f0804524ea09ac3f792d91825027e28986d1016900560bc8015013e18b4055808f0476454c3ab91f3070a47ac0f1890c813f08ec055808f002a08cc7b28757013d028605b8dd5047e3bd200ac0a10476029428980c9011e1d5c357801523fa1d5c15480dd19dd005611d8e2902c603742cb80151ec10326289823b0f590286052823b023201f43ab80c91f7a02840358e5d1c4e16e40aa8e5a81bb47cc1c28205087903261a2823b02aa02d611d8237011d0296052823b24f902963ab83810476173a050cfbd0f8210f204ec6bb0e8e070a006d349001a5752048c7070e1a1cfa041c1f3067e567a039c8bf0e660bbc7de40718a122eb2037c71301fd017612a946280ab001450940519442284c0028a1c809b061c816404382a225ca01dc6c7117e5a5c51d8168805f0a248fb87be805b2dc45ba895318122db2000c0010c8100ae0009386805300040b9402780024c1a011c00110c9004e7fc8f11022e382480c83bd29464fba004d02b1d4e403a003c9971d3900163a589cf03f6056419c868d000a215c2a484f1000e288c92a80d5027a05dcaf287910cc21f7446e955b0f25001e2a484f1061613dc50d84dd25da2852002c74b03f621d2001c48128210006001800101b60022000c009000600040118d89102e1b1c6ba80291b220ffca068d8c80070014001809d1ad235e401682ff1ab5000e0038001004600240098027000612340158d891a1200ec6d08651094e116c6ca83f51b4e0a9c35b402b8012123400080230056341401d8d8b086227e46c383f51b21000e0138005000635846b782ff1a11009e0118009092a016ca3e82a10775000e00280010006009c6828d6b05fe3572013c00700c2001400485970046009c07680e923b614ec273826901c208a40ff4027800e018400983d5000a00242cb8023004e09a471440278012165c01180390a6a14cc2ba85b324f2017453d8239032612b48c68c830ca6155425c806f0cf5004e0028da51ae6359400182ff1a1d001e0008023000e363c6d2801319a9001e01180390002002400380271996333c6618a7b199a0fd466b82a71d1d009e0038023004e00bc02882572b8500be00080231a3a3484694880707ea347a013c023156e009c68a4007800a0004011821f000e48b413480271a86004c69f4027804600e40048597054e009c9168001008a00bc2b58043020e043c03c8d890f720f22021c023054e00e4021402f80460a9c022922d0012165c01c802f00871fec064402f8002008c004810f00f218540d18d88804f17bc9729534800f00240118027130a001a013c0010046350c69f8013198d001e0008023000e34cc6978d39198a201c1fa8d30800f000401180071b22335c0098da6800f087c04781b7000d0016004802300722b549d394bb047626149dd800519aa331c0138cc3198a335c003c7d10c720b5a002c005005e008c9dd8009130a00e49d394bb0486001c693803b1a45001e00480071b720cac24683ff1b65001e01d8d45000e34d201dc46f2c86220a003c3d50afe0e6c49780eb0c7259d2002c00500464eec0048985007252ec2cb80070076))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a1e8e1b00ba1b3c171850080f313149ac84a707de233a030c04d009e47cc01f80d901c646a421a8205070a1cbc06080bf0c3e1abc15080a725b24e9c08d94bb068619448ff863b098a017c4c984ff1c6e0e1c21183c710ce0da41ba8ac2809f081401f8ef2809b01348fc947f06f5013610295311de500fe08c8079297100de25a8baa806304f40ac868d05be57e41384025a3e62b1a00dc6671dc5004e99b88552396215c3ca854300261db448880a700c23e02009cacb2c162b22004d2550035001e0038eb31821001e77781eb17ad000e04480b101122284044800908fa3c440018031000e3fe4073845f094e40642508e0902e2009411d804d22761dc4009875d04b246647c340079e22000c044803104c6090c814902d01d6403c23c800680130224450800880070224001890f0006176c807803f0112000c070902d08f23c4407a80371d4211cc81386cb009e56d457440f5807e403c044800301c240b423c87b31e21038636385da800700fc23280890006129c22f80e11e2203d412180e71ff1000e0709029011200c470480f50486000c1278ff881eb3c4401f902d01d618ca001c0e100623824814901907a602241218597002612849d6800281c30224058c03d0f6500fe0708f1101ea02c401f87b3011103d607091a31e21038604480e1090219442cb91fd0cfe1b1c05840e1806204ec0758007205240b407a8e8d01c103ae4508089811203ac8168491091a002600490b281d71984044846501b203fc7888031020d03860868f108113022481680e11e2200c40759025201e11b4083c007205223f480083011ff103ae07091671e21038607f8089a04a022407580e1020e3c42070c0e10612495a075c089204a061c788846f201e16541d4810a81130224788849d01621b1c0c380e1a81219f2058c031000e40a2044c0890d8e4edc3298108811300c481493bd000d01360758e08806323440188f11009a40b407093a8809b00c407a8f10806300c4026902d0162124c04480b10926044401840b18062013481693bd02320984044cff9022a0bdc7f6404d892a51f42cb814f10524954943920b2ace191486686c5119100c6018807f27e201342498579216501362478322800f382480785b711061fd43de80b11e2200f40268fed0256043c7fc88c31f0e045c816947d24ae165c329914b29220a240a1831b117608ac003834d045a3f1c04485df04e5043e01e900f0b6e06547c3808f021e011c185947b264603c4b28949d00b6123c962404d81623c4408f8ff9009a0bec800411f85e64002058c13b01623fb408f82f51ff102c605880ff0b2e0484091411f9e22269c816811f091a048e0858009a776002208fd02d0b2e057408441178602400208ad00f01ea3c440959205123e409c2008ea100b60f6c7354111aa62079c57596470011043e8588882821b03fc085c10b0b2e40040868491216504360ae82f91fd9042e2cb812102133fb417c9000820f11bc9de900e81ff40b4182900081fb1634b4140f586063fe2075d13b27f24062073c2f51fd9038613080b19ff20bfc8004073815e02c406a40498b0e01cc02440dfac0e053c01340dd8826316a05ac30105fe00d2052ca3b05d502865a7814f00b102760fd874b0a9a215c41d93970f2a1a2c93f83d3231d01c60e781d703b201a407e819f02e901264b1895e807713d40388bae804f02d401387cb1e55009e0138f390076027473783f7131e3cba01dcf371e12009c79c803b1baa02747378f31016a03dc12683f71e5e17bc55880a128f6012406e40a19e6202d40138f39073611942058f32813b009c9dd8f38804f029401380e11312375479b83d5013a1fdc3b080b51e623c24a5580dc804f211c0708dd507ea3cbc06f84031cde3c2401c80991dea028401380f11155037e05a80df1e6103862018e6f1e624fb405a40df87a203762088f2c816b03747378f35016a3ce406f83fb1e5e5024b4740df81ba39bc06f8f34816b037405a8e6e81bf100479540dda95a3cac79a8f3101ba0fcc797841527fa17bc796840f01be0ca479b40df807637541e88f091312093417080f1054e26aa06ecf35295a3cac1ff8f38807700eca04861880775a0401d40c981320b3201dd5df00763cac15389451cdd02de1208672816b101479a4027808e160c013940a814b0fd4797409d8b06009c1cf403b887e3cc2016c2012629009e0138465006a00b4795840307fe39bc79a8f3101ea153c9f68f2d1baa00ec79b82b11e1100b69e58034804f19840f684651e563ccc15e840307ea39bc79784311e61005e0a78034800b01f400280152a22001400a807d002e05e45b1401780fa001400a8a730eae011418587e5004e2db434b873f002e2274372802c802f001403e830b002a29cc3f2801716de07ec052874d16ca027492a80d506ce04f427c894c813b2dbc2a18b771c064ddc462402780fa0294002801514e607ec0ac8691004e1f8c18587570fca49ac1888b6505ba22744d1802d81aa1e145bb40278e9a49da00bc0a50e9a01f4002801514e61d5c00b86990d822d8c45b802385ca035200bc07d000a0054539801716da07ec3ab80a5008a1cfc8d285f30daa2d945bb80230a1a035410088b723820cb4ac2862b16c5008e1b5837900fa001400a8a7303f602943a6925d23c6214c31a80230a96) (ReplayFast.packedGroup 6 0x2e205ec33f096e304205cca1f1816000425b8453009e2faa041c4b5029e035409e879f0002287c06580731cd90006000956a80e312d45fe40018002035492a8c13152e00ae0268bea8003000450f8013017a000654b850b000a0c2400080f103ee06740028c1108a62e6c42b802b068621d45eb402ba8120dd46094001817200040ad8c03096e00040eb80f1033a30440d88b9a800303c40ce800118222e6c42b8795010500060fb8005008a0d245f580690a8e215c42a885910be1e548e5915700e205d40d780f3005600041be8bd702062f1205cc00506122ff40028c1108a602e41a18a9717ae19a40a0836c817b5a0450f40b998222a5c19f8e9b01bd02d692a8c12813b02d4538403b83ea02bc05e4037806e495401d40758cce251a01dc0372bfe00dc01d84f11d360126100818f0d9a04240e3403780922c2c3cf80370092420457f8515174900de0248b0b006e27a40868afb0976298403a8020806f01245858515141e07d401b8b9d09762a0c034802117a649fc3cc88950e6a2ee2024c4f1009202748f98d510a222e7c96c8a09015e29f405c9395171e0da437180b909d60404010833f02fe04f434e8a0903521e843ca894b172d040637187f281731b8c3f98a7d089a2e9c0ad8021017221043cd808281731104226901b174d02760248b05013a2bfc27d8b030172053c53087130dc62bfc3a88afb073a043c08c811115a210cc25c810115fa256cac08b00822304046ec410f95fe2bec1ce81011ea502e657d809d00922c1405c8a60820322f494084f281732bfc1ce80210f3e02145688aff0e26053c3348035117a376204ec049160a298404e802115f602e410384b5067e2c1c775843316021d243ec8afc8173008457d8a6113d212d45808075867e008403a8b06813b012425d8b0480eb1d240fc80691236461a024c4f10a1637ec6e086e314c207ec024807500421d2c583958510ae202c448833f15f6246c088809d2af60ffc5808af707ae113439140498bfe29840fd86e3160e043c57d958502221d3c33a80490172004c36940b9823217fc0fd8b072b0a044425b8b0102b61a1439d8695094a02e408083ab000a381a088cb070042246c1868eca821f2bec4f48b0714c2150c034843f010a043c25b891b0bb6396a087c74d13d217fc53081fb2b0a2164440933315ea2c043e987a715f9043625a8b0082170a1416183031d610426009805a820f00fc02d40eb8cea2722068c3d3295503060b68618816b02d412940b98c223842010c02123e62eca010cbb701822eec05c8b0900422dd41bb80050bb9008605c8b0901822eec0108b93176e1b641b781f701fd0086068928d15022e140608bbb0e8e02e42a18021141a423c0698acf1135034600980d12d022832068ca8101822eec05c95d31611030696c8a0d018203445ba8bb701722c2494688b281a302e4584850b176e02e458492d911462832060cb930a864b6450680b91612060452c8080817303ac05c8b7506e602e45ba860b0de2001474f40b981a22edc92a8bbb018228340fe810701722e12068c0c1020e2bc2060ce9b01820342083d25517764a345c9836b0db22edc54081fb01ff1424a6640f590ae21543ca91cb02ee075c0d540eba4aa2eea073ca7f1502170453c40e3ab6e261a070ca7f141601a45cc400780d2001c19f821923061aca003c06901e219f40a0803527e24cac707807d000e305205fc3ad21fd02f63018318816310f400140a9a8123e4a044cc8f149e0b2c618407988262ef2035d1f300ab00fc21f404d8e8e07ec00380790f0a013c06a8055009a01ac5f380bc80d7001c3a380790f0a035402a804d009e27f403583451442199c2e3818280d701ac3a3804f13fa0224ab4821f143e541c2e2825110ad022603587472a4a2862026c04d1d35015603c878501aa080402a804d06fd015603c80070e8e013c02a8a13144201e43ab878501aa57bc0358349116d01e6198833b00f22d8c7009381015201a443481ad01a901e6058832d067e0cec03c808903f6001c05f9381182202e45e340bf865a0cfc19d8079011207ec00380bd9422287c05cc62311ed02c619f833b00f22dd494a89fc81132f9c5ba963513f901e619d8747000e01a49c2929f10d2214c42c80a701aa1f9c8ab827d03b2076c069828f02760bd417f8975271a2d945f38bbe809f05ec9c2400780fa01e40448667067e00fc02780050162015403480068163525c06a83431d35022601f8079067e199c3a1807d23e628740fc8069124a208c5ea8c010d4605ac0448b871785022600280091d5501e6027807d23e6001403c8bd917ce218c043c03f144101e603e830b00c300fc03c4017ac0e005a027c309000900763a581e303d24aac9c980a7060a0be405e4009865a013c002807d06920d0c73e806100f21d242e08009143a2f5400e8a94801301f402a807d2b7a1a3454380ab27262f6c09e800880f328846068bd91532114ca914061981624d4608405d97fe2fec5e88413151d013e0269680807f5a04009c32d040a013496c803f009e030405f82a101c647cc1c286af2352018402e93a702360d0c8ff85e5166e004c2ec405d85421ccc93a80bf01c602e401f805c80c3013402782a1040a0e14399927523e600fc07191a9017e1abc05c806100bb021c71485650ace0d2c21a8733098a)) (q (ReplayFast.packedGroup 6 0x2a605490a4808f011c00640a986020bfc87480c31ea5011e0089085007e000ca04837f06120e040f08ae50e620c9c0ab932101c1003687280450006432ca318e411f52023c2cf801d18d2011c916800d1d9217447ef40458006011405c80a901d64394634801d049a0d443e68e4081d702e407c40e1a1d20c0c7a940a981c2004405c80a881c3004484280b9008a00fc00190e500e2092c9348a04817302e407082612109038619680b9008a00fc001830907020dfc572873103c2203205cc0b904c6421400990e90602429205cce41007e0004001807101720044a048e9b0f820a9c764830901ee130a05cc00321ca390486890e701a221b43ae830923e655049d9404580060aac05c801121ce0114131826104aa43940388c691c823ea42bd87b0808b011408c8e40808b02e4008800301c2011487240e18172004c87488fd1ea60c1485240b9807e000c84280b901d63b240708e41049203dc079908523463d4c181801321d103ce0388a0481c302e4001803301e6465ca3780e081e74214001823d0d723ea2075c0f300010386634801c81734d2c15590d10002000c03e823b01d609641328fa904f23904a2f87b522ba1f5407082a1238a02e2070c00301c23b22075c00101d603ce1508c6a81d74344155807121ca1674000823b00063b2407982571f52517c8b0886d081203aa079d0e5000243440018e4108c603ae11a90e681c303dc16a404598d2093400e4001808a038400090e70022144a022c0eb0006001402282571c82038400090e7002243943e0807d000e03c414685c100d22882078c21f000a01f41438227025d03ae0708001209e439a070c003008a09640024045800600140228003000a000487380111d010116132858d008a0384a2d90e6808b39042c68fa9000601147ef82b9055a47dc001807d1d92047449540e1800209642ff8cb901c10006001800121c9038646991b881bf0d241a18a9a80831644020915e819f172406740db94ea4d9c4e640438e1a47d2009c04300265a04021d1f3087e037c1da85a30d8e5a5c2b6816901b622f408988932842010c01c842e81bf0ed436392551ff5010e8e28042818310ec02140bd89e20c4a05cd0d915ae3ea2008d1f301b2004405ac013087e002400140a186ea0b0204fc569151a27d2041c74f030a0b6203ac5db1c1500de01b83651c3100de1e883d520b900b6100802d0212484201ac0051ba237fc17e92f31c1d007601b8a7f003a2e8401a8b8b02b20cc45fa91f3176100d603a82092382007401f8a7f1742050401b866b0de219f401a92250106038471e408380ea00dc00e8ba10cd629fc0a086f1007e282c0fc837506d60dcc5838b9116e6080cb3c8197031a1f043ac80210cfa1bb406087430fe200d45d4810915c64bdc9628fdb27a60a1203ac037003a2e8453f803f176213bc42b879500ea0dd458396790042038410c407594fe00dc00e8ba10a0a32cc0509679004100de5dc9255160e00745d091f31762141c53f813f006e05e45c583312be100de00e8bb924aa053c53f8ba1160e04fc0108ec3004e0cb45dc9255160e00745d091f3176229fc01f874b01c24b3a00eca7f23e62ec40418bb9003a027c03a401d960e47cc5d8809f004229fc1008083177200fc50581fd126624c4333833f016a2e440c680370b7657a44078e670306245c42b87250d121a1c5c58ba90fb6239c0b586010c1207bc3d7801d282d02d653f809f00420cfc0418bb90cce47cc5d8836b2bd1027e0418bb9007e282c8f98bb124c22c1cae98a7e810700dc8f9803f01060214070843f1cb1020e01f85290106032c8f98b07141602bc01f808501c210fc6e44083a3e6020c294803f160e147c50580af013e03ac04280e1087e1b846e491b501b246fa04fc6930851020e53f802123e62ec401f8a0b006e583c42b87951d862e6404280e1087e252c72c85292c2501d6a4b802080e301c474d80751c7e26f47ad8e611c7e0bfc468909080eb5a04038c8d11c7d00ae46587530e29003e3ab963a800318e403e800080170654005800e800f00ac0388a1f000e0cb454b81f300022fac034905522ae21643e08e79181501c60038a9700e20cfc60840719286001e038802b152e001c60180010f3e287c5f5806902961e5c8ab905480e3302c015850b000e300c54b815b027a4942015c0d5016a03540388c110eae00ac19688b680572a5c0158bfd028201d40038c0302b652146058beb08f607e43cf8a1e805701c46088a97097600ac605407580e23044287850907c22ff2038c0d500e2302c92a8c130e862a5c0038c031fd21e7c50f81f900ea2faa038c0b50e962a5c0038c030b76215c448816e802f07ec92e91cd05d1001e54b8017000e302c5f5804d0169001e00b8759096a495425c800723d6287a003cbfd18263044332874317d603c40fc806900e22f5c33e8007058a050419f803506864fc40e840718672249200bc083182602e405e8071068a304433384b50cfa005a038c0bd17ae01c404f8c1080e302e40418c1300e2035204fc349013d02f63e080b880e3135403840b99816020c0158c128107020c198833f17ae05e460840838172037c04183490179020e05c80df01aa020c6058bfd027a07cc60884530cd2005ca938bd706864bca05cd2d9017102f61a2809f813e2dca05cc0bd0106) (ReplayFast.packedGroup 6 0xb2037d1f3170204dc00a802102ba542442b8795067e07f457a94712a9604f40be815b004e016407b801106d203d405e8160802b1d5c1c0806f002a05741a2816502b20cb40b7813d003a47cc20b815682df01bc00a801d24c22bd4165813080f700f47cb406fa3fa144c00886d10d920464930801512ee00740b8806f029e54640b7915300f505c628986d123fa12dc074806b004905be14d801682db0294126806282d700fc02a801700020d1c1ea91be812f270c000408996662d7404b8b3a807f00fc0444051807e014202dc03f00b5036e01f80da813f00fc04f4169807e140a0b3c03f15a103be01f80ee80f700fc03d4127807e049a0b2c03f02cd058e01f856882c300fc5bd415f807e2d7a0aec03f1c91056e01f819a82af00fc8354155807e29720a9c03f15e1054601f93d4829b00fcad9414b807e5082063c03f018d032e01f80ca828b00fc4ed4143807e278a09fc03f13f904ee01f8a06826f00fc4ff4131807e27a2097c03f144504b601f8a1c825700fc4e74129807e290a092c03f1405048e01f89d4824300fc4f6411f807e289208ec03f1461046e01f8a2a822f00fc4ec4115807e279a089c03f1409044601f89d6821f00fc50b410d807e2952084c03f1411040e01f89cc820300fc4e840f3807e28ba078c03f13c1038601f89dc81af00fc4f240c1807e283a05cc03f13ed02de01f89ca816300fc5164085807e10ea03fc03f13bd014e01f80c0809314840244033807e0224019803f00fe014c0428265002e02c42cc8070816300fca6d9562815300fc9f540a580d638d201bc03720ae41341e98e12813700fc00b8089aac2000a040c0112811018e03590be808f018c1cd80810006011c04d4043891a010c13f404780c60204023803f073601c4029932b1cee02241308eb505fe3afa044c00313e2005c0408063073654b403880332c41020604080130111020675a80130101026ea9680168017095400540899dce23f473b83051d7d020677383011d7d018e06c8ec880b74c5c0584047802e000a022c7df0df500a600887c0804b01c400b40238d72089200bc03f002e008c0028025140a0b2c5be8029008a00848f98b970e9200141658b7d251a2e340239255173a03ac53c4047972e2e3457d8181010101169469261068a1f04a04896e8053008c0128005002e28141658b7d251a2e345c4804524c22bec53c832f02b200a2022c023004a00845c48a7923e6104c5cb402580460054022834b008a005c1698024808b005c1698023000a026c74d89f32812293c3e08a49251a152c51f401780fa001c0118b99002a026c2ed928d011e317c00b9215008a323c02387c11d36486464340479732176c047801123e60aa421e803900b652ec0058f60808b50248f780110552078c15d80392976583200bc07d000e008c5cc809b251a317c00a85db011e323413b82b3008a011c647925523e62d1c1458c8715920d2c00b831f0be63212023c07d000e008c5cc809b251a317c1b5807d000e008c5cc809b251a317c1358015191a018c02387ec80c71b6452592b506b22d1c0eb95ff190e018c5644047949601f400380231732026c9468c5f04d60054646885b008e31f45a34047abfe321ca848ac8808b1f04a048e9b190e4864647402580fa285c0118345140a176c047809b045e4a3451f802506d60da42d78a4e804b01f450b8023140a026c9468a3f149647cc526874913ae01f450b8a49004a27cc261813d002e1d4c02c84f1030e1512012d25501d6293a011c023004a47cc0224025a3e602240238025004629246268c8918ba02e40544089808e00940118839035a29246268045168a0564198802918b9011e0118be706861f04023404580fa011c9468be8804b0094011c0230a8610f41848089008a2f9c94680b71592035c5578ab90aa60b7c5669255281229a400883691e3e029482240b7811201149468be7061202dc0708c51189e28d419f950910ae21543ca91cb01d6314c92a8247166103aea8488551112215c448833f06d6199c45c8639030503862a18309011201145f3928d016e07ec0ac8331082632345268029169249542f286d906d603fa014c13d06d200a205bcc6108263122044c3090a8601f41438a8b17da00245f38e8a804701f40448287000e2a2c98b8b59179a47cc5f480f10e9a06b40114089808a2d649818089016e20e4930839914922b1cb3e8c4d18ba2d142118159066200a205bc089008a4c0c5ac80b9016e009205cd2552bfe176205bd1f31492313462e8c8901530ec45a24089808a4c5c9818b590a860c2412a94091d362582022caa1008a0224a0491f307320d0c0548046808b01148f98046808b2a840228343069202a60548c2f191a0b2c52640a98152104c60b82cb146902a62098c4e808b2a842a186f11d360114a4b85132aae130a023cc8714920b2c615404593e62d1c1658b22801b17042e280208003000402280a909a24212000c0450002000c006804718d20a8c0764047817200348728001008e038400891b904aa02da070c00d21ca011c8428be70a263e6a05cc00105420114076800c808f011400190cb003a0934720400d8006011c63490e7001a08ec872803f000202e4130825506920d0c7208fa901863f7c1508ec901ee278c52d8a39082647cc52a40c385ae06dc3e840b9a10a))) (q (q (ReplayFast.packedGroup 6 0x214007808300ae1bc4301852f00a5020e02b807f010a02dc27c808880af020c02b8089a3e603c202bc1430112045402b8101010a02dc99b88591102022c081893b0221022e04280b7011204541ba81430612035c3338728811347cc0788065028a020403e80d680af015c08a80890246021405b91f302c603c40a1850b23da019442a80c5028902260cc92de80af015c946812280af044404280b70a2a050c301808901e21d1415584c9036609ac04584b50a32038402b9215022e270c05f408b810a02dc1b78515028607c4453881f0e8a180c0d98111051205141ce840d080e022c2f388510f861d9c1f1840f01b2025a044c085016e4a342a58122810b495408a95ff0222050c078874d24c23a6c06b832d00fa006c0a288950092216c0ea807e81070104095407d88ca1c0a012c2cb0c461f3c442885d004a190a036c05500050196371851f01d5016601182a880a70154894404b800e2a6454a85c303fa03b2020c07d007d00be12a8236804b16dc10f806c801b003400e40018152004c00093c3005e0094001402f805e000428f80e7013224dc067809124aa0544192400181ce1c4438680a9005e147c92a800100820432000c0a3293e0a4c154804701aa00046e140418b9203940014001a77a100c000402fa8ae1c44073804b25ea14a40178041055100be073804b25ea14a424b849b0aca515c0548711019600bc06a80470002100c6e1402f8e2200ba025d1f3009619dc099404ba3e602a4383870d026619c446d88f107d1010604c8083055100e601c8041019a02d4a044041801e0104292813910fa51b424f403980521d4c460402b80561eb4533402b84c6299a011c03f23e6015402592550296014c0168039054203dc09382a7004600aa029c04b024e0a8401c90a311ae5832015c081042200ac45d9383044500ae07280530ce200aa011c04b0072495407b8127054e0f0406c80230c3e5022011c465002e00cc011809480a7232c2fe857680970164184805900960d0c029404b809600fc06c8059024e11941508039054e029c04680530c3e09541308063014a01943018085201a47cc094804902d202243b689a8810b023401f82a7024e119406c804b00b2014c12a8261014a00e430f806300ca180c11d82a123e602140498fa31f3a0fd41588fa108323e7a049c92f01863f52046c08d00a73a6c029408d809600fc06c8059024e119401c82a70c3e09541308063014a019431c91f3018e32ea032c08d125e3e9a025c03f01b201640938465054200e41538107012602ec8f9806506120b3444e83b30c3e0d0c397934d00920214025816a818f2bbc06e8cbc809746d42b88f1b05d63d8413a841900962be41828eff01a23c8c0de8f24810b02148eb80958002394c1a3892f0529024e06c8059054e04c4029c039018e0a9c01f82a100b204a418480e507021cbc8f980f701b2025404980550f723a4402941318072187c130803901ee47cc0b5405981b200fc150805881a33c746e98f2301a23c9202cd1f300b1049e01f832b024d04a615b825518d5049e00a829e81df1074077410d859e09fc040963681ef026406340c98232032406c8e20819303240148e2a81930e6c07b803907ea032471240f78bfe371207ac7c100a903b684395850e563c4a041c039018d0206040834900f5020603d80e70102020a073c6c90a25038e07180e6805700a4015408d80220232075c0290f110396072802c81b707cc07a401980320642018c333006102f6569800107aa46ca05cce5f148a0c14acd40ab8b82005a04ec0db14f901c61818a4480830044a36809c805300a4007c00f01021862007c0410022003ca048fcc80830044a04859300aa01049e08bc880830a8c008837f03be003c02a83810e5e0d8c262864d08b24102007c07b007e003c35e86cb010206e2007c01100da005c02a804100e249e40e9800e80f7005401f406d806609a202cc02d242a005400b85db01da0214038402d802a00b402c82c923e60b1c086806f023205b4047815300da0cb41a5831700f602e4602836902aa268c094407b80da01bc02c808f002a0d2c18b811902da00b416382c924aa4d0c0ad836b025101668f9815702ba03ac8f98157002a0574016801d059629640368011065a04c405580c123de077c09e815f1232215c09d87db00f601641b4816115b6487c33082dd060d01ee00a806d069600f403d949d1c3502ae0ae91f301ee055a036c02d00da0b1c165801c80df00542ed406d802a054c036806f23e63a6c0ab8131292e0572037c06d005a0b248f98e9b021a02e4a4b814280db01b4a04815480db5024060402d80de47cc01690c9023500b68f9801502a601bc03682d31552049c08c806d00de0b4c5548067014a00540a983410e9600b40aa925528120b9c008813d06d22fcc05e8c24805b0464036806f05a62aa403380a5002a054c1a081fd292e199c1b582e7184a3a6c44e802d228613c418b854906a22a42036c01502a601bc05881010b860d0403692550156056a036c06f002a054c08083410e96048409e806d002d03de00a949702a501be00a802123e62e0409b815d067e542442b88550f2a472c0758af500de552c0be815b01ee268c122816081d70054010950910aa222442b8891067e007492a8e9b02b6199c075950f0d66058439286390e02) (ReplayFast.packedGroup 6 0xfc000802d0bb6046401191fd23e6022a000c011000600a401188bd002e004c44991b900023f4a009c02900b2005c12a8003117a004c1078211004600cc01691f3281a131421a813500be1a7c00a85fb0146006400f4017800622f40098029004600cc01682690056005c0108031112646e400091f4806322f4014802d0e3e29ec02181348057000c0098033117a026c56f8e3b05fe3fda001c033005627bc0358003002e036405c402b806600b401880d9005603f400b80f5220626e41808305004d00c606c8033006200fc00b8071213100c6019826914ce005c039802314f600a4085402d861201ea010c0110075007602d803080330aac00c4015a62e00c2007cbe7006100368f9801d0232003c01e806d000a00b400b928d001a01a40b380c10212152c092400d802e0054006806f01050076007803d2bfe053401b80c10212044c07c804524c20074010838d04dd011600e87452a0e005474d8021001a0cb40f580630dee3b2a01bd5ff023200f401b801500de005c0068069010500de9308119007a026c0348054801f012402291f3001e00dc38d848b023203e4045803e806f47cc007848d092200da024c081053d011692a8084807b007402991f314fa238c470804114e600f40408a83008a298499b854b14ee4a341ad8030808b498401ec04114e629e400e805323e629f401085db01c6583c42b8891007a298474d9255065a2a0c0318ecb0dee3b8a01ec01d23e602749468a7706d2018a01dce65072900964828024806347cc03a8309006201940464031801e01d461e8031008a084c01e809f0076023456d8749154e198492a8b272a76306c1a18078807b024c0228213023601d401e8309154e0d0c04681f90282128c60d404580fe011402b8bc30236003c0248b27015a0dc4762407f808a2f0c3038c3c809300c402280571786003c03a820100fe06340e481470a521264290857328ae31041b98662808b00c461e8075154e0c24046803d0686306c04491ef1882199c04b934300920b7461d86030f261b5c27e8044812f01d404491ef188200f41a18c1b06120234553967f164d0226018800f01120804593807506120234553803d0686306cb3f8c40807b00c4553800f00b209ec74d940906fe0e045938c4103be1cbc0508361007a249c4cb408d811a30fa01dc097188100c605280310075025e03280968077026403a8aad014e02345558aa70f820d0c01d40a7a3e64984553854b14c902668f98aa70102023201dd2ed153900c6052803b0132027c0538c47188201d4aff8b2d0f820d0c0188c20814f00ec04c809f014a01d48f9800f187e01045e182171836495402c82df164e09ac3c983690fd6041204fc07523e60e64620409980ea0c24046c065011a025a01dd1f30de201d401d820101323a6c9bc80a68133080403a9379013100ee8f98075013e00ec59383090131029e03a83431d2900ee05291f3014e02a401d811a81530dbc36c80fe814f01d461e809906923a6c2a58b28814b029461391f300ca308a052c30900e9025e04c8c46811b019404b8c430e9a2aac03a821705ca307a032c09900ca2ab4052809900ca1d2c0fe80752a12215c046834310ea3082046c09900ca3a6c5968079827a0cfc046406580ca01d4053833f24aa02a409e808d0686010403c40a980820352053c0a700cb1d2c2a1800f00b2495413580a914ca01f41098065154a534442987e701562a7c044c089062502ae1b49288815301d492a821713620294057813d0152084c7698507015502be2098b208153019403a821703fa04f40548c1d183201dc27c80ab815e036a054c74b0a86003c0ac952703ba1984278871a814b026403a80b101e604743a49255024207dc0528857042e047c43a8052814b02c43a482308133024404c80f30162180c284866726f6239c09087251d36014c196880e81331d1c03a8099014a2aac74d8343183e548c61740a5814a00fa053c0411509029604c8075014a3a6c554834308263072052c35710ae224405580990cce0e34359409983fa02645958b291646170433386ad0e5654a204cc1fd0d7621544448099014a574c55540a58c06143437f40999886525c5544097a4aa2caa04ac0912a12215caa28891071d024e0208bc2812307f40fd8052811b00440134075805a00fa02ac00d00e9004600887c1020e0244249848f001e00de02a88928023004401f80910926041c01e861f0066022a008c03f0122123c2498107002204d4449803d0c3e023401984b50aae005caff9471240a25b407780e91c8e00dc17d84ce812347cc0488e9b029d024604890b9007e024c1a484c68127005476e834a812316a40838033007e459c045c017001e022a046c03f002e459c0098107006600a48f9808b80aa02f2042c0230195020e02a8e5a80e301c472f407380e60e5203fc05712e901ce811829a80af015c8f980b480af3a6c0654047808257642a18047007e002474d40478a86014c0658073008d014e04280b723e6014c09580cb0166011e02a804680a701ac0298115010a02dc8f981630106050c07891ed10a62084007805700fe02048f781e300060164a2b808b0202039496387b9022d022e02b91f3001e0164a2b806b010a02dc0b18083028603c48f68853108601fc946916b02464a7408b4089891a2b6a029c14323e6)) (q (ReplayFast.packedGroup 4 0x2244000802100fa00b4011801101f500060038041001e0054004874d06860cb4184804f000100560038041001e0d0c1848003002a00a400b801903f249543a481590d1a011436e813d00ae549c008c6610071003e00380410612000c008874d004a003ca048042802301040258014800700440048343000600bc00e4003808200441a48009000500460208011007e003c01381fd0d76215c448851300020104003803d0035009e020801500320cc4013813d00ab3a6c022403f800e0b2c01f401b80360152023c067008d001e02080068097005c014807907060112001c003000d0126033804a80070174001936700b60122001c0070c46000c04888f680bb001c00180150292005a02dc1f900d2001c311805b0056531400f405b800e188c069899f11e6005a000c0011cf9002600080088097000402540478002011a017c001005d00e6000803880a3000402840598002037a01ac0010069001e0008006809b000402640578002017202ac00100c10016000800480930004146404580020352021c001153500f60008e00807700044a9403780025452019c001027d00c6000812e805b0004543402b800204b2014c001181d008e0008a8e8043000454c401f8002021a00cc00117a9005e0008c0c802b000454a40138002043a001cbe90003) (q (ReplayFast.packedGroup 2 0x1c02080010056014c001801f0012001401985c306820252004c0410002014c001801f00a20d0c03c805480070204020800100a600ac018804d002500060008119001a000c0238037006a002c4f7808e80070104000807b0076003400280490191000600380410612000c007832d0686005403b805910ae) (ReplayFast.packedGroup 0 0x23e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31429 : (runProg 6 (evenMask 217) (s31429,get4 s31429 0) p31429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h76 h82 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R (R Z7515 u40 40) u88 88) u94 94),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4771,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1942 38),Z5404,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2761 38),(R Z6794 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3829,Z7643,(R Z190 u100 100)⟩,⟨(R Z1071 u81 81),(R Z4935 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2165 108),(R Z5775 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3016 u90 90),(R Z6921 u94 94),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4116 u76 76),(R Z7779 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1301 26),Z5067,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2358,(R Z6115 u88 88),Z2358,Z2358⟩,⟨Z3201,(R Z7071 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4504 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5218,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2546 49),Z6561,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z7308 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7543 u88 88),Z35⟩,⟨Z922,Z4797,Z922,Z922⟩,⟨Z2010,Z5442,Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6819,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R Z7688 u94 94),(R u65 Z238 65)⟩,⟨(R u82 Z1108 82),(R (R Z4956 u76 76) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R Z6952 u40 40) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,Z7817,(R u1 Z414 1)⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨Z2381,(R Z6267 u40 40),Z2381,Z2381⟩,⟨(R u63 Z3234 63),Z7101,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5295 u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6631 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7345 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3724,(R Z7571 u40 40),(R u82 (R u65 Z71 65) 82)⟩,⟨Z977,Z4845,Z977,Z977⟩,⟨Z2083,Z5505,Z2083,Z2083⟩,⟨(R Z2883 u40 40),(R Z6841 u40 40),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z287,Z3980,(R (R Z7716 u40 40) u94 94),Z287⟩,⟨Z1183,(R Z5000 u76 76),Z1183,Z1183⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5959,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3107 108),(R Z6988 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4288,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1414,(R Z5151 u100 100),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7120 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z715,Z4716,Z715,Z715⟩,⟨Z1808,(R Z5317 u100 100),Z1808,Z1808⟩,⟨Z2664,Z6716,Z2664,Z2664⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7609,Z141⟩,⟨(R u82 Z1010 82),(R Z4904 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2134,(R Z5670 u100 100),Z2134,Z2134⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4053 u76 76),Z7747,(R u79 Z334 79)⟩,⟨(R u26 Z1238 26),(R Z5047 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2330,(R Z6047 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z7018 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5193,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2524 49),(R Z6467 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7145 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4747 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1874 38),(R Z5360 u120 120),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2707 49),Z6746,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,Z7451,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R Z7521 u88 88) u94 94),(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4780,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5410,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u38 Z2770 38),(R (R Z6799 u40 40) u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z194,Z3847,Z7648,Z194⟩,⟨Z1076,(R Z4940 u76 76),Z1076,Z1076⟩,⟨Z2172,(R Z5784 u100 100),Z2172,Z2172⟩,⟨(R u63 Z3023 63),Z6931,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z383,Z4127,Z7793,Z383⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5071,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u38 Z2362 38),(R Z6143 u40 40),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3211,(R Z7083 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4568 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5237 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z6575 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7316 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R (R Z7549 u40 40) u88 88),(R u1 Z40 1)⟩,⟨Z949,Z4806,Z949,Z949⟩,⟨Z2024,(R Z5466 u100 100),Z2024,Z2024⟩,⟨(R u127 Z2846 127),Z6826,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3879,(R Z7694 u94 94),(R u38 Z251 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4963 u76 76) u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2218 108),Z5846,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,(R Z6958 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4224,(R Z7828 u40 40),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),(R Z5099 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2393,Z6287,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z7107 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,Z4672,Z692,Z692⟩,⟨(R Z1763 u102 102),(R Z5300 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6651 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R Z7355 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R Z7586 u94 94),(R u1 Z92 1)⟩,⟨Z987,(R Z4864 u100 100),Z987,Z987⟩,⟨Z2108,(R Z5588 u100 100),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6848,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4000,(R Z7730 u94 94),(R Z296 u102 102)⟩,⟨Z1189,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1189,Z1189⟩,⟨Z2295,Z5991,Z2295,Z2295⟩,⟨(R u108 Z3113 108),(R Z6994 u40 40),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z503,Z4300,Z503,Z503⟩,⟨(R u96 Z1438 96),(R Z5155 u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2477 u44 44),(R Z6391 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7125 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4732,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1814 u100 100),Z5326,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R Z6724 u40 40),Z2669,Z2669⟩,⟨Z3531,(R Z7409 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3773,(R Z7615 u40 40),Z159⟩,⟨(R Z1021 u88 88),(R (R Z4911 u76 76) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,(R Z5702 u120 120),Z2142,Z2142⟩,⟨(R u26 Z2981 26),Z6883,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R Z7753 u40 40),(R u79 Z343 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5052 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7032,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4444,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),Z5200,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2528 113),(R Z6495 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7154 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),Z4751,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5378 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2724,Z6767,Z2724,Z2724⟩,⟨Z3591,Z7488,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R Z7527 u88 88),(R u65 Z23 65)⟩,⟨(R u82 Z903 82),Z4784,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1989,(R Z5415 u120 120),Z1989,Z1989⟩,⟨Z2797,(R Z6807 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R Z7653 u40 40),(R u1 Z213 1)⟩,⟨Z1084,(R Z4946 u76 76),Z1084,Z1084⟩,⟨(R u108 Z2176 108),(R Z5788 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z394,(R Z4152 u100 100),(R Z7800 u40 40),Z394⟩,⟨Z1364,(R Z5078 u100 100),Z1364,Z1364⟩,⟨(R u38 Z2366 38),Z6163,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3220,(R (R Z7088 u40 40) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5255 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6595,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R Z7321 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z7561 u88 88),(R u65 Z63 65)⟩,⟨(R Z964 u81 81),Z4812,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2029,(R Z5472 u100 100),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6830 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3883,(R Z7702 u94 94),(R u38 Z263 38)⟩,⟨Z1154,(R Z4984 u76 76),Z1154,Z1154⟩,⟨(R u108 Z2225 108),Z5859,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),Z6972,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4241 u120 120),(R Z7832 u40 40),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z5117 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2400 u102 102),Z6319,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7111 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4688,Z696,Z696⟩,⟨Z1772,(R Z5307 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2635 113),Z6671,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7370 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7590 u40 40),(R u65 Z117 65)⟩,⟨Z995,Z4894,Z995,Z995⟩,⟨Z2113,(R Z5615 u100 100),Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z6855,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4024,(R Z7734 u40 40),Z300⟩,⟨Z1198,(R Z5034 u76 76),Z1198,Z1198⟩,⟨Z2312,Z6007,Z2312,Z2312⟩,⟨(R u108 Z3117 108),Z7000,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4312,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1455,Z5179,Z1455,Z1455⟩,⟨Z2494,Z6412,Z2494,Z2494⟩,⟨(R u127 Z3293 127),Z7129,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4736 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,Z5345,Z1822,Z1822⟩,⟨Z2688,(R Z6734 u88 88),Z2688,Z2688⟩,⟨Z3545,Z7422,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3799,Z7629,Z164⟩,⟨Z1046,(R Z4920 u76 76),Z1046,Z1046⟩,⟨Z2146,(R Z5763 u100 100),Z2146,Z2146⟩,⟨Z2997,(R Z6890 u94 94),Z2997,Z2997⟩⟩,⟨⟨Z353,(R Z4092 u76 76),Z7765,Z353⟩,⟨(R Z1287 u81 81),(R Z5056 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,(R Z6075 u40 40),Z2348,Z2348⟩,⟨Z3177,(R Z7054 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z579,(R Z4460 u120 120),Z579,Z579⟩,⟨(R u26 Z1517 26),Z5204,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2534 113),(R Z6519 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7162,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4756,Z758,Z758⟩,⟨Z1923,Z5393,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6773,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7498 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R (R Z7532 u40 40) u88 88),(R u65 Z28 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4793,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2004,Z5438,Z2004,Z2004⟩,⟨(R (R Z2803 u102 102) u120 120),Z6815,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7670 u40 40),(R u65 Z227 65)⟩,⟨Z1091,(R Z4950 u76 76),Z1091,Z1091⟩,⟨Z2180,Z5823,Z2180,Z2180⟩,⟨(R u127 Z3051 127),Z6944,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4172,Z7812,(R Z403 u88 88)⟩,⟨Z1370,Z5084,Z1370,Z1370⟩,⟨Z2375,(R Z6251 u94 94),Z2375,Z2375⟩,⟨(R Z3227 u94 94),(R Z7096 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5274 u100 100) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6615,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3437,Z7331,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3716,(R Z7565 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),(R Z4835 u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5493,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2872,(R Z6836 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z276,Z3922,(R Z7710 u94 94),Z276⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4992 u76 76) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2274 108),(R Z5869 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,(R Z6982 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z455,Z4252,Z7852,Z455⟩,⟨Z1404,Z5134,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6343,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7116,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,(R Z4700 u120 120),Z706,Z706⟩,⟨Z1787,(R Z5311 u120 120),Z1787,Z1787⟩,⟨Z2652,Z6703,Z2652,Z2652⟩,⟨Z3506,(R Z7381 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7595,(R u65 Z128 65)⟩,⟨(R u82 Z1000 82),Z4900,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2125,(R Z5650 u120 120),Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R Z6865 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4040 u120 120),(R Z7741 u40 40),(R u15 Z318 15)⟩,⟨Z1205,(R (R Z5039 u76 76) u120 120),Z1205,Z1205⟩,⟨Z2326,Z6027,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z7013,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4344,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨Z2504,Z6445,Z2504,Z2504⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7136,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4743 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5350,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2697 u100 100),Z6738,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3550,(R (R Z7437 u40 40) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z173,Z3814,(R (R Z7636 u40 40) u94 94),Z173⟩,⟨Z1053,(R (R Z4927 u76 76) u100 100),Z1053,Z1053⟩,⟨Z2156,(R Z5770 u100 100),Z2156,Z2156⟩,⟨Z3012,Z6899,Z3012,Z3012⟩⟩,⟨⟨Z367,(R Z4108 u76 76),(R Z7769 u40 40),Z367⟩,⟨(R u26 Z1294 26),Z5061,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2352,Z6095,Z2352,Z2352⟩,⟨Z3196,Z7065,Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),Z4488,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5209,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6543 u40 40),Z2541,Z2541⟩,⟨Z3359,Z7172,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),Z4766,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1932 38),Z5398,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2744 113),Z6778,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R (R Z7505 u40 40) u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7518 u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4772,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),(R Z5405 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2767 38),(R (R Z6795 u88 88) u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3830,Z7644,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u81 81),(R Z4936 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2166 108),(R Z5779 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3017 u90 90),(R Z6925 u40 40),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4120 u76 76),(R Z7781 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1304 26),Z5068,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2359 38),Z6131,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3203,Z7080,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),Z4508,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5219 u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2547 49),Z6563,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R (R Z7309 u88 88) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7544 u88 88),(R u1 Z36 1)⟩,⟨Z940,Z4798,Z940,Z940⟩,⟨Z2015,Z5450,Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6820,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R Z7689 u94 94),(R u65 Z239 65)⟩,⟨(R u82 Z1109 82),(R Z4959 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2212 u44 44),(R Z5835 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6955 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4192,(R Z7819 u40 40),(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R Z5092 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2384,Z6271,Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z7104,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4660,Z689,Z689⟩,⟨(R (R Z1760 u100 100) u102 102),Z5296,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R Z6639 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7346 u40 40) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7577,Z88⟩,⟨Z978,(R Z4846 u120 120),Z978,Z978⟩,⟨Z2087,(R Z5506 u120 120),Z2087,Z2087⟩,⟨(R Z2884 u40 40),Z6845,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z290,Z3984,(R (R Z7717 u40 40) u94 94),Z290⟩,⟨Z1185,(R Z5001 u76 76),Z1185,Z1185⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5967,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3108,(R Z6989 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u26 Z478 26),Z4296,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 Z1425 96),(R Z5152 u100 100),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2454,(R (R Z6375 u40 40) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z7121 u40 40) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4720,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1809,Z5323,Z1809,Z1809⟩,⟨Z2665,(R Z6717 u88 88),Z2665,Z2665⟩,⟨Z3524,Z7397,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3767,Z7610,Z146⟩,⟨(R u82 Z1011 82),(R Z4905 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2135,(R Z5671 u100 100),Z2135,Z2135⟩,⟨(R u26 Z2972 26),Z6878,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4055 u76 76),(R Z7750 u40 40),(R u79 Z335 79)⟩,⟨Z1273,(R Z5049 u76 76),Z1273,Z1273⟩,⟨Z2338,Z6051,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7019 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5195,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2525 113),Z6479,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4748 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z5361,Z1897,Z1897⟩,⟨(R u49 Z2713 49),Z6747,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3578,(R Z7472 u40 40),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7522 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4781 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5412 u120 120),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u38 Z2773 38),(R Z6803 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,Z7649,(R u1 Z200 1)⟩,⟨Z1078,(R (R Z4942 u76 76) u100 100),Z1078,Z1078⟩,⟨(R u108 Z2173 108),(R Z5785 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3024 63),(R Z6932 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z386,Z4132,Z7794,Z386⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨(R u38 Z2363 38),Z6147,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3214,(R (R Z7084 u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4572 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5244 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6579,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z7317 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R (R Z7550 u40 40) u88 88),(R u1 Z42 1)⟩,⟨Z951,Z4809,Z951,Z951⟩,⟨Z2025,(R Z5469 u100 100),Z2025,Z2025⟩,⟨(R u127 Z2847 127),Z6827,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3880,(R Z7695 u94 94),(R u38 Z260 38)⟩,⟨Z1129,(R Z4964 u76 76),Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z5849,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,Z6969,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R Z7829 u40 40),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),Z5100,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2395 u102 102),Z6291,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3241 63),Z7108,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,Z7359,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R Z7587 u94 94),(R u1 Z104 1)⟩,⟨Z988,(R (R Z4865 u100 100) u120 120),Z988,Z988⟩,⟨Z2109,(R Z5595 u120 120),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6849 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4004,(R Z7731 u94 94),(R Z297 u102 102)⟩,⟨Z1192,(R (R Z5019 u76 76) u100 100),Z1192,Z1192⟩,⟨Z2300,Z5995,Z2300,Z2300⟩,⟨(R u108 Z3114 108),Z6997,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4301 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5156 u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),(R Z6395 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7126 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4733 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1815 u100 100),Z5340,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2670,Z6728,Z2670,Z2670⟩,⟨Z3536,(R Z7410 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R Z7616 u40 40),Z160⟩,⟨Z1023,(R Z4914 u76 76),Z1023,Z1023⟩,⟨Z2143,Z5704,Z2143,Z2143⟩,⟨(R u26 Z2984 26),Z6886,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4072 u76 76),Z7757,(R u79 Z344 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5053 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2344,Z6067,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z7034,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),Z5201,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),(R Z6499 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7155 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4752,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),(R (R Z5379 u100 100) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6768 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7491 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7528 u88 88),(R u65 Z24 65)⟩,⟨(R u82 Z906 82),Z4786,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1998 u40 40),(R Z5416 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6808,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7657,(R u65 Z221 65)⟩,⟨Z1085,(R Z4947 u76 76),Z1085,Z1085⟩,⟨(R u108 Z2177 108),Z5818,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),Z6937,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z397,Z4160,(R Z7801 u40 40),Z397⟩,⟨Z1366,Z5080,Z1366,Z1366⟩,⟨Z2367,Z6235,Z2367,Z2367⟩,⟨Z3224,(R Z7092 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R Z4588 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6599,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3433,Z7322,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3704,(R Z7562 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z965 u81 81),Z4826,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2065,Z5488,Z2065,Z2065⟩,⟨(R Z2855 u120 120),(R Z6831 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u38 Z267 38),Z3884,(R Z7703 u94 94),(R u38 Z267 38)⟩,⟨Z1168,(R Z4987 u76 76),Z1168,Z1168⟩,⟨Z2241,(R Z5860 u120 120),Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z6974,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4243 u120 120),Z7841,(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z5124 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6323 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7112,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4692,Z697,Z697⟩,⟨Z1782,Z5308,Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6691,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z7374,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7591,(R u65 Z118 65)⟩,⟨(R Z996 u18 18),Z4897,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2116,(R Z5616 u100 100),Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R Z6856 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,Z7738,(R u15 Z308 15)⟩,⟨Z1201,(R Z5036 u76 76),Z1201,Z1201⟩,⟨Z2313,Z6015,Z2313,Z2313⟩,⟨Z3119,(R Z7002 u40 40),Z3119,Z3119⟩⟩,⟨⟨(R Z510 u90 90),Z4320,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1468,Z5183,Z1468,Z1468⟩,⟨Z2495,(R Z6423 u40 40),Z2495,Z2495⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7130 u40 40),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z5346,Z1828,Z1828⟩,⟨(R (R Z2694 u100 100) u120 120),Z6735,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3546,(R Z7423 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3800,Z7631,Z165⟩,⟨Z1048,(R Z4921 u76 76),Z1048,Z1048⟩,⟨Z2153,(R Z5764 u100 100),Z2153,Z2153⟩,⟨Z3002,Z6891,Z3002,Z3002⟩⟩,⟨⟨Z356,(R Z4096 u76 76),Z7766,Z356⟩,⟨(R u26 Z1289 26),Z5057,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2349,Z6079,Z2349,Z2349⟩,⟨Z3185,Z7055,Z3185,Z3185⟩⟩,⟨⟨Z586,Z4464,Z586,Z586⟩,⟨(R u26 Z1518 26),(R Z5205 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2535 113),(R Z6523 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R Z4758 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1929 38),(R Z5394 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2738 113),Z6775,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7500 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7536 u88 88),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4794,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2006,Z5439,Z2006,Z2006⟩,⟨(R Z2804 u102 102),Z6816,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3869,(R Z7672 u40 40),(R u65 Z232 65)⟩,⟨Z1092,(R Z4951 u76 76),Z1092,Z1092⟩,⟨Z2181,Z5824,Z2181,Z2181⟩,⟨(R u127 Z3056 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4176,Z7813,(R Z404 u88 88)⟩,⟨Z1371,(R Z5085 u120 120),Z1371,Z1371⟩,⟨Z2377,Z6255,Z2377,Z2377⟩,⟨(R Z3228 u94 94),Z7097,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z669,(R Z4640 u120 120),Z669,Z669⟩,⟨Z1712,(R Z5275 u100 100),Z1712,Z1712⟩,⟨Z2594,Z6619,Z2594,Z2594⟩,⟨Z3439,Z7340,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7566 u88 88),(R u65 Z68 65)⟩,⟨Z970,Z4836,Z970,Z970⟩,⟨(R (R Z2080 u102 102) u120 120),Z5499,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2874,(R Z6837 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z281,Z3950,(R Z7711 u94 94),Z281⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4995 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2280 108),(R Z5870 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3100 108),(R Z6983 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨(R u26 Z1408 26),(R Z5135 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6347,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z7117,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4704,Z708,Z708⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨Z2655,Z6707,Z2655,Z2655⟩,⟨Z3510,Z7392,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7596,(R u65 Z129 65)⟩,⟨Z1004,(R Z4901 u120 120),Z1004,Z1004⟩,⟨Z2130,(R Z5651 u120 120),Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z6866 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,Z7744,(R u15 Z320 15)⟩,⟨(R Z1207 u32 32),(R Z5040 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2327,Z6031,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z7014,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5190 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6455,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z7138 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4744 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5351,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6739,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3566,(R Z7441 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z3823,(R Z7640 u94 94),Z179⟩,⟨Z1057,(R Z4930 u76 76),Z1057,Z1057⟩,⟨(R Z2162 u44 44),(R Z5772 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3013 u90 90),Z6900,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z370,(R (R Z4109 u76 76) u120 120),Z7773,Z370⟩,⟨(R u26 Z1295 26),(R Z5063 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2353 38),Z6099,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3198,Z7066,Z3198,Z3198⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5210,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6547,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7296 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),Z4767,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1933 38),Z5399,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2745 113),(R Z6782 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7509 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R (R Z7519 u88 88) u94 94),(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4774 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1944 38),Z5406,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2768,(R Z6796 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3831,(R Z7645 u40 40),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1074 u81 81),(R Z4937 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2168,(R (R Z5780 u100 100) u120 120),Z2168,Z2168⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨(R Z379 u40 40),Z4124,Z7784,(R Z379 u40 40)⟩,⟨(R u26 Z1307 26),Z5069,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2360,Z6135,Z2360,Z2360⟩,⟨Z3208,Z7081,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),Z4512,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5220,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2549 49),Z6567,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7310 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7546 u40 40) u88 88),(R u1 Z37 1)⟩,⟨Z941,Z4800,Z941,Z941⟩,⟨Z2016,(R Z5451 u120 120),Z2016,Z2016⟩,⟨(R u63 Z2821 63),Z6821,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z244,Z3877,(R (R Z7690 u40 40) u94 94),Z244⟩,⟨Z1112,(R Z4961 u76 76),Z1112,Z1112⟩,⟨(R Z2214 u44 44),Z5839,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z6956 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4204,(R Z7820 u40 40),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),Z5095,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2386,Z6279,Z2386,Z2386⟩,⟨(R u63 Z3237 63),Z7105,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4664 u120 120),Z690,Z690⟩,⟨(R (R Z1761 u100 100) u102 102),Z5297,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R Z6643 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7350 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7581 u40 40) u94 94),(R u1 Z89 1)⟩,⟨Z979,Z4847,Z979,Z979⟩,⟨Z2104,(R Z5507 u120 120),Z2104,Z2104⟩,⟨(R Z2885 u40 40),Z6846,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z294,Z3988,(R Z7727 u94 94),Z294⟩,⟨Z1186,(R (R Z5014 u76 76) u100 100),Z1186,Z1186⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5971,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6990 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z481,Z4297,Z481,Z481⟩,⟨(R u96 Z1427 96),(R Z5153 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6379 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z7122 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R Z4724 u120 120),Z719,Z719⟩,⟨(R Z1812 u100 100),(R Z5324 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,⟨Z3525,(R (R Z7400 u88 88) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,Z3769,Z7611,Z156⟩,⟨(R u82 Z1012 82),(R Z4906 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2136,Z5698,Z2136,Z2136⟩,⟨Z2977,Z6881,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z4056 u76 76),(R Z7751 u40 40),(R u79 Z340 79)⟩,⟨Z1274,(R Z5050 u76 76),Z1274,Z1274⟩,⟨Z2339,Z6055,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z7020 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4432 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),Z5196,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2526 113),Z6483,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4749 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z5374 u100 100),Z1911,Z1911⟩,⟨(R u49 Z2717 49),Z6764,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3579,Z7484,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7523 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4782,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5413,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2775,(R Z6804 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z201 1),Z3854,Z7650,(R u1 Z201 1)⟩,⟨Z1079,(R Z4944 u76 76),Z1079,Z1079⟩,⟨(R u108 Z2174 108),(R (R Z5786 u100 100) u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3025 63),Z6934,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4140,Z7795,Z390⟩,⟨Z1362,Z5073,Z1362,Z1362⟩,⟨Z2364,Z6155,Z2364,Z2364⟩,⟨Z3215,(R Z7085 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4576 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6587,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3399,(R Z7318 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R (R Z7551 u40 40) u88 88),(R u1 Z44 1)⟩,⟨Z952,(R Z4810 u120 120),Z952,Z952⟩,⟨Z2027,(R (R Z5470 u100 100) u120 120),Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6828,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3881,(R Z7696 u94 94),Z261⟩,⟨Z1130,(R Z4965 u76 76),Z1130,Z1130⟩,⟨(R u108 Z2223 108),Z5853,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),Z6970,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R Z7830 u40 40),(R u65 Z441 65)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨(R Z2396 u102 102),Z6311,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),Z7109,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4680,Z694,Z694⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6663,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,Z7588,(R u65 Z115 65)⟩,⟨Z989,(R Z4866 u100 100),Z989,Z989⟩,⟨Z2110,(R Z5613 u100 100),Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z6853,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4012 u100 100),(R Z7732 u94 94),(R Z298 u102 102)⟩,⟨Z1194,(R (R Z5020 u76 76) u100 100),Z1194,Z1194⟩,⟨Z2301,Z5999,Z2301,Z2301⟩,⟨Z3115,Z6998,Z3115,Z3115⟩⟩,⟨⟨(R Z507 u76 76),(R Z4303 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1447,Z5174,Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6399 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),(R Z7127 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4734 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,(R Z5342 u100 100),Z1817,Z1817⟩,⟨Z2671,Z6729,Z2671,Z2671⟩,⟨Z3540,Z7413,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R Z7617 u40 40),Z161⟩,⟨Z1025,(R (R Z4918 u76 76) u120 120),Z1025,Z1025⟩,⟨Z2144,Z5707,Z2144,Z2144⟩,⟨Z2986,(R Z6887 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),(R Z4076 u76 76),Z7763,(R u79 Z346 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5054 u76 76) u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2345,Z6071,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z7035,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1508,Z5202,Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z6503 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,(R Z7156 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),Z4753,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),(R Z5380 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6769,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R (R Z7494 u40 40) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7529 u88 88),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z4787,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R Z2001 u40 40),Z5417,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u120 120),Z6809,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,Z7664,(R u65 Z225 65)⟩,⟨Z1086,(R Z4948 u76 76),Z1086,Z1086⟩,⟨(R u108 Z2178 108),Z5819,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z6939 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4164,(R Z7802 u40 40),(R Z400 u88 88)⟩,⟨Z1367,Z5081,Z1367,Z1367⟩,⟨(R u38 Z2368 38),(R Z6239 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3225 u94 94),(R Z7094 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4624,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6603 u40 40),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z7329,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R Z7563 u88 88),(R u65 Z65 65)⟩,⟨(R Z966 u81 81),(R Z4828 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5490,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2863,(R (R Z6832 u40 40) u94 94),Z2863,Z2863⟩⟩,⟨⟨Z268,Z3885,(R Z7708 u94 94),Z268⟩,⟨Z1171,(R (R Z4988 u76 76) u120 120),Z1171,Z1171⟩,⟨(R u108 Z2269 108),Z5864,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3096 u44 44),(R Z6975 u40 40),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4244 u120 120),Z7850,(R u65 Z450 65)⟩,⟨Z1402,Z5126,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6327,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7114,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4693,Z702,Z702⟩,⟨Z1783,Z5309,Z1783,Z1783⟩,⟨Z2645,Z6695,Z2645,Z2645⟩,⟨Z3501,Z7375,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7593,(R u65 Z126 65)⟩,⟨(R u82 Z998 82),(R Z4898 u120 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2121,Z5643,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6860,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4032,Z7739,(R u15 Z309 15)⟩,⟨(R Z1203 u32 32),(R Z5037 u76 76),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2315,Z6019,Z2315,Z2315⟩,⟨Z3124,(R Z7009 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4332 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1469,Z5186,Z1469,Z1469⟩,⟨(R u108 Z2497 108),Z6435,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3296 127),Z7134,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4739 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1834,Z5348,Z1834,Z1834⟩,⟨(R Z2695 u120 120),Z6736,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3547,(R Z7434 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z166,Z3803,Z7632,Z166⟩,⟨Z1051,(R Z4922 u76 76),Z1051,Z1051⟩,⟨Z2154,(R (R Z5765 u100 100) u120 120),Z2154,Z2154⟩,⟨Z3003,Z6893,Z3003,Z3003⟩⟩,⟨⟨Z359,(R Z4100 u76 76),Z7767,Z359⟩,⟨(R u26 Z1291 26),Z5058,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2350 38),Z6087,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3194,Z7056,Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1519 26),Z5206,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z7169,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),Z4764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1930 38),Z5395,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2739 113),Z6776,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R Z7501 u88 88) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z7539 u40 40) u88 88),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4795,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2007,(R Z5440 u120 120),Z2007,Z2007⟩,⟨(R (R Z2805 u102 102) u120 120),Z6817,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,Z7677,(R u65 Z233 65)⟩,⟨Z1096,(R Z4953 u76 76),Z1096,Z1096⟩,⟨Z2182,Z5826,Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R Z6949 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4180 u120 120),Z7815,(R Z405 u88 88)⟩,⟨Z1375,Z5086,Z1375,Z1375⟩,⟨Z2378,Z6259,Z2378,Z2378⟩,⟨(R Z3229 u94 94),Z7098,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u38 Z1723 38),(R Z5276 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2597 49),Z6623,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z7343 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3721,(R Z7567 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z975,Z4837,Z975,Z975⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5503 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2880 u40 40),(R Z6838 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z284,Z3966,(R (R Z7714 u40 40) u94 94),Z284⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4998 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5872 u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3105 108),(R Z6984 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u26 Z471 26),Z4268,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1409 26),Z5136,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7118 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨Z1789,Z5314,Z1789,Z1789⟩,⟨Z2656,Z6711,Z2656,Z2656⟩,⟨Z3517,Z7393,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7602,(R u65 Z130 65)⟩,⟨Z1005,(R Z4902 u120 120),Z1005,Z1005⟩,⟨Z2131,(R Z5668 u100 100),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z6867 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4048,Z7745,(R u79 Z328 79)⟩,⟨Z1235,(R Z5041 u76 76),Z1235,Z1235⟩,⟨Z2328,Z6039,Z2328,Z2328⟩,⟨Z3149,Z7015,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z524 15),Z4356,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5191 u120 120),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2514 49),Z6459,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4745 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R Z5353 u100 100),Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6741 u40 40),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3572,(R Z7442 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,(R Z7641 u94 94),(R Z188 u76 76)⟩,⟨Z1058,(R Z4933 u76 76),Z1058,Z1058⟩,⟨(R u108 Z2163 108),(R Z5773 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3014 u90 90),Z6917,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4111 u76 76) u120 120),(R Z7776 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1298 26),Z5065,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2356 38),Z6107,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z7067,Z3199,Z3199⟩⟩,⟨⟨(R Z591 u44 44),Z4496,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5212 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6555,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z7305,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),Z4768,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),(R Z5400 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2750,Z6791,Z2750,Z2750⟩,⟨Z3641,(R Z7511 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R Z7520 u88 88) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4778,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5408,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u38 Z2769 38),(R Z6797 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3832,Z7646,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R Z4939 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2169,(R (R Z5783 u100 100) u120 120),Z2169,Z2169⟩,⟨(R u63 Z3019 63),Z6930,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z380,Z4125,Z7791,Z380⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z5070 u120 120),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2361,Z6139,Z2361,Z2361⟩,⟨Z3209,(R Z7082 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5221,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,(R (R Z7313 u40 40) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R (R Z7548 u40 40) u88 88),(R u1 Z39 1)⟩,⟨Z948,(R Z4803 u100 100),Z948,Z948⟩,⟨Z2019,Z5452,Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R Z6822 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3878,(R Z7693 u94 94),Z247⟩,⟨(R u82 Z1121 82),(R Z4962 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 Z2217 108),Z5843,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,(R Z6957 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R Z7827 u40 40),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),Z5098,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2387,Z6283,Z2387,Z2387⟩,⟨(R u63 Z3238 63),Z7106,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,Z4668,Z691,Z691⟩,⟨(R Z1762 u100 100),Z5299,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6647 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z7351 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7585 u94 94),(R u1 Z91 1)⟩,⟨Z980,(R Z4863 u100 100),Z980,Z980⟩,⟨Z2105,Z5508,Z2105,Z2105⟩,⟨Z2912,Z6847,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z3992,(R Z7728 u94 94),(R Z295 u102 102)⟩,⟨Z1188,(R (R Z5017 u76 76) u100 100),Z1188,Z1188⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5975 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6993,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z492,Z4299,Z492,Z492⟩,⟨Z1429,(R (R Z5154 u100 100) u120 120),Z1429,Z1429⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6387 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z7124 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4728 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1813 u100 100),Z5325,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,(R Z6720 u94 94),Z2667,Z2667⟩,⟨Z3530,(R (R Z7404 u40 40) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z158,Z3771,(R Z7614 u40 40),Z158⟩,⟨Z1016,(R Z4909 u76 76),Z1016,Z1016⟩,⟨Z2141,Z5700,Z2141,Z2141⟩,⟨(R u26 Z2978 26),Z6882,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u76 76),(R Z7752 u40 40),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5051 u76 76) u120 120),Z1280,Z1280⟩,⟨Z2342,(R Z6059 u94 94),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7021 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1505 26),(R Z5198 u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2527 113),Z6491,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R Z4750 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R Z5377 u100 100),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R Z6765 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7486,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R (R Z7524 u40 40) u88 88),(R u65 Z21 65)⟩,⟨(R u82 Z902 82),Z4783,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1977,Z5414,Z1977,Z1977⟩,⟨Z2788,(R Z6805 u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u1 Z211 1),Z3858,Z7651,(R u1 Z211 1)⟩,⟨Z1080,(R Z4945 u76 76),Z1080,Z1080⟩,⟨(R u108 Z2175 108),(R (R Z5787 u100 100) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3031 63),(R Z6935 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z392,Z4144,(R Z7799 u40 40),Z392⟩,⟨Z1363,Z5075,Z1363,Z1363⟩,⟨(R u38 Z2365 38),Z6159,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3217,(R Z7086 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4580 u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6591,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,(R Z7319 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7555 u88 88),(R u65 Z62 65)⟩,⟨Z961,Z4811,Z961,Z961⟩,⟨Z2028,(R Z5471 u100 100),Z2028,Z2028⟩,⟨(R u127 Z2850 127),(R Z6829 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3882,(R (R Z7698 u40 40) u94 94),(R u38 Z262 38)⟩,⟨Z1153,(R (R Z4981 u76 76) u100 100),Z1153,Z1153⟩,⟨(R u108 Z2224 108),(R Z5857 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,(R Z6971 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R Z7831 u40 40),(R u65 Z446 65)⟩,⟨(R u26 Z1396 26),Z5115,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2398 u102 102),Z6315,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),Z7110,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4684 u120 120),Z695,Z695⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u113 Z2634 113),Z6667,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7361,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,Z7589,(R u65 Z116 65)⟩,⟨Z990,(R Z4867 u100 100),Z990,Z990⟩,⟨Z2112,(R (R Z5614 u100 100) u120 120),Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6854,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4020,Z7733,(R Z299 u102 102)⟩,⟨Z1195,(R (R Z5033 u76 76) u120 120),Z1195,Z1195⟩,⟨Z2302,(R Z6003 u40 40),Z2302,Z2302⟩,⟨(R u108 Z3116 108),Z6999,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4304 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1452,(R Z5175 u120 120),Z1452,Z1452⟩,⟨(R u108 Z2491 108),Z6411,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3291 127),Z7128,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4735 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z5344,Z1821,Z1821⟩,⟨Z2682,Z6732,Z2682,Z2682⟩,⟨Z3542,Z7421,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z163,Z3794,Z7622,Z163⟩,⟨Z1044,(R Z4919 u76 76),Z1044,Z1044⟩,⟨Z2145,(R Z5761 u100 100),Z2145,Z2145⟩,⟨Z2992,Z6889,Z2992,Z2992⟩⟩,⟨⟨Z349,(R (R Z4084 u76 76) u100 100),Z7764,Z349⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5055 u76 76) u120 120),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R Z6073 u40 40),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7036,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4456,Z567,Z567⟩,⟨Z1510,Z5203,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6507 u40 40) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3341,(R Z7157 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4755,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1922 u102 102),(R Z5381 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6771,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,(R Z7497 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R Z7530 u88 88),(R u65 Z27 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4789 u100 100),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R Z2002 u40 40),(R Z5433 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6811 u40 40),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7665,(R u65 Z226 65)⟩,⟨Z1090,(R (R Z4949 u76 76) u120 120),Z1090,Z1090⟩,⟨Z2179,Z5821,Z2179,Z2179⟩,⟨(R u127 Z3050 127),Z6943,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z401,Z4168,Z7805,Z401⟩,⟨Z1369,Z5082,Z1369,Z1369⟩,⟨Z2371,Z6243,Z2371,Z2371⟩,⟨(R Z3226 u94 94),Z7095,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5273 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6607,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3436,Z7330,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z7564 u88 88),(R u65 Z66 65)⟩,⟨(R Z967 u81 81),Z4834,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5491 u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2866,(R Z6835 u94 94),Z2866,Z2866⟩⟩,⟨⟨Z275,Z3886,(R Z7709 u94 94),Z275⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4989 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),Z5865,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3097 u44 44),Z6980,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4248,Z7851,(R u65 Z452 65)⟩,⟨Z1403,(R Z5128 u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6339,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7115,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4696,Z704,Z704⟩,⟨Z1786,(R Z5310 u120 120),Z1786,Z1786⟩,⟨Z2647,Z6699,Z2647,Z2647⟩,⟨Z3505,(R Z7380 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7594,(R u65 Z127 65)⟩,⟨(R u82 Z999 82),Z4899,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2122,(R Z5647 u120 120),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6861,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4036,Z7740,(R u15 Z315 15)⟩,⟨(R Z1204 u32 32),(R Z5038 u76 76),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2319,Z6023,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z7012,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4340,Z512,Z512⟩,⟨Z1470,(R Z5187 u120 120),Z1470,Z1470⟩,⟨(R u108 Z2498 108),Z6443,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7135,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4741 u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5349 u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6737 u94 94),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3548,(R Z7436 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z167,Z3810,(R Z7635 u94 94),Z167⟩,⟨Z1052,(R Z4925 u76 76),Z1052,Z1052⟩,⟨Z2155,(R Z5769 u100 100),Z2155,Z2155⟩,⟨Z3008,(R Z6894 u40 40),Z3008,Z3008⟩⟩,⟨⟨Z365,(R Z4104 u76 76),Z7768,Z365⟩,⟨(R u26 Z1292 26),Z5060,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,Z6091,Z2351,Z2351⟩,⟨Z3195,(R Z7057 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R Z588 u44 44),Z4484,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1520,Z5207,Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6539,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),(R Z4765 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),Z5397,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2743 113),Z6777,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7502 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3677,(R Z7542 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z917,(R Z4796 u120 120),Z917,Z917⟩,⟨Z2009,Z5441,Z2009,Z2009⟩,⟨Z2806,(R Z6818 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3874,Z7684,(R u65 Z237 65)⟩,⟨(R Z1098 u18 18),(R Z4954 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2187,Z5828,Z2187,Z2187⟩,⟨(R u127 Z3061 127),(R Z6951 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4184,Z7816,Z406⟩,⟨Z1376,Z5087,Z1376,Z1376⟩,⟨Z2380,Z6263,Z2380,Z2380⟩,⟨(R u63 Z3233 63),(R Z7100 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,Z4652,Z676,Z676⟩,⟨Z1736,Z5294,Z1736,Z1736⟩,⟨(R u49 Z2598 49),Z6627,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7344 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7568,(R u65 Z70 65)⟩,⟨Z976,(R Z4839 u100 100),Z976,Z976⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5504,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2882 u40 40),Z6839,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z285,(R Z3976 u76 76),(R (R Z7715 u40 40) u94 94),Z285⟩,⟨(R Z1181 u95 95),(R (R Z4999 u76 76) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5955,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3106,(R (R Z6985 u40 40) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z472,Z4284,Z472,Z472⟩,⟨(R u26 Z1410 26),(R Z5149 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6367 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7119 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z712,(R Z4712 u120 120),Z712,Z712⟩,⟨Z1791,Z5315,Z1791,Z1791⟩,⟨Z2661,Z6715,Z2661,Z2661⟩,⟨Z3519,Z7395,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z7604,Z139⟩,⟨Z1006,Z4903,Z1006,Z1006⟩,⟨Z2133,(R (R Z5669 u100 100) u120 120),Z2133,Z2133⟩,⟨Z2961,(R Z6868 u40 40),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),Z7746,(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2329,Z6043,Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z7016 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4364,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5192,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2515 49),Z6463,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4746 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),Z5359,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3574,(R Z7446 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3828,(R Z7642 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1070 u81 81),(R (R Z4934 u76 76) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2164 108),(R Z5774 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3015 u90 90),(R Z6918 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4112 u76 76) u120 120),(R Z7778 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1300 26),Z5066,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2357 38),Z6111,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z7069,Z3200,Z3200⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5215,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6559,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3376,(R Z7307 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z786 79),Z4769,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1941 38),Z5401,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2753,(R Z6793 u88 88),Z2753,Z2753⟩,⟨Z3642,(R (R Z7512 u88 88) u94 94),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31429 ok31429)
