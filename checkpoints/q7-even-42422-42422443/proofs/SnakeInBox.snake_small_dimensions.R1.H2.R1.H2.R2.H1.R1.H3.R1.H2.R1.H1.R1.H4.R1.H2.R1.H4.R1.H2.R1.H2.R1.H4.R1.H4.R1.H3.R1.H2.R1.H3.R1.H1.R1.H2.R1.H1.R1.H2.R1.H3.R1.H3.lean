import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s30613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 1098959680723779604) (lf 90117)) (node (lf 24741897609229) (lf 6641530507245635469328) (lf 909834884116725828) (lf 24741897609229)) (node (lf 860169) (lf 113255335444524) (lf 860169) (lf 860169)) (node (lf 68726792478765) (lf 972882534013272102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624500363) (lf 3285391) (lf 1098959680724369428) (lf 13624500363)) (node (lf 64324987412501) (lf 981863889644453904) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583932433) (lf 1135006070466052148) (lf 7583932433) (lf 7583932433)) (node (lf 139104933028069) (lf 666607512983797768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 1080953531236483100) (lf 765703203366191142) (lf 1761431)) (node (lf 12953526453) (lf 918820091528314908) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 8855419052257054507084) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 9002839845076273135624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 981891933230809140) (lf 9002956961756329164850) (lf 1564815)) (node (lf 1564735) (lf 1117004865827602472) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1044909887320743944) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 828755793682972684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7305712375291212873748) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1080943082922639376) (lf 7748542346939895201862) (lf 11142328850567594819598)) (node (lf 8634004080183119200394) (lf 1117012562409111596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 945857083193573432) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3506553) (lf 972870983906312228) (lf 11745239183)) (node (lf 103915996995733) (lf 864776894657396764) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 9150503894947532996662) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 6272559592575707807752) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605059732) (lf 113262784528424) (lf 9002857875967457067046) (lf 118759605059732)) (node (lf 102816351084699) (lf 9150666010240467468316) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 9298276019115222040654) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224719069) (lf 9002893888271801679880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414894044227608610) (lf 1135014320695902262) (lf 8117450199120411656248) (lf 88255274414894044227608610)) (node (lf 17248559293) (lf 1135043453861691432) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 111057050353676) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 1044936275599491084) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 7231970434992514236436) (lf 13221568645)) (node (lf 131954281660560) (lf 6715425569931664982032) (lf 9003056054142271029322) (lf 131954281660560)) (node (lf 7315628109) (lf 927837186387722286) (lf 7315628109) (lf 7315628109)) (node (lf 140753663541480) (lf 1044942872669577284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 3539327) (lf 101162317971492) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 981870486713892892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 918839882737614912) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 882780298319003656) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 112163272884268) (lf 8560118005998136262698) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 95663149137960) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 9298276023513268551766) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 8560280116893024223240) (lf 974943) (lf 974943))) (node (node (lf 1035927981531652258) (lf 927853686511222860) (lf 882808888305942588) (lf 1035927981531652258)) (node (lf 112163408068740) (lf 981883680853491756) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1044942872669356044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7748524305053594992660) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 7527136352371890192400) (lf 133603213598867) (lf 133603213598867)) (node (lf 7449731147) (lf 7600923348458071916596) (lf 7449731147) (lf 7449731147)) (node (lf 16846315699) (lf 1098989367538212938) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645083369476) (lf 89620666974236) (lf 1098986069003108388) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 9298122889031309770816) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 9002758780282980319240) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120956816408724) (lf 864786796906020910) (lf 1044928579286925354) (lf 120956816408724)) (node (lf 95509714830349899516968988) (lf 100061195714600) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2097368) (lf 666607518017028104) (lf 2097368) (lf 2097368)) (node (lf 8658067521) (lf 97859890610188) (lf 8658067521) (lf 8658067521))) (node (node (lf 1400875) (lf 131948912214051) (lf 9002983988851651575868) (lf 1400875)) (node (lf 581701) (lf 1116994970222805036) (lf 581701) (lf 581701)) (node (lf 1117024664621465828) (lf 111057050353700) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408175) (lf 120953527566348) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7748380189865518874644) (lf 155659)) (node (lf 59926403964941) (lf 702640712344371216) (lf 8560235113882099269700) (lf 59926403964941)) (node (lf 99740291233317385855918146) (lf 1117005965339246636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792233005) (lf 1098983323579875366) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143965709) (lf 3482023) (lf 882796790993436708) (lf 42333143965709)) (node (lf 31339638464533) (lf 8043744265628499492880) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033618231379) (lf 9150566944242804670516) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 828737101985054728) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10134659209) (lf 1135014318951071772) (lf 6936804525309719674918) (lf 10134659209)) (node (lf 1116998273120780468) (lf 9298077833243826683932) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357895706) (lf 963883575726997582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 7748479262460251439112) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346513) (lf 837769597188259894) (lf 1098976173398786098) (lf 4362346513)) (node (lf 516143) (lf 119852807913512) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 81370235961356) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 972870983906312204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3162439) (lf 801722104780570644) (lf 1089541)) (node (lf 11745419407) (lf 810727101253910544) (lf 945864780647383110) (lf 11745419407)) (node (lf 5167996997) (lf 6862999539014284247086) (lf 5167996997) (lf 5167996997)) (node (lf 16175194287) (lf 882810542942093372) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3375485) (lf 828760191729549348) (lf 11745222791)) (node (lf 134702859493557) (lf 1080949679992406044) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045651) (lf 8043744286519220420662) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 136350381572136) (lf 9002893904764476096550) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 100059182366760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 1135024762163740756) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 8560181037701221892104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368103) (lf 981886984287633466) (lf 8560181064089500958776) (lf 1368103)) (node (lf 581699) (lf 864786790262095916) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 118753631862796) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 891816085010481164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 7969840197942238478356) (lf 2617319431)) (node (lf 32439284441139) (lf 810727103401459728) (lf 8560280157574954451026) (lf 32439284441139)) (node (lf 51132458639373) (lf 1116988373153251374) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 1098986069003329604) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 783715955024183312) (lf 909830483788398628) (lf 14161191059)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 9298077853035035983936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955257345633878072) (lf 972852292208590856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 10939433004) (lf 7969840210036866383914) (lf 51129237020685)) (node (lf 35738221977645) (lf 864790088797028392) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832738461) (lf 105012488036360) (lf 14832738461) (lf 14832738461)) (node (lf 2105591) (lf 1098953083654602760) (lf 2105591) (lf 2105591))) (node (node (lf 31338833174565) (lf 981896882039767116) (lf 891816087560699964) (lf 31338833174565)) (node (lf 1630279) (lf 837769590141796396) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 972858889748545556) (lf 8121032807) (lf 8121032807)) (node (lf 3326245) (lf 1044943972181000204) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 7748542319452104507412) (lf 9731907719)) (node (lf 8929061900174174208146) (lf 9298023783451228373008) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813011087502) (lf 9150449850652492824628) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727597867123) (lf 115455969452114) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 1098987168514752548) (lf 99516339626131)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108004270019068054) (lf 8855365009061525962828) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056315) (lf 7748398197666958622728) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 981880387217866798) (lf 8560118010396182773810) (lf 270363)) (node (lf 103916399665309) (lf 864793387331960872) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 801715506838388744) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 108856349065228) (lf 17249050873) (lf 17249050873))) (node (node (lf 32438747488267) (lf 1080981571400237142) (lf 1044938474891575356) (lf 32438747488267)) (node (lf 729159) (lf 105558753935404) (lf 729159) (lf 729159)) (node (lf 136355549880548) (lf 127550328922148) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522863) (lf 134148204101644) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 6936741465019331723284) (lf 1138821)) (node (lf 59927477723149) (lf 79167790317584) (lf 972885278900027460) (lf 59927477723149)) (node (lf 99740291233317385788735498) (lf 131948912214060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630434348) (lf 882803389875388466) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 81000834017453136398098442) (lf 3309941) (lf 91266713174052) (lf 81000834017453136398098442)) (node (lf 64325524299813) (lf 9150566924451595370512) (lf 64325524299813) (lf 64325524299813)) (node (lf 102158438020455122562727954) (lf 7084387493895012302902) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 909801896485683208) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 98966985670696) (lf 9002839861568947552294) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 963856087936303132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 1135020364117213262) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 846751503984590856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 417827) (lf 927848737836482614) (lf 7748479288848530505784) (lf 417827)) (node (lf 1564847) (lf 981902372551442472) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 105015306240012) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 828760191729549324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7305739396888977145876) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 927820693310373904) (lf 9002983994349209714758) (lf 8781505959233624260750)) (node (lf 51132458688581) (lf 9150395804158429397038) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 891820484734795844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3473789) (lf 972875381952888868) (lf 1187857)) (node (lf 1098981675520925874) (lf 810733698323677212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158293) (lf 9150449853951027707962) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 8559955857719852957704) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 98966985670700) (lf 8560262118987189125158) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 113254932512808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 1117024657037197396) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609204125884) (lf 909801898767892488) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 56628540153895) (lf 1135009371618508858) (lf 9002956965054864048184) (lf 56628540153895)) (node (lf 1630403) (lf 1116988373152940076) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 127550328922124) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 1044938474622779404) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9002857866071852417044) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 9150395787665754980368) (lf 9003056058540317540434) (lf 92484965266054652776169490)) (node (lf 120960038027460) (lf 7527091336166825705524) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 990900776048754758) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 878307490117713936) (lf 1044938474622779428) (lf 14161240211)) (node (lf 135801968418983) (lf 6715425576528734748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 9150512907644345892928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283625) (lf 1098953083654012936) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 131952334995500) (lf 8560172049193664806954) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 963869282075574312) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 105015709261880) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 846758097832804364) (lf 2056431) (lf 2056431))) (node (node (lf 57728185999399) (lf 1135019269370642508) (lf 9002920938456868274236) (lf 57728185999399)) (node (lf 127008023109831) (lf 963870381587218476) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 1098983322371915796) (lf 8121098345) (lf 8121098345)) (node (lf 3457321) (lf 1044946171204288524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2885787659) (lf 3309923) (lf 8560235087493820203028) (lf 2885787659)) (node (lf 31339638579237) (lf 8043699229632225706000) (lf 31339638579237) (lf 31339638579237)) (node (lf 647245) (lf 8855355988668131672116) (lf 647245) (lf 647245)) (node (lf 68727329169461) (lf 118754504335448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 878301993364799516) (lf 118754504278052) (lf 99516339626117)) (node (lf 66524279119913) (lf 9150422815860589019164) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401685) (lf 981896874993287244) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 6936777487219280986120) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 1135002774548742190) (lf 8117414167024857743410) (lf 778267)) (node (lf 139101174472861) (lf 1135009369000722472) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 134148203511820) (lf 17249018097) (lf 17249018097))) (node (node (lf 90068884532266470469812234) (lf 1117012567442522202) (lf 7969885260326791331908) (lf 90068884532266470469812234)) (node (lf 729157) (lf 1116998268757737516) (lf 729157) (lf 729157)) (node (lf 7315742795) (lf 860285396503117862) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 828743699055018004) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 9002776801278559600660) (lf 1204359)) (node (lf 61026049810471) (lf 837748699420753936) (lf 9003002007648207601732) (lf 61026049810471)) (node (lf 129207314800843) (lf 1080981565829988396) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1098976173398679602) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3408249) (lf 846770192460890148) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 9298275985030361579536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 981902380672499858) (lf 9150449851752004452406) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 74774038544392) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 105564055535656) (lf 7969840207837843128358) (lf 14564139157)) (node (lf 138001394393267) (lf 1134992876326518812) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 9150566958536455831630) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 7969876220142187741192) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 1080971125167358006) (lf 846777892263657528) (lf 29140078370853)) (node (lf 96718788228421268288241696) (lf 1080983764853276712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 107758515421196) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 846777889042399244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 8117396136133673811988) (lf 2483200005)) (node (lf 16174817425) (lf 1116971880478507024) (lf 1098987168515063878) (lf 16174817425)) (node (lf 59928551710733) (lf 837765193840148526) (lf 59928551710733) (lf 59928551710733)) (node (lf 8657969261) (lf 945863680263340100) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731948680) (lf 3383707) (lf 846777889042399268) (lf 9731948680)) (node (lf 1499191) (lf 918820090991181852) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 981886979388637242) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305946681) (lf 765686706262540296) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 107214597963820) (lf 7748434245155675324458) (lf 14698111123)) (node (lf 35738222026781) (lf 131948911886376) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 9150566962934502342742) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 945830695786921992) (lf 1007735) (lf 1007735))) (node (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 9003056044246666379320) (lf 88859811084653856798556166)) (node (lf 5704884293) (lf 864790088797028396) (lf 5704884293) (lf 5704884293)) (node (lf 15638257863) (lf 134148203995148) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 909834881834975244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 100617462112403) (lf 819734302656217104) (lf 9003056064037875679324) (lf 100617462112403)) (node (lf 120960038027460) (lf 7084387492795500675124) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 963877532305375248) (lf 945863679390810148) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 810733700471226396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1116998268757901376) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 7231871349203642138632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572230805) (lf 138549404860460) (lf 7748542331546732412970) (lf 121506572230805)) (node (lf 68723570810909) (lf 1135006070465789992) (lf 68723570810909) (lf 68723570810909)) (node (lf 17181671640) (lf 118760074371160) (lf 17181671640) (lf 17181671640)) (node (lf 1958079) (lf 81371108376588) (lf 1958079) (lf 1958079))) (node (node (lf 57727112224777) (lf 1080977173353726030) (lf 9002956967253887303740) (lf 57727112224777)) (node (lf 963883583311200390) (lf 864793387331960876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 105015977410596) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 1098993765584617484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11476787339) (lf 3244397) (lf 9002983966861419020308) (lf 11476787339)) (node (lf 33538661834773) (lf 927820693713305616) (lf 33538661834773) (lf 33538661834773)) (node (lf 647185) (lf 9150512901047276126260) (lf 647185) (lf 647185)) (node (lf 112434676543674628493180980) (lf 1098999263142862940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 134148204101668) (lf 5838921751)) (node (lf 12416639157) (lf 7896071240443822080028) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 8043744298613848326220) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 7305739390291907379208) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 837768497676632116) (lf 7748524321546269409330) (lf 1269903)) (node (lf 9298023808194401697948) (lf 1116998268757737512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876163) (lf 945830694914506760) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 882796790993436684) (lf 17248952513) (lf 17248952513))) (node (node (lf 1053937981793255562) (lf 1135039060579942512) (lf 9002902928456405270596) (lf 1053937981793255562)) (node (lf 5973254153) (lf 963882476215304236) (lf 5973254153) (lf 5973254153)) (node (lf 16040943787) (lf 882796792805621798) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 945837291111481364) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 6789149498030877360148) (lf 155653)) (node (lf 59926403964965) (lf 7084252365015470014480) (lf 9002920942854914785348) (lf 59926403964965)) (node (lf 7047159817) (lf 963883575726948396) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930637) (lf 990896932522786854) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 909820593553129611) (lf 3408241) (lf 765703198936973348) (lf 909820593553129611)) (node (lf 33538930286629) (lf 1080943082922999824) (lf 33538930286629) (lf 33538930286629)) (node (lf 925713) (lf 8855401024664405458996) (lf 925713) (lf 925713)) (node (lf 139104933028021) (lf 74769206706184) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 1080971123422527516) (lf 6789203551122010554406) (lf 12282159251)) (node (lf 136902151184565) (lf 7896125283639350624284) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398278219) (lf 9150666036628746534988) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 7231970428395444469768) (lf 2072701) (lf 2072701))) (node (node (lf 104463940632718) (lf 1080971125033140276) (lf 9002983983354093436978) (lf 104463940632718)) (node (lf 532543) (lf 1135019264605519912) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 74774039224328) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 846770192460890124) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3260741) (lf 7748434233061047418900) (lf 1335443)) (node (lf 11745452199) (lf 1116971880478474256) (lf 9002920943954426413126) (lf 11745452199)) (node (lf 8634058123378647646346) (lf 1117024657037197356) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 1044940129259290680) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3539321) (lf 1044928579017981988) (lf 13892722831)) (node (lf 134702859460787) (lf 918820090991149084) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610195) (lf 7896134305132256542774) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 118759605059720) (lf 10939433000) (lf 7748515307749944885286) (lf 118759605059720)) (node (lf 138001260109995) (lf 9298275991627431346204) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126020867820241050) (lf 981902372551442516) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224719037) (lf 7748524298456525225992) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274378863047984037892) (lf 864793393975787578) (lf 8560172056890246201400) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 810743593928343596) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 115461539381260) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 101162317971468) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 7305757411287486660628) (lf 13221666949)) (node (lf 131954281660560) (lf 7084360451406527102992) (lf 1098989367538319434) (lf 131954281660560)) (node (lf 6241755149) (lf 963865983540953134) (lf 6241755149) (lf 6241755149)) (node (lf 1990771) (lf 107764958199876) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 95668450910254) (lf 1098979471933243428) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1080949679992438812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 7896125303430559924288) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 891787497707962376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 113260637044780) (lf 828755797172748330) (lf 1286173)) (node (lf 33539064438813) (lf 1135002771930857512) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 1035923583015338118) (lf 112155823800355) (lf 9002893916859104002108) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 1080962874132037676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 107759387836428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3244381) (lf 8560181044298291658772) (lf 1122313)) (node (lf 6863008549520194945170) (lf 7600923328666862616592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717255) (lf 864790090139303988) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 972892974609006674) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 107212853018652) (lf 972886377069330468) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 819740899725983772) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 9298276011418640646208) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 6789167505832317108232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282651873428) (lf 918829992434565166) (lf 9003056036550084984874) (lf 990895282651873428)) (node (lf 106115557187765) (lf 1080963973643681832) (lf 106115557187765) (lf 106115557187765)) (node (lf 876645) (lf 105012487553032) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 101158828146700) (lf 8658034801) (lf 8658034801))) (node (node (lf 32438747504683) (lf 131954482479188) (lf 8560280145480326545468) (lf 32438747504683)) (node (lf 5973270597) (lf 1135009369000722476) (lf 5973270597) (lf 5973270597)) (node (lf 131957033582820) (lf 115455096930340) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440943) (lf 1098999263142838284) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 8560036929110215540756) (lf 286739)) (node (lf 33538124849165) (lf 8855139796094808195088) (lf 945863681135755332) (lf 33538124849165)) (node (lf 99739700883462732043010058) (lf 1135020364117164076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42334217707533) (lf 3539313) (lf 891803990382395428) (lf 42334217707533)) (node (lf 64325255864357) (lf 8855401004873196158992) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438020456222141603906) (lf 9150666023434607001652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 846751500762972168) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12416376981) (lf 10939105320) (lf 7231952430489609371686) (lf 12416376981)) (node (lf 1531963) (lf 927827290783072284) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 981897974504915022) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 7969840191345168711688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 864791194952532022) (lf 7231970454783723536440) (lf 303139)) (node (lf 1581247) (lf 131948912214056) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 12818087948) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1044928579017981964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3211591) (lf 9002812830075578630164) (lf 872488965)) (node (lf 16040452263) (lf 819734300642869264) (lf 9002956972751445442630) (lf 16040452263)) (node (lf 6241755211) (lf 7084360467899201519662) (lf 6241755211) (lf 6241755211)) (node (lf 16040943823) (lf 882808887433527356) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3391869) (lf 846774590507466788) (lf 13892706439)) (node (lf 134702591025301) (lf 1116978477548240924) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995624981) (lf 8855401025763917086774) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 7453151213295266594824) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 138549404860456) (lf 9002902911963730853926) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 102258474057768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 1080983764853276756) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975676) (lf 891787500258377736) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 891813888537444408) (lf 30239724216359)) (node (lf 614467) (lf 918829986595848236) (lf 614467) (lf 614467)) (node (lf 134155989721284) (lf 120959097602060) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 945859281344233484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 8117414150532183326740) (lf 4764803079)) (node (lf 32439150206995) (lf 7896017190651223769104) (lf 990907373990936658) (lf 32439150206995)) (node (lf 59928551661581) (lf 1135002771931168814) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 909835982755938374) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 810737552788455440) (lf 945859281344233508) (lf 12013723795)) (node (lf 101717107859607) (lf 7084333436405832597532) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 927847081992372288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 990866690986508296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 5637693484) (lf 8560136020396645777450) (lf 51131384569877)) (node (lf 35738221977629) (lf 918833285130780712) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353181) (lf 12818571276) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 81366276538380) (lf 2105583) (lf 2105583))) (node (node (lf 22542605918217) (lf 1080976071694614604) (lf 9002902924058358759484) (lf 22542605918217)) (node (lf 5839118407) (lf 864791188308672556) (lf 5839118407) (lf 5839118407)) (node (lf 66527500754985) (lf 990873288258060308) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162407) (lf 108858899480588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3514795) (lf 8560199058696801173524) (lf 9731907717)) (node (lf 8929061901273685835922) (lf 7600977371862391160848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130855776895118) (lf 9298023803242437673012) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727597867093) (lf 1098993765584724050) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 810737553593761820) (lf 1044950569250865188) (lf 10537312389)) (node (lf 66524279136297) (lf 7527109337371195686940) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270018969750) (lf 9150512914241415659596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389615707) (lf 8560054936911655288840) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 1080959579020197934) (lf 828760195219259442) (lf 270359)) (node (lf 139100906021045) (lf 918836583665713192) (lf 139100906021045) (lf 139100906021045)) (node (lf 843811) (lf 860288693024784392) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 118753161674764) (lf 17249050865) (lf 17249050865))) (node (node (lf 58827831894059) (lf 1117010368419266646) (lf 9003056046445689634876) (lf 58827831894059)) (node (lf 860231) (lf 963875879145439276) (lf 860231) (lf 860231)) (node (lf 1925227) (lf 7248535588) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 747678904554389524) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7748398204264028389396) (lf 1204357)) (node (lf 11068532865973856059404) (lf 783705503087001616) (lf 9002983993249698086980) (lf 11068532865973856059404)) (node (lf 120410416455883) (lf 136347495596076) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824868412175078228012) (lf 972875382422962226) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 3342709) (lf 1098969576328445988) (lf 81000834017453136196747268)) (node (lf 64325524299797) (lf 9298140877041540218896) (lf 64325524299797) (lf 64325524299797)) (node (lf 102158438020456222074355730) (lf 837769591886659638) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 945830694041518088) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139159) (lf 100066497314856) (lf 7231970444888118886438) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 981870486714220572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 8043744299713359953998) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 9002857859474782650376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 107214598209590) (lf 7969840217733447778360) (lf 1368227)) (node (lf 1581121) (lf 1080981565829988392) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 105015708942348) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 846774590507466764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 7453313349478921994260) (lf 1409392645)) (node (lf 12953444497) (lf 79170474704912) (lf 8560280150977884684358) (lf 12953444497)) (node (lf 59928551710789) (lf 9297969756748374245422) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 909834889686761540) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 3506557) (lf 1044932977064558628) (lf 1140957193)) (node (lf 1098979476296319124) (lf 819740897712635932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133264076869) (lf 9298023806540972556346) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621122617) (lf 666607518889443336) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550643867) (lf 98960543219756) (lf 1044926380263669798) (lf 12550643867)) (node (lf 1548349) (lf 5637505064) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1135039055815114836) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 9002920909869565952008) (lf 1056887) (lf 1056887))) (node (node (lf 30239724199943) (lf 1135014320964337722) (lf 8560280143281303289912) (lf 30239724199943)) (node (lf 1663171) (lf 1135002771930857516) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 12818677772) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 103361341259788) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 7305793440084505690132) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 9297969740255699828752) (lf 1044953868054364248) (lf 92487031301390908245950482)) (node (lf 120960038027460) (lf 819754093865517108) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 1044943972181205062) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 918823943845543952) (lf 103361341259812) (lf 14161436819)) (node (lf 135801968320663) (lf 6862999529118679597084) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 9298086860234290741312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 6272640657369000624136) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663780156267462668) (lf 131954482479148) (lf 882798992701292586) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 981883680853491752) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 105015977697340) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 882786895388639244) (lf 2056383) (lf 2056383))) (node (node (lf 57727112241161) (lf 113262784577614) (lf 7969939299124273365052) (lf 57727112241161)) (node (lf 118211393151111) (lf 1080963973643681836) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 1098959680724262932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 111057922768908) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 945837292856688660) (lf 5033271307)) (node (lf 31339638579221) (lf 8855355968876922372112) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583948877) (lf 9150503893848021368884) (lf 7583948877) (lf 7583948877)) (node (lf 112434676557187077582389300) (lf 1098997064119607384) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733704834072708) (lf 837759151358033948) (lf 1098997064119549988) (lf 810733704834072708)) (node (lf 66524816023593) (lf 9297996768450533867548) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 1080976068271833164) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 9002812823478508863496) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 1135014320159031342) (lf 8560136024794692288562) (lf 188431)) (node (lf 139100905971869) (lf 918839882200645672) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 765703198936973324) (lf 2105593) (lf 2105593))) (node (node (lf 102816082649227) (lf 1135026965952036954) (lf 8117459212916736180292) (lf 102816082649227)) (node (lf 860229) (lf 1135012667535654956) (lf 860229) (lf 860229)) (node (lf 7315742763) (lf 860288695038050342) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 846758097832935444) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 6789203541226405904404) (lf 1335431)) (node (lf 11142112669538808283150) (lf 864770297587630096) (lf 1044942872938086468) (lf 11142112669538808283150)) (node (lf 120410416439435) (lf 1117010363385823276) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 860290895269298232) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3424633) (lf 882798990016725028) (lf 5301985295)) (node (lf 103916265447603) (lf 85764860084252) (lf 103916265447603) (lf 103916265447603)) (node (lf 1089988771729391762) (lf 9298023804341949300790) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 1098953083653816328) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139145) (lf 112161125400616) (lf 8117414160427787976742) (lf 14564139145)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 9298140911126400680014) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 8117450172732132589576) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 24741763391493) (lf 1116992774085738550) (lf 9002857885863061717048) (lf 24741763391493)) (node (lf 11806492703664705601568) (lf 1117012562409111592) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 108864469516300) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 882806686598234124) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 8560117993903508357140) (lf 4630683653)) (node (lf 12886327440) (lf 1134986279256424464) (lf 8560235117180634153034) (lf 12886327440)) (node (lf 6241755205) (lf 9150422825756193669166) (lf 6241755205) (lf 6241755205)) (node (lf 13577380161132323242088) (lf 972885284470063172) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3408255) (lf 882806686598234148) (lf 1204243)) (node (lf 31339772796967) (lf 927827290380140572) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 8043744288718243676218) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621024313) (lf 801715503818375176) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627467) (lf 102265520603180) (lf 9002812842170206535722) (lf 12550627467)) (node (lf 68723839311931) (lf 136347495268392) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718491165) (lf 9298140915524447191126) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 9002956938666584981512) (lf 1007727) (lf 1007727))) (node (node (lf 88859811120682653817520134) (lf 1116998271643877440) (lf 7305793462074738245692) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 918833285130780716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 81370236092436) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 945863679390810124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 133602945179827) (lf 9150404794865009737744) (lf 1098999263142969436) (lf 133602945179827)) (node (lf 14765629636) (lf 7527109350565335220276) (lf 14765629636) (lf 14765629636)) (node (lf 16577880275) (lf 972888576562495562) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 981891930814890000) (lf 972885277557686308) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 8855247889082935050268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1135012667535818816) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185273) (lf 7748380183268449107976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730843) (lf 810743601377476654) (lf 8560235099588448108586) (lf 121508719730843)) (node (lf 68723570745373) (lf 864791188308672552) (lf 68723570745373) (lf 68723570745373)) (node (lf 1802456) (lf 127556167467103) (lf 1802456) (lf 1802456)) (node (lf 1153058960071049406) (lf 1098959680723648524) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 57728185999369) (lf 1117005970372755534) (lf 8117540273311982485564) (lf 57728185999369)) (node (lf 1035941177349128326) (lf 918836583665713196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 107764957872164) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375405) (lf 1044953867785797644) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13624270987) (lf 3260781) (lf 9003001981259928535060) (lf 13624270987)) (node (lf 64325524299827) (lf 8855364976076177129488) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583948817) (lf 981883680853753908) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187076642734132) (lf 127550597431391) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237139) (lf 107212853379100) (lf 6789167522324991524902) (lf 1237139)) (node (lf 12953526455) (lf 9150449837458353291292) (lf 12953526455) (lf 12953526455)) (node (lf 1777879) (lf 8855401037858544992332) (lf 1777879) (lf 1777879)) (node (lf 16846250203) (lf 8117396129536604045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 864790095440904244) (lf 9002902918560800620594) (lf 1564827)) (node (lf 1135012671898730652) (lf 1135012667535654952) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 972852292678778888) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 1044926379994693644) (lf 2105537) (lf 2105537))) (node (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 7748542345840383574084) (lf 1053944578863022218)) (node (lf 7046995977) (lf 1080976068271767596) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 891817740720455718) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 972858889278357524) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 6936723450620822208532) (lf 90119)) (node (lf 33538124898317) (lf 7526974222785304559632) (lf 7969939303522319876164) (lf 33538124898317)) (node (lf 1663051) (lf 981897974504865836) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1044940128051331110) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559941) (lf 3441009) (lf 828753594659684388) (lf 15944059559941)) (node (lf 33538930286613) (lf 1116971880478834704) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513271052682756112) (lf 9150548929844295155764) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 1135043461982863588) (lf 747672307484426248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 6936777503711955402790) (lf 12282159239)) (node (lf 16711622837) (lf 8855355975473992138780) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 9298239989218691383372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019261) (lf 7305757404690416893960) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214830097) (lf 1135006073083625524) (lf 9003001997752602951730) (lf 2214830097)) (node (lf 516155) (lf 113255335444520) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1098953083654496264) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 882798990016725004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7969795161945964691476) (lf 1597587)) (node (lf 11745452175) (lf 1134986279256391696) (lf 7969939304621831503942) (lf 11745452175)) (node (lf 8634058124478159274122) (lf 1135039055815114796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1044936275599810616) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3187075) (lf 93465736462372) (lf 11745222795)) (node (lf 134702322573461) (lf 927827290380107804) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369429) (lf 1116992771199762486) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 119857706909736) (lf 8560172046994641551398) (lf 1269787)) (node (lf 138001260109979) (lf 95660598984744) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126020867820175514) (lf 1080981565829988436) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224522429) (lf 7969885227341442498568) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414891845003001860) (lf 918841538850160698) (lf 882806689282687032) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 819750793317302316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 115455096930316) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 1098979471933243404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 107762072748165) (lf 3227987) (lf 7453331363877431509012) (lf 107762072748165)) (node (lf 16107700368) (lf 7527082309176361648144) (lf 972892975481421906) (lf 16107700368)) (node (lf 7315496973) (lf 981880382318870574) (lf 7315496973) (lf 7315496973)) (node (lf 7986913395) (lf 107759388057668) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 89619861667856) (lf 882808885621522468) (lf 10403094675)) (node (lf 101717107957927) (lf 1116978477548273692) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 909801896485879816) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 113262784528428) (lf 9002839863767970807850) (lf 33537319477269)) (node (lf 68723570860077) (lf 819754091852234792) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733389981) (lf 9298239996915272777818) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 1044909887589253128) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1035927981061849222) (lf 112163272949836) (lf 7453376421863937851452) (lf 1035927981061849222)) (node (lf 125357547602052) (lf 1116991671687872556) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 909808494965243924) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 1098986069003108364) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751602697) (lf 3277149) (lf 891794097328144404) (lf 2751602697)) (node (lf 8929061901273753084066) (lf 864770298930003984) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 113813078204559) (lf 7896071253637961613364) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 990907373118521426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 89620667007004) (lf 1044943972181000228) (lf 10537312403)) (node (lf 66524279136309) (lf 7896026204447548293148) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068102) (lf 927853679062138956) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9187586568371679461560) (lf 6936741458422261956616) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120958896808090) (lf 918841538044854318) (lf 1098971775352274986) (lf 120958896808090)) (node (lf 106115557187741) (lf 1116992771199516712) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 74773166325768) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 103358119837708) (lf 8658034753) (lf 8658034753))) (node (node (lf 32438613270539) (lf 136352529055828) (lf 990895279363031100) (lf 32438613270539)) (node (lf 7047012421) (lf 918839882200645676) (lf 7047012421) (lf 7047012421)) (node (lf 136355080093924) (lf 118753631862820) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457327) (lf 127550597431308) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 9002758786880050085908) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 9150287701274697891856) (lf 9002956971651933814852) (lf 59927477723173)) (node (lf 99740291179273090748661770) (lf 117653516222508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630956) (lf 882798991828877354) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42334217805837) (lf 3178869) (lf 972868784883023908) (lf 42334217805837)) (node (lf 64325255864341) (lf 9150548910053085855760) (lf 64325255864341) (lf 64325255864341)) (node (lf 102157552558725185994768402) (lf 9298239976024551850036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980596) (lf 882780298318807048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14563860629) (lf 4496654376) (lf 8560118003799113007142) (lf 14563860629)) (node (lf 33539064487979) (lf 7896134290838605381660) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 1080977167783460942) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 8117414143935113560072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 918841538581725238) (lf 7305757431078695960632) (lf 319523)) (node (lf 1564859) (lf 136347495596072) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 105014500835340) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 93465736462348) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 6936804515414115024916) (lf 1409359877)) (node (lf 96218744414351) (lf 837748699420786704) (lf 8560262136579375169606) (lf 96218744414351)) (node (lf 7315497035) (lf 7527082325669036064814) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 990895278490615868) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3416479) (lf 882803388063301668) (lf 13892968591)) (node (lf 134702859460757) (lf 1134992876326158364) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158341) (lf 9298122883533751631926) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 7748299118475156291592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 95668450738220) (lf 8560235097389424853030) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 105557411594280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1117012562409111636) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606779068) (lf 9002902895471056437256) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 25841275035655) (lf 1080966176089964602) (lf 9002902921859335503928) (lf 25841275035655)) (node (lf 680003) (lf 95663149137964) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 120952655151116) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 972880879511109644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 8560136008302017871892) (lf 4765048839)) (node (lf 32439284424723) (lf 8043591143241168617488) (lf 9003002015344788996178) (lf 32439284424723)) (node (lf 59929625468941) (lf 6863008549512073887796) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 945864779774967878) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 972880879511109668) (lf 14161207443)) (node (lf 135802102669479) (lf 7527055294175667142684) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 7896134310629814681664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456473) (lf 1044909887320260616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569869) (lf 117658683621420) (lf 846770195682263082) (lf 51131384569869)) (node (lf 68723839311925) (lf 927840484519739432) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 105014501302310) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 765693303332175884) (lf 2105535) (lf 2105535))) (node (node (lf 57727112241189) (lf 1080976073842098252) (lf 7748542341442337062972) (lf 57727112241189)) (node (lf 5839052807) (lf 918834384642424876) (lf 5839052807) (lf 5839052807)) (node (lf 7047274537) (lf 1044916484390510612) (lf 7047274537) (lf 7047274537)) (node (lf 3375401) (lf 1098987168514752524) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79174032212100) (lf 3162467) (lf 7969939277134040809492) (lf 79174032212100)) (node (lf 1482805) (lf 918813494458548240) (lf 1482805) (lf 1482805)) (node (lf 130855776862350) (lf 7600977391653600460852) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867061) (lf 990910671653404760) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990677) (lf 878300893853155356) (lf 1098993765584617508) (lf 12147990677)) (node (lf 35737953542185) (lf 837755298235498524) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 9298086866831360507980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615675) (lf 765686710691774472) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 1116988376039227438) (lf 9002839868166017318962) (lf 778273)) (node (lf 106115557138589) (lf 102260219002920) (lf 106115557138589) (lf 106115557138589)) (node (lf 942187) (lf 846751500964691976) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 127550328438796) (lf 2105597) (lf 2105597))) (node (node (lf 90068884532267570048622626) (lf 1135024766928781398) (lf 1098981670956924988) (lf 90068884532267570048622626)) (node (lf 581641) (lf 981890277923356716) (lf 581641) (lf 581641)) (node (lf 7449976939) (lf 134148203995172) (lf 7449976939) (lf 7449976939)) (node (lf 3309875) (lf 765693303332306964) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8560054943508725055508) (lf 1335429)) (node (lf 1433647) (lf 810727101253877776) (lf 8560280149878373056580) (lf 1433647)) (node (lf 129206509478091) (lf 138546787287084) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623227781164) (lf 1044932977064927282) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 801734195516096548) (lf 81000834017453136398098436)) (node (lf 64324987297813) (lf 9150666003643397701648) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953375891) (lf 7527136373262611120182) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 990866690986311688) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416360585) (lf 107214597963816) (lf 7305757421183091310630) (lf 12416360585)) (node (lf 103916399648939) (lf 1080949679992766492) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 9150548944137946316878) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400995) (lf 981884785264377910) (lf 8117414170323392626744) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1117010363385823272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 105015977410572) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 945853783786012684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 7748461254658811691028) (lf 2483134469)) (node (lf 16174817455) (lf 963849490866208784) (lf 1044943972449714246) (lf 16174817455)) (node (lf 42336231399437) (lf 819750795330633774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211053) (lf 909834883244310596) (lf 7584211053) (lf 7584211053))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 97863783039012) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 837755296490553372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327672078421) (lf 918836584202731578) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077785) (lf 9002677715489687502856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 100066497314860) (lf 9003056034351061729318) (lf 14698127515)) (node (lf 35738222026805) (lf 117653515894824) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556749) (lf 1135043453861691476) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056879) (lf 8117513223126915891208) (lf 1056879) (lf 1056879))) (node (node (lf 56628540203047) (lf 918841539252813888) (lf 9003002001051137835064) (lf 56628540203047)) (node (lf 1728707) (lf 819754091852234796) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 7248535564) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 1098981670956531724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 7748515297854340235284) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 7084369458605781860368) (lf 9003056061838852423768) (lf 92487031319405306755432466)) (node (lf 13758972100) (lf 7896026217641687826484) (lf 13758972100) (lf 13758972100)) (node (lf 16846332147) (lf 108858899685446) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 1098981670956531748) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 981890277923520576) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 6789149491433807593480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736230924) (lf 136350381572140) (lf 7748524317148222898218) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 1080962874132037672) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 107764958093380) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 945837291111350284) (lf 2023663) (lf 2023663))) (node (node (lf 31338833158153) (lf 963883583041880142) (lf 8117513251714218213436) (lf 31338833158153)) (node (lf 127007486173319) (lf 1116992771199516716) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161833) (lf 105014500835364) (lf 7584161833) (lf 7584161833)) (node (lf 3162411) (lf 1098989367538040844) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885902347) (lf 3211625) (lf 9002956945263654748180) (lf 2885902347)) (node (lf 64325255864371) (lf 9150503874056812068880) (lf 64325255864371) (lf 64325255864371)) (node (lf 5302231057) (lf 9298077846437966217268) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582258228) (lf 1044956066809110620) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237015) (lf 864780749122306076) (lf 127550597431332) (lf 1237015)) (node (lf 11511308769138242388008) (lf 7527136358968959959068) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120901719) (lf 1117004865827668044) (lf 8120901719) (lf 8120901719)) (node (lf 16980599003) (lf 6936804508817045258248) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 819754099167117364) (lf 9002857882564526833714) (lf 86441664369572614215221262)) (node (lf 864795044787683484) (lf 105558753935400) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925349) (lf 891787499385962504) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 828753594659684364) (lf 17249018049) (lf 17249018049))) (node (node (lf 837765199679471754) (lf 1117024662070427760) (lf 8560181070686570725444) (lf 837765199679471754)) (node (lf 565257) (lf 927853678659469356) (lf 565257) (lf 565257)) (node (lf 7181262891) (lf 860290894061338662) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 882786895388770324) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 6936777493816350752788) (lf 1204363)) (node (lf 11142328850567594852390) (lf 918813493921382416) (lf 9003056050843736145988) (lf 11142328850567594852390)) (node (lf 8634058124478226456770) (lf 1135024762163740716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960495) (lf 882810542673657912) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 3449251) (lf 891806189405683748) (lf 9731956875)) (node (lf 101716973740181) (lf 810733698323644444) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970752647314) (lf 918834385179476022) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 666607514057605128) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165137297544) (lf 112163272884264) (lf 8560136018197622521894) (lf 101165137297544)) (node (lf 138001394393259) (lf 8855401011470265925660) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 9150666037728258162766) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 8560172030501967134728) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 55528357437477) (lf 1116999922186387510) (lf 7305793459875714990136) (lf 55528357437477)) (node (lf 11806492703664705568800) (lf 1117024657037197352) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 108858027065356) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 891813885987192844) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 828743702544842772) (lf 4630814725)) (node (lf 16107700398) (lf 6641611572038928285712) (lf 9002956974950468698186) (lf 16107700398)) (node (lf 7315497029) (lf 864786791604420654) (lf 7315497029) (lf 7315497029)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 3441023) (lf 972878680487821348) (lf 3422724115)) (node (lf 65424767508531) (lf 85767544471580) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610133) (lf 9298122885732774887482) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 828737101985251336) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 105564055535660) (lf 6936804527508742930474) (lf 14698111115)) (node (lf 33539064504365) (lf 138546786959400) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043788) (lf 9150666042126304673878) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1007711) (lf 8560262102494514708488) (lf 1007711) (lf 1007711))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 7969876248729490063420) (lf 100617059360903)) (node (lf 125907840311429) (lf 98961684070444) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 972885277557686284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 882786898073387028) (lf 13355901063)) (node (lf 102816485367955) (lf 7527109330774125920272) (lf 1099005860212736104) (lf 102816485367955)) (node (lf 1695823) (lf 837768492375031860) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 1116999919636250640) (lf 1044942872669356068) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 9150395794262824747036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8043744292016778559552) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 8560036922513145774088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121508719730837) (lf 819750800632234030) (lf 9002956957358282653738) (lf 121508719730837)) (node (lf 95509714830349899919687724) (lf 918834384642424872) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 17181671640) (lf 12818677855) (lf 17181671640) (lf 17181671640)) (node (lf 8658067577) (lf 91262015537164) (lf 8658067577) (lf 8658067577))) (node (node (lf 10920940896786378440712) (lf 1135020368882270286) (lf 8560262131081817030716) (lf 10920940896786378440712)) (node (lf 1035945575395639430) (lf 102260219002924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 107758515421220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457325) (lf 118754504278028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476885643) (lf 3309933) (lf 1044916484659019796) (lf 11476885643)) (node (lf 29140480991253) (lf 9150512881256066826256) (lf 29140480991253) (lf 29140480991253)) (node (lf 925773) (lf 1080962874132299828) (lf 925773) (lf 925773)) (node (lf 139104933028083) (lf 1099005860212703327) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 963877533110681628) (lf 6936741474914936373286) (lf 1237127)) (node (lf 136902151184567) (lf 9298023790048298139676) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 9150548943038434689100) (lf 16711885015) (lf 16711885015)) (node (lf 16846250171) (lf 8560117987306438590472) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 927848737702264884) (lf 7748542335944778924082) (lf 1237135)) (node (lf 1135011022429913244) (lf 112155823800360) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 91266713174028) (lf 3162371) (lf 3162371))) (node (node (lf 8633913991695749628042) (lf 702640709391581200) (lf 8117477227315245695044) (lf 8633913991695749628042)) (node (lf 860249) (lf 1117004865827602476) (lf 860249) (lf 860249)) (node (lf 16846250155) (lf 909832139229970470) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 1044916484390027284) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 7231871355800711905300) (lf 155655)) (node (lf 59927477723179) (lf 7600761199080276983824) (lf 8117513256112264724548) (lf 59927477723179)) (node (lf 50033081294923) (lf 1080977167783411756) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 105014501408806) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957921293) (lf 3457393) (lf 846767993437601828) (lf 24740957921293)) (node (lf 64325524332597) (lf 1134986279256752144) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 8855419039062914973748) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 765686706262343688) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 9002812839971183280166) (lf 14429905047)) (node (lf 16711688377) (lf 9150503880653881835548) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 9298276018015710412876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 7453331357280361742344) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4362346525) (lf 1135014320561684532) (lf 9003056040948131495986) (lf 4362346525)) (node (lf 516151) (lf 1135020364117164072) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 105013292728332) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 891806189405683724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8560090972305744085012) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 783705503087034384) (lf 8560235114981610897478) (lf 16040452267)) (node (lf 1679437) (lf 1135043453861691436) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 101162318291000) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3219847) (lf 1098971775351734308) (lf 13892706443)) (node (lf 103916265447573) (lf 85767544438812) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 1135007169977679926) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 6936642379230459625480) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 131952334995496) (lf 882796793678037030) (lf 3959660571)) (node (lf 138001260044443) (lf 98959536521256) (lf 138001260044443) (lf 138001260044443)) (node (lf 1126020317460381850) (lf 1117010363385823316) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664395965) (lf 8117459179931387346952) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414894044026257412) (lf 927848738104918074) (lf 9002893914660080746552) (lf 88255274414894044026257412)) (node (lf 565315) (lf 837765192095219756) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 118760074313740) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 882808885621522444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 7748479269057321205780) (lf 1105927)) (node (lf 1466419) (lf 7600869285471334072336) (lf 9002984000946279481426) (lf 1466419)) (node (lf 59929625468997) (lf 1080959575597416494) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255348851) (lf 1098986074036666436) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 89619861700624) (lf 891816085010481188) (lf 12013707411)) (node (lf 101717107957911) (lf 1134992876326191132) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 9150503900445091135552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445145505848) (lf 945830694041714696) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 5637505059) (lf 7231970447087142141994) (lf 33537050976269)) (node (lf 68723570860061) (lf 837768490630152232) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353229) (lf 9298276025712291807322) (lf 16980353229) (lf 16980353229)) (node (lf 2105595) (lf 9003056017858387312648) (lf 2105595) (lf 2105595))) (node (node (lf 8486322024707295297670) (lf 963882483530252364) (lf 8560181066288524214332) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 1135006070465789996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 945837291984273428) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 972886377069330444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3293533) (lf 9002902902068126203924) (lf 9740061023700435124228)) (node (lf 8929043885775664726162) (lf 9150449830861283524624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855776895174) (lf 8043645206227906461748) (lf 130855776895174) (lf 130855776895174)) (node (lf 2007157) (lf 1044950569250971730) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 107212853051420) (lf 108858899480612) (lf 12147925139)) (node (lf 35737953558569) (lf 9150404801462079504412) (lf 35737953558569) (lf 35737953558569)) (node (lf 972895731106496662) (lf 7896134317226884448332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854496202495295672) (lf 7231889363602151653384) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120958896808084) (lf 95668451049518) (lf 6936804531906789441586) (lf 120958896808084)) (node (lf 139101174472891) (lf 1135007169977434152) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 860278797419986952) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 107756703219724) (lf 8657969217) (lf 8657969217))) (node (node (lf 58827831877675) (lf 138551552344148) (lf 9003002003250161090620) (lf 58827831877675)) (node (lf 4765294601) (lf 927847081589604396) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 127556167467044) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506479) (lf 1099005860212703244) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 6789167512429386874900) (lf 1106053)) (node (lf 59926403915789) (lf 9297861653864642740240) (lf 8560262135479863541828) (lf 59926403915789)) (node (lf 99740291233316286277107722) (lf 119852807913516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016382146554406048989228) (lf 882810542271004722) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 1044926379994693668) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 9298122862643030704144) (lf 33538661720085) (lf 33538661720085)) (node (lf 102158438002440724053245970) (lf 9298276004821570879540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 891787497707765768) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416376969) (lf 95668450738216) (lf 828753598149492774) (lf 12416376969)) (node (lf 94905178124558541550665770) (lf 9150512887853136592924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 1117005965339295822) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 8560136001704948105224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 352291) (lf 927841589735833654) (lf 7453331383668640809016) (lf 352291)) (node (lf 1564855) (lf 138546787287080) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 105014769303564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 1098971775351734284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 131403384971407) (lf 918813493921415184) (lf 972886378411655238) (lf 131403384971407)) (node (lf 5167996941) (lf 810743596075876398) (lf 5167996941) (lf 5167996941)) (node (lf 16040714415) (lf 1044938474623066172) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 891810587452260388) (lf 7600842263877932630150)) (node (lf 846777897163571348) (lf 783712100156801052) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 46734814781461) (lf 7527136375461634375738) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8117233999950018412552) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 95662008287276) (lf 9002956955159259398182) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 112155286667304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 1135026961187029076) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054572732) (lf 7748542312855034740744) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 30239321546759) (lf 1116994973108994106) (lf 8117513249515194957880) (lf 30239321546759)) (node (lf 1614019) (lf 963865983540641836) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 127556167467020) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 990895278289027084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 846758101054357524) (lf 9597689991)) (node (lf 63225878470707) (lf 8855247882485865283600) (lf 1044950569519480914) (lf 63225878470707)) (node (lf 121509793849541) (lf 7084369478396991160372) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332403) (lf 972886377539240006) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 990895278289027108) (lf 12013756563)) (node (lf 100617327796375) (lf 783712102706954268) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 8043708263219759530048) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 74774038741000) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280084) (lf 119857706909740) (lf 7305793452179133595690) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 98961684070440) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135028616763637916) (lf 105015306608690) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 828743699054886924) (lf 2056439) (lf 2056439))) (node (node (lf 31338833174537) (lf 1117004870861127756) (lf 8560199080687033729084) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 100061195714604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 81371108990996) (lf 8121032805) (lf 8121032805)) (node (lf 3408169) (lf 990902974870536204) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138699) (lf 3260771) (lf 8117513229723985657876) (lf 1138699)) (node (lf 33538930286643) (lf 7896125277042280857616) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071970524325265550) (lf 918833285667848244) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305913909) (lf 1044953867785855064) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925125) (lf 819744752848519196) (lf 1044953867785797668) (lf 12147925125)) (node (lf 66524816023605) (lf 7896044218846057807900) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 963882476215369804) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 9002776794681489833992) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 1116999921649516590) (lf 7969840214434912895026) (lf 221207)) (node (lf 139101174472885) (lf 1080966172666970152) (lf 139101174472885) (lf 139101174472885)) (node (lf 876611) (lf 860290892048072712) (lf 876611) (lf 876611)) (node (lf 17249050817) (lf 7248052236) (lf 17249050817) (lf 17249050817))) (node (node (lf 90068884478223274941366282) (lf 1080983770423492698) (lf 7748524331441874059332) (lf 90068884478223274941366282)) (node (lf 7047012361) (lf 1080969471201902636) (lf 7047012361) (lf 7047012361)) (node (lf 8255283307) (lf 860280998456541222) (lf 8255283307) (lf 8255283307)) (node (lf 3326259) (lf 801722100888141844) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 765693307761541140) (lf 1138823)) (node (lf 25841409253391) (lf 819734300642836496) (lf 990899677409542212) (lf 25841409253391)) (node (lf 113813212455051) (lf 981902372551442476) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 1098976173398417458) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3375481) (lf 828755793682972708) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9298239956233342550032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970954113218) (lf 864791189650931766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 1044909887320064008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563844233) (lf 102265520603176) (lf 7453331373773036159014) (lf 14563844233)) (node (lf 103916399648923) (lf 1116978477548601372) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 7748515291257270468616) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 8560136028093227171896) (lf 1466531)) (node (lf 11806492703664705601592) (lf 1135024762163740712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 107764957872140) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1098976173398310924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 7969822183543728963604) (lf 4630618117)) (node (lf 16174669969) (lf 1080943082922672144) (lf 9003056051943247773766) (lf 16174669969)) (node (lf 59929625469003) (lf 7084387489496965791790) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194665) (lf 945863686705791044) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956873) (lf 3359103) (lf 1098976173398310948) (lf 9731956873)) (node (lf 1098981675520925844) (lf 864776894657429532) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51133264076821) (lf 9298077849736501100602) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077753) (lf 747672307484622856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 100060054863916) (lf 6789203553321033809962) (lf 12550627475)) (node (lf 35738222026797) (lf 119852807585832) (lf 35738222026797) (lf 35738222026797)) (node (lf 51132995575837) (lf 8855419057754612645974) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 8560235080896750436360) (lf 1056863) (lf 1056863))) (node (node (lf 88859811120685952419553314) (lf 927848738507571264) (lf 1044936275868319800) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 837768490630152236) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 134153237331980) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 891820483057057804) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 7969876226739257507860) (lf 11208351879)) (node (lf 102816619602099) (lf 7527091316375616405520) (lf 1044956067077619804) (lf 102816619602099)) (node (lf 14765629642) (lf 9297978767246163886132) (lf 14765629642) (lf 14765629642)) (node (lf 16443662547) (lf 1098987168514957382) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 107212048072720) (lf 891820483057057828) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7527082315773431414812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 1080969471202066496) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 6936723444023752441864) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386186389) (lf 136352529055788) (lf 891806191956049962) (lf 103914386186389)) (node (lf 68723570810925) (lf 1116991671687872552) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248788697) (lf 115461539487826) (lf 17248788697) (lf 17248788697)) (node (lf 2023615) (lf 1044916484389896204) (lf 2023615) (lf 2023615))) (node (node (lf 57728185999397) (lf 981897981551394894) (lf 8560235109484052758588) (lf 57728185999397)) (node (lf 1035945575865442498) (lf 1135007169977434156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 105015708942372) (lf 8121032745) (lf 8121032745)) (node (lf 3309867) (lf 1044950569250865164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033517067) (lf 3178861) (lf 972858890620960788) (lf 5033517067)) (node (lf 33538661834789) (lf 9298077826646756917264) (lf 33538661834789) (lf 33538661834789)) (node (lf 925775) (lf 8855364995867386429492) (lf 925775) (lf 925775)) (node (lf 112434528969722038816768052) (lf 120953527591004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838659603) (lf 918841536836894748) (lf 1099005860212703268) (lf 5838659603)) (node (lf 106115288719541) (lf 864776895999770652) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901717) (lf 1135019264605585484) (lf 8120901717) (lf 8120901717)) (node (lf 16980598971) (lf 7231952413996934955016) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 878301994975412276) (lf 9002893911361545863218) (lf 1269911)) (node (lf 1135012671898730676) (lf 1080969471201902632) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990885) (lf 909801897895477256) (lf 1990885) (lf 1990885)) (node (lf 2105585) (lf 846767993437601804) (lf 2105585) (lf 2105585))) (node (node (lf 1053944579064422562) (lf 1135039058432458864) (lf 891820485607211076) (lf 1053944579064422562)) (node (lf 7047159877) (lf 112155823800364) (lf 7047159877) (lf 7047159877)) (node (lf 16040943819) (lf 882810541465698342) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 891794094777729044) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 7231925398996240449556) (lf 1335435)) (node (lf 11142328850567594852366) (lf 79170474672144) (lf 1098986069003436100) (lf 11142328850567594852366)) (node (lf 8043708269824413548682) (lf 1080983764853276716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 882806688410271800) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956871) (lf 3473785) (lf 945849385739436068) (lf 9731956871)) (node (lf 134702591025331) (lf 819740897712603164) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206034056095482002) (lf 7896125297933001785398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 6124985639985762959368) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757323341960) (lf 113260637044776) (lf 846767996659007526) (lf 118757323341960)) (node (lf 138001394393243) (lf 9298122869240100470812) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126020867820241098) (lf 9298239990318203011150) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067049149) (lf 882780301003620360) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88253503491431971867082756) (lf 1135007172595253302) (lf 7748515317645549535288) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 1135039055815114792) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 111063492804620) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 990893079265738764) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 16107552912) (lf 783705505637187600) (lf 1044946171472969802) (lf 16107552912)) (node (lf 5167947789) (lf 918829987132964910) (lf 5167947789) (lf 5167947789)) (node (lf 17248952553) (lf 990899676537126980) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3506559) (lf 1044936275599491108) (lf 5570207763)) (node (lf 30239992635415) (lf 963856087935975452) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045637) (lf 7600977398250670227520) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943320) (lf 846751500763168776) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 112161125400620) (lf 7231952432688632627242) (lf 14698373275)) (node (lf 33539064504349) (lf 810743593928343592) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 9298239994716249522262) (lf 14832853197) (lf 14832853197)) (node (lf 974959) (lf 9002983960264349253640) (lf 974959) (lf 974959))) (node (node (lf 819750800901554310) (lf 927853684363739212) (lf 8560172059089269456956) (lf 819750800901554310)) (node (lf 125358017388738) (lf 963869282075574316) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911015) (lf 882810540257738772) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 990899676335603724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 9002893894868871446548) (lf 13356032135)) (node (lf 102816619585683) (lf 837748701165731856) (lf 102816619585683) (lf 102816619585683)) (node (lf 5302214727) (lf 7527136372163099492404) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 111057922941002) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 1135014318145765392) (lf 107759387836452) (lf 10182981046450943836164)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 8855401031261475225664) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 747672312182259720) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103364630364308) (lf 837765199141748782) (lf 972870985248866346) (lf 103364630364308)) (node (lf 95509714816837451367415836) (lf 927841584031383592) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2097372) (lf 74773166129160) (lf 2097372) (lf 2097372)) (node (lf 8658067569) (lf 93461307228172) (lf 8658067569) (lf 8658067569))) (node (node (lf 10920940896786378424328) (lf 117660831105108) (lf 972880880853516348) (lf 10920940896786378424328)) (node (lf 8486466157489704943750) (lf 1080966172666970156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 108858027065380) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 1044956066809085964) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 9003056024455457079316) (lf 13624369291)) (node (lf 64324987412517) (lf 963849490866536464) (lf 64324987412517) (lf 64324987412517)) (node (lf 630801) (lf 1116991671688134708) (lf 630801) (lf 630801)) (node (lf 139104664576181) (lf 134148204101727) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1499287) (lf 981891931620196380) (lf 8560054953404329705510) (lf 1499287)) (node (lf 16711622839) (lf 7600977378459460927516) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 9298122895628379537484) (lf 2040025) (lf 2040025)) (node (lf 16846119099) (lf 828737105475076104) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 107214463991860) (lf 9002920932959310135346) (lf 1564823)) (node (lf 1135012671898681500) (lf 1080976068271767592) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 801734195516096524) (lf 3187075) (lf 3187075))) (node (node (lf 33538124898341) (lf 702640709660016656) (lf 8560199085085080240196) (lf 33538124898341)) (node (lf 729097) (lf 1135019264605519916) (lf 729097) (lf 729097)) (node (lf 15772246187) (lf 945860936248999974) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 81371108507668) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p30613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed424b4331871a0cc2195c38d06550ca61c68328838b064c0e241c1832607020e3c193038d07ee0ca81faa4f301e493c4263832e098a133c19704cd127e1da849e89330ed424c41bf832606fa1eec3b107b90b561c782d485b30e3c16c426b832e09aa132c19704c909a60cb826883fb06540fe43df87620f7a1edc3b107b50f5e1d883d687b30ec41ec442187661082211c3b3084512761da849c874b0e2c1d25273876649ca836c2ff20d94c9e0ca9326a5a7065c96952ab871e4aaa308c1930c2120d60218834a6cf015c96f41c38b8a070a3dcc7b902e91ea643487a901c14d963fd885590d621523fbc89d0fed44a61a88bc4a01340248945363847229429b0c22500f207e29afd3111121481602b80a925bd448e0cb86f70de209aa054c0a9014a009a836c38f0d4203fc16c5057a0ae128c25e84b920a9415e83684b1095a415a836d06d098a481224dc3b5093540269af9009098a448a9afc4b1095a401a9aec18706724d6e093814ea6b312c49035357898a12c49045355827a02740c147b5903a1ed29a9c12d0dde122428353518dee0caa1e2c04107894d3e2dd85e4a69b1894311858ea6970e3c07f82d49137227444d53499e1e3a5c0a38eb0a68f417c90984a5241944be83d9219095e49325f0c7490e9e1ca224dc66309352bc65f08afb15e20cdc5625129a01a44bc25791288937034c24d4cb1876617fc2c74be199622fc419c8be0865b0e34196534582ee04723ecc80f0fb14d0e76b8e9f028e3a129a0c0c909394cfe02981c4a67b170c2df875a84a706441294cb186860d3c658533b983612246105339876a032424d53378dee0cb299ac76f07494cce1da849aa66303fc16d4fd5876216e41ed4fcd9f9a117c7ea532fa3f2117c901532d832616ec0e0532b87160dbc1d2532981320882197c38d065d4c9e2ff808103f54c963ae866d0e254c8e98f8fcf831e01c40f847d58eee158221bc2090fa910c67e784311f7e10cc7f044319f9e10dc2188fc2a50b08240388439250910de21b8fcf9fa63f3c2238fb8a3fb110c21f842f23f94c862f9818f00e24bec0f8931f90ea1e3a98ec75f0e254c6e08084e8a50b0eac2fa9285262d4c6601b9314a62f063c03b81f0a62b166c1dd47d58896166c2f983a7031e01c401b81f10faa0eea412c86910494c4e05f8039052a12c494e9299a5320382988c8690f514c3e31f863d0eb54c3639386888f57203c3d5530b9e6a3d0c2568f1aa61315f42bf8700a4f7171493d530781b6053a982c0a308d54c0e1c5877b07494c063bd855ea5ff22ac4568882a5fb1d841cc52cd8b3200bc96652fb80e24b0297cc5990e16184a97bc59d0be6063c03892bb03de4bd643a87bea5e71bcc3b4875aa5e31dec2b052ef8d9e1b6c3ad52ed846201ec05684208fd722943f552eb814602e2974d2e903aa073c84452e9a216072c85d42c1870e0b020e1c19300be08ac0e152e7858a49ea972c1350262107a3efc8b90fbd4b8e0c080b88f5f22b43d752e18202048a379c6f30de2163a96fc193038549ee0c9927aa5bb169436a85e0975f28d41198baea5b704a4284528f815a4a3a96cc6ef025a0c4296bc38d0dfa188c3ad52d5871a1bfc3ad43c380860f0a969c66301a6099a968c59703494b3e3e0878b914e1e2a966c18b25970a4410681a68dcf1bdc3ad46e58dce1d2437252c990f21f0a963c6f50e514b160ec81a2a5871c242268612a58300ac22280b3011d4afe2b88877114a21b295ec709098619e295dc18b006a083c0d352b98be2183a95bc5f30412183a95ac31b03054ace4108879912a21e2958c633047d4abe14892a98e1619e23ead2a90fa94ab643b860ea5571aac08382d8a553229440f52a7802e004403652a5804200441e252a38212060a950c59f007613141dd529f896202fc071529d8b420a540d3529b8d56041c27452998f8a1e9e44087a6905b20b4452878ea52f1b2c368875aa52b05242268094a5271b1c3fa88b9112d4a460ca8eb88db31b3436c875a8c2b0ecc94846118b760b2c02d81c48ac718542b186108217042c0c152918bfe020421040c3818a030c0c1528f8c5e11aa398c62f08dd0f061d783c08e5f1cbc3a38730a4ef065c1529276a51b03fc17c811ca517088c11f52898c66178a414c8a510590f1e1d783c68eff1dfc4144835875e20d243ac8a50fa9211e08081828f0b1e1442347818f0221d2415c78110554a1e1d783c4a50b10343c487d6a50720b44528876a50316942d390e0906b16a41e347898f1220d293fcf670b4e3db23e5c8a50f9549f606480f28f4322243d04105820a040c01340fd81fa03ec013527b80be071264cc801117222a21cdc38307352d9614e80c704cd1a3e04380b48d131a3c2bb868896b72d6c17782e105da2d925adcb5b19320b8c5bc4b5b85ca0bc45ad5279832608b40fa5277818e1964133527581fe048a939c131026a108a938c1590305499e25f84a7236149961fe91be8347062c0d15263a4ca499c931526f9f263d9413f8fb4a4cf499c86a827122e94996932828704de0a0c85b526d939249ae24489c6a4d31d343a381330659499e13a828b2155498e9319265a4ca09ec14890a8a4cb430c13b916ca4c742e48b3827f2335498602b805b0305497e92f9261005600bc7a55261a4be3a7401a8e80a4bf00b401980391d05) (ReplayFast.packedGroup 6 0x32269c5938096af02347d94887978a08e46458c8f0c0a0d6c5ab877b0abe14a429f8c89025211dc2ea888718f14d8e56e8a5126c64fac64753ed8f5e05429b1c48319161de42af854726c631ca9f5c483191622c43bc8bc506b6021c5ab83a525e2019408d8e8aa7d303fc09053e78aea161434553e598621d8440c8813101e1ecc44793988de31cb439787510de219049f1c5a50d154f863b6855ea7bf15249e053dd85f64c0a9edc39b02a21ecc40c53798eda4de29ecc1bd04be009a9e1c12727854f5e0978131004d4f0e1a393c2a7ab195c99c42cf83060b3c11853d38c264f463cc887ea79f1a8c3ad53cd8cba1d6a9e5c621043d4f2637a85410e5930c61a98c30a78f0d3c5e253c5824e4f0e3768312a7831ddc2af53bf8b524a1a9dec76127770e6c38a93b9911e204a9d0c0eb27414b8627d92e0a7171db49c553b78f92209a9dac17d02394ece37784070a11041608282daa7631bfc29353af8d3203e426953ad81fe0b62130c6f9026e098419853ab90ae1eb29d4c715274f1ed445a53a5825a1bbc18953a39f12083c8af53a181ca009a976c40508264bb4644539f82fa047a9cec5bb2737014c96f53978c5219029cac5bb25bd30c63b0839a916322c43bb8c3126f24e2c6399395186222c43bb847f08e2294463c8627260a028c2af856108da1c7c2a086410b720dd42f2838d0aea1d6c21184db002e0f72618c8b10eee4e5c639938518620dfa9ccc5290a7e322463f81290dd6141c0a784b10e2530c69cb8c7311621ddc5ab83330abe14a42a4853f15ba3224094823914a206140328235178a30c4043809902a24cc699880b4a72f323c458877706664e546348761272e157c2b0815b08fe11c45288c790c4e4c14051840508da2f141bb8609071a14140c184dd19094e5e1bf939591624d8e23f9362a72317141ee48b1a7064e442a488b10ef61db4645855b08ee120c63c8a5125d6045c0b0813306ed4e4e0bc80b8a72322c43bd876d06fd4dfe9bf848314a14dfe56e8c6926fe2064407847718f24c14202841319124e3e0948533271b1bac28445058a52150c6448c7f0dd6122438a8505101e22ca458c8b127064e2e2a3855ea713083c95d9387a592184a458d38311624e162a4855e91632b745ab8c8b2706323c19984770baa120c63c8a510abe14a429f8c890252221c3028bc4910f1bac3af8715116622c440788870a1218ec202861726094e0e645938188fa31ca9bfc18726fb1d9c1cd537b8a86157a9bcc54b0abd4dde2d285e49117206c445537580a201b29b9c47f18e54dc609486eb26df1224283536d8a7231fa9b5c62104414d4e2d393478b721792998c7a10f614ca63c28822a6431bac2834869880a21a298cc17d02454c563ec87bc80a3013c0288182a62700343dd52fd82ea21ca97dc62708d94bde3138640a5db1bac43452db9d3a12c476852d181a6198c13452c3801e006407952bd8e26166438a52af871e4cc294ec3b325d948160c99204a52b415c9a348c180664a5245fc599257922f62d092ae91771664961468f830a1a3a45cc55126a522b610493209157112c98c48a787124ca2452c38325f922760c59312912b0e9c98a4889841e4bda435c20925f521a62a892da90bf00e494e481d83164b42128c19104a1067e0c5819e873b0e0c1ce421f8712087a0f6c18f03d907c60c781f083df063c0f7441187561042161c387058506ee0c681ba836f06340db41b9831a06e2110c3890441086e1c4821a881b0eac206430f870a0c3a10ec389043906960c581a48343062c0d041a78316069a12ac19104a90e661c18398872f0e0c1cb439587060e521ddc3a70775123e1d6848e879f0ea41e7448b875a122a249c3ad092512361d6848c8a13154428445058aa214123dbc81d0f6d206e40e881a9017207440547fd903a1ff23f4c81d0fd11f4e40e87d282eb21ac0ba47b390d61eca407c86b10bd1e8e43587a28f93203c3e44799901e1e623c6c80f0f191fbe40787ee801b21a4006486790d2219a41ec86910791e5e4348796910f222444347e591121f923eec8890fb91f4644487d0909b227442647f3913a1fca429c89d10a5223e45688aa90b322b442c484b915a212a401c8ad100521be45c886e8f0f22e43c348579172215a400c8b910011fd645c87f491032204447486591022192406c88110191ffe44087fe90c722544314831912a20c23c9c8950f2520e6453883890db2294436477d914a1df2420c8a510811d164608744916f22ec3a24873917e1d12438c8bd0e8921be45b87448ae321bc2b8486d90da15c23dec8730ae11eee438857082eb1eec0ba47b78f7a05d23c3c7b702e900363c3800c8f071e0c006477d8efa0032965c18b0b324b2a188c38506210c4e1c283128a0f154428344d18aa61342269c55309a5102e1d5840a881f0eac207440987561022248c3ad09214d860ca9360a6a30e349a843c5875e0f1299ac38b26694cfe0c9933e996306546585337871a4cda9a0c3b526814cae180932aa5cf171497353178bea4c5a972c3b325c94a861d392a0a577167495d52d9870a4b621e1c3af07854da62d3928684630e4411841f5832a07d20fcc19503f107de0ca81f6877f0ebc1df44258766109220fc3b3083d10761d9841c96cb065c5b242d7871e0b5a16dc38f05b50b761c782dc892f)) (q (ReplayFast.packedGroup 6 0x9b410e8039034e1f143ff87c726224b3417a80dca70f169425d84af1c0237fc36986570d090bd66c685a5043a37541bc826d028e37d41548df3270e380425284bb1bfe37dc32b86850d5e0bd40ea94191acd4e1e2d286d30d0a15fc2f24c9187162fa261bcdd506f209b410e8039034e1f1c98892cd186e380c2618c90986f37541bc826d043a00e40d387c7104a1e5c9888c37254237dc9c38d4d9a9a113c6c68e071bfa506403992c11acd4e1e10e935f99224b3605f80bd1bfe1fa46f84c379baa0de4136821d0072069c3e39311084e30dc6f880bd192235362628df71937169c1df4c919baa00e41bc826d01c130de6ea821d0fd222746ff47e9871a0e3c383c0d30cc609aa382c041078d0af6381837a843b36f47038dd506f208741568e090b421c146c6820f05791c161bc82ad1c120e341c587030e120dec0ae8e02843b08746f8838d071e031c13585770c8615fc6ea8379054a38242d0829d1bea50b41368e0728521c2c38287c50f86220443c86730c1a1abc31985e08e0b381c6ea8e090b4237d4a16837904da4b340d08c9b1acd0af6a148dd506f209b495d87e9270d08766fa942d1baa0de41368d4d071a0e041c783910716381c2ce8d8d006a4aec3f487bf0f8621d443c94290c26509430792f90e0a1c1c6f786331c12090c15580b11be64d7c6488c37057a0872a14c5f3285237baa19c19f28631e4c047542d9baa0834703535f9baa0de4136859d257650a43e387c30f2e21e43f48095068e184a3f4c44b1bee169ca16421d8c3608743a2c7e90e891fb632580bd0fda0bac671c0e126be19da64dcdf51be638243a9874d071e1d5c1c58e070e561c2c64d82eb19c6045c371542f8cb20992a16c42708960f0c6fb542b80e2024aa14c38d072217ac2f881fd010237f2a12c30d0be63f3a3c9c7930f854d969b293f6a843159c2ec541b89aa4ce2a0ac4d5282316e41ee4379a82a37c4a088378a82f069c33b88810f8950566ea839107160de413e82711b7a37cc08a92e304750de61c783791baa2ed4a09ce07041e36323f6c2530f521fb21bcd4151baa505ca0d8e01284204546de942506f2165c2d09412a84b12ec25e8df71c12508e2d483c486f3505ca1081151b7a508c6ea8039282a1abc1bc80e126222244a128df1285238243258676a853505ca0a87590e9a0e441c586d5284f190411e5425871a0e3c13286430cb219dc7045423871a0e3c05d80bd04c637c2a10d41b1c020ffc6b3541f8b4e50760219286a837505c16f8dd5282a0de427786dd023613f47028d6703b20fbc5a8869901f24fdc9b284d2a82f50543a68757282e13fc37154198b4e0f12a0bd4170e9a1584a0a86d3022e38142008d66a82f50540bf84ff024150561bc838f071614141848df305d20bac5a44379a82237c41c7838b1baa09c413e827f04ee37cc6de8e091bea0c2436b874d06f21c9c2ae4379871a1d341c5837902ba1572a08c38d071e5042a09ce050daa3822a08c265225219646de8e09052a3752a07c053037d50369db81a2a79b19849e6540b811206140a854098d2a13d435f47a58efa1e94070540782ee149aa02c101023d500e03d8454a80304fc37f8522a7ff027404f8026a7fb04c409793fb80d601a401353f9824e1bb418853f78d3203e416153c586b6078c9e253f58fee20129f9c7c90f794fc633382b4978b0d1c5e253efa3c63ec40a4904ca7cb041c27653c78d2a1b0a9d4c12f02bd4e9606880cd03054e66180811ca70704cc1b4815e8a631d84375853127754e061c6813303054c1e099832ea5db4bb423c84831a394bb654a847714f932160fc862b25d9205e31780ad08d91f7607c8c848fb7078c9d2421383c60cdc10987db0fba1f7c40b821f0e6a0e6a2f4c1290a5e4c1a2f3c5e70ae617a29bfc0f90d3205d43fd82c0a6e717f40fd47158dd61c529b6c2d50d4a09a29b1c24925b144a60638262991f041c2754c8b820213aa3fec7fd0e8914861da83b30a41321634c82c098ff104c2924c798272060a292c7470e9614940bc846a98e74e9c0a84c698f6620225e2c1270dda4ea40a84b5786261424407880895bb04a42834a5182f21492458c799104d1bc62d292868a0b1bc428293c08de3322c2418a5108ee31e437885050ab622c4975811702cd14163788c7f14a244a42828add16ad1416378850516af4de4647450598fe29443788b5718e644a411c8c690ec22f14304847118f2028c313846b080a1ddc282856109f63212894cb57270531fe9b98b578a921bc256ec239225231a2443c03f00a2009a378c6f10abe1ddc645938115ba221c63486f10abe1db464783530eee322c3a5937e8de32b744438c690de22d5c9e38c7f271631cc4588471077231e49758bc5011a3e9c644c04107812d5e6478c8916ae31ca976c5ff08d53ebe2e083dc96af2b744438c6906a622c45e2860916ad322656e888718d2061c647835327c91bc66448faf14a222c42418c8b0ed61bc27d7cc8914a2151c9b94c8994a2221c6348add1162323c1a98c8925da31cc044853b1f5d4bb65288c8925da4f0464552ed95ba4db423d8c7919122b744438c69030e30c440c880f25da115a644cadd110e31a40c38c311026223c40c87b3101e1d841a9939926e5221e9b18239191632249b18add0472322c4439380a7d73c4488f81cb21a5) (ReplayFast.packedGroup 6 0x7d40fb806f0bd636cc0d8843308aa32720d8c18d035e06c498941b7817a09f40db8219042e364c15481ed1b6d085e10e82bb042d086610e838d071e0e446298c5d043230ba0dbc0bd04fa168c01e84af098212ec2628da31b56369c6db8657036e364c0f4c2a90dae4c320dbc21d057607240d287bf0f961fac414825304a215b42b481b7037607a4023804d1b3613541ec849708ba140428584111b3d0afe0c393da857b0e341c587c70f8a4c4444080e3057a19e20f6c0bd0b4600f41d3821d031a0e341c8864b03da217c0d28217035e06c40d58c3903ca079c989421983d2168c01e83a7031a06ac0d98d4c842f0e341c78391192630d40f18bce83db02f494c41458182194424840759b2a362c3f4817b1b2e36446c3815f007a168c13b8145034e1efc3e387c50f861f24988882510f207b415782b5043236cc3f580bd04aa190c2b6825110ea0e9c6a5821d031a0e341c880751b1e509c21982170776183c38184bb1b4e1b5c34285750b4a07f46d7806f0ba21df40d98c3a843302f41d3838f07220e2c1868d8f284e0afc6d9821706762b2c10c8ade857f0c34a138347042e36ca10cc24f0369085e21985f10c2506d610e818d071a0e440da41ed817a0e9c62681ed04320c3410b8d8e843308741c68b46842f08740c6838d07220e2c1278339185606d60da81b30f7a1df42f5806f03f907b605e80dc828b08346d94075901a02f410e830d0be601d412881ed0356224a03ac0bd043a0e0418685f303da07c412a835d06be09443068219042e01d4326864f0ece051415f92fc912709b41c6838b11260372a24c5b10c6e1762a23c6d70d1130a640d88a2968f0e4461481ab168d511612a87ef0f79510e3b286c31146206c1ce54418eca0e725d3cba703562caa5f1c35317c550fe2ba85850d0931361c6838f07163134627833915a150f626a83dc8fd31fa46c5543b8f560382a1cc7a701c150de3e581b88fd31fa42d1859d1c8550be2f9860ea55315fc2bb85e496d30eec959860e91270d4c5b447e99126361c9548d97043a00f40e48289034a1f1c98887e91b4602fc25780e0a553365c4498d87043a00f43f4818d1b46364ca1b942f1b6e0a54954885ea85f0e341c7942ea86f0e341c783911b6608341018d951b1e0a6c0fa801d04c550be32c829f04c94aa625880bf253149de25886492551224ea1788931b2d07ae0da81eb10d9224e1c7838d22520a74136821d007a49dc44987c9034a07246c95277871e0e34894826d1c0615dc321857f24ee1fa46d78da31b6e12b433b86af0bc950be1f98d96a853083c0d141a183423246964860e843b1d643a6821d1921509e6c78dd51b3d4d7e3208242a62f003c94352cf8cae4cca966c6d30bbd382603880731c1637547194e07851606922fac5f5262a4c5a1b0c1f706c207d2702c7810bb1380e1c6838f018e09aa652c2e71949380628584969bff1adc2824dfd80e200326fdc38d071e0e440df801904d615fc0e04df784ca098c2bf8019038d37d61c6838f1c8e50bc7074df380e2023a6eac38d072236f62ff808103f93636216860e843b0de410e4d67801e0f1a6a6c77d0f7e0692386d2cf0345003600687c686f30e3c1c8932c86c315f400b81c6843b0d84701821d0882381a10ec21d1b7a359c6fb870d00860f1c10e8dbd1ace37dc386883506c21d4c3ac874d0b4e38143208e070e5218dc1bc8d048e1b381c2138d4d1b190de61b08e03043a36f41bc87090e193536a148dd50b3a0d84701821d1b7a0de4136820f25761f0c43c861311761c363868df286c308746de83611a9a37da6f9cdf5055a38221b0c361043a36f46f8c04307810d861b08dd506f209b42138d671bee113c7038dfd1b1a1674a148035257601cc6f7c7bf0f8e1f0c414879710f21034047847b0c1d359e10e8dbd1a9b0fc41fa8e01022e359a17ac0730f8e1e5c049421da84e087470484c51bee381ca1484c31c060d8417a87c70f2e353470287c310f237542d086370c1e11146c6421da84e4b346ea803901ae0de4136817f043a380c2608df70b520f146f987c7262203740a58df50552047210ed427259a375401c821d06f209b41b082f50f7e1f1c3f5931101ba50dc6fd8def05520a7c36b8df51be20ce41a982550aca190c9af86849bf750dca1385730b4a16a47028df7095e37fc1fd8d6707ca37eca1ac4d5270f01541ee4defa86e0bd43df8829284e035c1bc838d072250d46fb84af1bfe195c3f482af0e4e4e1c70283e51bf6135424b93330a02142c00e80191bfa0f742be81fd1bde0ee403b85f5081d50d617a87c70f2e0d84a1a543785ea1f1c3cb8361284e380425d8df70b5250d66c683c51ace0efc2278dfd1c0e50b603992c0a84f4b346ea803906f209b494c82f586c2375401c837904da0bd40d34df39ace375401c82f51baa0de413681a7034a50b40ea8df5055237caa12c6b5097a19da15ec1430579504e1a38bd8843b08743ac874d19230e441c59426986f1f1444086728fff05fc08e421d843a0d86a098dd4843b375410e82f58b3a381a10ecdd5043a00e41bc826d0716069c3e387c5101a30dc70487ff19220bd49af83611bea0dcc55b535f9baa0de41368039034e1f0c43c935f1bea051c6c6535f8e4e381c70194290a6e184a648d31126bd1ffe3818c9105eb30dc7048dd506f2))) (q (q (ReplayFast.packedGroup 6 0x3ace03f8513084536ce01e8db298f34d5463c93fa9d5f192c1294eab853e099a751c2890349353618a837c81bb1f1c98880dc879b083c1e64677896219da436c7eb032221b412a85eb1a99349e2518d269d43158c96492ba91630eec45880929d3f20a42e54e9b8b2e4b1274ac39f054e0dfa748c0c704d10d7e2d1835e9d0350ac45888949bfb226c4384def802612626dbc0bf051a03826d9c3bb276e0d7a6d7c0810bfe10926d5c31506ed369e18a83749b4700f4a0683ba9b3f026c9e54d9b817e19249894d95a7721c4a6c9c0c90931364614a81a49b1f01541ec4d8d8dfe04fc1974d8b8ec21bac9dd4b698b362da26c3c05f272135fe1b593368dcf1dac3734d718ee6157a6a6c30b03f5352e107885e992708047764c4d989a09fc1408e9c989b3a8c14a8eba968f01cc2f88dee959716140fd40dfa622037a4e1c145077d20363aa86408c9f0c540fd45af8dea147a0dcc5ff0845051602080430052004c008800f076e15cc2c885750aee16a41de85a7028a16bc25881b90c9e3d2496d8e9b0f7a083c95d87c310f220342b688bd888a18dc307480da5761f0c43c87bf1082083c05f83cd1e66108c2808493099e0f743ecc3eb1e591e9611192de8c9f003c0088013005216bc25884010371183622280b3012906e605f85770aea16442b983ad24ba43dc7f38f47041e18340dc456980e610e404741b9801e1e9495d87bf10821f2c0c580bf005200441d6864f226a01243be807100e6458c92084230a021f6410a81b90ad216cc2499237099e0f723ecc01103f1193e007864e8f4b072c89a864fa5be0854111888922c516be2bb85750b2216bc83e907f1ffa3ac47ab864f041e4aec3df87c70f2e50b483584230a023d5c42086490ae64b04004880d092516be2b983ad08023acc74e8eb51d02083c32485af25761f0c3e088790f021f6431b87a48fb3073474f92df042a088c4448ea08f4b164422287a48f4f044c0c147a58ac6183c33594208ca304d4293440d885e10321e6c5f10c6e36320a2c0290026004432883cd080205122e5c0730be22b2a0a2c5770aea16441d68eb31d3a3ad4740820f0c9216bc95d87bf0f8e1f1443a88410f2e220433c8677117a1c0c38486b71d4e3abc75285cb1d46051428084230a9e3aac0a180730872024a2e5c29b04d20c2c18a8c3b1d4116be0c585770b2209b413f829105163a8c7538ea504ce09a4162830b062a3a7c75085b10be64c5461d43cd8aee15d42c885730052004c008800f017e2d1c32484010b963b3c7418c4d1d7e0f3442488410fb222342d7826d05023aec134830b062a30ec75c45af9d9e1924a1288bf1d923b2c2ab84450c6e33cc1f586411d86189c1ed43cd875a123c24884cf0a020f742118ec31d8a16bc03985f10872270c1e693128b97192405f83ad03160a543d28e990b96123c24884cf0a020f742118e8f1d2216bc2f885030ae23a5444087a70cf24a7c300c7030286153a2e5c295031621243c288410f92223440e885f0cf219dc2e586010ae11e9614a86490f4a212442087c9111a317640e85d70ced1e962198649017e123c24884cf0a020f742118f2b1e6201cc1e687a4989b0a4c93b814711224c4494f4c3b8be608247e74c358dee1caa5a3cb4708023a6a5a3cb4708023d225a3c0bf0aee15d42c88029002600442008ed1041e1ef495d87bf0f8e1f0c420931110f2038c0a181491e862d1c77981450a02108c2a78f330e0617c421c8612968f02fc76892bb0f8e4c4407181471e262d1c14d8f0103ae3b441078b32968f111463747bd841e09b413e828f1de63c4c5a382691dc20c2c18a81cd0f7a3bba5a3c26d0512099c1628f00959710e420646518aee16442b980290026003c1d68651017e2b2c92e90f71fce3d1c1078b470c1b062c014801304da09f414782890c1a461c8f591b9058a09a489a8315039601248b18dfd03452d1e05f80290c992b2e05f85750ae600a40078acb21ea3d147f282951126192405f80290022003c2478491099e14041ee8423246a48fc02580730f492b2e32480bf0ae62b2c93f8e97168e123c26783dd18570fb47e44b47852a224a3d2c295031602fc1d687a4959710cc766844501660fb453690e525d60f6a449d43b1091194683e907f1ffa3ac47ab864f0ca2203626783dd07da418a327c20f04da09fc148828b0c9e409c826903b04d20b141858315201640540e587bd8be6068c97a8fce8ca3083c32492bb0f7e1f1c4208797091e0024960464f84da09fc13390268c9b4a6495d460d84da09f413391868867083c44e44118202139a1c0c6ab27c90d7e01e81a686bb00d40178e8c857b08741c7838b039a072c18481150daa35fa128c50b268108663b281ed873230a4361407580ea365a0f4c5a10c96069412987eb0f7d06de10e81c90396387408d8d7080eb01d46c587e9043a05fc01e85a31b22361c13e80bd036e363c0f48d93057607240d287bf0f961fac12985690c8619440dd8da3008e01346cd8121071a0e4426a83dd266615f400e81fc83d307b426084bb098a36ac6d381e91b6d085e154868883db1fa46c881b71b1e02f413e85a3007a0e9c10e838d071e0e440f68db70552314c62e8c2f049e06ac0d287bf0f9206d20f6c7e91b2206dc6c78dd5284e02f413e85a3007a0e9c10e838d071e0e4432582bd034a) (ReplayFast.packedGroup 6 0x4f1aa90c4fb0241529ea53942aa2cf40b48b3827d21711c3e447870eaa3f541c01340d381a61272394c5410e51547678083e7234d546e076811caa3303b415b54e184ae538419655178d2e0ba4a2f55158cda19bc5435513aa260d341a98a00aa27283c1a58a52aa23061c1a5945eaa1f17cc0d0550d86420ac2a85c797011d54260c3945eaa0f1d64a43c0cb290d0e663b28398aa0b16f41ef55039ffe0a0485a55018cb2099aa7fc0a308d153f613f9028a8bf1d94a2f54fb82920002a5fc5a5297d53e62de83d68c6315cc31854f784f245b2a7ad19b205a0a048b354f393b611c44e746318aea18c2a78c5f7084148ce91983e7242953be3ac94d9294a4ad2a76c00f002202baa75c0cf062e098aa74c05907b5539e2fc81f8a9cb01f40c154c981fa532401354e38b1a1272a70c17705b12b66336866b15b1537e2a593c0a9bb005c1ed54db876a50044f954d98bf207daa6bc85510311c66046871898db11dc23e8c6ca9ab11dc23e8ceca9a71d443a5872a8bd30d2c2f454d189fe1f52a67c1ab27ed533619a8b2aa99716d42f14fcf80360f6a626cc4d07da3f3aa64c0e70239096e17c825a914b061c1a988a5185252eaa48c08929210dce2a583730e5953062bf85850c614ece2aa93b30dde530255acab515620ce45db4ab586960cd455a53d986564f6419654c7827607e29d3c539274d53160c9819705ad530e4548712a983216445b54bf8b6a177a762c62d1d8952f65618353184952ee3ae866b0d8541ce83984a120b952e61ac8ab6a96f0a9c39554b5876a0ec427254b385d2024212dc25b275942c614090b0a96352c427a84f1182552c660684f718351cce87283e721b91b262e885d716711b1636487330d8952be09a8160a95b0cec37694ab8cd61c4aa54c66f0cda2e3aa53c7392649529603c81f8a9474ccc2934d079a0e19bc63a53a78e264e9c0a754a18ce21412a4fc66d0cd62d3a80ad015243a0fac8fc471986aa1d7433686090a76054c9d38718a93b11e423f8bf4a937007400c80aea92f095c9555461820e0b727fbc0f909a13d267a48ff7292e43da626cc4d28c152661b1826b0565525e1408295216552561f090dca9270d9c1b782688ffb0e1c34c87fd27ed52461dc85371f7d35fe12b8d7ea91f05dc16e548da6824c6a7fbcf491ff93f3e7e78ff6a9170fec1f790d6a91300f41dd5487819e060aa10d4210f7d521609f81370939520e08382daa90300f40d25437a86e1efaa3fd16122a60f948ab547d9fca3f0c1f28fca98ef293c23c8c76a8f73d1490d83e724694a4e94993f6a8f3120c23b8a30a8ab033ca2a5477830e0d4c452547590b2204a3c9c0350f2637ca000c03500021e4e3c981a2a8e704a46398714a8e31b742f34c4d989a3ad413e8ef282ab036c5f4415382a605a40aa546f852a13146d9546d862a0dea5b1cb7705d22d8a02dc05b038951ae85d83f51d794c5618385e6a15f4c548774ff7a1d23fdc14090aea8d34c541f490e4a8cf4fe486f843f1edd519609f8330a8c7017c96f52818b4a4a041fa8ed0a8c33134768545f8732517661486c6a8b73cb47a383e51e41516609f813506f9515e02e84dd07b9515618b8268a8a71d443a585470e5150ae3ae866d0d850b86a158bd505c22fc22d5c6890b55514615182d8a89f13ec645544d81fe4eb4150811ca85b50b4598544b912e228c3fa881b058605ac1cc543b863607eaa16c3cb166950ae17282ef179550a61e584d2a84f031c133542587de0fec8fb4095977a30543368c1281231a5c3634001812a00040485421817e1df2a06c0551fa937f66fe86c6a7f310f42228f66a7cb19c4921c66f184d10d690f9243086a3fa25bdc05507b5038e5bd835b1541024e071800901254f6e00b81f8a7b301f40fc470d805e1c320d0c59d0341193601a864c968f10b45a345f5875617d23f6c28d0fd94dfe2a9937ea797065c9ec43cd8b3a0f320f4c27f03d11836015860c917b164c45e529d87224a72798c0cf1e6136ce2d18db2a77700d4a144ea380723a8a373c38d0dcd352e0c58d4a857b0aac15e53b3825a4eca9b8c52f26e107be10481ee9d3700bc74d435d807a0d72618c34727f122ae0c38c30874f0e9c455485f8316217a97dc0a325f54cae3b7932aa7234e449dd89b10672241a9ddc33b06a623ca9c8c9a3137a0d1c47a534d87d60fcc86b531587fa0fac8715313832e06541bb837f02660cc20f7c0710be607ba986c50b08454bf606180f2991f1aac64752db8b4a1b4c9a752c58b6a16dc3ad429f8cb20a7c34547a58b761e92960c5a70e090b0634b82c0a533150c9e0527f826a148a332c7550ea219949a652778b0215e42ef525da4ba10041f58f22a4bb489c1f68f36a483175c2e889269e4b3c941fa83ed23e13c9679283e11e3148fe0bb8160a2c717dc212507d8b7a0f6a835c05903054086810902504ee3fea810c28f04f242c27a1c09f03053ca67a190211e520fac78e5021a0423d0e1fa8f42a0433ca478a501587c20fcc91b4fcf9f9e09fc13e90669f9f408414a917a9e933d248c38295204d3d2613f827d20fd3d0e20083ed23e93ca61f983e11e51388e10e81cd0392388a386c1cb0e1a019a798c17b1ddf4f341344ecb8146060a431c86310893b2612482989d8b18ac2c74c7f8a7e31fc2af455d8ef6157275dc6590d09)) (q (ReplayFast.packedGroup 6 0x8c2ad6c5490ab556ae2b99286ab5301641ec55a78a924f7c980823ca49b06241cd47458a5a122492642218aaa0e2431087450441069607f811c81bb00e406e81a4aa4b0624a92445187660ebc22855a58cae125aab6d56d24393f3e2c18fceab3306642e982f1217e43d4851839f2acf081c868554387ae54e61ee805908d5547e02a806ca9072e342e88b8aa8c71a54a2ed45d073951160c2835b010e51ca9ddc5fb08394df61b691ab86020e928cec7510e8e19023f0c5c70c811bce2ee85db0de505a63f087df10062044189816926f944c627f908d8ee615827fcc5b90bc50036006819e994303b49fe815e992b46748d183e123512d762ce93ba84b71a9412d491d8d56520a3dec5c528c51ea601a87bc8d070644a22467f817e1ea2167c391059d0aae3a58561055618f4aa8437396ba0dcc64a8cc686e70b9c1798ca085571d5405882ab2b3255c405b938b06e61d2c2af854100d2558495784fb2a721d640888183022e01ac3418c8909de1c0caa1891d027601fc03e867f1f72559c1519597211a2d747fc8cc105ce3272846d13123552476846951f0cce0ecc7dc891d131a273c4da88f705d6175c9e9c1872a4932561758c94a26346749e9508d8ea21d2c39582b306d6541c2c5951e9fa73f4c0eb81d121193f4e87781c922613ee67dc8fd2a7a7468c2cd93d2a35746ac8db83e523494f4e7d0914127a6468aad1d5a3087a11147cd55a3a34a10fc7d155a1841e425aacfd111039a430aacec11b0fa93ece84c8fb2ab331d2c1558f85823615824f7cbcf03562eb24f4c9e9041e082484d49e99f0a080c7b349e393d227bc24489e2a133566484c559b8bee1072aa3cbe52a762ae2900d0f52a8e3f927e9cfd3085e10fc9004fd39f8610a47e955998422081c1068f5ea13342647b282031f0542661079098a37b47741f991bcab2f015483e5595a52a415c25d84a120e93fe67fc9008aacf18b49c394fe9ff3559c1f98ff92ad9564e1f083f3238d56462de846316f5563e0299562a74701fc28c8140a00f4e8c0a39006ab1b12c47dd55899eba0814841556da4a212bc83f4ff9895a13147fc81cd20e1559e80490d9200e07349ab921ca1db3fe487690009ff312b42628ff8a9d3444c86281cd237d401e7fa9007039a416a9d1cf791ece07347e042aba9d254cc1558122a2bf4e8c8af54b7ab12450a155d53329d2047c3a8874b055652daa74d56d0c7a189c312938b017253a427d95672b170f041df80130aee0514aa4d33324b92d86aa4953491170ba45b045bf8b7e07023b3c88b0ecd562684b82091ec5559e05c92eb2b123ca2aa4ce872a92559c8a85589813e41f2ac3cb2d16760ba45944b5d97022dcc1748b5cab0b561c86095851d9d561eac3958503923b7aac3ceff0396443aac2c1d5039e42428a1d0c11f4608048a15549841e552284cc20904224262ab3c2092ad53a1eab38e86aa93072caa453a3a74642841048f6aaacf08241078eb89f7310b4222843d1f71457e8af8fdd040243c298fc86b263e07baa9ad535226643d40e58f44aa6b54d476781cd1dbd54d60ec95669117222ca9a55839d120fec7cd5581897e0eeaabfce8f07ca3a5aabec3fb07ce48daa85c5d70baa34c23ebd50b0fad55ee5f48abd06722f72abcc20b03fe3dca8a4cfad219a08048a45577a14e426c256909eaaeb12fc2538f3aaadb4cacab655739eda072c7bd557186de4cd2ab7c1d503964442ab6d56904793a1674281cd1d2d55ae7b681d31eb955a605080b8aacf42440e990f4a1170124025908aa06b40bc81f84ad2069559617982eb1795557eab2955f1d9a3adc0e88ebcaabf557c0eb81c91db9557eaaf8efcaacb55940ed81cf03aa423aab2d565210a074c85f556583b2072c88655638b7e4b7aab0c5bf04564b7aaafc1cd1da946c6aaf84c5095e46c2aafd1a70962467aaaed10f040643eaaadd55b1d523ab42568eb4aab7556c26284af1e75556e79084b11e2d43b625790ecaab3192c33c4eeb9dd6073476955578c9219e2aaad5551e1e3afc0e68ed6aaab555486881d3210d55560e581d92239436686c8ff509624382aa9c1870d2a0bcca2f470d80921c32aa0c3392a812d8e5b18b9caaa313fc2f3554f8bae1754681554da0b60fd47585151a2a2074c0ec9082a2a3428c0e590fe9dcf454477383f31dd545462009150aa97552c78783f31e05552e20083f5237d3a1e74382031d0555261018f72aa8f08048b04c939d32324c76753a384064e8a8e0d0df22a607fc8e0551f832e547a9e9c03727a5034e33180d2a86701c41009432aa8b16740d25543855e1c9c15953d38be6082403893d3011d550609382beaa7f46dc10790bea33b0fcc1f5919c8cff1d443a5872b055e19fca834807900e1f946cf553d9f62083c8684fb39f66453410090d2aa770ce41a78bdaaa4b1d94a92839c995f0d0c65755398eb241be9d2849897a31a545e843738ea21d2c1b95059a0de12b482c47678ece0e72a9bc3e71f9145461fa9150aa6b1d9c31d46838e961d5434186e0a98f1d9c31d888b26f91e4e1008792a66f4d44a639336aa6705f405c55318dd604a42998506aa0f541c135552f89f61582a96c17702fa020c07e552b858205bc18851fd856615dc1354431a3fa10c2a94c341195d549e2a3845aaa4b30a4362552394d20d6452153c79852) (ReplayFast.packedGroup 6 0xfac2bd85790ae615442a98649028a39cc1e08427089e35f4728805516f620ec20b87851cd6009a2d9c0390b6539ce220848c9cd702ec2494e61822e373a726c7770c813926020951e9c0f4aec6a5826d24fa37326f6cc891b01370e01a8d4b259637340ae8e2e809b013441c4dbb83ae381a6dcc20d25f136de2208e449b1312a42618e392836370229ec53d1ae535662a98cee98bb135424b440b8aaa154420548939b4a36246ce941b1b51218e2048e7a8f5736ec08b8de48c9f085411f448b8aa23982128c5510aa61924245404d8ae6013412883f507e60fc41f08d811cde394c9c384d51cce154c3248551095a122c42487ab022e046c6e68e25007636da128c04d0ae639041f5840107fa38c46b982511c7916ce14a8c5c84a313ec9c3404d84a2391402680c9888a3662026c2511c8a37742c880c91c620fa41f68e3d1ae6193c3df87c70f861dfc3cb88791b320fb46b985550aa6083c01a804d1be6023c7068005079e16cc6fc80530f4901362aa85530906183ca1785671c1a0f3c023804d0f4a37e2327ce451bba36646a5853d822e3702246c5510aa61924254848d10c6122a246c5510e1212a429e40c984a237740648e390c9e37042588295017e123401c88928c9f09440648e391c8a37743278d731b3200bc32485510aa602cc1078d590f7e1f1c4208797092600240474d59a5762d74145827f0396387c70892e71bf1193e7228ddd1b320eee32485510aa635643df88410916128c08b8e3c819309447228ddd0af615e42c883bb1c7a0ffc6b980550c9e370401f80c9004e01bc6cc820f006a35645a387c70f8638d43cb88790102023c7068483285d356695d828b022a387a327c2511bba39143278d4b1b31193e1288ddd00720a5472283bb1c7a12f42b983ff1ae64e1ca068d550aee16443df87c70f8a1f0c4148797110221e42048e3508ca36641078d590e1638ac32794170d72193470f80bd1c220a6ca2a88468c9f09446ee8e45041e15d42c8856d0c96183c70884831be6023c706806f0c9d356633c856d27110eee2bb85731c9109462bd85790aee16441fa83f107c236e46f682511af6393c6ac8de5281a015401e8dc31cc639341dd92a1097e37249a08e6d007e03242878027014e4a8a726c0551ab215ec2bc881f104e20a43e484091cb611947268dc9007e0324013807f254539366a58da884a315dc2b982511aca35d401e8dc31af2392626a83dd1ba700649994dc38aa2154c6e142518aa2154c7248ddf007a09447268dc3895a19246e9889484a300f42bb85911b3a083c72b835f1b662d1c25f84c51c9639441288dc29caf0a5472b4e618e1214f272bc1171b8539262b9938709aa39246f18e61098a395a730c03d0ae64e1c26a8895104e1f246d28d4b1caf045c6e34e498b2215442a984ad0c92122c3c2882307764a8401e81171b7537b62c885730aa2154c72a8deb1b0639c49c3803d09aa39a425686490776374e994848a9b7310fc21e8db4907320e473f84451b7110262aa85510be210226c2c04100d9210e0eb8ea2881701cc2054839abaa374c41c8e4900760fd41f983f107c2361473e8e731cae16e49c384d51cd612bc246878510460eec2c884fd0bc920e6aea8dd30aaa3a7c6c2840107da0ffc0168e7d1cae39cc2d385b9250e003c1ee8db91bda13540598e6b107212342558c9b1cf2113c73f8e61041e1cfa41cc5a70aaa210c41c928909093a7e74f8db8abaf1214058951e9d3f57546e980411cfe15542a8855328324a1c1e08e7d0ae637b41f583fd0c6e083c72b8e7300aa4e1c26a8e6b017e20ec3c2848d092612ac2b68e79117a113c43b8e9f1cc120ee2aa883b090a02c4036448d8aa2154c05f848cabab575c72480432baa39cc94385a707fa39f2aeac1172ba9577627d8d12abb71ddc2ac55d98eee4bdaaebd5d72bab57546c255d787e2045c73955d588020fd473e941f1c91574e287849d09321a8c645440f8be2103aaddc4fd2b7557461c786a10eb506e604081b8a917017cae9501f8bba176c2c741c7a4c2071a7facff5052a09fc80f4733aba2522c39955d38b8a0f6a97ad2f5034d57467668ec107ca3b0a9b9c6a709d542b618e93729feb3fd414090acab9f15f42ba85e4a8174f341324487890e141a634c127278631a4a0554178b42505a4bfc97f13ce27ec337898692ff52844f2866d12fd528633594a08cb7197c32d875a99eb33dc637866d19e957362dd81c499331d7437693c319321c4aae5c6550ca61d6a9e3c1890eca4f1c1ce55c9830a0d6c0438150ab8f1bdc19855c5865a035437f86f9092d4dae04d936a8d3b1ebc40983948d371a7434d858eab871dd4181873a910b0c142f3488385fe4aba416c17d08d91cfe2b4882d0b951cee1b683a48e1f1d8c3bd88830c761cfc39d86bf0abe2264294870e91072214441889b111e1b1435f82df0e724c0c1998710ab83007c21155bf89c256f602e83dcab771a7c2754e8188963a02adcc3d729f256c62e0875aaa3b4b142ef54a9a95256c28d6d51d235956de25384bf24a156c62828b8d0ce22e82ad3c5d116a911662a495a72b6202849c280b908a21d2c2ad8117022205849c0813127fa1164adac193046156c62a493012b61116699381fb0aea0f1422c55b3802a006c03655b1a7be091263bcc77090611dc52355afa64e)))) (q (q (q (ReplayFast.packedGroup 6 0x14961e28454819344c406442518eda20ea064c4fb04a2001441c85550aa614942ab85950a7e15041df85cd0f1234242d980c926091e2641e88390cd61e2241ec5550aa63454064847f260a2a323c4c8390aaa154c68b847f01924c142e245cd99fa33fc3358cee8b2b15442a98d390b2a33e42a38d230cd634ea2cac5530aa21554689847d08fe34dc0268a888a4b13ec2a885530a4a165467c847d0b99149612887890a4a157a3c4c4fb107215542a98d090aaa154c68a866b0f12345a0f4c5550aa207a241dc5410abd20de536848319e5032600580050ea21d64313951d019239ea3ddc62708d5094627d82508f0b1e1471f843d1ced1e1621d8db684a31e1412887bb1ab211f42af85530eee34923ddc78504a220e42a987bb106e35c467e48378aa620ce898855f0eee11f469e47bb8cd6157c3bb876d0f5733fc23e8d3e8f0b15542a984fb0f0a104c12891311a2a20e43c48d170cd634223c4c76d258d1e1612884fb0b291c2e051846c8e0b39d425f84c30d473904a0e8dcc8b9b4f0469b45958aa6154441c8d711a72348c2a885530cd64e2c69d4251907215442a984fb04a214fc2a38d231a7619ac29ed1311a71122e1b7823a84a313ec2aa85510aa609442458cf91a2611f423f8d3725f62a22245c50b04a213ec00288390aaa154c2a083bf0916165468483b91c6238e41f684b10a79165627d8251000a0efc2ca88390a22155c2a0848b0b9a189ca6545cd8aa611b40c080a30eb61b342d9847f0b8b2a3c3358a8c8b6711fc53f45958016127e72983e11c81122e2a98cef19fe19ac8988cfc84a313ec2a8855304a2122c67c425184a2122e289851109f6002c0028557077e127c23284630b2a515c9c38183091635522cac5b90b82356c3ad449f87ae56e42dc8d5a84a313ec2aa85510aa6344c23f8a8904a215f49c392ea84a3154c2a885551a26002c002842325d600743829387022e15fc2dc849f04a239022b7c4650305094600588391cce373425682510f0a208c950843f1b6112361fa8d8089170fd46a444578b6e1a8c2c7443399da19ac6754409887e36d20f4cd190cd6346a064c43d1c81002e21983f303d2032400543cd880235ca005c1e907e636640f4843307e6002c71a8409105221dc1e68ddc8777088c3de400b83d217142d9883908660fcc6ee83f3080235cc22b8dc10776002c71c445787e610046b984570c6e15546a587c7107a575a22bc20f07e618dc2ca8011007e370414a8d4b0f7e1f0c43c88bd285e158c2b3856d0ade38343858e2b264e0c5470880bd10d907a60f484331072165400283c5077e4a1c22780290086115c2008d771ac235941078b471a95115e2008d5e83d310cc2e6845703d200141e284011af907a62008005107207a426183c5250e010c6b041e99072165421986370e1212342e283c90b6613bc002848b10ca219c43d88910ac6182c2b68679078a359414a820f03d1115e2e285b3107210cc1f986370b2a171c2a98e3f088212343848e391bbe135471a84011ae650d4ac8857f1b12115c67f8cfb0eff1db432045cd888211146d645c587e600141f584011c620f146ba45b387fa0fcc71e800508020f146bd443388660fcc72244578aa2154c26a8d8f0826348a219c005078a10046c1440b9b9612f473643bd896a130c6e441e99b4a224c6ce8d5f0afe36a20a2c76d0ac101363139304801750d426a857f0b8a126c99c93331bf238446e080bb039a00e40f482bb0236387a002c8390ae601342d380051cf60fac20083fd1caa360c73894351cd232246f585a71cf61644213800b1cee113c6da8e5f006a102c41b87c91b76046c713400b8c9212a4128884910821f2444685b31cc100162d385730aa2002c6f480051cde0ffc1f48d811ca601045bd83bd0866113c2098e750e1212d40a28d2e877b39bc1ff8dec828b1db42ac40058016169c2bb8005077a399c0a283c0877b0f0464480131b024ccc1f684d51ca500162d3800b1bd215dc2c885550aa6109c1de8433089e36c473a820f006a12343848e6708ae1efc3e387c30efe1e5c43388790916184c2b184c30ace120c6e6808f283600141e78e5288af352c95d8dcd051604647124433884e39742f88409106e20cc41487c90f0a21dc6dc8e2f0866399c22b8db11b86381a219c5510aa619247398251092639d425880bb0182373470a815d054203ca005c59107d610041fe8637107631740a283c1084e002c6bb8de11cb6368421981171b89002e32483ad0aa2154c2f884091bbe20dc41987890f921e141288493096219c400580030f761734aa287ab1ac931762b98c5d1ad2109c6bc8de3081220a443b83cd1b3a357c6d4d4351b51378e6bb8e5b286a392a6efc5f108124a0c3054d79884e3964204882910ee0f346d24d698ae635a241dc3fd08020fac2b98e6b107635a61e08c89001e35d46bd943d1af120ee2b98c5d0aee16441de844f107531766b28ddf1bca50d46f1483b884e18dc62e8e51082620ec3258d69270e39947108e6301a6384a6b4cd7901a635a2728c3d716f635ec26a8d7898bb36746ba8e4f1ca2083c3848e571d4120ee41d8d7b18ba35e241dc63700aa4e1c7328e211cc64d0441d8dc911020a5445f4e218e1218dc26a8da5041e00d42b1887f0f92217c6dd8dc702323882732ce6509aa39b2735c6370802) (ReplayFast.packedGroup 6 0x4ee498e41e9800a154c240860303d229fa205ca8f1a7e120467f43cd8182001412986570afe1d343a5874709ca11ac28995bd030507a60f48e711cd220d42528dce84a7030400286570e92155c98d40c1aa5e03042a885531a4631fc67785c52a5e030400285530c4e12341298a7f0ac24bec97b86d3268d094e2a980c12a5e15446918c7f19de02c42d940c18abe094c31380c12a5e15442a985410a8e34dc23e8cf884a7030429e952f000a15442a9825305be157c2a087272606095666e82f31721094e1e680c10a7a1abc00282530716572c995868a84a70304a9785510aa6094c1288cdc84a71d0429e8737000a199c12986c31146206c0b6839c84a713bc2b040c18a7a1abca9780050aa2154c34483cd0d0a195432980c11a764dec58f82530eb64b541c5838f197a3384656833905d2127a129c553018254bc2a88d3b18fe189c3d540c1800a14f435783cd0d0a194c32a952f0aa612cc9bd80c110da14d4129862708fa2c72129d37b0e821cdc2a9875b25aa0e2c1c78aef15f22b942b094ad05d213bc457889b29750306002853d0d5e0f3434286530cae19543218ebb0d1209b42a8855308161d6c10e8d571a9e030424988490fde094c12a82bb068e127e6a882a91aa5102e2b084b318fe189c1e68539000a14f435786850d1254bc33387410e7a05c40b687370aa613bc20584a304b61c3c433849f06024c0c199871311661ecc0a88445087e3912433c2e911491c3e23e8caa893f11f466f440b896631fc313952f0aa633ec3ac80050a7a1abc1e686850caa5474251849f081512ce002853d0d5e0f343428ebb2a5e199c3a0873d0aa21cdc2a984b3084e4e1443685390ac213bc43395cb0c4e34dc43d8cdd1722305c2e986050e1d219e3a085510aa60e2c1c7821d1a9e337465482bb114912ce00284a30aa254bc2a98cf9000a14f435783cd0d0a194c32a88670c4e12cc3ad48678aa2154c67c88671a6d0f36a9783cc88670bdc98143cd800a16942d48573079a4e1c219487b86a64c74457889b0ba21afa436c5510aa62c6c63f8b0290cf180c2044863878e3ee2422c13f0dfe0cb241cc307074920ce45a881b073520b69ea81608a7b54bc00285530a7a31fc251913119fa20cc1dc847d1aaa34f431392f72b9616942a086848ecf16e49c3453daa5e15442a9853c891b169432043cd879a12347204743873a30a4360460790ee50ba1e6c3f3079912d62bd858d0d0912ce6aa843d1ab910262048e44894716a41df44a18b4a1a1224fc0050c4e118ca5f8433893e0fcc1f58e308817001432b86590c8611f4205863707e6100472294231b05102e2a885531cba385473380c1092621144188862877b195c98d41e99c8a39c425084b31cd2142c73b40c9800a16a42d2800b801638f41fe8e4080170fcc1f88e6e800b03242b080c90ab603240f480050eda1ddc978800b0e8615540b6853f0a86102c6658d111a1a2c2c67286030779102e0f4853f000a1db43bb87731072155421984a30816180c3038c0a8817155441c87730eda00143bb84a301924bc4005840b19a634845c3874302da0bcc3b3440b8aaa20e43b9876d000a07a429f84330eee128c2a180c925e2002c20544a39a3e19ac68e440b8e8615540b6866b0c06334458783bd86a6531a002c1e9000a31fc1df8005019207a41de8749296a102c3bb87730bbe219a205c57f0b060f4441643bd83d2032441c85550aa60ef4205874b0ee61ddc3b68d151a8234f463f8cfd0902180c54693050ab6142c7348d271ce1102e0648560877b03242b0883910da19ac25181e9019200142aa85530eee1db468b8c7f19fe102c98283bd096921b62aa85531a1207a463f80c90aa633bc2b087770b8b11f469244a381921d2c2b0440b8d5e19ac2e284811a7d0ef620983c700860ef4205850b094612f42588e62894737242518dc690cb04e401344b590ca12e425a84a31c7e142c71c48659c7a12b425f8e630a1639b2416cec508ce11b420c817d26e6163a382c7051c7a0f84727470587d20fc471846a38d4638f41fa8d7a8d470ffc1f88d728a4f501c27444e582f2119429341e98aa2154c0f4853d0aa6154443d81e91a7621b441c41e990f61c14064800b000a20e4272882d211a07a41e886a30faa177a272c0c9112615843bb84e50aa234ac23e8cf089cb032438284e90ac21ddc3a5908d0ab605f4272887b000a20e443283d108d6177c2278866912703243a48560912357042c7487b81920512436c66b1a4520b684685610e921d2c3b684eb105a2192433c0c90016219a41ec35301120afa382c5510e0a20e4064886d10f620f42b0487b8ac21d2c3a687730eda156c9d288650a9e126424e930508da1614270927303051c1643680c90016001441c87050ac21f549c5874b0e9a1dcc2ad93a510ca1274982857f089e177c433ce6f07e23902382c0c9107215443828559107b1dcc3bb876d10cd1c1606485610a8e21b4064800b000a20e42a8874b0e9a1dcc3bb8865107a4e94236846b090612641e88d2b0bbe1c12436c0c91072154484685610eee1db443280a310cf20f42418d2b1a8619ac6a248658aaa15440f48d0a907b2a04548866b15251c163828e6f089e12e472046a39cce12b425886a28f13119c234875502fa13b23a8c46708d21d4452845cd968e4aea2cac13f2761)) (q (ReplayFast.packedGroup 6 0x47c215ec5830af61782153c0b7030506d62ad85490ac21d343a592f10faa102c0da81b9054e107c972841d013a060c2be823d01fe4cfc11842a7a5e21f54051846d1b0e08c411e41b78afa15d42ef41b58faa156c2a49379191215843a6874b25e2102c84693051f72179c6c78c89036a126405b93a4836b06d40ae81b703d60af415391bd1a0a0d4466242bd89e213dc67e42a7a37a535423b8351197d06d60db81b503d72fd423b8bfa836f33cc23b8ce4836b12340da8d011a0633a467d848909ee0f2c91241b58c0a53520d9c1952b6906be64787bd123906b612c82d4833f4f5c0af416993d2454c86f82011f8500366ed838f0aba15540b48d971c1200d40d68dbf001a383c6fa82950b662ed2006c21d071e09f40cf800d176906b66ed8d97006a38242aa81690aba08741c6838f2252383c0cf800d176a09fc1388e471c3a0af4594400d831a093412481ab036624cc006419f871e0e445d18249174905a66cb826d1bb605a495d8e4282d338241c5838f035e2f2c1c88ba5033e383c136855d1bb60e343df87c3105221e40d680bd1b7e06d4705932703ee38cc72185eb0a4e16742e59389081e183c6cf833b0dd605a20dac38f035e067c707855d1bb608741868e29054e38740e48b28835b1efc6ed80351c120e3c0d7893707222e9410e818d0efa06b459441af833e383c136855d1bb608741c8824d057638740da8e29054e0aa46df80751c8e00e4704885f0f7e06bc49781ab121906be10e818d07221df40d981af164906d62ae824f049a376c1c6839107160c34705932703ee38cc7218d970bd60eac293859d257600d49c487bf0f920cec0da8ba8833f09b42ae8ddb043a06341c6838f07220e2c38387e91c6e00d41d681b71b7e0a741508e03054a387471486430b0a391c0e481f70b42067c70587bf0f8a22042e2864d03d62ea2326c33b05d219ca2e2c38f07162f2c19c80ed156506de1c7826d0b662ca41c7838d0e0e38dc05f87e9036e376a2d9c38f071a1c1c71b80bf0fd2376c2d981b7836e38ec252864d1c8516ce1c7838d0e0e38dc1d68ddb043a1fa401a8e09017e06341c8819f0f7e1df40d98b248abb157410e838d072215545d3455d871e0e345e485559bb6365c1078e428a7b16746488b5c8a4f0e349938e330872365a272cbcd17ca0ba45fe44b3871a0e3c14e8262893f10fc21d8fe089231b4c9bb448d891a41dc90884af2489123683984bb094a482a204c0ff071e1d6c95782dd05f20c9479843cd8be6184a1dec18f00e21df2188c5bb0bc50c3e91884ad24490b0605f84b10c92124214bc297205612b48114297898a12bc8c041398272035212ad437034504ae1cf90aa81bf0b9412486970dda1d7433682550fe2225c4548ec9052e50ac36087130e2212dc2c982c1100a30c4188830f0256080c2eb80390346037c3e342c18cda1bb43ae824905ca095445487130a521a5c44b87f11d9250ac27780d704da0ae435787f7058203d42ae8309024109563fa88012a5505b629688b8818314bc56e400b90b22142002c555000a03042a8800b0aa65772002c00b09f605b429f800b0182001489893010aa615546668d0909de1d0468a938b08b2157c3448d17161a1d241a988a510ce14e416f8ca31c5a03fca2841718b720f5a0b6c00b09f600142a985550182128c0b88ce680170ef42ad853f077a102c1e68005001616a497880c10e7a15540b687370aa612346668b0d08120952246c005001616a41de83c7002203042b082550e921d1c2c286570842149a1dec00b000a16a42ad85510aaa03042a98d13077a0f1c020883528090ef62a38561211a1d241de86848817150c2ad44099a2e3424333853906a644c43448d1504b6094c1748ca2879b1db42a0855884ab15842ad908d0e421a120b8c171081107a609e886480170304351800b281a1c120b8c445087a3662064cc730e2503060b880c1000a1dcc3b680c90aae07a43c281ed8b521a120f4c1e9018203242ab876d0eee1dcc0b88747000a13ec34285a518fe154c67e8cfb19de07b44368135105a49fa0f6c55319fe14e42e88e74819303043b68773019107a6060877b079a07a40b885510aa6095416f81ec879b07a42a980c10eee15441e68d370ef6337424680050816169473d85d317210f3627d83cc891b0014333874102da1cdc31b8742881703043b681e90d5e05c43428004879b03043b681e90d5e03260b880c9000907b63a484fb0202523409041e9818207a40b8800509f644c43b680c883d315442a987731a710326064868482e3030400286670cb205c43b9876d0ef607a427784fb0e921d042a8816d0e6e154c69d8cdd1a720f340f685530aa2102c66e41e981821dec3b6877302e2001432c87490cce1cf42a8816d0e6e154c0f48d3b19ba34e42ad8529079a094c205c2df05d24eb465443cd8aa2154c199835306762c6c9348cba84a71c4c9dc839883d3030400286570e924c6a0b8c0c10e8e1d2c002865703d2104c0b8927f0ee61db43bd855b0d1213bc251878509f61d042a98cef19fe33f45818cc310ce096c64f41718182155c0b841e988ce1394235417184a6030400287210a52195c3a581710e6e154c3bb877b18fe150c1e6846708da028c20581e919be33ec58e883d151507a600286670e7a05b439b855303d22c0c66183530736) (ReplayFast.packedGroup 6 0x1bac2a889df084e26d429489f511c627941d889570c0a1c5445988a9101e21bc9b88691289e27aa67acceb0a8e27ec29f89f10dd6109c4da852913ea0d4c0c389570c0a4ef2675c45127c233aa46ec48111b933ae2c585790d0a273c4fa89e5075e0ed44fd85350c06492c90b84ad24b5339e78d8f2707ca3d0232bc3b1076a1a5432b4ce186ca25da66fc39f1f6533161cf9554998715e42c085e493bf1d7c3ae89f493b30d1c9ad46578d2e195a4dcc3b1076a1a5434b8cc4936f0d4c3c2499d8c2e119a4c8c3fd23e913c64c884f109ea26724c8c4ef1322277c27b913113d526d64828549139d267689889e493331bac3b0871293230ec41da84109307021c15f497d841e4332350c5a329010b5e35082d692ef04cc194460790ea181a4a9c3e107e648b24a2c025086a151c9364939831616742f893f3034d24862d18da2922b0f8487149038b2a153a478c02f0b3a32440d147ab84ae0b5c16a874f0f5523b630d861912ca11bc4e048e38c3618644ed846f12dd234683c84af248d20d63a7872a8caf26841c089ec8b5f0ec41d994fe8b0f13bcaca44e78a92114221ac10109cd0ae61d883b3195100962a085ae8043008411b8021046611bc4db89b9197e11cc4da402188de23446708ce7106a00840128235057210d44be847b130510d6673858b0af215242a5868d086a338c4e244358b0e0ebc1d9865713f2273433886090869195e2378cea8b0f0ecc32b89408a9b219442c42b9846a339c2418902804b08d415c8ce70a9a0db42c58025060203b41578cdf02bd1536237854d11f100864688ce1106a0084471858711e2239e1b6898091c74cac010458791a220d4673846f0b0e234417b95c306da162c2bc86852a310086673802111c6239c1cf88ed05f6162c2bc89a112ee0d5c3ba8687133a2454336819921a923b617d893891cf4c0c11a8ce708de162c012815b06ca09a4473899108f62662473c39101fe4d2c114818291c711bc2c3c8f9046a153623d8902804300842c38921128a153447888ed05f608d499a88e3120649dc1b381fb2b32239a2a6c3af0766153466e8fb905f626324a2c921133a241417d8cdc9243162c012892111e21dd4a49906c92430dc43ba483591a2338467a883489cf0ec41da84fb09cd20d6673883508de251411a847b12a520d611a8ce708de20d44ec83af076611d422a89cc906b339c294846f124220d4661847b13b9330e04381850ebe18145e2847b134d248623d8920906b0ed41d9859519ce20d44c3c36313030c049814835810e061467e8cc3130e26043af860506b620d267ec087030a0ccc1cf83a119fa261c4c0875f0c0a20d267ec58b0af216040cc8f631ede0b8c1788605134227ec350868d0bc61b8267ac8d119ea338267dd56b03b255ca67cc381131933d6673846f046a151c1d783b319ea3ee44e64cf58a8e33ae671847b1381339e1d783b319c6115446a4ce38766195a670d30111a1337e099826a99bb0dc499a4cc591e20e0447e4cc386aa06647b245af87660ed42d748d188de26dc4688cbf08ea26d265fc3af0766115265ec0db0ce24e9a65dc5430a4111be31783b1076602b42374cada3660fec77d4521826a1482295c5350a5627ca655c3ef23e532a631384668e6302b4398416381da058a4c9c9930702277a651c6eb26e21d7433588572985327e6f8816098e7004c008815b0281317662e829110b1317662e900104f63fba62ec279052642da627d459063e4c2261ad387182f13ec3ea4bf585b62f6e2e086ab270d2f2617d934a974f13ec9784ba580fe10925c8c6272b2d12367fa848c8d0341e47fd827f204919f633e86810b1d02961c880a500fe060a3b7c76f18692c7e0fc81f50bfa0cb258ec4451ef119363268fe50c9a10f47e04b1b8d3e13a2586c073011d2be67fe827921652bbe3b685470ab1286e50d82e9142d19fe252867e95cb189ca8249c393860f0256ec1010d3e13f42744a8b85d6313a544c77309f2158231dd2ff0c75294631780ad03660e4498288171b0e13ec42381010ac201fc05c874927f6034427449e981fe016a49bc6ab28c1123624690e09267142c06947dd868209249b193f50fb924be2898140921b17ec2888422912702042ff81f89107196c24e45df8afe15dc2ef487b8a224eea436c4271be1219e285849c90cb09fc14882952039216642c827d051e45d242cd05104ee40aa428c26d295120f63508882907313cc36348358a6651ca1e9c62707a611b23bac775107120b60588242900b3f1c1f08fbc8fe34f3413547efa4c6141205fc649017e338a3f4c22925bd0c5e18b826a8f5705dc19647858ec204a429982be8efb14a498047438ae615fc3464741838206fc2be93da81bf0d0406f473d83ea1cde03c94e48a1b143424b430f8b3a0c3a387d1b120691c1631693868d47527c5ac46538ca63fa421e8fc48ce733d4a508d068caf0ebc7dc4655888611047e14653887e111490f464d887e111490d45cd8eaa563c16d45c5a37e0fac8dd45b39ede07fc7c6455d896a0ac22aac66b24b1127e21e849e881708447b142a7854e2ffc19d8bda854f0d4419b8cb6836b102c2b0874900d606d43a68101296a13a42758055054e149e06894e327ad12367fa917704fa417a207d54f170217445bf43ad888a10f47de430f806a083c2e6430d861e))) (q (q (ReplayFast.packedGroup 6 0x24b236fc19702550c0e36189710cce065c181895b0dbe0a54140828d060e42a236fc6670d8625c4181895b0286195c4af81970046064c00a80f3060e20f44ae82491fde0a2c80d4303832e0c0c1b782b08d8744c44b6866b12cd195e0cb81950cae0d8c19587472355195e0cb819519c223a42c6857b12b6195c9a8832b12e21d1c1ac83a50d861b7c346819710b2435236fc9710d8623a44ad83590b1a15ec0c981150eea1a1c487912121aa072c78946c392b619b4183896c8caf0d9c4b8895b032e065467088e90b1a008c2bd801512ce1a3407980db0ce20e7c0cb902b032640349a5895d057640fa21ac13f086919460cb819506d64d4230cc427030e0ce41cd8811100220643d9812701624e2c4b886ed2786186415f93bd26ba08240f7807100661f5a30cd38b12e216be29c89668b170c1c18086888b0f008407593ff017116063a48363074915e612f83308a570084650452189aa361a01dc03b0b3e1fb2281c223047913c66c38bdb255d139e31485cc89a31d543a586de8993415c94a858711a111be3b08d95072d114679283f108a1114e01086f90dfa407a228c3ff07d23c5221ac197032a1bfc1984021a26200821dad55d21090ece34c88e287633cb42568f22875f3a1c64943138912132a15cc3650749058e33782ef278d008621a816319c615e41d7858107620ed422989c700420ae44e083cb23de0fcc2f292268573058c2298ce307620ecc15c94ff139a120c46a402199c627149358ce300420ecc1da89a50b2a2722186c48902db13440b7932082c7338c0b18cbf1389058e2c585790d0a058c228816d07c212bc27883af07620ed4189830c82db058c1d884510b1615e4342816c88a3058c2c585790d0a13c41d783b1076a12b426283e107ea0c3483081171e450c4e1fa9067022e3cb20b6c3b507c248aa0b1c1630626338c264816d0cd615244e8416d8b1615e42954163862605b42c585790d0a338c1d783b50a4216bc0b19219241a140c22889c882c704cc4bf836902c50c4e0b6858b0af21a1426483af07620ecc1da846f09ce16bc30c866b1212536c297920723e6122422f831313d918661d783b52432483428188ff0a72536a2d7c58b0af21a1401084c9075e26cc4d5866b0a5a4862273c58b0af21a1401084c9075e0ec41d983b50b2a1d444d989a70cd64cba237cce300420ecc1da846f12062692237c16d0b1615e434284c9075e0ec41da846f241a47bc335845f13ba16bc15c88df090627e2237c3af0b1615e4342846f07660ec4997853f086a186424489d70b5e0ae427388da8c330ebc1d983b1265e27542d782b911b2139e24189e288df008426483b3076a11ba0b6c58b0af21a1401084c9075e0ecc1da816d23f6480c237c66b136616544f9848911ad05b61d883b3076a05b425683e1244105b62c585790d0a0ec41d983e12445009634b82e90d85008667184c908de1d74376858b0af20094342838509e20ec41da80211976139c4e289c90cd6154430c8381138e1a543a2848902da491c42d880f0aae226c47688730d7e273430b87e08c33139c4e2846f004213242788cbb1392263434b800b086a271a273c4e7004311bc264802111f619ac2c58579004a14ae34283af0762330c80a400b91c6002c0b6446f80420094484846f09ce2742237c02507620ed4237838113da154c01089090ca2132432b89e7070a0ecc295878913e622e4407861913f21d8c46e8873133a27723c4c025004232ec484452b8a521484295446f804a00844848cbb13e613241c289e70ca2268423789dd0f1211c44e848dd870a1d8c4b74789804a008422c890888df154432b84f107620ecc1da846f057225cc4fc88dd0ec621cc42a88e30f1227b2328c3b3076a1ba4377865113e52376310861b13ba0ae44fc451f8a7e147a46bc43513d9008665f802086271e244ee4021804a00843768ce313a1008601283130041186615c847113b90c4e189853b0a6e279a189c9d10a722712010c0250992338c4e889c50eba0d1c3358713115222d4400881b115600844b293c512810096012876d0abe4de42298957025a1bbc26485290c32338c4e688f70572270446b896512820d0c0f188070625235e9bc845311ee008411b8765067223544c189408c3314a4229895709920ec41d9876311f2237446b86170c32119c4e948dd89920ec41da88dc91af27141c283b107664ecc4e994ff0902235a47cc4c90ec614a4229937912ae1bbc2a8838507620ecc1da894511ee26e44c988732766203c47c88b90f1223f24c9c3b10766185c30c846711f125164ab84c9075e0ecc7dc84530dde15441c2894511db1d8c1d883b511da21cc34a869719f2271a4a2c80f128a03024b7c6192765255e1d783b308a63ee44e44453875e0ecc2a38452920b55e4ac448e389123fda46ec6950d2e264a264c8e3139e11442a3853f13e210d44f588dd11c6273c9ef890513ca27ec29c858b0af21a1415c89db075e0ec41da848926e2216c42684c912ae0f2c91584c523dd255e1d883b3076a41a422f90608993237415c89db0eee279427883b1076a035c2648561022e0f2c1fa8f2291c7237421382b929e5237647189cf13ea0ec41d988dd29fe11cc4ed48dd91c6273c46e89f491c733ac2138547136a27ec4ab835b19ea00844b7838919d6151c4fd853f13e2) (ReplayFast.packedGroup 6 0x1d8445581870dda049c9e08819102614a429f87b3101e223c4a48713029e253c25885068857101c31d812b042a08f49ef88e4880f10ac3a884050c7604ac10a87d7047a24fc4a7804d080e250a3ebc63b0f0b04ac10a823a885718ec49e87510d0e256449d893f0ec20cec215842f085a55048f2854311c91d463a886870c7624f44ac88e512760cec0cb81930256242c3c281ab126a24dc4a68215047a00842c680230af616242c1877727be4dec4a4849d1122253c24491cc8f0b008409582150b1a15ec2c481930b06445c11e93df253222423a8c9590c761a1c0a19391032e24f449d876111561bb440c881110261ecc400888f18621c5c9e0852926ba1c4c06b82810cce0ad449847178256085411e46c38c321082343c959032e0654194813311ca18ec343835312791a1e09586c30d0e06ac48546c390c624d2343c193210e065c882819521fa0ca4099832b0dd210d4185863b127a242c4a788e505ce14cc0c3878508de362c01a827f0b424bd461d463b832e065438b890b0c760cac3a386868c771c5c095863b121606ac0cb81931276157436189310492441231dc12b0fae186c0cb8193032a1d4421a8ce110c626544778913133e24d4299835b0ebe181488f90d3039a18ea3a8c789126a1d440f347d78fae08e40958195124e27dc4a887ed0356265c43189ad068a3eca431c1970326065419583290e9e523a3f6c197032606543f689ad19c224041ad8859a1fa421c101911e8fdb04ac0c9819503c60d1487e463b8c761c523f0c12719791f5e0958215047e1de438b868712151c5e0ca87171f651e260cb819317911c5e38b855d0d851d464cf834513111c5e095819703260654670832b06521d3c0bb890505ba1c5c49581ab133d1c5e095871706b606ac477474583c6245a2aec7750ab91a1e095858d032e15ec0c989590eea15741d289550d0e24c417d866d126a06ac883912104ee424a38bc197032a242c1ad8345122e33844704711842a4ac237ed34b12251b7e0c98cc52abd15760cb83012656157219fc6df067e24ec1aa88f2867f0cf419f88e48dbf24c44bc834311d51b0e361893112f20d144c246c38d860d041ab893a8d87256419e89b08a4b0be40cb819326950ac67ff827321690796ae383748367443c8db81cd2181067621284550af60054943412b825606742bd801f0b12079415880a103661d2c2af853f084a149405c42bf82520afa34cc69911ca0ce449d4699866e0d3c4794657832a0eba328c93d137a0d144d142b182560ac40f245afa5e20912158c2b10af6160c2f185ae8c3314fc21245af833a3f3c2bd8015250e56cc79442b1833a15ec00f8589002a1ddc2af853f084a4a1c22a41e582560ac40f2454599f63a1474144b59eea3d8c0e58e888563067415843718392450a181c33b24990ac62c4857b003e108400a8862849f02e4126cc891f710796095819d137e079411b84771395079609588d3033a11e44df419d815a18bc0d9400b8d32002a095c12b12c624b42bd8195002a0f1c0b483b912cd04ae095857b002a4a1ca93412b849a0794095819d12d210d42a2837701da52ba0cec971033a14b44b3419d92e204ac4b0819d049e09344968d8b0c0a4f7c4b5424d92e2079409588e906f610d4496812b12c206743b08969025214cc4c188c9049e1634011819512ce1274455824d1b1620644098209041e1ecc447909f029e12c40cd424f825625840c3845911d109360ce812b12c21d843c28969086a18644af41e7832a3eca0f2c195033a3ecc496419d925a04ac4b0833706a20d244af89710ca2256a0cdc533133104ae0cb819302562f244ae412b85620c0c32b895f032604ac183819d12b64cac0d8897111d224b43768127049a30c49e1824f1192021c0f287b31166079c4b5890f03360aec7ae82030b5e1c5a127c65712be06744ad932b12e204ac18381b111d20934618892d0af6064c2c181950472243c4b586052286178c15d85d52265093632b895f02560c1c0ce895b036223a4093932b12e21bb449682b10606202440087b311520794464823912d6079e3af86050e210796ae485291ae1067609583070cae1bf44af412b8256067448741b1832e03b41b682ae833b25b40ca82eb033625ac15e85d3217e45048db82031259066e32b895f1186065c0c981950ef208e41d2892d11920dc44ad836d11d2021c7ba8f811f223d8c0f381e5049e09340ce819b03610dc612486de82570ac432b895f032e0c044ad890f049224b40cc812a8563195c4af82b106e2256a158c3010666195c4af81970d86256c158932b12e20d1c47495c309691b0e32b895f067e0d044748cdd12e10c0e0cb866706060ccc36192630562256a361c6c30602256a361c3030cae257c1b8c33d12590c0e361895b060625c4336896d0e8a0dc449647458d86256c18189710cda25b432b895f032e064c16b895d0dfb0924496890f0dbf065c171819921510dc648781990cae257c0cb82fd12ba09240954303860623a466e83710d86256c0cb8193121e1b7c13f8865220a072c08a8ef08dbf195c4af81972156092417d895c8d870c0c4748667032e0db418082b086070c0c4b686c312e2195c4af819703264cac4ad86df2696257449682e5049242a40cc890e8dbf1b0c4b8932b12b6195c4af82fb12ba243c12486df0332)) (q (ReplayFast.packedGroup 6 0x206210fc01b002a24c4171817501ea16340cb857b03260e7c3059103049209fc49d911106ce1a3200dc015032e064c49a801b043d0af600a895502ea04ac10a80f50326254411e82bd0ba60e7c886437181ea008c11c837a82eb05d41b8401b802a006a1b8c12b035600540cb8193126a087e9a58015126203d4199812b042a0b7c1cf82ff047a08ec49e895500461d941ba88e5072e10d440c894f03631ecc16b894882eb005409581ab0037149449a40158256085407a8175073e08f40d880150326065410f81ab0ffa064c0ca801b0ea1087e17c830505be03d4199812b0b060dc44cd898b0eca0e5c40887df1b3e263c9758c3525f505d6095821f035605d210fc19703264d2c00a857b0b06065410f8371212e197c89885e486e303d4199812b03c626243f68369086a0d8c47789950d32262a10fc19703264d2c00a80f50256087c0f1820113121fb41b4843506c61f9a10fc175032a07241b8820f1f0106c600a812b042a03d40ca823b06c60e7c0d88789043e06ac466898911de078c0438f5f03923e0210fc12b042a08ec07a839f02eb064c0ca87fd032606541b8801b8406083c7b94015825608540cb8193032a087c9a583b5047619440d58015003633840ba88cb11d6021c7ae8f7304063df20bac1990c15006e4bc819902e9005600d8015061605d403687a88ca304ac00d801512ea0664328898903c601b43eb46518256233404c80f5032e065421a8ce106ce2654477899f0cae061404381290a66018c99895c88c1704ac0c981ab05c642121dac3b50332065c0c9821f2696182c17182f12262266a1dac1970326087c9a5812b032a25d40d583b512f608e441686510ffb3d743fe9090905b15ec2c185e2843f03d41cf812b042a08ec11e802306ea0dfc37b838d0af6160c10f863d25de179210fc0f5073e04ac10a823d2b3a087a0bac12b0356064c0ca908521060b8c0ba47d7832606543eb90828caf064cac287a9032a195c30581cf10133d743fec20921051fb607a898906d6267a3f3c98b11de26dc4ca4683817a192c34147d7832a425c0e792908f53064c0ca958504061ea40e581d52ab91ea60c981951dc607247694371832a0dc43a8c193032a44041008f7c8e2f45447758eb88dbf0aac3bf4699830e14cc4db82091b15197e0c9819521060744851460b832a52da1dac12b032606540d582e70769084e10e8de703a2375a011d4d10046084c09581970af6064c2c185e50472182c9a580b70cbe044432886990bae26ec4cd81ab05ce421234cc12b03260654851908f2702078c0d589888ca3064c0ca865103ae1b7a32fc193032a197c7e983fd0d321b7e0e48f7b040243fa34cc1950d0f3db4851820921e9197e32890bf07fa42f2328c193032a18ec10090fb039a450231dcf75039a3e82305d59d004517d60bd875a804708e41098023043e15ec2c185e4843f064c0ca8b6080474baca6f80f50b1a008c0c9821f2abe0c141bb8435093a160c00d8add07be15ec00a85e9a50e3ca2181c7610605066e1a9819a8b370ccc62e4579a62603d20d8c3010361157609b85788a1b197c28643d381560f4a18bc0cf062d154e17d81a48aa3165c42141ad820606b2259c0c7096502a60108215025602a2283c5970f5111ce01a9432886717e4a77442b85de5442203c5530ff90e1e3b094ac831f063c2fa433f870e4dfa16bc1870bd1093e3b294b2843f15ec2c194d10bc9084e010858d0af616242c1801527be4a6449f83c7043d079e2cd860a82eb04ac4bc81e3126103d607a9379080d03d60ba80f503ce23920bac197032a101c9a8833f032e0654203935101ea157434c88f481eb0084203858d0af616242c1801501ea4e2c0ba893f04261c5c9e083c70a82087e4488fb884270084203938b127e16342bd85890b0608e4109875112862244051824e82eb101c0ba8197032a4d4409581932132087c0f3833f0d3224144d181ab0866262210fc12b032a078c1a1914c842724fc239895082eb05d40cb8195080e4d440958919122e242c34c81e3271618ea0bac197032a101c9a89303122e242c1a18cde81eb03d40cb8195080e4d44463842b119d03d6058850701ea05d4109842b1215084e0109303080e16342bd85890b060654ad9938b0dbe1d4466f8891127e326c7dc417581ea4c0c2838197032a101c9a88cdf127503d62838197032a101c9a880f51f6624ea07ac65105ae1a1c28382130252154409581850132065c0ca840726a20e2407a878702ea087c40887e7101224d4926839525b21cd415d88a681eb065c0c980f50fae24d416a82df072a206417c87b3129217a449847d781f2305c4a642d78d0e101c3b682d7042620ec4a74213830a04ac04c8195010e426410942d7880e1db40cb819526a220ec4d4421f825602641c4819703261e1c0ba88110fce49341ca87350eca0b7c10f82d7135e078c4aa47518eda4f22343c197032a101c9a889a3085624f2283c5070d0e0ce41a1893c8d0f065c0ca840726a2141c34c89a28ca304ac10a882c8c9f193c0954507832e065420393510a0d18ee48d808d1f05141e995833e885706541a18fb2880f10ac28384070c76065c0ca835106b619444bb88f48a0f101c31d8197032a26f42158337069e26c44bb89068857079c203c4070d0e18ec21581432722256438b893d1276) (q (ReplayFast.packedGroup 6 0x1ad635a86bd23d61ae48ee46bd8d6e1af48f045c5ab2617124b2d47b284a3c7c1f28f2a92c325944b08f0e92cb25844b1c3ed238d25861f584011e09257e086818292bb560c7d046b5a336465c35a919292b718547dc495987520eac8e249579d9e100487a46e18e9e1d1c370495592aa3b0420090dc92ab0fcc1fa8ecc92a325441a8834f1631254666d835b15ed038e071834f06a22ab24a7ca7514da19ac53b440da192250c039840c929b466c14a902c92931a6c15e494587d6439a4a1d0c908be431a26ec4dd07b125060878182927f0a547da493d8222060a49dc28d21a924de0638026819304a437580c8926b4c8c6f942e185c22ed45dc893185d21412291c37f28da0aca049c1e90a4500ce01993110f2e024a496c5a100723642495d2c90361234601a8b0c8f1f083c4684683841e17c429e464b8d2e23da1decdf3077a1e3a0c7c683031e45f47ca91790c9644e2341d23d24563f648ae864b88be4a120c7c5990c9624ac1d4818f20d245642f98682831f192c2cc85f1031e1a0c809492ba442063c8aa4925a79a099a41ed2af107a16dc2f248ff91fe24947e5820122ad2496101820f1f0d248e31e94ca923f17ec212451b8a3617d248dc83d11e617942db840892332d3423c8a1483fb0c9c0fe49178be20eac2cc8649257e4ae2488c6f50281114e1c684530eb5243e03988d09217117c39f4909841a241e1058fdc920b0e2c3bc92c492071a0414a827d23052406373837e91ff3da48738209213923f609d88fb826e009a271c4e31f5d23e603f84228a4f04d429341038206035247bc1ab05d64a4a47ac60b0171047ea99811e91e70e3c07f818291df039c07780a891db02cc78948638142060a2a6c54d10c63fca475c3f525d123a617c951a85ef0d8c17b48e5862a4b421edc53907b5238e080952091c3168ca4448df815208c246ec223112518ae0bc92e524e618ac23648dba696236648e849a894f23642539075097e4152253c4a70952417a46cd05920f5235e313846b251e52921b2c13306ca057a34ecb5b168a14141748b4887b71d74a5542d7824e1bb4064408f830e0d2c34e82d6801322441ed40038012000c04748d58b7250d2469c637256d234695d80352861178e2bf85770bc5233e2bf868a919b00740fd48cb84123a021e6c203079923162be939a9177168413f955890b317442ea8aaa8d431a842d193b729111e161798ca48e8b0f041df800f0ae60f6a37ec6710a721c4a109ce23042516064828858861b22cc40788af10a60c3217bc2f70b0253843a383a48c9f540c14a94fc8a4b3fa4100916489170a3405f4435827e1bfc6c6832d11264b4c2ca401f8036007c488812b042a03d4327801f12221494489848b1256242c46280f50256065c0c98195010e10d41b18301122e078c7bf8f7305763e02245c01f122204ac10a848b01e9193e470836d047510d60a1870301ea24641bd89b7086a249200fc01f00360b7c37e82e5226224a22bcc3dd1e51007e465801b0c9e007c13680f502561d143bc85788e8b1e141cf82b912161d1445d45798e8e1dac2bc48cb8036007c095821501ea065c462890b11c208ec043839f11933d8c7d2827f1f211b8e14a901a8d3f1a7c37148c7a12a082485a48c3841243e237ec19703261bf245dc197032a44dc84b827f228922e6299882c803f193c45c801b04da007c3b892f70b1a15ec36988c508fe246c577868c917309b42c6857b0d1516263b984670ac213e41ee419d8036248a00fc785117222ec23a801f0036246a00fc01f260214fc2c4819c900f078c40393c49183006c48548bb8036231245cc01b123d22662d2868c9123017483547058a665112051c0a325d64c143828468910f1e240b04865a32a4644253918a90c7435414090aa909702ac013484385f24fa2116c331030608b49b347e18dda1f82416c129264251d4a3b47f78f7a1fb6947948a8fcf006c48c47d78dea1caa3d4c765049e0ba434b944a8b0f03942c345bd8b7a56c2265c6c5099619f642588988043008433e45278042149a3cac02114a1115e010845683d300840f4419f8042067a3c4c02127ad1bce01086f28d37008434d4105804204123a8c0212a591a6601094c88ccb008463c465f8042199232bc02127f5194601093fc8c1700849ff458f80424e821dac02127950e56010888686e3008490242bd80424bca07ec02101f9009e0108026849300842c7421f8ba250220d8c7090ac505d614694388047230438487950f32220443f86790ada22ea00dc015003606c44aa401b802a008c46380f50256085411d839f003605d40c982eb1eea02ccad98ed48363008c095821529a208fa011c01b002a03d401182eb05ce255449e83a109fe1582011c01502ea06c4058821f1276006c09580f500460dbc11c895912a20af4376861b0ebe101c544894c804700540ba81b10162087c00d821d01ea0ccc0958215047a24f4011837111ca1dac1558187072a205440887f70fbe4fdc9b5894d12864bec02682490dea1d6c26d87d4849300842c6857b0b12160c9c58890843f03d4199812b06d20dac21a836311ca25644a7893d030e22ac29989b71b1604a440c88110f66203c3ef814f271e4dac019873e8363006c00a80f5066604ac10a893105c6087c11e823b127a008c1ba88e5086a061c4a783950362) (ReplayFast.packedGroup 6 0x114081860a92730eac49c47e597522fa40d587e49927190497b916298f31dc431e86cf08a52016a52880498bb44240e6919691fb23f449e416581ea05940b3803f0f1130d62c3815e86870d0c56a4337866e0d3c5754c17a726257a569c325019e09aa102c337069e2b4a0ffd149040a3e240ff8f6a840b081410590a091f307a447c42218eba1a5404dc09b044110a62148fd097230ad49c1826a8ff354cc08e47e5a7ee1fec3fc88550fca0ecc9b58cce96b70dfc1bd8af784ae26724c8c5d711ed254e96f939324c10f7e9c992eb07bd0fa61f4895323e20fac90743e987e20fa44c84aa1a21642ec0e691a2953f07440eb908893eb072489a443b887610fc7cf463b8c763d8a041c0830f1204ec1bd49d58c52563a4abcb4d11e51a6e34d845292ab0e340c1469d96b61a723f3c0f500421caa2c0c7e7041a1f9c101914a81c71604071404d809a3b3a3accaab153e0ba4550474d8e9a1d64320458192aa080c773448b98f210041fa91a281c7255c026840122c207fc8f4404d95ee3bb200ac48b13ea00543b88641172227d400a87710c824bdc61a82370916038ca73801720f900564fa8c35009a0054071d20108020eba00ac9f5186a0134900880d046e122c3de8239016e01545c886410e9a1dac071801507fa24f48af40e393ea30d4026920102360ff48af401580d627ac00a8b4d0f123ecc2c081d101c501362458237112601344ea92e318b9275611b8893009a122c60b838d13a920363a4880c98f33bdc1f98efc986b30d43ac86250c4e31e49c98009091531e661a8b91091530d64fa8641186a31e4743840113e131e64fa86410e9a08dc2458893009a31769c980b9001215f49b04c358ee21dac3a6874913ea08e405b8c17213227c461a83fd0082457c08d893d13d600545a64c178916015405b8237112601345bd83d90afa305a61ac9f118570fcc0b44c1783f201f44234bc9885a3f42245c9f5046e2f243208759091527c64f88bdb8406083c7c5491392263ae41038ebe9227080c1068ee48fcf559c85140158fce005449494c505d2244a5e4c74d13ea08dc2454b618086182a2d9cfb30b66081410590a492133dac4848fac969b01a43288b4991fa0dea57ed5ab2735272e2b9857f0d0926e6212851308b525164e581828917122c4dc894521e9276e03f81e9084926e64dc89db21ca100476149db87d60fb476649b9816e26c44dc88ff07d627c24dcc9db28d242ba402c9bb03f1122e40288ff07d64804101820f0915201657e80b71372201257ecafd161b2c3491a84011e552c361f583ed1e892bf61078afd1d2e0fac7474afd880230aa4efc3eb11fd26e64dc89db13be48d41fe922e93bf0fac1f492529373080c107848b1372276e4dd81f90aea0f124ddc07d127926e64dc8fc907d23f6a4dcc3fd137120164ef80b7100a51f410582010b8a51fc4dd89da900b277c4028203041a083c2e289bb091723fc1f58f8a805b00b42454af783fe3c424d9c37f06f60a6c4d94af39e3e0fb48fb4aef868a3eca4fdc0fd004e030c09049f5a26227d24edc9db23ee0fa490849db87e20f849174805922a083c40283e907e23eda48ac91507d20fc486b434593ae276c574834515f927d64fa89fb075e4bac05c809f1faa2a2e1f688fe901327ac1d781d5039e2024ac24a5187c223fa4fdc9f5283205a41f088ff0b7230d2483d1df120e43c24fcc20b1f4527de106820f1f3127d611b95cf294a02e411b95cf03ee07e409d838d294a24f43ea49f380fa009a343c1db03aa1a1a4f8cf6d0412428a26ec89109ba060a4f6c1c1037e15cc6b3469d8d3a14141798a8a93d7450c4f582092b4127ae7b182031f01279eaaa953513cb08341088cfb1d05278e08086ac93bf1ccc4b2820f132d27762db86ac93b70cdc1a88af293af0d3c1ad8343196527560fb81f50afa53724e9c76b0e552746ae593cd0569273e4bd82d8939b556c1fa955b07da47e482984b123dd272e03e943a9393116c29f8dae86630dfc198837a938f01f40fd49c58ec61b1a4e0d5cb0d151a660778698937f095c1bd496792ce3bfa48ac91521b526f695a873c9377044449e831b0e790c7e18f851518e50cc614d833093730fac7e349af8bfa26ba4dac0cb124926ce37f946493634d34a4a90e487bf22441ef49af863a07da46bc65b266515be44988d680bb01742b749ad91220f724d5c01d015d26a6ae5868b0ae61ab24d3d261037d0b763a7831905b91c9638f8724934b1d3c18c82d8845b095c11649a386f60aac1ba4281a18642a41408ff0932f265cabf83fb2a6d268644883d8933f15fc9994975a18225d481e499d85f24eb24cdd33d0389265e7db8fc107de3a324cac2cd0eb5264e512866b1445130626084a69207129c262912e8d4f4f3c35382488d031a0448190b121e5263e1fd83ef23de47e425491f284c3098419886ff092d26360fd89738afa25ca4c5c4af098a3f624c4c65b130b4e94999497f9ea63d6c2568f548e4b1c943ad497b8d521a941244979842a04ac1c881f3063603f40c1497783f6161413545fb8bf61d6a4bac27d22d525ce2c286ac92e31ab43ad496faa2a29224b6d3cd16c925ae4b58f0507c23c0a4b5c3ed07ea46ea4b4c39101fa218a4b3c3f523491af60be88ef0239138e7448f9b07ce3e7202ec05d09c51ae677183f5227d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0427d852907be12d498784090dd2057c4b58c9b271614fc4a0865708ae05545dc44578eca0b840c3881528be226c34a8457177d12d625a897a87bf16e41ef44578d8e1b1434a866d1839048ea6882390612161cace802502461f54277811908ae4c3c37485cd25f613ec4b58015046e08e416f94d10b0e171c9e0852919364e2c9ef853f1282195c3d48beb0fca2f2a3d4c18728be545c5e8465797e230846138cbb1059173695485b909220ad42e6801911220c9413545cda5d63f5222bd5cf2552009400a88c10b6e1ab426d84b508ad161eace8025046e0244ace80252aa915763de934f096b169c4b543779d4e40140e58ff285c31d941cb42a981de039c013425fa74a1272091c21d1ade072c6ec4103804a08dcaaa80918f7a258203ac1370cad00960818239002a01d40918b2d164e534459d876505de0e5c40a881111361f7c1098cbf004a171c04886c716521a4495740258206048c00a94d1167632fc11c8b2d00ea2c9c1778765072e20443ef8213004a2ca440692ae804b005411c8b2d05de1d941cb8815113600943378b328427005411b8cbd1649048e03a8103002a230411c837702461fe412f938b06fd048e081807504260ddc1b485c729a200544608239046e0aa407f81a50246507c2778c17013a027c2c793952b0a4abc34882e12b464fe421e84450857075474642e197762f945fe842b15710aa6081807504260ddc2e394d1002a08e411b932d05c25614a9984b5024611142778bab17ca2ff41548bcc86ef084c2e394d100ea040c00a8239046e02dca0c939d255210cc1bb938b04724f7c1bf443391e651549a5437785c21ea2109c07502060ddcaaf8213002a230411c82370866254c07f81a50ae615f42bf86250d52161c4e789011d210dde03a81030aba0ddc9c589568abb02dc00a88c1047208dc07f855d0b9a1dfa4abc07529a2040c11c8237002a0b84a07863b12ae32245504957887e0fc45d58be517fa2f341f982a886ef08e400a806b00d202dc460837711f21f520f2c1e506fd097e0ae80e504bd0da610e8957039e07246b1407582060da4650801500ea040ca6883690b8e2cec11c8b2d11822f5c65f8cc305d22d845944cc38eca0e5c40a889b0d8e093c348944d165132fe27787d4997b06a43de936b25f62cc25ebc015167608e459688c1046e02dc9ce8bd705d22ca40d68bb31f7211545974bd7802a08dc9ce80b71182568c597845517ae005411c8b2d16761d941cb88151136171c59487d509de024203ac369020601d4650d419283e1fe2237c3ed21ad01d603a8103002a23042374bd7835a2ece479807f0cad23f6ab28bf105ce2f5203ac07500d601a405b8015118208e43ea88f927164f7c1bd48f9871a23f203ac36929a2040c00a88c1047208dc03a88f916c30e3c07f81a5024603bc073860b182d23e699688f906e62d6eac288eb087a2d3676c81c91d8123e699685c7123e561421e8bab17ca2ff45e683f10eca1a5c0d5944b012101d6a6883692b9e171c0818015118208e411b80b7273a01a40358075269623cc95782a10ca223e434888431f7213bc5f28bfd15722d26179950880eb01ac0348237273a02dcae785c7002a230411c87a906e63ee447c87d5022e01d449e47a9ab462eac5f28bfd179a06ac88583f10f51255e10e8d6b0396375a48fd2e91ded101e3de8bf486d30da420383690dbe00544608239016e15760358956880f1b7c11c880d01fe23a45ad43698206005446087d5080e0da4237c7f901de039c47a4369802a230411c80b700820da2203d4d10206005411c8237080e11bcaaf87bd1e5111be5968b3b16520ba42454433aabe084c9c989a686d31b7c5a68368880f1f543a6811100d601a405b8015118208e40c188fd169a19444d1877e86d31d3449e418f8f122d2208fcd8f07d101d603a843f0019040e3ea84fb29a21f5408c8113023613bc08f81030ed60b7c11c8015031e0dd4184838d0dee0da42e392c5261e124434882c925d656e46268bb90a0a5424558436984720dd437b876b046e190497b843329f215749c5883b09320aae79489c324b9063ea6887d50236040c15582f9031e4aa44ee93c125c61c92154c1ab0f510a6e0d481c104c3087499e408f97e22b14609808f1841097e05c8b6108b5063e36f8102823f537c081c23902060dec1bf830505f21ddc08f84fb123e00549e0852902260984460838d04be153c97584ef06160a6c154826d1d2a0b7c11b93930172027404f83d906d232840fc85c725520cc422a84970dd2169c2f285ad1282063c60e8c0b1766309c5eb8bf3167a18840d58765080d063e0c78beb17e22fa45f68695061a0f6a0c7c761072e061c2378815277a226c0c78cbb0cd602445e74cbba676304a4a0cac5158e2adc55e866b08dd247e2be85850d5a4b5a1b4c893123e0cc2130c23906f60e3411b89b326aa539c0fc95cf0c81047e0818e9504720054460837b071a047c12fc0b700d62d344a04103a7be08e49e087d50eee534427d937b02ba056c08d811325c64bac7a183d906d20c2411c8377002a230411b8103077e326c1e089c30aee004caa441038172027497180450c16097c081849704c2539c32d436985f20da465d958b1e5132ee95495cf19672774380930e994b16f44d64ca184724e4c05c919d26c20cc2081d3930172) (ReplayFast.packedGroup 6 0x484421f8fdc8a57186422a45098f0a325c1758cd889970be495744c181021b0a25ac9b908a90c5e1598317056d12ae07a858f02bd110e4e7819305a90bb622184ab05de0bb45c044ab96e60bc4663444396960bb462f443b8956130490644398afa005c96f44098cc6521496842538eba094a1f1c2d505b6065c4bd4105a98a04121efcc511262317a19cc43b0672110c7cd43c9971a222c5ba43b38ad24f4495c439d81ea182a1cbcafb05d62b7a19cc43b23410c4e8109049219a09f48b742e18b0a17f44ee875a854f10e4487424f8de6274a11cd12f12064d642534237a74a220a109c6a70eb505ae37992ee820725ac0818bc708122ee2081c10329722fca091c2b306d609aa078c07f083d03a625a8120811f498496f402583562ed200ac015046e08e40128333011e2cb407880e9167a1dac0918a9b06720d2c5958b270dee095c6bf855d05f24d2c09f857d197e525c109939b166e274c3968b350fc64a343338529109a035c1898b3282470ccc46085cf0cae2c9c09994cc81e3005411c808f165a009459480e9167a1dac9e087d529a220ec2a584ef09f62cec5998b3715362cd43b282e9030e0ecca6b839c81d30d341a9833b164e2a6c59580ed2705023e0128333002a230411c823727821f543bb94d10a5213bc27d808f17522fc45f48beb0bae03a40918ab701e22fcc41d8bed091205ac5dc82f10cde036c265416b847200543ea808f17d203c45f9938b17ca0ee427d8beb0eee20ec5f6848929a213bc11b8ba917e2175c074825b0dbe125c64d920b088a3eea078c015011e08e4460802506661f543bb94d109de08dc5d48be909f62fac5f885d701d2048c55b869506b21d74335834717721afc5ec82f9112e1eac3ef82e081d32fc434a88fd179606ac47b93f70eba1fec5f9885510760ecc5f6408f8faa13ec27793c10a5253443bb802506660054460823901d2048c078883b271605ac176808f0eca175c127834b030e518c5df424f957a2ac455f8ac1157219bc24483b90d8a19f4263408f811e14120b5c0f127161ddc41d80151182009419987d501d2048c27d94d1047208dc12d86df092e326cae7855d2af605ac1798af082d70be40b595a32a7505ae55f8ac1157212241dc919e81e30054460802506661f54074812309f613bca6882a70a1203c417986950bae1b1c45088a310aa206c1ce816b030e50a426983c91575048e32b8397272503a63ea84fb09de53443bb8025066600544608239046e23f412793df01d20c24091932d19360e5c48f836907c20fd41ef8ef8872f01a40358117033d048e00a823729a21f5427d823911fa0c249ef95d907c6122c4f6955e81d3005411b80250eee1f54a6884ef09f608e447e824f27be537c19988c10a561ea464d812301d1093e1cb883b0fca1d944168187073a205444d85d7049e2f44363482d955e2acc55f869713211f965d88c1318362f5461081ab26ca0eca1cbc2a70a1203c434a85d70d8e225c45187f510360e5c0c3839c8f5300941998015118214ac3a680e88caf23cc05b8c348b9f03fc29588e88b0f572c9f1455d84ae4cda176c2ed05e61412284cac506a6309a22bc33917c510261a98ab0880f1bdc4e943c987924bea1f1cd8f191232521cbcabf155e533c55942e183521ef49b592fb17cd03c655f8353183903a6a9993930172057c7a1809d01d203c401342a78eca1d846134123871a087400682a7077227ba081c34d06962b1a012c239002a00940818b2d02460b84a688b3b07c6171c3ea84fb16662cd41cb82e916520e3c0d283df08ad0e5e34a8765072e30a441c42e1802a08e40818b2d05be0f8c2e3863d0c7e101c59d876505c22054408889b0fbe084c65f86c7049e1a4434a8b2908122cd41c780ff11e63b2c04f8fd5289d101e1f186dd0fa90f8e091802512c232fc1cd84fb25c64e4c97589a087373c2c20091dc8247005411c8103165a009411b80b12b3a048ca688b3b2832573c65f8bd7164e0bbc70d8f99233242e4ad19193100a16743c9913c82470054081959d016e08e45968025118208dca688b3b197e1d9409182ef05d22c9c594852b01fe2a6c0c3839b10221f7c109880d05b5048e03580690162386c7cc919723260b8449e85cf022e044447c8819024a19440f4902d16561cf44078a9b166e052489e86ef0a1242e421787928207009411c8237002a048ca6883e30206101c47e81cf034a1ef422bd41f12d5101e09183e30b0d040e08183e3a9a2048c0128015118208e411b80b700d201ac2ae863d0c7e4e74a0c865711fa115c41e80ff11e64d2c2d28407019e0f8c08b88f9056e3bba32bc55d2832048c01280152172462c1f883e12326463408b88d50b7240b48c88491113a466a2e6c8f3019e4d2a2aec06b29a2048c0128015047208dc2ae88fd01fe101c2e28afd02a915760918025046e465c1f9918b02aa4e6c2b983c4839f15740ea81cf210d161e012823721723bd40e591090f7a0fb48c6455d9d7e072476b44b58da60ada22bc21d039237621f1c9150392446488a83e32225076e22b81db21a2075478741db83ae076c75f4457a32e42e40ec8ef482ab055485c908703a243420aacc5d03ae072488e4123a9a2009411b959d0b0e1574a6885872b9e18fc31e85c72b3a0b7c0128015118208e4091838f05f21f54277811906ee)) (q (ReplayFast.packedGroup 6 0x18f497088eb0a8e1af431f855f0a7e4e2c60b4967979e304c1748be88a8f11544bc854691d7181c9c5863f25c218f49a287ff034a04744df8b7301f630844f686b9979a0b8a352c2350d39181e9ef842725c218cc475934b255e1a940d28be725863a44a08830b184227aca3589670d72138c2ce860718752f9e47581a526960a845f848eba7164f7c21392e10c662f9c60e868925865044610946b12ce1ae48d6835d0be627ac4758bab2942490a610c45512a6205c4494c1d97ce115431f855f0a7e4e2c970863d17e225e435e8c17847608f4ae792a9130e32ca4bcc0ef11264c9c477897897e34b8431e930315e6151e22a895311264c9c6ea88170a8e54344df4be788aa18fc2af853f27164b8431e8633268a4ed43ff89bf08da2dcc8378daf0e1e27ac47549ed8c7e18f415b82b3279a2f9c13548eb92ce1ae42f988eb13d92da631995a30d7251aca87896695e708ec35ec6bd046127b6ad1946b12ce14f45b4494597762ff41778be491d311bc1068af307c20fd4795446f91d211bc76048e987c20fd476142e185c208944a2406191de039c077806111d208c2171c9ed05c614141758bb497db0b845f5d4a5137929c60438a1e94df568c33991a707ea3c0252ec0c71ddd295e1ee89ad002e05023a6d19d25ee1d34adc8f288d0b28245408533150d079e25f870903cd002e53b8a6d14ba295c537800b14e10ec61f083b08a8f4aa42d286850a8e4f025f3c9dd06324c3a5f1cbcd16652f6659e8a9b166e195c59a4bd796522cf45958b33166e002c59a4097880a025c235459b802a166a5ead3330e1d2ad61918ab491f723ec551808714390136489804c97a30f847964bb18be62eaa0f3c1e71129280ea89952314052da67448f9b1f0200c45b4465f84c6197a5b4c5f316d1247e03d842291d7247c475843d17612f360b483f5075d2ec65d88b68979702cc5084bb7964e2edc5ac427b84f60a4c80d41e7a566079a5a6d2e916992ede1ad8a9c976300f475e412382460ada5d5c59d1922069a5d4c9dd261d2dd632d849696e7572c2504b6180be041202dcc8f00b52cb600783dc9257167449581a295fb0f740b88059082a11aa57dd53902e1230e00c88c291fb23f4ac34af18baa308a572cbfd165e0bac5e64adf84163a62569cad3011a022c5044ad39602021c5364ab7a6324bc43ea80b904892ad62fe8700956709840474aafaa7e3e8250dd48704cd27e611d89f78eee4e5a4f9c04325f91ea64bc8374857308d44bd8779057226bc0fb94d90f5127be4df846c93db2cec59482e5164d273e1d089af0eb5272650d8a22937f16e44d642e385e20b8c5ea473185c207da317c62f0e6202b4ad749b9846e060a4dac46d01564e524c8d2c5049123ee046808b13f914ee317853a91b3236479e83f31e31236620083f5241d14ee05682308873078c29d41f584461d0411d82f703ee10e40fa46878d0e27aa3a0c2230e81230e00b814124c11d7e7b888c3214d1c1e2d285e08cf717e42fe9296881723643834361881623ec4fc90c085a70e844d7836129b249e43ad82d3137919d60a0889089d70c840a0440b91f627dc205405b80b613aa2b2c67b0aca19d2382c6050ebe1c124c1c2350f7925f612392aa9133089ca7346d19e0255bc86146878d0e0eba365d26127290af636886cb057a572c44c423d871608f2067c0cf065d25364a690b892f71de41d24269a90e09a247dcf992172083c8cc432da00e53a2195cf5d028e3faa0f9c32b065a07cc47d434daa52332219ac335069a32da11ec391047708f411d495ba64e4a3a4abc20b1fc92556a9e91e8922b3f0486e820f2435240648083dc921346f41f89264920f241c48a890892a7272422a465591461f4c0ef449f893e195490b84451f7d254632092f729e1250687690d88c9f194c21e864e926343bc7ed878f24a52456108897c8b6742642d9490f95ca19022cdc23b272e091211ec015047915362cd854c885310fc214490d92a230545f483531579240e13b90d092034c242de48f783724a3a474c9f30305219e6498454894f57249d5938c82b7056c0c1443b8e3a4b1211cc239094e130c21d4409a07642fc13e9168870310241c0451ba61a161443342378a3608da469d5010cb2032e06780cb12aa0992465c5050bae569a445c5fb0845218ea508bc690b35304ae545fb8bee17ea011c4c3004520ee2f98934907331b463847e18fc2224a416c8170a95132699984c88ff753c43f2c90d0eb51f8e28595a48fc3205c30a47ab856e26fc159413781ea020409b93268f5325cc3ad452b8a56116a09bc137004d1e1642c8b210bae2aa2396d30904c11bf68f090490986476a13bc6fd051e09dc81346fda2e609f482645cf95622f1c1a38bb688a71dc422945938b26234a016c4b100590d061a087e082c713cc0b1434986b21bf2186c52d0619067e07a819e840b2ad41a4820482ff05fc4da43cd8b3a0f3201dc4c50075087e3b1821e8a7714ec2e745ff806e232a260c5ff09811b7e32c8eaa8d870e4443146a78cc22b4a33ec50b089e15d4211801d0aee1272130c1a904c1198e2e1875a8a0f0a5428340bf896202fa09bc1372b890d3e1a789828caf14bc651453d841e14f230cc0d12ba5182e1a38c988b9f0d1c6344569998e33243358cc08abb0a3c148903e8a97109c4ad43ad875a) (ReplayFast.packedGroup 6 0x8ea09dc9b90d0101d609d8074854f473c8f490d1054e3ec20bec13124e625cc44540d582fa0354053433d867a2a6a246c64f091926a61018f8e869b4b541648844866b0cd41a649378406451a492d5350e2e081caaa438d871a2492493c30104890d5e19e835715591d360438b2281bf2cac59e8b2901be2cea110c6ed0441198e0e085bf2612198a359d04d21a222748eb469ba3c2474c25890488a6f14dc359442988521d3223dcd0f150a11ec69845dd8bba1a6a153c20f054d164e22285928edf0d9c3b7422f8bf208ba0cbc197126d0c1600f8015124d020e00b8082845b0e3c11640e9860a03a23f3c74913511a6e3b8869a819314cc06447698ed21f9a4ddc079137501763ab805c95cb2ac40a6814b1e9d0cf61ac8355167908161aa8205067a2ba2132c8990eb5033e13380cf04c92ac6816919502923e6253dd267234d29be9958244866f0cdcaa34a55811228ca4a6c089165d24ee9d48b9089cb13943ad48f791ee14ea1a1c20518b20d0c5dc422f845e52922aece91284e03fc9c0433b98ea317c19d8c5a85270a4c52a855d12763fca2aec287050a4002149c94d0aba430c1498ff094ab0a24141828b20a11a9e353930a85730ae4a7a48df8eaa237a4f7c2f305d62952240d48704c50e6e4f7839a88eb29bc24084751a3d29be682847b19d927be1fe83ff1e1d23b64768fb493db11ac234862d07b9274e0298d8493730ff47a448d9a51e1ef446c49ab950611dc53c44a5894a12f48ec49a184ce15324c5c47d08e211fc53d44d789b2135c4dc497f814e11b21c6c38d04c525e676589a092cf230c96f495fa386472c1f38f129097212c1f983f51e8d25160598792837b06f41844911a5864bf44d580f28fcb155c3f2425d84ba0c22475c2c51bed236623484670156558a466c4d50935057e0bc815e8fff1ffc46c4291919a0a42474c2931ff90a461488f47039644d2466c29103b20734770484b9e42100490e40a7814e212a3f8d4870fe1218e2868181194a143c83747ff87fe0fc41fe8f1c8eb32994543835314111d462d08c37034d1d368ff842f1f810c960c1832504d11cc658a848314111cb60a38fde8d7b1cb496f46b981663d9229bd5b70d7114d629a85390a6e2e0a29acaad0a6a2a8a35cd20909524872359d259242a12b492446a7aaea3c5c2548f208d4b2b7494d8308842704042748749042513b66fd86a484271d3c3aa8212846f1ef40e089a70b7e170c0bb8179046e13b2352c1c1134e1a9c13040d181a24e8a351ced121ee074c849467984ca5304a0540cb8196099a33ac81724f614ea303d0cf1fe605247b2454b8b1e04722a3c1c104c21bdc0d4821d038206fc4d38261002e00644884515aada4d5c83884ad20b51426a2d957d23f20fbc90e44e58bfa0c8c46687f0801b003427f8ab6898318f4229443b90a21a8c28243df8ef208ea1e4c97f072f262cac68fc486d30da43ac43918a120f220c0c1790302329219bc337195e2bd21b4c39705e60b9c57342e19202005c00c8674801b003497087770e990afe11e895e85730ae4146827520390ae6828827322e905fe03c895e82c710ec24841038c1219e207dc89103060024053802680c316e4248400d820618fc2af852925c218f400a800d00c20ae49bc854101f605fc0b195a328ce2f34171838f255e161c3a7865313a60a2c199850514522ee45588bc10d66022415f4163979a058a0bfc63d07164c0c1b3872525523a449a589dc81f74b8400680610c7e158415c9379258650442af85410206043431e801501f606e47dc816302fe369c1ba934b071a0b845f6416397762ff45178bf917ca058c5fb42b9820600343448a6f05720da41c894670ca60a2c5e6886317790e465e6894486d30ae4081863f0abe0034030868914de4b84981815d258650441b4946716b6194c5f1828b29422d621b4cbcd17762d3459742b9820618fc2af800d0d1229bc97082b91f721f840dc85131baa26fa15cc63f0ac2018408680fb02060034176417f91d225aa07dc38b046a4c0cae78bea80c3040c31f855f25c218f400a801f0ffe0474303806101f615040228751277610742c2854681f7018431f800d0c7a1ffc2c381a502061ae453740618c7a1ffc31f92e1023a03ec46b81a5001a05fc2c39345137e181c08180610a960ae4626850518be314463782e90e1d0ae611a930306ce1cc2030c63d25c21ffc303863f0abe130408e80fb11ae0694006817f0b0e4d144df81030a9629bc35287310b2a153c15c8c4d07bd003631e800d26562bcc31f855f001a150499592e10ac223ac08680150c7a040c00f81b9047a08ec030928f02e1003631e92e10c7e15842af88eb020603b42a7800d06d21af411e92a904764c0c150934b13ba4c3c28a8511137e3ee45e68bfd15ca2fdc5ff866b23590da611e95cf26c2257c03e813f03f5003613682ad16e612849818391071e0e3400683690b0a07dc5778b6909ca0ee44b348eb8c7e18f43ff81a5023a03ec4f68b730e36572c2a34607a68a4ed44f745478ffe06945d441038c0e18fc2af853f27164f7c97088eb0a8e1a24961941118422f344bc837f020525e69709303066625e45a68b3b17b22cca5a6c46f05162d340ea8bd092f314145588bc1178e2efc32b8bbc8a8f23ac970863d0a8e1af44bc934b05422f9e981823a92f3))) (q (q (ReplayFast.packedGroup 6 0x6c03a8215025627ec97e8121020203fc068caef023d01d61e5801b022a043c06882f9060204ec10a80a10d8604ac03a869904260fa41e285730aea15dc2d4933f138e08c4a8389a3056904ee21480d18796043c00d84eb042a0284361812b00ea04ec17f830701a20fa41e285730aea16a499f84d1138e08c209dc3cb09d60854095810f0d8601d4050811500d601a400d823301a20fa440b83c50aea15dc4ed82690b520dd409d8343054d034610a812b021e1b0c03a80a10036084c947932701a21a9446244eb80364bc411d4429860208ea109cb7b0ae6363c5bd8fcf0afa15fc12f82128797006c9788a1a870b0e7c50d42598b7a0f72102c5df27c507f603f851d0be907ae03e85f50bfa07f20cbc49b056503c638780a3a01207244a0408f94a205a200dc4ff09f600540478111023601ac03480b7047a006c460800511f21994078823326061dec9808529014613ec83786c9127a179c08b811b09de065c28a87270d121af448082a326962f5c0f58c95039226c20f5d00b225a12bc89240a3802a304c6078bdd175a304455e8c0d0dde0e1430d87630d2a11dc4398c01101e21a40514197866613ec08b811b28460f042e2844f271613c44f6864f0cf2065c60d83cb1811065e0cb84771576300c60586571809065e6128c191586195c60f40f189de023c27d801b002a1b240358069016e230447c8503047608f4088866520de24f42f38117023608143ca80f1031e065c28a868913961934157933f03d6096422a4197a846065c14983430d6503c600a86c90bce4e2c9f08c8901e10816277808f09f6006c00a86c900d601a405b88c111f2140c11d823d02221994837893d0bce045c08d8429031e081428a8689055e521c275865911be09aa102c08f047a02dc49e80690036230403581110cca08ec214818f11f2045c08d9287040a065c2bb826905a910a600a86c90bce4e2c9f08c8911ee03c6078842903d5140e609957b16662fa455e95531819006e047823d016e044408d806b00d2006c0c988f90cca140c11993030ef64c049cd86bd0e3e0982281c01b011e0054281806b00d202dc0c9823d127a17340c785b28b9b005404780690bce08f405b893d0036140c44e84fb1b0e5584385938b27c23224467434581e23ee200dc08f047a02dc27d80150bce044408d834504664c0c4de801b09e212364ef889c8037023c08d8345260608f408880b7046626f427d80150bce12342c1857b003624a49c383c513624904340448d868a023c08d9303047a044405b8233137a1dec49e84fb002a179c08b806b00d223e4332889d0b8a12344808ae8891b4c0498180152ae24e2c39384811196123420745c5a8460f04943938b0aee0c5c1be438faa16520a1a2c08f047a02dc088811b00d608ec10a812b0cca0d1416a85cd071e237a1a2c015011e046c0358069016e08ec10a812b11f213ec34c8d8f040a20ec11e81110cca41bc49e811710b20d149c593e101e21c9c7dc837306c10d162f38345031e1712467c0f11f72103a42cc70f04721a742ab82b70566268c3f8483b8bce0e4464a47fd9856227238bc9eb113a07440eb87fc8d33256c33a4205811e01ac03480b70476085409588f9047a24f408b811b002a508c9438577062e25e4065820484bf199412f468ba9424f945e34679980211dc6084579870215e2305d499056d11368c8919b095a462a0cbc2b7055e16a475d40df83c6182a047c01501be54cc05c811d01424b8427f844d011e52942ba81b7283a3ca2047c4ff002a179ca9980df25c2113427f80b9013e027408e808f0d322ab4460408f81720274a99809f089a028408e92eb25c64e4c00a8f29008650740cb8573011e557c16a8aad0d9250b417191a88c63084475f421d80fe10820e3c1a9043a06949a281c68b9f1b4c2f3451d8a3a108a1c0c573119d0ca61c092aa81bf005408c8113047a4bac27d84ff28e202e450d956906020bec1d193010652037ca52822f0afa16142fe897081bf113406f43298d122164345871b0ae618c44b840df94360e7c975801501be16cc36481eb2b16193206fd56914360bec05c809f037e0e8c1cf830127264bac11e8427271616cc33c83290a9a037c2e795548cf3497c00a80b125a619e454d830b2a6a151441d8716854f005405882a692ef01f4a43832112ed1d1e11589948cbb01f41908acb04d110ce481865088130bec9a592af0e92197421983a481bf037c59341f38e8e07cc102c5e70d3a2bc42049167040a1b22578c5e711960d0c8cb48df91be4aba577c9ed010219d21f3c3af02d20f9c47f4973851a37fa364c6c912e52ba61f583f31f6e47dc104914e95cf072489246c98d922bc24bcc375047601d4481c215025509de13b8af912050d5e1ab8bb681e3144c07848c59b0e08c429d94f8889b4e4c9718978889311247e08fe5088e3f7a224c44d2436112492b444d889a112c90a4205840a0d0a12cc2591765110e9a588c508850e3e1c788f3290e13aa556c89d075e1ea61f788fe83cb08ec3d481e491d30e7c11d44eb80fa13aa351c29111d21a8a54dc973285a193a50dc0b9014208ea011c59900451ace35991ea93e308447b649b98b661d044f349738d922cea44ec9f124011a065ed9200854f153446582a6819f286ca5280ce8c9f48dc9139063113a43920f9c0f503e6) (ReplayFast.packedGroup 6 0x1af2254c4a914f646d2254c4a9235e12b48d044a9a4ce12a48cf4231848a08ec3148230872b08f41ca412d825a2d5a29ec0371161149e67b8cf1196a32743ee8cee815f4a9c057407980f208bc08792ee8483006c120446988ce08bc23444c18d9a1302291d20b243e12c482e451da54e04aa281ca9f154105ee0bb817b137913ae1cf8ab689bf30bc0d58c5286570cac84341e983d2127225dc035040237ca221c26d1a9a0a4a219d46703ae1932214c4f7169d04863a7874904c20482208c74905920e32201c97b047d0fbe5de866b178d0a5e324867681c31d94179945c81bb1dc49cb40bb852e461c26f8f97052e461c1fe918300360fcc8bb804107d645ec08d916d216e0fbc88381cd022e40ac2cb84430f821e042d891890c6e176435d86b10f8621e43e39311051200e402a801f1c32385c187820f0b2611148bf88bd0ac644ec04085ed0bde009c43780bb1152038406e814707b50a5e2018ef30852507c14b44038806104414b442f8036547a208c3f108210a5e815842f08663bcca0c917709760a5c8c188d507c245ea219c4290a4e109c1f79107009242dc0e5902b086645fc28e8f968867109c1f79107216e072c2a5442fa0560fbc88390b709d645fc2818ef3039601247cb80b3085e10ca28ec0b3086710cc28e450389d6140c00d85231c921152275c50320560fbc88390b70a7a109c2b38ef3003639248bb85a309d5159e29e842720560fbc88390b703960fd48bb854b889e3e5c8c491850166167410794fa8a7b148c779852787ea326c8bb4523a0560fbc88390b7258245dc2d18f97087e13ae47088270f92110c8b6811b09d5147601c88d10f221e2c0334503a2f60f848bb917b28320fb4779444383923a8a1f7c3ef08863bcc029801b1b0a046c8bb84eb87e2460a221d1310886461c2dd83f522ee13462d385e487df0fbc7cb442987ea45da1f7d16d07de088c89d821508523bcc029918909a201b226fc4011de5110e8c483ef044644ec10a84431f2d134685b803f1f2e40ac1448888888707bc43a88770b2510ce107918887df0fbc219918700361004779940f047608fc17d897a87df10cc8c384431de61ef41f7917a88874e6ca0788e90ae603fc221443388663e5a255c01b047d10ce9ce8ef3085310a43de83ed22f510a68c4821504464c7c89d406d803601b2208c1172305100ea0c917687f32d7429e87c10ace38121e5c07f12790e761ce8f471e420fdc79f439d873a0fe41fd9254873b48742019212870b4984ae643758b4a1b4c19384a0803b222c00e888284f709eca7b903e86871d2441a43278e421c6cae589908607556c4a081cb20110bfe3a2948b00190bd61df83c10ae62cb2153c4db1949027604e8182853f00d417a817e84d31b5c14f426594520194593425f94aa2fda109c363028107c600a801f0c7e169c2dc865b049217ec26f83dd15fa359a0f5c12926dd079610981eb03ca2aea0f5c01b13fe07ac23f8ab883d72af40f58ac30faa13ec55f86950eee157c29484f703e231fc9c58ac1158e12243ae866b0c82171c0b6c6bf11422154407816c8467006c1224213a2622b120f9c81b060507c60f28abb0c4e2b0c0f5c48303d5079623c847703c907ae00d89fe83cb2b0c00a89fe837b1cf419381eb0bf24f620ddc10f0eb500965d18025164d06d658e9126833f42b4132419d8be607c20c7cf4d1eb2080c7a5417f806a068a0b2c0eb01ca0654013878902fd04ee009801900d904ae02780ae81ab05e406a4121859a070208fc6a7131e14da087c5fd03f103467a8893f1ec902e605c84010fb102e691b83ed1e8d02de163865d03050286a5e8bee813b13644c2407da79a2ad43ad406fa8262fca035c5b10375006e11e801b002a01a689885e6803701bc03580690036027408480e500fa05940ab80b725450276050806f00d601a400d819f013a4e0c1b680b704760854095865112d224f44798847003a2bbc05c9423023d02e608f91fd07890276037801b013a1164644409d80de01a400d806b033e028405b80b901a21944443893d108e1c9c3a1809c81a315ec2c6812b0d1a085466e823a817301bc05b8069003601ac0cf81b500de01ac034801b022224f40ad86510a4e08e40ce40a180de043c00d80a1060202dc11d843303050286037806900360454035819f021e046c05b839f0306194429385830af61a941e2809da70e0fa2037c01b013a01bc05087f880df027400d806f014303ac07292eb1f9e23d204fc1bd0475027600d80b92a66027404f80a1276a152c075857b0bd1028600d80b9013a4e4c04f83850955020e11d82fb038101f60ae839d24e101d62b981c680df006c05c838502bd006e11e806f0036005484685e680df006c00a80b1079601a4035807509d60854050812b13f601bc0688c89078a508c21385770dca08cc041810925fa4a8c052825f04da01f49478213082205140c785b30d9252c4498408389d602841e5806900d6006c03a8215025627ec0688c890466508c1e28577003a048407f813b056e048c2918083089e156a09dc01b024203fc0bb86e50aee0054065856103ca07ca068c3cb00d213ac050806b003601d410a812b13f6034408480a5251e084c1f440d189d604ec1e58069014201ac00d8075042a04ac4fd812110860404068413b879601a427580a100d6)) (q (ReplayFast.packedGroup 6 0x2a1c51f8a7f1502287c519875d0d2a175c1ad864b14b203fc9ee80f7112e1afc4b7898714be201c0f18a79025a10141ef40f7950e2a043758389000a215c437938f0c4210141ef8a78816b066c9e0853f0a521f5427d938b08b200140c28479012e0e2404c80b51a5234bc5c78c1502520194043868f0f361e743c387af01f20544653833327b902d604c87d509f613bc89880b51a4634b45c48c0f0d2a1d7403285d70d1e1e7c3cd889b10021afc9e2866d1972261c63d40b5813211e40c293c10a5204a405a8c01170a57240438065266102d6375812901320e240c28235278214a43ea84fb09de1ddc8988005043e3034609894b128e2ccc34a875d00ca175c3258bcf01fe4f7419983df080a4e3c42d885d10c2215c407889b0f421ed43db88a910e61afc36380b5029e03dc95e861d0c3e19a404281750ae10f7e11e87bb195223640c082dd05c1087e31381292b921eb442b938d080a1eec65480590c9e0f7a0cdd38b08b2006c10f846703364c04294853f0e62120c23c8d331a563434094928f080a129c608419b88b2006c39884672716066c2418d32870704a41a78c148337066c1c188ab19ad0e0e233819b11560e0c3828be887070e0c233419b88ce087c213819b0707120c2338d2b18fe11e4686419b9026223c40c880f0f662044898801b000a04a43758533271a54c4ae48405251e11ec3ae848313c2335c686838306a6066c230871510de1a4c48b4467847a006c2c98a8127162a1c8988a850eba2a0c22c8a09043e26ac2e88817251e10149c7885b10c2226c40d84670ef62e9c1708a7f130e25bca04446780362a1c2338a088b27006c63f89aa88cf006c340421f8036119c5418477043d13a61c183891879119e898938b08b2006c24184790e62311c6868d331a620e2463f875d1a5604a429984e908ce21843da859288cf08f48988d31174e349434a877b1a6634ac29986eb02521d74002938d080a186c45988730c2e119c170898718fa0d64992461b9a6634ac29981290f66164eae48c1089d314cc3758129030a11e42c9867906a626dc6c5834f1032204c042880f111e4e34243d2bd0859087e9c584590036282453c8a8718fe1a1454081290dd6087c53f84fb174e04042b086790e922064274880f090d087e00d8a83147e186c1c4938b150e44c4542875d08b22824002869510e222dc437889b1006204410f46819156299210fc01b147e2a0c5439131150a087c4b78679130e297c9e28a328cf322ac2c9409780360c8404b8a3e864308d43ea84fb09de44c422c801b06422c2c6848b851a1e332c53c81850d2a18062eb80e0864308f431493c10a7e1f5427d877722624e2c22c801b102e4a3c6c382e10ac6113c97b8b730ece26fc00683210636046415a854d169e29245de80650c01025e9e0853f0a524e2c22c8acf189631046228b410252189c0328bad2b921eb43d888570f424e3404b868e8cef2aa40438b3884bf2b4c12f81e48c072a1c541860314d919963da884e845f08f411781ba877b15443e2888105121adc26187090ac90a5e3e28881052d068e2d180370346112c3e188790cca1e4a125c93504960ef2332c44b09064ada1bcc3790d95198626a92ce840f081c8e0465d943200545b7450b8a1606e2324d4d30efd18c6786844f1e0d12f625e91e6829718c40a581491f6118c639691e28c33006ca8f861926e912f60a581471fc512de37e84bd096e479a2ded54d080216f2103c207041a24da103d09b040e43121c5d4d907151806280860115be4faa300c20d0a37083c74545019d0618c47674441808217621e3c3c50ae650d2081c4451eda197421384411fbe040c7eb867d078e0044009851a8207109c08184a31fcd040e4368f57007211047ef859d0cba109c14a8103096214040dc889d10be1f1c3e2931111024a7c3009556858301ec053842082070a542cc864909620b0442488410f922234081885e8cbb11145e444478eaa111a259c4b312d904b6377812c82f705e40bd41eb8a5e07aa2aec0ed0ab90c963a983248bfb1db42fe44118eaa104232dc0570fd10af62d282bc82c71c8c0b146518b5227021c5c38b139d111e3ab87e6864b198419241e7888e079a327c5b915f50cee00d8a10866b0cd419d45fd8dea1ca22fac73703f117be47d81e5129a28422f4c5e923520fb477e45e987d6100477c45cd95ca2ac47cf81472071084e1b682128b7b3ac41f98ea8885b17c421685cb0e7e20a424192ac8b27335c2418a6487ab2b9c86e43d18c5a119c1e883d50b724c14947823f07bf0f7c48743e58b9a16f41f285e928e216f42c985e91d6a37449a284fb137e0fb483345e98b7a164c75a83ff20f116f600d85e90b7a3ad22f4c40120fd17362e6905e87cb17a484083e51d6a00547ad9001041e2f2a2f4c5ef20fe0f9475a85e9201a072c80045ef87ca3ad40ec900087cb00542f7805520ce16f41f245ef802a17346c2905e87cb417c2c983e520fd17a62c98eb50bd20854111901921024c7c7ad45ed8b4e4d3a2f4c7bd20ce164c1f68eb48bb3014c03645cd87ea0fcc75a859320fd171636c92ef156d16f62c9907f1c920fac83345b1880608ea2c9c5930ece506482f83f109f641e22c9d41920be0f84833458d84e202ea2bdc17924e627b22b3d49d145d158e6c3853b2b5223122a5c779046a) (ReplayFast.packedGroup 6 0xe6461e92f1023631245a085d7003628fc032839f1e1e2eb4ae7856f00990e6604b82df0df2311c624801b147e06243b28399102a226c16f87d509f6310c34a86fd0d8d025e624845d0df2311c04b823a8dfb175c5a04097803628fc9809303168214a41998bad00ca175c04b8c2f05e206640ef87cf0fa2223c44f94a718964e2c23f8c3e812f2eb4980852926061ddc00d8a3f0e760dbc1b18acf189630e40c280870eba2f143048097187d1be600d92b0892b046c9784093804e125404945278a4e31ba336c66d23711bde10283218ed60c8237ac18f0412083c7f646e3a8a61dfa140c2810dc60f9413e80ba8dc709fc37140b5816a26aa31dc6d921590f466c793870afa0f4475984650c21186630c863a87ab0f545504503887e10f47be43d58a060f52377c6ef0392075c89946198c3207240eb8f7a8ddf43d40e890908c333db40e88f5c886710ccad1423d847a18621e5c23d079506f611e81bc8db308f439b4327847a0c9a153c23d054d0dd611e837485a708f41694385847a0e1200ec23d0039067e11e819e84b308f412c4165847a059236bc23d12ed1b2e11e89f280fb08f403e46c9847a1d1a240c23d0901033e11e80ce82fb08f40be4663847a198a26bc23d09ad1b0e11e89668d7f08f44314237847a08da35ec23d0fc91aee11e89108d6708f43f846b1847a2972353c23d16e90b8611e82e082c708f40b146a5847a2dca34cc23d14ad03ee11e80fa8ca308f43284693847a2aca346c23d12010af611e82bc8d0b08f446b4681847a26fa33dc23d118519e611e867a82b708f40ad45fb847a17ea334c23d0ff505ae11e816a8c4308f44dd461f847a26f226ec23d09b9187611e88048c3708f43924617847a26b2308c23d1279183611e899a8beb08f44d345c5847a25222d5c23d24c1002611e80088b2708f44484587847a502a2b8c23d110514ce11e86d889d308f43d344e5847a1cf2269c23d20dd132e11e8eee896708f4a8e44a7847a572a250c23d2b71124e11e9374891f08f497e4487847a211a23dc23d258911de11e930e88d308f49d24051847a014222bc23d25dd104611e9296821708f408540c3847a030a1a6c23d0eb5060e11e818286130894a7642fd8456563a16ec23d13110b1e3bb853f0abd027611e809c853b4aa4250422f85160f920ddc08f17ed01be22b806e836f132c1b94195847a4a344e8893a816f08f42e24079847a031c14e8411016e1b6c03c81bb09ca4bbc52e8195058e0b7203cc0b7044e01e20cac23d0db60a749778a5d0dee08f414e80c7082212cc52e834d00f902de14e80c7082202dc14e846907460c2205bc23d058e02dc39b9361044a08bc31f81b680f308f414e8195047601e417e801b090231e411f446996ca12cc31e85de88cf091c9f84461830a061c00d8a60885f32242d54405890611dc53543a983ca28e40448bfc86ef0104217424b902e08ea0f8c817112611a2090c627102e26d2001c405209a0f7c8208f51000650647534003847a10148268063209e3fcc0018b5d06ee0754816861107be410409090430fee4d4c13781c31b0e1b740f88b1a824302cc7f9904f00062d740ea902d00c60ddc95d820f006a0f7c8208405209a169c12590110242242c82241218b760484658424b80960ea4059904f088a3fcc0018b5d03aa40b495d826d00c60ddc10780350be622b498f824b06160854475901c824308f42dd8223265a36f409082c50df2153498792dc80071f1c3cb904f10d640447f9820f0b3a00d45a39045088a02cc001860d0f7e21041ef9041080a41342d383ff20920fb482185b91962190c98b8405209a0f7c8209411282a133c823848f092614bc64d844f2095105e02f87a4880b10142008ea6880b0f7c820801b1c920fac82143df87ea3a9c1f9904d07c2410c3b383f109f641221c1c203285d06ee11e87a50446005c09081ba864308f42c3426f8b4e3fe210fc01b25150846115939482f73d447b282891f3105d611e8223135e08ec1d0817b156505be0b7817521aa083c8f641758416084487c416f9ee23fa41068fb4825b08f42fa40f7850609bc1428fee816b11e42418d0c810b006c9c5913103364f04294853f016a03dc0428cdb1a6a2a1c69787650705021607b80b503361f5427d84ef22624e2c22c801b010a0c8423c8174810b03dc05a819b278214fc29487d509f613bc00d9131010a2a046228d2319aa34b404c86950ec222ac40a881910a61e8c607834f0d1e05bc1f684d2810b03dc05a819b278214a43ea84fb0eee44c49c5845900362434096808507be087c5f440858ec206143758129115626dc9de834f1032204c042880f111e11e4243938e825b1bac2748005150a28fc53f8a3314ca1d7434a8187115626dc9de88191022082440787df10de4e3c6cf8617080a29e4096864087bf11e46654175950a29fc50f8a650eb21a542eb8b4882a3189c096c64f195103de05a819b003611645048479064208ea05ac19b278214fc29487d509f613bc3bb91312716116400d8235016a2c5c5048acf16322c445898aa703ca1d7423c86950bae2c2c3258ae301fe4f7419983df080a105c2278893192603dc42d88611136202c35f8ad9130e1f6c57640f7847a4e3409289bf011d02d60cd8235278214fc29487d509f613bc3bb91312716116400d80b5150a)))) (q (q (q (ReplayFast.packedGroup 6 0x1684149828104da17cc03881e30c2621dc43e8875104a06741d3830b25a21c3a0f1c26d0e0619c42ff843702860c2c1be41c1a76a507c0064037838217d4627829a806300dc018803d1d05077e19083f517a106d600a801f049d06b69f681b48137107c00a8a05013611e457f409b883e12940d68aa308b22c0c34a8015140a0d6c57a81e500ca175c04d8b0103be4cac56b866f0332195436241df883e1f5458084a5035a2a8c22c8b030d2a0054502835b15ea4c040f28235159a01942eb877701362c242a7875d29760e6432588a315c21f4c9ee82fb11b6077c259934b0332322408b8ad705461c3a0d6c459160612942798b00813706b4570809b083d06b625282eb1545026e2178af50ef20b7c22c84a50d5e026c07f897b255e4d2c551823503ca1d541788acd15ae0bdc0d682a105462bac09a939903c63224580868520120724abb409b88b206a42178af50ef212945818695154608d41788acd15ae4cac17b8b0915d61d74376809b15fe4f041cc854e885f10bc25244b3834a37c4006401d8a2e0072252d131160d12866c38120815711ac0558588890f091c422445989f61f5420f442f85e62a8a20fcb050036120c5024409ab3e46e21e6c49b123a4b4a1e5c1d121250e6646c85110a261a4a0cfd28f0ac602040cf9327063601721c5c01716c10d9674c8e83041a3a2a19aca0d153222e45484321a3f20fb4790422f851208ba135c44b1241058e96d811b002a1b4c2d2811709224aa409d829d0c4a16dc1c0883d02c61b9c13582ae84c30c84344424d8b3e5602121c62f047d090695983cc842f098496f41f7803629ba0e3c22729b100160028dfc836b00143dc41958b5607120bec39f0ee905962d284a70491058600592c282bf11ec2f2415d8e061a2204ec50f0139056e27c87730d3d01ee03d83ca82b3140c0da415780364a9a09ac1f7071613942be858501fe278a099c5a5259904c637b8688825f000c252869a815312dc001409f87ba119424340838b3608ca005c00b026616bc0978459191202a427f9379026a04c404f84590b5e04bc64481350c9a4de427f81310d12046c054800b09f6020c0ab862b0c22568c329891f0d6e52844b985850772351c6a08497091241520abc459049a04ba041c4590b5e04bc64481350c9a020c27f838e826b16bc0419550825f020c2d784ff0bce002c09781338a8652ba098c8e7010608ca097c4590b5e13ec05481059e520aac072cdef0781038634a818901c1027e34486732029020e04189f908b216bc27f80a927824a643bb80e50106002c9bc8c9b053a573c20e8105013e046c088938102b63ee415b867305da0cd48cd409f8b5e13fcae7863d08b2326c3bb801b013e08c4006811309d24e044e3409f8b5e13fc9bc829d08b2326c005801b003e16ec4f4818302b604740978131032a011404f8026820b4a6422c85af09fe02a43bb80e52b9e107427d863d0d4e4de414e8c9b0106002c00d810504520894099813506060f9c300413582363ee40478bf717fa2f94179870e826713fcae7841d1f72023c59741058476020e3bb9299015216bc27f8459010603963138ca925ee11b4ae7891e810716bc9bc84ff0eee4df434482352532002c27d84590036007c08281330c7a020c0728135027610bc24c865e826b16bc00582350eee4df49bc84ff09f64a640828133010618f422c80a9026a23a40af84d3055504d600693b51386134c92e40838c4a275404181c6826708d432095cf25521c041a689050d5a154c9cd80e4820b002c1b240e58036154c28e8408815316bc27d93790152150c2ab80e5020a1a0430b862d1c9a16bc22c84fb0152155c9bc85431b0e039447b84aa820b16bc05484fb1b0e150c22c93790aae039447b800b09fe006c0bc81330d1a01540828eb302fa118c2ba855312364d7a082c00b02ee16bc054855709f64de42a181330d1a015408e82df08b2003c1e08d8701ca23dc0bc86bf09fe1eec7dc82410aa6162c9be9315081e145429340e587320f5c2508133261102a62d784fb08b202a40728745193e0f041df8179026204d40078575084627b2054c00b0b5e13ec22c80a900aa4e1c6c7857d0af60582072d3c1001616bc27d84ff26f211640b38161295e127c0bc84d301ca085c11c40eb88fe039600d88368153002c91f811c801716bc27d84ff09de4de422c801b01da045c08c80eb1be21a240548159026604c40ab8135260603946c3855f093e1d243398335020a23b400540e58b5e04640548157260604cc0ac84591be2045c07684ff26f2127c25940a988b216bc6f880eb01ca046408b80ed09f613fc9bc801b003e0afc05380a90a8605742ab93030732090c20f858f02ca01ec9838fb909671a24339833512bd107e1cc8689002e16ac20f800d1f7219cc425895f235a12cc94082831071090e2d7811901520394075801b003e0afc05384591be24de427f80ed022e0574981854327761a247dc867305da46b2054c01b0b5e039407582bf01524c049e082428c032fdc23f8a3288af115cae745af80361f542d7456f931a067a1ccc59307b1025e04b801b147e120c3ea8c46812f13fc00d8a3f012e11e4620435b8312180204bc09709de1f5400d8243012e13bc97840978df2311c04b801b147e2eb423f8c3f27be4e2c567835b1895025e04b86f9188e) (ReplayFast.packedGroup 6 0x29e31e8164806300c41ae8ec100563d9a03fc0a7004e01fc23540e988563d9a06cd40300ff01fc0c140bf880a33a423c8a72815318a4313949a812b1d943b18bee80db1d84419899880d71a2c04a404f8f7a16fc236403b8e82088c11d803b03b60b2c16682c507461b640de8b1e807708ec08a801b0805001e00d8007023600ec02083c1284601ac054804e80d70104003811b00760f04a11823d025e013e3ea819a800f010494385732846506402786e500da001c8e483eb23d1001e02092870ae6013ca0c94230dca01b41e08007089e506403590d107d6431a036c3c715ba4e1a035d41928461b9401d829300da01ac7d8830f239d01b67cc830f231d01ae02083c10d5e109c943859103ae18dc1f583f900d63ea2003c03b0006508c14982b72832013c3708041250e15d42b987690b221abc03680bf23c6465400390ce817f1c242618c80800f00ec00180392832508c02092870b22013c357806d056e0a4c0eb881d077a02fc3df91d513a6446c1e6800722e101b68f6919b23d643542a881d70f821e044e994492241013ea11941900760adc149850500820f0403689d302aa013a036c16f06c21adc4aa404f856e0a4c0018427177a4e2c1f78bc71f6a47b486a804f033a07948e8844f02cd013e06c8539084e47b425e91eb21aa113c2e485d1034247442b689388077508ca0c804f0036045c08a86b50dca045408b89d302aa2aac5118b3b010e00ec483404fa84601049438577283201b40278115022e03b42ae86b50dca1fba065c11b02a901aea118fb5078e3eac03580bf852e24b2035c117000500ee035813328323e9c0748f65007a168c00d813b1f32045c088800302f6056c7da84c5017e13fc9548b4f039200ec7bb8f930b76196c065818b864a11da05fc5e70bc61abc12a80be82b7058c2e740e98266045c08882b701d2058c2f341339f5a50641f88fa6817f02fc7d5406b87fa3ec2003c7eb0f960aec0e88eaf000e01aa098c00322ce0a2413990aa81eb2554045895721e9022e10689f080b313546c9850f282a016415f405b841e09aa023c1cf03aa0b7c0ed805b011603d413880471de103d6788851b026218cc07a41319e0616ec09983f11e15022e0ea81cf05be076c02d8f1305163c4404586330a3603d6781843d007a2ec44b584171dc9022e0458f031e22178c2f3851b1e223c4c07a84ad1e12056c99c40f586be1f1c41283a71d15022e7898f03000613147888f03087a36cc026841712d5016e64d805b0b760b7c2488ab680b73c4c1458e8b0b763c44213820f25761f0c43c805b1e1a113c1878f0680b7169c94481b0808f16ec2d280f50cb2092402381310c46532a023c047054a000c01c826d0b76169407a8659049217ac788805b0c6601dc5d581f5009901de2228e8a80b7167401c85a501ea19641248707026619e42088f0b12261bec0d380d30f8e19fc7844047854a000c01c826d0b76169407a86590492062c3aa8623038617e410885f71e2204cc02d8ee51226011c4ac8f070b3a126c03b81a728423c22044c08901160792100c68929420f920c9c287050a0f920c7c5d717f904c62dd8193057a04c2075c53302bd02d637a818f1ffe080480b409d9912326c01184a307820aac1df80b9002615dc5869333093a136404e95d92b7617f405a80eb0cd60a7c23f847d15290a7e4a782038906340a075c0eb0c0502d605a894f0906341205ac47f08fa2a5a04ec0132666136424e95bb0bfa027405a92ed0cd611d454b847d14ed0276009849d13ee53b404e93c083b30d3418c84ca839b3ccc22f8f2c8047326c0e680231912270c79c8401249d073626a82f480e3080c5d840238782003c1df857307ba13542bb8df11912497c64d89c309460a7c03882e7004501c6009807103b218dc0e68e931d5a141c76d820f088a0eec5d88ee880e3040c7eb90711e6e4944059829503961e3c89680710776456a173c9c3193632241e0800f077e15cc1ee84d5053e136c3a2845d002216446f8925f05ce040c7eb8f37041e2514216915b2476224c11386bc85cf11742008e93041e10b479784630d790a7e763840121d5008e14f8fd720e2492479b9251041e02cc14a8022853f100431b8e931e6a3cec107844512550a6e145858c81970b44065424f939227bc127426fa8f211e46034105820a3ca415583c1077e19f428780130aee528a12ac4fd2665093e5118a6705ce296a0f7c4551f72026a0cec59d041e0a7a05bd2b70e2207ba030cf4f033a40ec05b8ea500c240bc1bb83eb2061067605b8ea500c2506481740b7a07a3fc4107859d033a40cc2228061205e100481d85a7016600ac127900f11264c9c10a80b70446400c0e58001165e113c2e640b79246018c0ba9003063a01240e58255016e16b42f2424fa07a3fc42ce844500c240bc200903b0b4e02cc43587930f32072c43f9003256e18cc188419da07a3fc42228401207602cc0158061205e167410783b30e7e18cc22f826f206101867a7806107ea3a92030d03d07e640ec21f83b71fe2083c030819d1b660f841f8870f2062235481b406187e640ec1f083f12062018481b41e3803605d411185b0833b40bc1f28ff10b420a4c140826d041e112c0ce900f062a2394993870f20660e9c03985f1104214f443c81430c261c0c221419da05e112c7f8820f07ca)) (q (ReplayFast.packedGroup 6 0x1202074c7bd0241037e00a801f0d9e114a06ad2cf032d031e3af820f135102ee0c1846903d102be1eb83d90afe374a050c0c7001603ca04ac0951832006c51b8c11001644c40f28c230d2a13cc06a8c250eba02ec1378c7f183e1bac32b830d06920ccc05780a08177006c05d8a3681ab006c51b938b017711fc5fd40af93022f0a04acc11174e02548988c22812b2fbc00d8a37001607940c280d3184a028429c88ab0cd6205440c8811102601b43f987b31002223c60f80af012a2f0c1bf80db05de121c14c409597de034c00581e5184a22ac40c87b310222004409888f015e025416f82e9017502565f7809501a6002c0f28c251156204c447801b146e061429c80a10cd61c4c39c84f72885034e27d81448177525c5e940af83ca309429c8bef0ec202840c38bdf06f61bb44ec834118621c4c06b84671785028e02280d481130a0405d828b03ad01d60c982b880a3067c40b4037846a005498183330ef600dc0288075283218f4978811702c6238c00584ff0276573c3b386850312187404483c90bde4e2c163808f17b102260478b3280eb4bc401b95d900a208d400a930306661dec00584fb09fe045c08892a71b1e062409586110c3e4c04320862309ce04bc03a938b058e14ac0579423087653ac05d8b5916a62d3c32b8b5080eb00549538c8912a23ee42468b2e80a31dec2af8037002a007c11a93030ef601441b1836700ea50649ce863d25e2045c0b184c109f604ecae792a90c3a1d9c34280a3011e01ac3298085037501d6981805106ce0d8c01b82350ef64bc4320862305fa187427f87170d1201ac0d84051801600dc11a801526061dec028938b0a821c9c38f836f00ea02240d8861904be4bc408b8c8903a1022600a913108ee4bc427d811102764aa414189dc80a3002c01b8235002a4c0c3bd837d00a214fc0449419273a18f489892f10d4a045c15984fb026a04ec954840b07a2028c0dd815928ce0724ad140a381462f52044c01500a214fc01b877b19121904aec843305fa071c38b856680a3002c981837d01120144057c177006e1dec97881170a9e1904aec862309ce2e9422a9423078a15dc18b408980160224981837d006e5064978811702c6153c15980d301e20212028c03700a208d400a92f12bb202bc3084037801600da03ac67b042d00de98184eb09fe037c03a938b058e00dc00682872abe169c954941f26d220f414e80130c1601ac17186d0806f4c0c01b8363011319ec2a5407581be08d403a800d011200da03ac0751936557a044c235260613ac27f8363026a0dbc06f800d13060f9c0448553268a17d2044c4ff09f6005400f82ad01de039c044862712fd022600681a9002a02244cb80e906f102261d485670112289c51a8a2d1476088451840e9932e138cae792a901d211bc10e933903aa3ee41d88bf681bf4c0c27584ff046a00540768363026a037c2a982a1133a4d2c35489830d860b1c6f883e7142211fc59740df846a4c0c27584ff01da0d8c1b7818909f613bc00a8633066605ec07580df013611fc4fe40df81be287c04b8b8f16da10e45be40df8bde14d406f866b144a2d0c5b38b9716e206141c4809901f2049c0d640eba6060ccc27584ef09f613fc0c480ed06de0d8c0bd8235026a1dec16382e10cc6003455680eb2b9e4aa438040df8bde14d41498a13144a037c32e4293852611fc5c14293830a1d7416b847f16d505ee00a81e514222ccc59e8b2b17ae061429c875d0cd60b1c2f782d681db4c0c27584ff046a00dc00680ed0aa605ec17181e5164e2ccc06d806082f74c0c2758037001a13fc14993530b4e03ac0bd88ff07da0eba149c235260613ac01b800d01da154c9da934509fe062400a95d909ba24641498a1708f22d7a149c2e50bd104be4fe8479154903b600a86cb283e57640764037a60608d43bd80370aa603fc9619563025e085a143c00d2abe169c075817b10110a163be801b0a524f04122427d813208d4592427584fa3bc2099c29b02661d7c13a88c685074db4957427b97c21b9a045c08b2a7909ae2ce838280df275c037423d8e9e08f20fec22305a5064e0c9827a839f17ec0fe40cd819a073a134c00f0715095e0bc86d68153005405442558036007a0d9c6ef036509262d28326847b1d24153421189ae0b72106c25705a907460e884c507a907661c682d103b1075e13a828d1fdd06c620481b103ae0f2a0e8c061041a075c0e88fea841b3ff40e4900a81770f9405d82730501082e24c870e839f13844cf95be83874e1c6c3800c837b337c4f541b7873e04ce464829b02663dc201bc547006d06c64fa90f6811b022451c808d141906260c48b81036211f45ce41b1837a06260c4877b03624e1455541b1828606c40db8b9c836306249c58ba116764c0429f8b9b0e0a06c20c4c23303862aac9bc8ba127be2e045bc80151446062459d860906a214c494c8b9a8387050c0db81bd9702005423f8a22836f2aac5c68015144606dc163938b0faa2e6c5d084fb02522e549b888610f6a572459d41b78a5e0b1c5cd41b18036288a03acdf100ea0efa0d3c7d5002a02720d0c1b705d906761cf89b281d7169c3bb863d01d5066e1b28501041e082c788417ba54a42b20b7c5a904d10596144828307bd05560c38189140104ce13a8f60825f1d3c4d282d905421ac2076d4ed0d75) (ReplayFast.packedGroup 6 0x4abc7dc912300ea0ad45a58c51148a141462f869706b5029e3ea938b1936005408d80b9271618f400f816b2b9e1dac06480cf0fae101c053896b001e038c7dc800b066d029e05c80cf080e1dac3eb811b023216e49bc8135014e5042067c0c9002a046c05c938b0c7a007c0b595cf01521dac30d81190b6e17f409a80cf2b9e04d435389dd05f20b2462680d11f72038e759891f09d103465a5830300ad033e11e8eb32a8503263b5855e817318f400a801f02d6573c3b582490abd00860109376815f0dac20340a98afe16142bb85c52551029e00c8698813f006c541808508fe015a04cc4d5015d007694d82cd003a1b2204bc05504b101ae381820080c718fc0534057803629b402b8cc1090633cc02ec00f006d015e1c9823b003629b423c8ce5251e205c05682450eee18a402b927b1b0e041c35581cf0305015e1c9823b003629b423c8ce5251e205c05682450eee18a411888f7264e04fc02e92d4809b08a44798194804b164c04f400f805208d41cf877906020bec035804d0b8e003c02b80250c82467431193d929b100960078025073e32fc0ff400f809a0094035800f046a0e7c3bc811b02264efc2e386410c4604b4071405780361b7c469813b273d01360358057012e13bc031802500d6003c11a839f060e09dc189815b2b9e1bc4089812d0099025e3bc856080c700940358667046a0c0417d830705be006c2828063142a2d1459f8099012e228421486c4812f006c50a800b153a21543d1868f07fe0fb45d393af16a1018e18383010a0a00940358667001e08d41cf82fb05be006c04b80630d8a13dc524406385f6006c1808a41046a28f40d583070a0a1a5c012806b073e1de416f889711461f7c3fa87d326d64fdc16181dd148e292c0b980630c4e086c13081e1046e249204bc5050cce0194054809703ba1f4444f86c10d2e02e204bc0a90a0a199c0d480c902ba025a064c065013206ac05c88a10f461a3c0058ad08173006ca0486c10d8a315434884ef280a547c64540a98a0a199c3ae80a90352025c0d58c572716002c1c084df0946314405c8ad0812f30cc9c5800b0702025c2518c2d159202e69bb83b9065902a639a806503ba1f343e887df113e229c36284f7012d00960358667046a0c0417d830705be006c0548505164e28a45d18025176a09942eb81dd0d2e1f343e887df113e229c39a86c081531de42b0806b00ae0c04007839f0ef20bec18384fb288e4efc1c0844727164ddc13b80b90abe1c6c2a095d91f72566c1a64057846a0c0417d830700361b7c46980a929360984aec404f837e015c027406b892a01ac0678301001e0e7c17d8307003603244dc95d91231033e11a839f060e573c2d987d5022604b2064c2350ef2153406480d12b9e4aa42d98323019d034611a87790a9a13b44f382350ef21534276812725a6002c00d89fd01a203ac9c583c1154e17bc1cb85bc81a3002c00d80d111f61b8c42888ec824f006c1aa81270006034406d8a7080d7002c1808235073e1de417d830705be006c0f2812b025e153412380c909da10d4035812706762ca413e8b37030a04a419f8b35026b13eca024127aaaa15143518291028e0cac0e98e9c80d70e7c18082fb001e153418392a9024e099c5d38019282201ac9b481de825f1414593802504ca175c9a1932d269104ae3bc8f84801f1de47c2800e8173063c597400f801e00a608c87d4801f003c18382fb06021de41cf8013008a006c01481350c4e41f411a812f025616cc0a186df0c9201ac05c41438a9a128c9c5858a826b0e34328854c825f004c008889903f20e349f3854c8053011411a800f037e00443bc86330a0a00a409785b311321902097cb27004a09942eb8edc8053003c0df80290022573c64d81f9084e16cc01282651dbe3b4c5d88eb682574aa49f189a0824f1de42a6876f0191013610383f5009904060a895d881e706dc93740eb976e0d5c19e40c981d6161a05dc0bb00162aa205dc0bb16de049c89881891716006c51080c916ee1d940798b990a5e0d3c59c40f3a26203240c48b7701762dbc00d8a21171609445cf8539070e07cc45a40bb81762e4c89881890d2a2e2c279801b144206140798b550cde03245bb834b05de0862079c1f7173e02ec5c9913103121a545c584f301922ddc452835305be2d8c32b80ff15ee08345cc874f0b8604fc11640bba26203245bb84fb02020c140c4812b05be0bbc5b188e316aa03cc12d86ab035e4a6c13480ef11de02ea095c01b144206140648b7701a62e7c5c585390cd60d4c129873909ee0862064c09501920ccc1aa898116a903265c591310312050c00d8a210cee02540c2812b173e1d7429c866b01920b5c5cc8b6f130e2d5434480db0e322dfc29f8fe282572e2c89881890286006c510867727162dfc97884ef050a0ee49958b550cde036c0a98665099903e65428a6505e6287a079c4fb191d03c6239848317610376078801b048a0374078824a81bb3ca41f4880d0036046c64a80f101e6124c30894ed06120374114808f255e23f2079c3e909fe03e479483e901e2046c64a811101e6139c72640f99e52203400d92a708aa12d43bb85fa81e703b41b940f181e603c464a40f387d2046c79440f181e20b7c01b40f1803608fc40b80f1011e254c41680be81e351e404a40ed868a127a075c2630152))) (q (q (ReplayFast.packedGroup 6 0x51bc0018e8b0b4600e440f8827104221d43cc887900f23b9425d80b1016d00e600380151e063c4421e80351dea007c7898e8b07e20e9c4b58f0b095a23347844035800e016c02380151e06001c14586a1097212fc25684c512d63c2c7868f0900b2000a019c0591e110056788800700c63c4c00a80070b4e0f0c745820f00c63c4c001885f052a01843e340159d16083c222859d006a001c00a800310be0a543e38b47006618c200ad41f000f001c021819b002a00e2021c0012aaa0eec1f58f04802b005450884792bb22cc200ac01500730004788863703360252003d54b1e223b940008637122617cc03b804303b601cc08c80070072000a039c00107fa3c2a021c0010b2e18dc307887f0f9201ca003c00700863c4c08c816f04ea000a021c26d000e0a5413f800300863bc2039c5971d3605fc745406180063a2c222830f1e0e00cc786844f193500ce0cd8e8b029200cc261805b80c63c4a025c75f018e149201dd5cf024e1092016c02d219a001c1ff8ebe805b3d940168001000e100475f402d993601d486a941f000e3afc869802d089e1ae486781670c0e1cbc384802f8036283a016c07521aa434c2cc941f0006169c0038ebf0056432401783ab00e617c4865802d0bca17b49a985ad210e422c0c68d9a805b01d486a86af0dba00b485c402fa1a643242f88f65005e172c22e8099081900be01d8f65219201cc015882f106220ac01780bd2156126c26a83ed218d00ee024804b210e1484863402fa1920eac3c1818d032215ac84390ab0a42126c86384cf12860f3a000c001000e2424017811b232d00be01d8001005e059c07a91e9000e46fc7d890d102ca018201dc001000e46fc7d8843f00b6026c86891e901ea00ec001814b011601861878061239d022e0008007237e3ec421f803b00b6026c00180db00ad01860008007237e3ec421f90d112120374017811b000604c48cb828923d636cc25791d709aa1f8a02dc001000e46fc7d8843f007604c48f5800321a200f48f480f508b611540f2890901ba0154030805b095e036c8eb80f10cc2135449980cd2296004c09b4061819613ec6c3403b800200be003812c800347a401d95552a963c3c868859d005e3ec40458103016600045ae8b47239d00eeaa5803b00360e6c04e8961084e01843fb80bb1f62022c24180008077552c8f48f0f020604ec01d85f1239e23747d8808b2aaa02cc000403ba3d2040c09d80910c6603d48688f0f005e23c45d59555007609da09dd1e90c664344787914b0b0217cc03088f0812303d48f481030c663c3c8688091239e3ec405980012aaa23748a5886b27a209aa048d0d123d218cc78785f111e2076caaa92e712c5000686891e90b3a006c0488a1d0002113c9f741318006434407a946e812343448f4859d01ea3ec42228091229625140d18f0f000e46fa048c13b044604c4003809082773ec486891e90b3a03d488e8131000e3c3c059870c826346fc1fa8f0f025b045c48440f984822252030d54b1e1e55548f480610f7a0eec10a914b263e3ec2030c00712c101068988131008203e400a812f255204ec3ea811709f601d40309333025a46c402b413180821ddc00a8131254e0b1c4338131002a1f5427d9131254e010401b95cf0ece092c295413181f2010401b913100161f541768373022e13ec27880dd00c600843d5404180824a1c2d3812f8eee00dc2cd40f9884e322421380370eee00543ea812f25ee01d4953913109f6157cae783d10202568c32994670242108c0ac854108fe07244c980f8825f109c3bb8fb9093e01ec210866910f625442ba86cd02bd04b6163808511c6082a032ca2f00ca2cba095c6ed07b504a61068698824f04842f3412399ce48cc1fd8caa812f0d3426d80968223132402b40f7826203dc030828f04f242a2083c01b0925013e40b804e81d71b7436d856081bf48a483284b12471034635b818880fb1c0403e831d056902862e885d50311010e02180a0819f196c24740c9801e4c5205cc77101be4bda054c2b12181029e1448271205101c600d813a80c744c42f38021053900e601c8070803f1b5400f801b0bbe249c9f1401f8042006c00f86d50b4a272ca1f80630bc1023e15f80e7028101d636985e709221b4c2da85832b9e15fc1ba863f0abd008603a85bb011e005400f802126ee188c05c408f80ea16ec898865b13d24e2c0c1876b00ea4d3c2d3863d2b9e005405386e70ede101c13d831b0d223acc3fb8fb9011e15845178bfd165e2f94277835a814f1dac03a934f0b4e18f4ae78015138e029ca4580ed011e159a053c0e902424a3c33a8d870d56073a03ad1310faa005405380cf0b4e003409d863d00ea03243b580a90bfa15c2054c0a7019e169c00681170c7a01d4064938b0152127c11c80568153029c06785a7001a044408b84ef0c7a005400f80a900ea0324ae7938b02764a9c30d869101a202bc1b7812317ea07ec11d808f253a3ee45f28a2f17fa0d6c59740d18c7a01d405380cf0b4e003408b80150192573c9c592a70bfa00dc2118fb905da1c3c02b40cf80ea1dac0af871f0abd03263b585a501721c740af4075814e005400f863d00ea02e4ae7938b0492576c0b184a3001902e600a801f0de6104203ad38b036a573c1a1876b0e561f5c05380150faa13bc64d800d254e04ec08b842312f6) (ReplayFast.packedGroup 6 0x18f400e8027083a4eec22b4027a53217f40ce401d803200942d988e90c7a18fc40b8675015a158c35581cf09d2006401285b30c7a23a429d86750c7e205c00e85628033009400f805b0c2a1f849938893037211942dc813f015e08d426892a9005a042c0dc86ff0c2a02bc0408045006a00641e98093004e142c94d825d0271006665f83dd075a0064088402d827e13a2012c05b156e004401280810c2a1f849938893004616e40068045038600b41da92aa804b009455b8011006e08ec0d28674804b0ebc0128a8a80b7033c3ea4055894e07b2001c331065e01bc0014051a93a016c23880bc80533b341078e96802f03fc003811c801302949818009006e1dec028804e8013238c003c009000e37c47dc4009800a046402091310ab637c422887ff0b72573c7598008800f001408c8041000e005c4428df10ffd005e89880170ce6005c8988007000a04640208df10d12179c1ce4017800a04640a240078052001602092e1000e37c40068d87000a058479495cd002249d2003c00502c237c4898804125c2001c02a801700ca11f423f866f00ed015602a8017802e08142bc4055806219bc10180a6806302642418c70802f212ca0881de800b0104970800b01de039c2d784ff021a005c2ab8055000a054c2fb857d0b0a17ec32086ad009e15f42fb81430832361c094400580aa005c02092e1000a57640128032800b37c47dc85af002e155c0868df100824b840278031251e00145e640558b5e13fc00885e680630254241805a802f16bc27f80172782179a00bc0310b5e13fc6f8804125c2005c156807f093e015c08f8d87001a103a00bc0170afa15cc02a85af021a13fc6f8804125c2002c4c080dd1b0e17041f1839106d20684a48813a802f00c42d784ff1be201040058017055a023c4cb811f02b5023e9708d870386557c0c480bb0ba201fe29b844900ad005e6f880411e52260401880550b5e043427f80e701de37c402092e1001603ec6c383dd02f2005c03f808f041a127c1b9407fa802127c19b954a806316bc08684ff01ce03bc6f8804125c2002c99c857f0aee179432192cf093209b42fe80311e52126407d8d8703861464aaf8431081e2e0c04d80570a721552018c0311b0e557c0c44031806214244b2899702461ccc384820f0ea101562d784ff1be201049708055267215fc2bb85e5091501562d78df10672015c005809b008212a403a82ad10ca015465691a080ab05344ae4041807e041c08b8561018a0454084803f0e9601040a1805500fd0106020804e819f046c02040bf834e0032035c23300162b5405f8c6b0206033c63095d90faa44c49e080112552018c27d850508fe31940808c6318be104c2278e0100d6319c1e481470cad033e23c8102817f040c9c5847f18bd0236046816881730d1c09540af8c4e02e2012c04105fd00260128008814b00dc255408d816a1314025405f85ba058c342404f82ca02fa026d1310d1100ee046809b17fa021c053402da4f6013a010c02d2189004e7dc8e01093d004608b941f0232043400685bb0022236409080e9015a070c02f927b014a1aac9558149031500468988117283e046400685bb021a002c06b80750022039c07783712b9e4aa4a4582bf024a004c076821d01364f0427d803708c214a499c8021007616542fe8337029e1ebc40981df0ad204dc455847919d900ee005808f015e153a010c13d0041004e22a80d9096900468988117283e046400685bb001601d496181c525be3f5411a804d00260ca409f8d93002203b4176805709520086010854e8023002c9618fd5022e507c08c800d0b76033c96f804d002604fc008913100761152009d41f022e046400685bb0016033c96192df009a004c008816b08aa24bc22d416b8232045ca0f800d0b76002c96192df009a045ca0f8119001a16ec00592c325be08d40678013002244c403a814101da0bb402b8337278217f4287837f0899033e2dd80ce82a73acc0a982be813b42541048f6080cb11fc23e809c8037006c0324167803631da0b2c01b1315028e12a80a282ab006c0aa408d8036023203fc25500fd058e00d949a82bf006c19a415d8036090a049c2550125056e00d825e82b3006c2f7415384aa0b0205fc01b017d052e00d823082930954154414384aa25fa09dc01b049d04de00d894e81f7095407d41318036280a096c2550bb9049e12a8394821f006c52441058036294a081c01b148503f600d8a4a804f095401340f9803628ca078c01b1475033600d8a388197006c51540c7803628b205ec01b146102de00d8a7c8163006c53140a980362a32053c01b14e9027600d8a4e8133006c522409180362802045c01b153101e600d8a0a80ef006c54a40738036299a030c01b140d016e00d8a2e80b3006c5474047803629a2021c01b152500f600d8a4c8073006c548403581fa240c11d4033820a1434155401592ea029c0544007810a027c23e8056800b1b6464281f1021e0602001cebf1ada001c2e380151e0600f4788843d006a3bd400f8f1300663c3425f824d0e12208c07c88811dca22ec778807900060a5445f85650ada191432381e70c7218d41f880048067001c00a8f031e2210f401a8ef5003e3c4c0cd946f000600e4778827f1b6612e4256896b00663c2a01cc007002a3c0c788843d006a3bd400f8f130336)) (q (ReplayFast.packedGroup 6 0x4c0c006800f000e1abc017889d044a030c11383a1156e0844005810d000a0afc36c863b06360504993851e801b000c00786af001a1a24006800326060e8400780070d5e00bc1b1801d002622741138054801b4c0c1d0800f000e1abc017800d002a006c00c8363003a22741128227251a1aca00ec00f000e1abc017815711c622742b780091085006e1178060802724541fa8012802b003c00386af005e2aba003c6af000d002611281170c2205dc00a811b0012007c12b82db0e920e94008401580161884856811b044e0894004801100e20e843088117012e0c6c0a08045264e010c00184fb0a3e03541be400fa262003c008401380523d12007c00f002a0e7c005801302360c040c48907003203d41fb819900720d540104013801e0e7c00a80090312004c4f29554801f002c0018189005e00240d98619003a1814007401581920042009c0092a6a0324ac24009806a006c00a8009005a0044009802f004500560048667005a00440f1801308821764027803f113a023401b4009805a0054013804b00c6005c004802b08821fb4556402b805a0054013804b00c61ff2013c02d0006088c013823b00264c0c199802b00321a24079402d85be005c111801a802b005401a804b0b660ab4001804c802b0054013804b0b6619641519455002e08ac11482cf11a5009e1118be7000600ac18a81fd1b550056013801f02ea005405a82730035009e006801f004e0062015c22304760d8c0fe40278006004400b80130ef608ac02a801106da004c0fa8063004e056401d85d71139009e0048454802b017c04e801480471a1c068889c803f0abc07b8018801b0acc04480188013237400d82df004600249a280110aa60e14006400980224bc400b822911ba16cc00883a105fa014c00485d900e201ec220845b0c220c7c2898c730c1a574410983670d12007a011c0231b0e2e9c008402380ba002446e948b00224c04978844f022e0f9a00fc01b05be16cc00c81d90265002646e801b05be0024008401b8b660ccc0de8010803300f403593010a524bc427780130a0a000c015801f0eba0144a50805b0036152429f802d00322e9c375802703d600cc244885b07e6008a01ec393002100c634b82eb0ba62712015c02b22621412015c7630906000c082802b01fa00c402c85d118fe00f4087803389ea1a5435794a10a5a12240b64031890600c2015c483005600c602d8098805713ec2418003020a1abc08794a12b5a4bc4048813100d614e40aa855b0a7e01b401e4023909a131a009c4ff25e1001e2eb804880074e2c2d7876d0abe150400380d300ae000c032803126f211f40098033004616f423f805b01b600aa009cc9b00ea004a02bc00308fa0142009cfb900ae004c2698585123d015e1e4843f088a148a001c76d0abe1504032803126f244c406980070006270c64d802301ca4972001c02f00ae026c2de80db000501963b6804f01a6157c0a28c8907a20372030cffd051a43da012c5d30cd9007600e80870049017e4f582890169017640b8016809302840244031a6560042001c0030061016e001806480b3000c0b340518006027a027c00300d1012600180ba808f000c04a404580060572021c003009d00e60018784806f000c1c740358006087a017c0030bcd00b60018ada8057000c03c40278006320a012c00300ed007e0018c8c803b000c590401b800631c200cc003190d005e00184aa8023000c119400f984e1d34045400d913a0ebc93d87a88007000c3bb800d0c4e4bdc00785db0156105409693271512128429d823b02fa00da007c7770006003497b92a900c631fc22e84270c6602143ea84fb0abe033c00881510942125c22790092ab60f24024802b0166121441f878d0606019a006c00327be4e2c3bb8cbf2262005c2e392a900ba021416387d509f6157c14e80cf002205c424b89cd0bda1344227847b0dd2003c006801d0032011c02c802f0086061ca20848928ea030200cc00327164f7c006801d003219ac00d401d815201cc01c848902bd006e00184270c6607347e683ed2446037c89590e903961a0a00cc0b1016e018400e93d2801b000c9ef938b08f2003400f400f80061ddc89880170faa004427d817127160a7404282c72552125c06789cd09a2189423d85a70bda017400c95cf05be070441e869d00fa052a006c01d00360034a92800e803b19ac006801c803f334c68b8d2101c22e1a00ec66b19a22c3c45c8d1880373cec0598fd8803316dc26889cc802f1ddc02e859a801f333c2448ccc801b34642448d148007005c00787770b36001c02d863f0c7a005c00f800d0faa326c7dc81350c9e015c00182111399000e001800d19363ee402b863d00b604d43278151002e18fc00f8019044a023400d401980ae017c4e6400382f2003464d8fb900ae016c09a8151001607bc31f855f002e003c00c92a90c7a007caad805f092e14341128251000500660758017803200dc3bb805b000a005c9a283850105006602d80be801b016c00e8025001a007402d8019002e49ea00cc02502420062012d5d90031007600c95d92262006495495cf00b6189c3bb87d5000e157c08984fb01c6326c7598e010306106c35e89dd0592028a00cc01900a1003664d800c8033006400e95d90c29007600c812f003216cc4fb88e88033009400f80190b66) (q (ReplayFast.packedGroup 2 0xc0406380f909ee19ac05c88af1152226c01888012812032c618897d175d000600180f100320bc41ac8001073e0022006c00509060cea004c6890049001600b8011001e1abc0178007000a0e7c07a4005801e001c357802f26060e84006889d044a030c00281570082049c004800b0636050429f8558800b) (ReplayFast.packedGroup 1 0x1125e213fc00080050006120c0664003800a011a000c005008e002c00281e5090600343b18011000e000c0178005002e03c410a8001130e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30613 : (runProg 6 (evenMask 217) (s30613,get4 s30613 0) p30613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7052 u82 82),(R u1 Z4 1)⟩,⟨Z1082,Z4754,(R Z7746 u118 118),Z1082⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5390 u86 86) u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2762,Z6274,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7172 u118 118),(R u65 Z239 65)⟩,⟨Z1298,(R Z4884 u106 106),Z1298,Z1298⟩,⟨(R u40 Z2046 40),(R Z5571 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3002,(R Z6713 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4178,(R Z7305 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1432 76),(R Z5158 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2295,Z5808,Z2295,Z2295⟩,⟨Z3175,Z6828,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),Z4404,Z7622,(R u79 Z754 79)⟩,⟨Z1553,(R Z5283 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6019,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z6934 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7098,(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z4781 u84 84),Z7770,(R Z1154 u24 24)⟩,⟨Z1920,(R Z5410 u86 86),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z6471,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R Z7197 u82 82),(R u79 Z334 79)⟩,⟨Z1320,(R Z5062 u84 84),Z1320,Z1320⟩,⟨Z2138,Z5623,Z2138,Z2138⟩,⟨(R u127 Z3051 127),Z6733,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4224 u84 84),Z7352,(R (R u76 Z614 76) u80 80)⟩,⟨Z1490,Z5190,Z1490,Z1490⟩,⟨(R Z2343 u111 111),Z5837,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3215,Z6847,Z3215,Z3215⟩⟩,⟨⟨Z886,Z4468,Z7648,Z886⟩,⟨(R u88 Z1647 88),(R Z5312 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2550 49),(R Z6071 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z6979 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7118,(R u65 Z65 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4813,Z7816,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z1938 40),(R Z5481 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6559,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R (R Z7236 u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1364,(R Z5083 u86 86),Z1364,Z1364⟩,⟨Z2154,(R Z5718 u106 106),Z2154,Z2154⟩,⟨Z3093,(R Z6754 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z669,(R Z4280 u86 86),Z7431,Z669⟩,⟨Z1507,(R (R Z5215 u84 84) u106 106),Z1507,Z1507⟩,⟨(R u112 Z2377 112),Z5862,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3242 63),Z6878,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4592,(R Z7695 u118 118),(R Z965 u84 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5335 u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z6998 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z7139,Z139⟩,⟨Z1280,Z4850,Z1280,Z1280⟩,⟨(R u40 Z1980 40),Z5534,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2956 113),Z6627,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4122 u84 84),(R Z7256 u82 82),(R Z483 u12 12)⟩,⟨Z1395,Z5118,Z1395,Z1395⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨Z3119,Z6778,Z3119,Z3119⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4326,(R Z7486 u118 118),(R (R Z719 u70 70) u80 80)⟩,⟨Z1526,(R (R Z5240 u84 84) u106 106),Z1526,Z1526⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z5959,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z1023,(R Z4661 u106 106),Z7726,Z1023⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5361 u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R Z2695 u84 84),(R Z6203 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3538,(R (R Z7032 u70 70) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7062,(R u1 Z12 1)⟩,⟨Z1086,(R Z4761 u106 106),Z7756,Z1086⟩,⟨Z1892,(R Z5395 u86 86),Z1892,Z1892⟩,⟨Z2773,Z6290,Z2773,Z2773⟩⟩,⟨⟨Z262,Z3830,(R Z7178 u82 82),Z262⟩,⟨Z1302,Z4889,Z1302,Z1302⟩,⟨Z2084,Z5579,Z2084,Z2084⟩,⟨(R Z3014 u106 106),(R Z6719 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z593 76),Z4188,Z7332,(R u76 Z593 76)⟩,⟨(R Z1442 u84 84),Z5164,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2319,(R Z5817 u106 106),Z2319,Z2319⟩,⟨Z3194,Z6833,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z766 15),Z4422,(R Z7632 u118 118),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5293 u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6031 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6941 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7105 u118 118),Z35⟩,⟨(R u88 Z1161 88),(R Z4785 u86 86),(R Z7785 u118 118),(R u88 Z1161 88)⟩,⟨(R u40 Z1925 40),Z5419,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2841 127),Z6494,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R Z7215 u82 82),(R u79 Z343 79)⟩,⟨Z1327,(R Z5070 u84 84),Z1327,Z1327⟩,⟨Z2142,Z5638,Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4246 u84 84),Z7361,(R u15 Z622 15)⟩,⟨Z1494,(R (R Z5195 u84 84) u86 86),Z1494,Z1494⟩,⟨Z2348,(R Z5842 u106 106),Z2348,Z2348⟩,⟨(R Z3224 u118 118),Z6853,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z917,Z4494,Z7657,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6083 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z6983 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7123,(R u1 Z91 1)⟩,⟨Z1236,(R Z4819 u106 106),Z7837,Z1236⟩,⟨Z1942,(R Z5492 u106 106),Z1942,Z1942⟩,⟨(R u49 Z2920 49),Z6567,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3990,(R Z7240 u82 82),(R u65 Z441 65)⟩,⟨Z1371,Z5088,Z1371,Z1371⟩,⟨Z2158,Z5724,Z2158,Z2158⟩,⟨Z3097,(R Z6759 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z689,(R (R Z4286 u86 86) u106 106),Z7439,Z689⟩,⟨Z1511,(R Z5224 u84 84),Z1511,Z1511⟩,⟨(R u112 Z2389 112),Z5875,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3249 127),(R Z6883 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z972,Z4604,(R Z7703 u118 118),Z972⟩,⟨Z1765,(R Z5340 u86 86),Z1765,Z1765⟩,⟨(R u36 Z2655 36),Z6151,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3496,(R Z7006 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,Z7146,(R u76 Z172 76)⟩,⟨Z1286,Z4858,Z1286,Z1286⟩,⟨(R (R Z2025 u104 104) u111 111),Z5540,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2966,(R Z6667 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z491,Z4130,(R Z7264 u82 82),Z491⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨(R Z2238 u111 111),Z5793,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3124,Z6787,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),Z4350,Z7575,(R u15 Z726 15)⟩,⟨Z1532,(R Z5247 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2515 49),Z5979,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1037,Z4684,(R Z7730 u118 118),Z1037⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5366 u86 86) u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6223 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3543,(R (R Z7036 u70 70) u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7071,(R u65 Z20 65)⟩,⟨Z1096,(R (R Z4768 u84 84) u86 86),(R Z7761 u118 118),Z1096⟩,⟨Z1897,(R (R Z5400 u86 86) u106 106),Z1897,Z1897⟩,⟨Z2777,Z6411,Z2777,Z2777⟩⟩,⟨⟨Z271,Z3848,(R (R Z7186 u82 82) u118 118),Z271⟩,⟨Z1306,Z4896,Z1306,Z1306⟩,⟨Z2108,Z5587,Z2108,Z2108⟩,⟨Z3018,(R Z6723 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z600 76),(R Z4198 u84 84),Z7342,(R u76 Z600 76)⟩,⟨Z1470,(R Z5172 u106 106),Z1470,Z1470⟩,⟨Z2329,(R Z5822 u106 106),Z2329,Z2329⟩,⟨Z3199,(R Z6837 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4440,Z7637,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5298 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R Z6050 u70 70),Z2541,Z2541⟩,⟨Z3373,(R Z6959 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7109,(R u1 Z39 1)⟩,⟨Z1181,(R Z4791 u86 86),Z7790,Z1181⟩,⟨Z1929,Z5429,Z1929,Z1929⟩,⟨Z2855,Z6535,Z2855,Z2855⟩⟩,⟨⟨Z353,Z3877,(R Z7222 u82 82),Z353⟩,⟨(R Z1336 u82 82),(R Z5074 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2146,Z5661,Z2146,Z2146⟩,⟨Z3080,Z6745,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),(R Z4258 u86 86),Z7389,(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5200 u84 84) u86 86),Z1499,Z1499⟩,⟨Z2356,(R Z5850 u106 106),Z2356,Z2356⟩,⟨(R Z3229 u118 118),(R Z6861 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z926,Z4510,Z7677,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5325 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6091 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R Z6989 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7127,(R u65 Z116 65)⟩,⟨Z1256,Z4824,Z7841,Z1256⟩,⟨(R (R Z1971 u104 104) u118 118),Z5512,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6587,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4008,(R Z7245 u82 82),(R u65 Z450 65)⟩,⟨Z1382,Z5102,Z1382,Z1382⟩,⟨Z2212,Z5730,Z2212,Z2212⟩,⟨Z3108,(R Z6763 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z695,(R Z4302 u86 86),Z7450,Z695⟩,⟨Z1515,(R Z5229 u84 84),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5907,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6890 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z979,Z4620,Z7711,Z979⟩,⟨Z1808,(R Z5346 u86 86),Z1808,Z1808⟩,⟨(R u36 Z2664 36),Z6166,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3512,(R Z7013 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,Z7160,(R u1 Z200 1)⟩,⟨Z1290,Z4871,Z1290,Z1290⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5556,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2984,(R Z6683 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z502,Z4140,(R (R Z7285 u82 82) u118 118),Z502⟩,⟨Z1409,Z5136,Z1409,Z1409⟩,⟨(R u36 Z2244 36),(R Z5797 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3151 127),Z6807,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4366,Z7584,(R u15 Z734 15)⟩,⟨Z1542,(R Z5257 u84 84),Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1048,Z4704,Z7736,Z1048⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5371 u86 86),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2706 49),Z6242,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,(R Z7041 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7081,(R u65 Z25 65)⟩,⟨Z1142,(R Z4772 u84 84),Z7765,Z1142⟩,⟨Z1911,(R Z5405 u86 86),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6447,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,(R Z7191 u82 82),(R u15 Z308 15)⟩,⟨Z1311,Z4903,Z1311,Z1311⟩,⟨(R Z2131 u106 106),Z5606,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4210 u84 84),Z7348,(R u76 Z607 76)⟩,⟨Z1480,(R Z5177 u106 106),Z1480,Z1480⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,⟨Z3203,Z6843,Z3203,Z3203⟩⟩,⟨⟨Z875,Z4460,(R Z7641 u118 118),Z875⟩,⟨Z1629,(R Z5304 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6063 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z6971 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7114,(R u1 Z43 1)⟩,⟨(R u88 Z1228 88),(R Z4797 u86 86),(R Z7796 u118 118),(R u88 Z1228 88)⟩,⟨Z1934,(R Z5447 u106 106),Z1934,Z1934⟩,⟨(R u40 Z2873 40),Z6547,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z3881,(R Z7227 u82 82),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1341,(R Z5079 u86 86),Z1341,Z1341⟩,⟨Z2150,(R Z5688 u106 106),Z2150,Z2150⟩,⟨Z3087,(R Z6749 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),(R Z4264 u86 86),Z7417,(R u79 Z657 79)⟩,⟨Z1503,(R (R Z5205 u84 84) u86 86),Z1503,Z1503⟩,⟨Z2367,Z5855,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R Z6872 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z940,Z4544,Z7686,Z940⟩,⟨(R u36 Z1723 36),(R Z5329 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2623 113),(R Z6099 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,(R Z6993 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z7133,(R u65 Z127 65)⟩,⟨Z1264,(R Z4831 u106 106),Z7850,Z1264⟩,⟨(R (R Z1975 u70 70) u118 118),Z5521,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z477,Z4028,(R Z7251 u82 82),Z477⟩,⟨Z1390,(R Z5108 u106 106),Z1390,Z1390⟩,⟨Z2219,(R Z5736 u106 106),Z2219,Z2219⟩,⟨Z3114,Z6769,Z3114,Z3114⟩⟩,⟨⟨Z704,(R Z4310 u86 86),Z7462,Z704⟩,⟨Z1519,(R Z5234 u84 84),Z1519,Z1519⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5935,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3261 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z986,Z4640,Z7722,Z986⟩,⟨(R Z1813 u100 100),(R Z5352 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,(R Z6190 u82 82),Z2669,Z2669⟩,⟨Z3525,(R Z7026 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,Z7166,(R u65 Z232 65)⟩,⟨Z1294,(R Z4876 u106 106),Z1294,Z1294⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5564,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2990,Z6699,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),Z4160,(R (R Z7292 u82 82) u118 118),(R u15 Z531 15)⟩,⟨(R u76 Z1423 76),Z5142,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 Z2274 112),Z5802,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3163 127),Z6820,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4374,Z7599,(R u79 Z748 79)⟩,⟨Z1549,(R Z5266 u84 84),Z1549,Z1549⟩,⟨(R u113 Z2528 113),Z6007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R Z6922 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z1072 u86 86),Z4728,Z7740,(R Z1072 u86 86)⟩,⟨(R u36 Z1833 36),(R Z5384 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2739 113),Z6255,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3577,(R Z7047 u82 82),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7056,(R u1 Z5 1)⟩,⟨Z1083,Z4757,Z7747,Z1083⟩,⟨(R u36 Z1838 36),(R Z5391 u86 86),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2767,Z6278,Z2767,Z2767⟩⟩,⟨⟨(R Z244 u70 70),Z3827,(R Z7173 u82 82),(R Z244 u70 70)⟩,⟨Z1299,(R Z4886 u106 106),Z1299,Z1299⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5574,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3004,(R (R Z6714 u70 70) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),Z4180,Z7320,(R u79 Z550 79)⟩,⟨Z1433,Z5159,Z1433,Z1433⟩,⟨Z2300,Z5814,Z2300,Z2300⟩,⟨Z3177,Z6829,Z3177,Z3177⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4412,Z7626,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6023 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z6935 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7101,(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z4782 u84 84),Z7775,(R u88 Z1156 88)⟩,⟨Z1922,(R Z5415 u86 86),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z6482,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R Z7199 u82 82),(R u79 Z335 79)⟩,⟨Z1321,(R Z5064 u84 84),Z1321,Z1321⟩,⟨Z2139,Z5626,Z2139,Z2139⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4226 u84 84) u106 106),Z7356,(R (R u76 Z616 76) u80 80)⟩,⟨Z1491,Z5192,Z1491,Z1491⟩,⟨(R Z2344 u111 111),(R Z5838 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3216,Z6850,Z3216,Z3216⟩⟩,⟨⟨Z887,Z4470,Z7649,Z887⟩,⟨(R u88 Z1650 88),(R Z5313 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2551 49),(R Z6078 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R (R Z6980 u70 70) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,Z7119,(R u65 Z70 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4815,(R Z7817 u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z1939 40),(R Z5488 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2912,(R Z6562 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3915,(R Z7237 u82 82),(R u65 Z434 65)⟩,⟨Z1366,(R Z5085 u86 86),Z1366,Z1366⟩,⟨Z2155,Z5719,Z2155,Z2155⟩,⟨Z3094,(R Z6755 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z671,(R Z4282 u86 86),(R Z7432 u118 118),Z671⟩,⟨Z1508,(R Z5221 u84 84),Z1508,Z1508⟩,⟨(R u112 Z2378 112),Z5866,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z966 u84 84),(R Z4593 u106 106),Z7696,(R Z966 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5337 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R Z6999 u70 70) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z7142,Z141⟩,⟨Z1282,Z4851,Z1282,Z1282⟩,⟨Z2015,(R Z5535 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6655,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,(R Z4124 u84 84),(R Z7260 u82 82),Z484⟩,⟨Z1396,(R Z5120 u106 106),Z1396,Z1396⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨Z3120,Z6781,Z3120,Z3120⟩⟩,⟨⟨(R Z720 u80 80),Z4334,Z7487,(R Z720 u80 80)⟩,⟨Z1527,(R Z5244 u84 84),Z1527,Z1527⟩,⟨(R u49 Z2510 49),(R Z5962 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1025,(R Z4664 u106 106),Z7727,Z1025⟩,⟨(R u36 Z1820 36),(R Z5362 u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6211 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3539,(R Z7033 u70 70),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z7065,(R u1 Z15 1)⟩,⟨Z1093,Z4765,(R Z7757 u118 118),Z1093⟩,⟨Z1893,(R Z5396 u86 86),Z1893,Z1893⟩,⟨Z2774,Z6310,Z2774,Z2774⟩⟩,⟨⟨Z263,Z3832,(R Z7179 u82 82),Z263⟩,⟨Z1303,Z4891,Z1303,Z1303⟩,⟨Z2104,Z5584,Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6720 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4190 u84 84) u86 86),Z7333,(R u76 Z594 76)⟩,⟨Z1447,(R Z5165 u106 106),Z1447,Z1447⟩,⟨Z2326,(R Z5818 u106 106),Z2326,Z2326⟩,⟨Z3195,Z6834,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4426,Z7633,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5295 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6034 u70 70) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z6943 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7106,(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R Z4786 u86 86),Z7786,(R u88 Z1162 88)⟩,⟨(R u40 Z1926 40),Z5420,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2846 127),Z6495,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7216 u82 82),(R u79 Z344 79)⟩,⟨Z1330,(R Z5071 u84 84),Z1330,Z1330⟩,⟨Z2143,Z5640,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6740,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4250 u84 84),Z7369,(R u15 Z630 15)⟩,⟨Z1495,(R (R Z5196 u84 84) u86 86),Z1495,Z1495⟩,⟨Z2353,(R Z5844 u106 106),Z2353,Z2353⟩,⟨(R Z3225 u118 118),(R Z6854 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z922,Z4496,(R Z7658 u118 118),Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5318 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6086 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,(R Z6986 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7124,(R u1 Z92 1)⟩,⟨Z1241,Z4820,(R Z7838 u118 118),Z1241⟩,⟨Z1943,(R Z5493 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z6571,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3994,(R Z7242 u82 82),(R u65 Z446 65)⟩,⟨Z1375,Z5091,Z1375,Z1375⟩,⟨Z2159,(R Z5725 u106 106),Z2159,Z2159⟩,⟨Z3099,(R Z6760 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z690,(R (R Z4287 u86 86) u106 106),Z7441,Z690⟩,⟨Z1512,(R Z5226 u84 84),Z1512,Z1512⟩,⟨(R u112 Z2390 112),(R Z5879 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3250 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z973,Z4610,Z7704,Z973⟩,⟨(R u36 Z1770 36),(R Z5341 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2656,Z6155,Z2656,Z2656⟩,⟨Z3498,(R (R Z7007 u70 70) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3763,Z7149,(R u76 Z178 76)⟩,⟨Z1287,Z4868,Z1287,Z1287⟩,⟨(R (R Z2027 u104 104) u111 111),Z5541,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2977,Z6671,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),Z4134,(R Z7280 u82 82),(R u76 Z496 76)⟩,⟨Z1403,Z5129,Z1403,Z1403⟩,⟨(R Z2240 u111 111),Z5794,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3127 63),Z6790,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R Z7576 u118 118),(R u15 Z727 15)⟩,⟨Z1533,(R Z5249 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2517 49),Z5982,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),(R (R Z6912 u70 70) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1038,Z4688,Z7731,Z1038⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5367 u86 86),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2700,(R (R Z6227 u82 82) u118 118),Z2700,Z2700⟩,⟨Z3553,(R Z7037 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7076,(R u65 Z21 65)⟩,⟨(R Z1100 u24 24),(R Z4769 u84 84),Z7762,(R Z1100 u24 24)⟩,⟨Z1899,(R (R Z5401 u86 86) u106 106),Z1899,Z1899⟩,⟨Z2778,Z6431,Z2778,Z2778⟩⟩,⟨⟨Z272,Z3849,(R Z7187 u82 82),Z272⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z2109,(R Z5591 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z6725 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4202 u84 84),Z7343,(R u76 Z601 76)⟩,⟨Z1471,(R Z5173 u106 106),Z1471,Z1471⟩,⟨Z2330,Z5823,Z2330,Z2330⟩,⟨Z3200,Z6838,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4444 u106 106),Z7638,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,(R Z5300 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R Z6054 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z6960 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7110,(R u1 Z40 1)⟩,⟨(R u88 Z1216 88),(R (R Z4792 u86 86) u106 106),Z7791,(R u88 Z1216 88)⟩,⟨Z1930,Z5430,Z1930,Z1930⟩,⟨Z2859,Z6538,Z2859,Z2859⟩⟩,⟨⟨(R u40 Z366 40),Z3878,(R Z7224 u82 82),(R u40 Z366 40)⟩,⟨(R Z1338 u82 82),(R Z5075 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2147,Z5662,Z2147,Z2147⟩,⟨Z3084,(R Z6746 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z647 79),(R Z4259 u86 86),(R Z7395 u118 118),(R u79 Z647 79)⟩,⟨Z1500,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1500,Z1500⟩,⟨Z2358,(R Z5851 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3233 63),Z6862,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z934,Z4512,Z7682,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R Z6990 u70 70) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7128,(R u65 Z117 65)⟩,⟨Z1259,Z4825,(R Z7846 u118 118),Z1259⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5514 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2940 113),Z6591,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4014,(R (R Z7246 u82 82) u118 118),(R u65 Z452 65)⟩,⟨Z1387,Z5103,Z1387,Z1387⟩,⟨Z2214,Z5731,Z2214,Z2214⟩,⟨Z3111,Z6764,Z3111,Z3111⟩⟩,⟨⟨Z696,(R Z4304 u86 86),(R Z7451 u118 118),Z696⟩,⟨Z1516,(R Z5230 u84 84),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5911,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6891 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z980,(R Z4624 u106 106),Z7718,Z980⟩,⟨Z1809,(R Z5349 u86 86),Z1809,Z1809⟩,⟨Z2665,Z6167,Z2665,Z2665⟩,⟨Z3515,(R (R Z7014 u70 70) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R Z7161 u118 118),(R u1 Z201 1)⟩,⟨Z1291,Z4873,Z1291,Z1291⟩,⟨(R u40 Z2033 40),Z5557,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2987,Z6687,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u106 106),Z4142,(R Z7286 u82 82),(R Z510 u106 106)⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨Z2245,(R Z5799 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3152 127),Z6817,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4368,Z7585,(R u15 Z735 15)⟩,⟨Z1545,(R Z5259 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6917 u70 70),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z1063,Z4708,Z7737,Z1063⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5372 u86 86),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u49 Z2707 49),Z6246,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z7042 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7095,(R u65 Z26 65)⟩,⟨(R Z1150 u24 24),(R Z4773 u84 84),(R Z7766 u118 118),(R Z1150 u24 24)⟩,⟨Z1912,(R Z5406 u86 86),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6450,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z7192 u82 82),(R u15 Z320 15)⟩,⟨Z1315,(R (R Z5057 u84 84) u86 86),Z1315,Z1315⟩,⟨(R Z2133 u106 106),Z5607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6730 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4218 u84 84),Z7349,(R u76 Z611 76)⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨Z2340,Z5831,Z2340,Z2340⟩,⟨Z3209,Z6844,Z3209,Z3209⟩⟩,⟨⟨Z876,Z4462,Z7642,Z876⟩,⟨(R Z1630 u24 24),(R Z5305 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6066 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6972 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,Z7115,(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4798 u86 86),Z7805,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z1935 40),Z5452,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2881 u24 24),Z6550,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z406,Z3882,(R Z7228 u82 82),Z406⟩,⟨Z1343,(R Z5080 u86 86),Z1343,Z1343⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨Z3089,(R Z6751 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z658 79),(R Z4266 u86 86),Z7422,(R u79 Z658 79)⟩,⟨Z1504,(R (R Z5206 u84 84) u86 86),Z1504,Z1504⟩,⟨Z2368,Z5856,Z2368,Z2368⟩,⟨(R u63 Z3238 63),Z6873,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z941,Z4546,Z7688,Z941⟩,⟨Z1737,(R Z5331 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2624 113),(R Z6103 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z6995 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,Z7134,(R u65 Z128 65)⟩,⟨Z1265,Z4836,(R Z7851 u118 118),Z1265⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5523,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),Z6611,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,Z4032,(R Z7252 u82 82),Z478⟩,⟨Z1392,Z5112,Z1392,Z1392⟩,⟨Z2223,(R Z5737 u106 106),Z2223,Z2223⟩,⟨Z3115,Z6773,Z3115,Z3115⟩⟩,⟨⟨Z707,Z4314,Z7476,Z707⟩,⟨Z1520,(R Z5236 u84 84),Z1520,Z1520⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z5943,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6900 u70 70),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z990,Z4644,Z7723,Z990⟩,⟨(R Z1814 u100 100),(R Z5354 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,(R Z6194 u82 82),Z2678,Z2678⟩,⟨Z3527,(R Z7028 u70 70),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3814,Z7169,(R u65 Z233 65)⟩,⟨Z1295,Z4880,Z1295,Z1295⟩,⟨(R u40 Z2040 40),(R Z5567 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2991,(R Z6703 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4164 u106 106),Z7295,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),Z5146,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5804,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u127 Z3164 127),Z6825,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4378,Z7604,(R u79 Z749 79)⟩,⟨(R Z1550 u86 86),(R Z5267 u84 84),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),Z6011,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6929 u70 70),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z1074 u86 86),Z4732,Z7742,(R Z1074 u86 86)⟩,⟨(R u36 Z1834 36),(R Z5387 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),Z6258,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7048 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7057,(R u1 Z8 1)⟩,⟨Z1084,Z4759,Z7754,Z1084⟩,⟨Z1871,(R Z5392 u86 86),Z1871,Z1871⟩,⟨Z2768,Z6282,Z2768,Z2768⟩⟩,⟨⟨Z258,Z3828,(R Z7176 u82 82),Z258⟩,⟨Z1300,(R Z4887 u106 106),Z1300,Z1300⟩,⟨(R (R u40 Z2054 40) u48 48),Z5575,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R Z3012 u106 106),(R Z6715 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4184,Z7321,(R u79 Z555 79)⟩,⟨(R u76 Z1436 76),Z5162,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2316,Z5815,Z2316,Z2316⟩,⟨Z3186,Z6830,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z760 15),Z4418,Z7629,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5285 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6027,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6936 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7102,(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z4783 u84 84),Z7782,(R u88 Z1158 88)⟩,⟨Z1923,(R Z5416 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6483,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R (R Z7200 u82 82) u118 118),(R u79 Z340 79)⟩,⟨Z1324,(R Z5065 u84 84),Z1324,Z1324⟩,⟨Z2140,(R Z5636 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4234 u84 84),Z7359,Z618⟩,⟨Z1492,(R (R Z5193 u84 84) u86 86),Z1492,Z1492⟩,⟨(R Z2345 u111 111),(R Z5840 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3219,Z6851,Z3219,Z3219⟩⟩,⟨⟨Z888,Z4480,(R Z7650 u118 118),Z888⟩,⟨(R Z1655 u80 80),(R Z5314 u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2569 113),(R Z6079 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R Z6981 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3701,Z7120,(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4817,(R Z7835 u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z1940 40),(R Z5489 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2914 49),(R Z6563 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3982 u84 84),(R Z7238 u82 82),(R u65 Z437 65)⟩,⟨Z1369,(R Z5086 u86 86),Z1369,Z1369⟩,⟨Z2156,Z5722,Z2156,Z2156⟩,⟨Z3095,(R Z6756 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z683,(R Z4284 u86 86),Z7433,Z683⟩,⟨Z1509,(R Z5222 u84 84),Z1509,Z1509⟩,⟨Z2383,Z5867,Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R Z6881 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z967 u84 84),(R Z4596 u106 106),Z7697,(R Z967 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5338 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6139,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7000 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3746,(R Z7143 u118 118),(R u36 Z160 36)⟩,⟨Z1283,(R Z4852 u106 106),Z1283,Z1283⟩,⟨Z2016,Z5536,Z2016,Z2016⟩,⟨Z2961,Z6659,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),(R Z4126 u86 86),(R Z7262 u82 82),(R u76 Z486 76)⟩,⟨Z1398,Z5121,Z1398,Z1398⟩,⟨(R Z2236 u111 111),(R Z5789 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3121,Z6782,Z3121,Z3121⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4336,(R Z7488 u118 118),(R (R Z721 u70 70) u80 80)⟩,⟨Z1529,(R Z5245 u84 84),Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R Z5963 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R (R Z6906 u70 70) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1031,(R Z4668 u106 106),(R Z7728 u118 118),Z1031⟩,⟨(R u36 Z1821 36),(R Z5364 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6215 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3540,(R (R Z7034 u70 70) u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,Z7067,(R u1 Z18 1)⟩,⟨Z1094,Z4766,Z7758,Z1094⟩,⟨Z1894,(R (R Z5397 u86 86) u106 106),Z1894,Z1894⟩,⟨Z2775,Z6311,Z2775,Z2775⟩⟩,⟨⟨Z267,Z3842,(R Z7183 u82 82),Z267⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨Z2105,Z5585,Z2105,Z2105⟩,⟨(R Z3016 u106 106),(R Z6721 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4191 u84 84) u86 86),Z7340,(R u76 Z595 76)⟩,⟨Z1452,Z5166,Z1452,Z1452⟩,⟨Z2327,(R Z5820 u106 106),Z2327,Z2327⟩,⟨Z3197,Z6835,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4436,Z7634,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5296 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6038 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R (R Z6944 u70 70) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7107,(R u1 Z37 1)⟩,⟨Z1167,(R Z4787 u86 86),Z7788,Z1167⟩,⟨(R u40 Z1927 40),Z5422,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2849 127),Z6519,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7217 u82 82),(R u79 Z346 79)⟩,⟨Z1333,(R Z5072 u84 84),Z1333,Z1333⟩,⟨Z2144,Z5642,Z2144,Z2144⟩,⟨Z3068,Z6742,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4254 u86 86),Z7385,(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5197 u84 84) u86 86),Z1496,Z1496⟩,⟨Z2354,(R Z5845 u106 106),Z2354,Z2354⟩,⟨(R Z3227 u118 118),Z6855,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z923,Z4502,Z7659,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5320 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6087 u70 70),Z2594,Z2594⟩,⟨Z3451,(R Z6987 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z7125,(R u1 Z104 1)⟩,⟨Z1247,Z4821,Z7839,Z1247⟩,⟨Z1944,Z5509,Z1944,Z1944⟩,⟨(R u49 Z2927 49),Z6579,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,(R Z7243 u82 82),(R u65 Z447 65)⟩,⟨Z1376,Z5093,Z1376,Z1376⟩,⟨Z2162,Z5726,Z2162,Z2162⟩,⟨Z3105,(R Z6761 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z691,(R Z4290 u86 86),(R Z7442 u118 118),Z691⟩,⟨Z1513,(R Z5227 u84 84),Z1513,Z1513⟩,⟨Z2394,Z5891,Z2394,Z2394⟩,⟨(R u127 Z3252 127),(R Z6886 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z974,Z4612,Z7706,Z974⟩,⟨(R u36 Z1774 36),(R Z5343 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2657 36),Z6159,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3508,(R Z7008 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3765,Z7158,(R (R Z190 u84 84) u100 100)⟩,⟨Z1288,(R Z4869 u106 106),Z1288,Z1288⟩,⟨(R (R Z2028 u104 104) u111 111),Z5551,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2978,Z6675,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z497 76),Z4136,(R Z7282 u82 82),(R u76 Z497 76)⟩,⟨Z1405,(R Z5131 u106 106),Z1405,Z1405⟩,⟨(R Z2241 u111 111),Z5795,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3128 63),(R Z6791 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4362,Z7577,(R u15 Z730 15)⟩,⟨Z1538,(R (R Z5251 u84 84) u106 106),Z1538,Z1538⟩,⟨(R u49 Z2518 49),Z5985,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z6914 u70 70) u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z1045,Z4692,(R Z7732 u118 118),Z1045⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5368 u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2701 49),(R Z6231 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3560,(R Z7038 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7079,(R u65 Z22 65)⟩,⟨Z1129,(R Z4770 u84 84),Z7763,Z1129⟩,⟨Z1900,(R (R Z5402 u86 86) u106 106),Z1900,Z1900⟩,⟨Z2779,Z6439,Z2779,Z2779⟩⟩,⟨⟨Z273,Z3854,(R Z7189 u82 82),Z273⟩,⟨Z1308,Z4901,Z1308,Z1308⟩,⟨Z2122,Z5599,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6727 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4204 u84 84),Z7344,(R u76 Z605 76)⟩,⟨Z1478,(R Z5175 u106 106),Z1478,Z1478⟩,⟨Z2331,Z5826,Z2331,Z2331⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4450,Z7639,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5301 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6058 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z6965 u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7112,(R u1 Z41 1)⟩,⟨(R u88 Z1217 88),(R Z4793 u86 86),(R Z7794 u118 118),(R u88 Z1217 88)⟩,⟨Z1931,(R Z5436 u106 106),Z1931,Z1931⟩,⟨(R u40 Z2862 40),Z6539,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,(R (R Z7225 u82 82) u118 118),(R Z374 u24 24)⟩,⟨(R Z1339 u82 82),(R Z5076 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2148,(R Z5673 u106 106),Z2148,Z2148⟩,⟨Z3085,Z6747,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),Z7396,(R u79 Z648 79)⟩,⟨Z1501,(R (R Z5202 u84 84) u86 86),Z1501,Z1501⟩,⟨Z2365,(R Z5852 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3234 63),Z6870,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z935,Z4520,Z7684,Z935⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5327 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z6991 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7131,(R u65 Z118 65)⟩,⟨Z1260,Z4827,Z7847,Z1260⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5515,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6595 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z4016,(R Z7247 u82 82),Z455⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2217,(R Z5733 u106 106),Z2217,Z2217⟩,⟨Z3112,Z6767,Z3112,Z3112⟩⟩,⟨⟨Z697,(R Z4306 u86 86),Z7455,Z697⟩,⟨Z1517,(R Z5232 u84 84),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5915,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6895 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z984,Z4628,Z7719,Z984⟩,⟨Z1810,(R Z5350 u86 86),Z1810,Z1810⟩,⟨(R u36 Z2666 36),(R Z6170 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3517,(R Z7015 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3794,Z7162,(R u1 Z211 1)⟩,⟨Z1292,Z4874,Z1292,Z1292⟩,⟨(R u40 Z2034 40),Z5558,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2988,Z6691,Z2988,Z2988⟩⟩,⟨⟨Z512,Z4146,(R (R Z7290 u82 82) u118 118),Z512⟩,⟨(R Z1420 u12 12),Z5139,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u36 Z2250 36),(R Z5800 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3153 127),Z6818,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4370,Z7587,(R u15 Z741 15)⟩,⟨(R Z1547 u86 86),(R (R Z5261 u84 84) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2526 113),Z5995,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R Z6920 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z1070 u86 86),Z4724,Z7738,(R Z1070 u86 86)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5382 u86 86),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u49 Z2719 49),Z6250,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7043 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7096,(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R Z4775 u84 84),Z7767,(R Z1151 u24 24)⟩,⟨Z1918,(R Z5407 u86 86),Z1918,Z1918⟩,⟨(R u63 Z2821 63),Z6454,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R Z7193 u82 82),(R u79 Z328 79)⟩,⟨Z1317,(R Z5059 u84 84),Z1317,Z1317⟩,⟨(R Z2134 u106 106),(R Z5618 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6731 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4220 u84 84),Z7350,(R (R u76 Z612 76) u80 80)⟩,⟨Z1482,Z5180,Z1482,Z1482⟩,⟨Z2341,Z5835,Z2341,Z2341⟩,⟨Z3210,Z6845,Z3210,Z3210⟩⟩,⟨⟨Z877,Z4464,Z7643,Z877⟩,⟨(R Z1631 u24 24),(R Z5310 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6067 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R Z6973 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R Z7116 u118 118),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4799,Z7807,(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z1936 40),(R Z5457 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u88 Z2892 88),Z6551,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R Z7233 u82 82),(R u1 Z414 1)⟩,⟨Z1345,(R (R Z5081 u86 86) u106 106),Z1345,Z1345⟩,⟨Z2152,Z5697,Z2152,Z2152⟩,⟨Z3091,(R Z6752 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),Z7423,(R u79 Z659 79)⟩,⟨Z1505,(R (R Z5207 u84 84) u86 86),Z1505,Z1505⟩,⟨(R Z2369 u48 48),Z5860,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3239 63),Z6875,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z960,Z4550,Z7692,Z960⟩,⟨Z1757,(R (R Z5333 u86 86) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z6996 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R Z7135 u118 118),(R u65 Z129 65)⟩,⟨Z1267,Z4840,(R Z7852 u118 118),Z1267⟩,⟨Z1977,(R Z5525 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4044,(R Z7254 u82 82),(R Z480 u12 12)⟩,⟨Z1393,Z5113,Z1393,Z1393⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨Z3117,Z6776,Z3117,Z3117⟩⟩,⟨⟨Z716,Z4318,Z7478,Z716⟩,⟨Z1522,(R Z5238 u84 84),Z1522,Z1522⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z5947 u118 118),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨(R u63 Z3265 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z995 u24 24),Z4648,Z7724,(R Z995 u24 24)⟩,⟨(R Z1815 u100 100),(R (R Z5356 u86 86) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R Z6195 u82 82),Z2684,Z2684⟩,⟨Z3531,(R (R Z7029 u70 70) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3816,(R Z7170 u118 118),(R u65 Z237 65)⟩,⟨Z1296,Z4881,Z1296,Z1296⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5569 u106 106),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2992,Z6707,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4168,Z7296,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨(R u76 Z2278 76),Z5805,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3165 127),Z6826,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4392,Z7606,(R u79 Z751 79)⟩,⟨(R Z1551 u86 86),(R (R Z5278 u84 84) u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z6930 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z1075,(R Z4751 u84 84),Z7744,Z1075⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5388 u86 86),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2744 113),Z6262,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R Z7050 u82 82),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z7058,(R u1 Z9 1)⟩,⟨Z1085,Z4760,Z7755,Z1085⟩,⟨Z1873,(R Z5394 u86 86),Z1873,Z1873⟩,⟨Z2769,(R Z6286 u118 118),Z2769,Z2769⟩⟩,⟨⟨Z261,Z3829,(R Z7177 u82 82),Z261⟩,⟨Z1301,(R Z4888 u106 106),Z1301,Z1301⟩,⟨Z2083,Z5578,Z2083,Z2083⟩,⟨Z3013,(R Z6716 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),Z4186,Z7331,(R u79 Z557 79)⟩,⟨(R u76 Z1439 76),Z5163,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,Z5816,Z2318,Z2318⟩,⟨Z3192,Z6831,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z761 15),Z4420,Z7631,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5291 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6030 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z6937 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7104,(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z4784 u86 86),Z7784,(R u88 Z1159 88)⟩,⟨Z1924,(R Z5417 u86 86),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R Z6487 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R Z7201 u82 82),(R u79 Z341 79)⟩,⟨Z1326,(R (R Z5066 u84 84) u106 106),Z1326,Z1326⟩,⟨Z2141,(R Z5637 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z6737,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u84 84),(R Z7360 u118 118),(R u15 Z621 15)⟩,⟨Z1493,(R (R Z5194 u84 84) u86 86),Z1493,Z1493⟩,⟨(R Z2347 u111 111),(R Z5841 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3222,Z6852,Z3222,Z3222⟩⟩,⟨⟨Z889,Z4484,Z7651,Z889⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6082 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z6982 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z7122,Z88⟩,⟨Z1235,Z4818,Z7836,Z1235⟩,⟨Z1941,(R Z5491 u106 106),Z1941,Z1941⟩,⟨(R u49 Z2917 49),Z6566,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3986 u86 86),(R Z7239 u82 82),(R u65 Z440 65)⟩,⟨Z1370,(R Z5087 u86 86),Z1370,Z1370⟩,⟨Z2157,Z5723,Z2157,Z2157⟩,⟨Z3096,(R Z6758 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z688,(R (R Z4285 u86 86) u106 106),Z7434,Z688⟩,⟨Z1510,(R Z5223 u84 84),Z1510,Z1510⟩,⟨(R u112 Z2388 112),Z5868,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3248 127),Z6882,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z969,Z4600,Z7702,Z969⟩,⟨(R Z1763 u106 106),(R Z5339 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6147,Z2647,Z2647⟩,⟨Z3495,(R Z7004 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3747,Z7144,(R Z162 u12 12)⟩,⟨Z1285,Z4857,Z1285,Z1285⟩,⟨(R (R Z2024 u104 104) u111 111),Z5537,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2965,Z6663,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),(R Z4128 u86 86),(R (R Z7263 u82 82) u118 118),(R u76 Z488 76)⟩,⟨Z1399,Z5125,Z1399,Z1399⟩,⟨(R Z2237 u111 111),Z5790,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3123,Z6783,Z3123,Z3123⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4342 u106 106),Z7567,(R (R Z723 u70 70) u80 80)⟩,⟨Z1530,(R Z5246 u84 84),Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z5966,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1032,(R Z4672 u106 106),Z7729,Z1032⟩,⟨(R u36 Z1822 36),(R Z5365 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6222 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3542,(R Z7035 u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7070,(R u65 Z19 65)⟩,⟨Z1095,Z4767,Z7760,Z1095⟩,⟨Z1896,(R (R Z5398 u86 86) u106 106),Z1896,Z1896⟩,⟨Z2776,Z6410,Z2776,Z2776⟩⟩,⟨⟨Z270,Z3847,(R Z7185 u82 82),Z270⟩,⟨Z1305,Z4893,Z1305,Z1305⟩,⟨Z2107,Z5586,Z2107,Z2107⟩,⟨(R Z3017 u106 106),(R Z6722 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4194 u84 84),(R Z7341 u118 118),(R u76 Z599 76)⟩,⟨Z1469,Z5170,Z1469,Z1469⟩,⟨Z2328,(R Z5821 u106 106),Z2328,Z2328⟩,⟨Z3198,Z6836,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4438,Z7635,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5297 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6042 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R Z6945 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7108,(R u1 Z38 1)⟩,⟨Z1171,(R Z4790 u86 86),(R Z7789 u118 118),Z1171⟩,⟨(R u40 Z1928 40),(R Z5424 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2852 127),Z6523,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3876,(R Z7218 u82 82),Z349⟩,⟨(R Z1335 u82 82),(R Z5073 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2145,Z5654,Z2145,Z2145⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4255 u86 86),Z7387,(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5199 u84 84) u86 86),Z1497,Z1497⟩,⟨Z2355,(R Z5846 u106 106),Z2355,Z2355⟩,⟨(R Z3228 u118 118),Z6857,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z925,Z4506,Z7674,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6090 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z6988 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z7126 u118 118),(R u65 Z115 65)⟩,⟨Z1248,Z4823,(R Z7840 u118 118),Z1248⟩,⟨Z1955,Z5510,Z1955,Z1955⟩,⟨(R u49 Z2930 49),Z6583,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,(R Z7244 u82 82),(R u65 Z449 65)⟩,⟨Z1381,(R Z5095 u106 106),Z1381,Z1381⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨Z3106,(R (R Z6762 u82 82) u118 118),Z3106,Z3106⟩⟩,⟨⟨Z694,(R Z4294 u86 86),Z7444,Z694⟩,⟨Z1514,(R (R Z5228 u84 84) u106 106),Z1514,Z1514⟩,⟨(R Z2399 u106 106),Z5903,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),(R Z6889 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z978,Z4616,Z7709,Z978⟩,⟨Z1791,(R (R Z5345 u86 86) u106 106),Z1791,Z1791⟩,⟨(R u36 Z2661 36),(R Z6163 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3509,(R Z7012 u70 70),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z194,Z3771,Z7159,Z194⟩,⟨Z1289,Z4870,Z1289,Z1289⟩,⟨(R Z2029 u111 111),(R Z5552 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2981,Z6679,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z499 76),Z4138,(R Z7284 u82 82),(R u76 Z499 76)⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨Z2242,(R Z5796 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3140 63),Z6792,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4364,Z7583,(R u15 Z731 15)⟩,⟨Z1539,(R Z5255 u84 84),Z1539,Z1539⟩,⟨(R u49 Z2519 49),Z5986,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1046,Z4700,Z7735,Z1046⟩,⟨(R u36 Z1828 36),(R Z5370 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2705 49),Z6234,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3561,(R Z7040 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7080 u118 118),(R u65 Z24 65)⟩,⟨Z1141,(R Z4771 u84 84),(R Z7764 u118 118),Z1141⟩,⟨Z1901,(R Z5403 u86 86),Z1901,Z1901⟩,⟨Z2806,Z6445,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3858,(R Z7190 u82 82),Z300⟩,⟨Z1310,Z4902,Z1310,Z1310⟩,⟨(R Z2130 u106 106),(R Z5601 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6728 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4206 u84 84),Z7345,(R u76 Z606 76)⟩,⟨Z1479,(R Z5176 u106 106),Z1479,Z1479⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3202,Z6842,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4458,Z7640,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5302 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2545 49),(R Z6062 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z6970 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7113,(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R Z4796 u86 86),Z7795,(R u88 Z1218 88)⟩,⟨Z1932,Z5443,Z1932,Z1932⟩,⟨(R u40 Z2871 40),Z6546,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3880,(R Z7226 u82 82),(R u88 Z385 88)⟩,⟨(R Z1340 u82 82),(R Z5077 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2149,Z5679,Z2149,Z2149⟩,⟨Z3086,(R Z6748 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R Z4263 u86 86),Z7411,(R u79 Z656 79)⟩,⟨Z1502,(R (R Z5203 u84 84) u86 86),Z1502,Z1502⟩,⟨Z2366,Z5854,Z2366,Z2366⟩,⟨(R u63 Z3235 63),Z6871,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z939,Z4524,(R Z7685 u118 118),Z939⟩,⟨Z1712,(R Z5328 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6098 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z6992 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z7132,(R u65 Z126 65)⟩,⟨Z1262,Z4829,(R Z7849 u118 118),Z1262⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5520,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z6599,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,(R Z4024 u106 106),(R Z7248 u82 82),Z459⟩,⟨Z1389,Z5106,Z1389,Z1389⟩,⟨Z2218,(R Z5735 u106 106),Z2218,Z2218⟩,⟨Z3113,Z6768,Z3113,Z3113⟩⟩,⟨⟨Z703,(R Z4308 u86 86),(R Z7459 u118 118),Z703⟩,⟨Z1518,(R Z5233 u84 84),Z1518,Z1518⟩,⟨(R u112 Z2492 112),Z5931,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3259 127),(R Z6898 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z985,Z4632,Z7720,Z985⟩,⟨(R Z1812 u100 100),(R Z5351 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),(R Z6186 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3524,(R Z7024 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3810,(R Z7165 u118 118),(R u1 Z213 1)⟩,⟨Z1293,Z4875,Z1293,Z1293⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5563,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2989,(R Z6695 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z525 15),Z4156,(R Z7291 u82 82),(R u15 Z525 15)⟩,⟨Z1421,(R Z5141 u106 106),Z1421,Z1421⟩,⟨(R u36 Z2256 36),(R Z5801 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3154 127),Z6819,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4372,Z7596,(R u79 Z747 79)⟩,⟨(R Z1548 u86 86),(R Z5265 u84 84),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2527 113),Z5999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6921 u70 70),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z1071 u86 86),Z4726,(R Z7739 u118 118),(R Z1071 u86 86)⟩,⟨(R u36 Z1832 36),(R (R Z5383 u86 86) u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2738 113),Z6254,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7044 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,Z7097,(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R (R Z4777 u84 84) u106 106),(R Z7768 u118 118),(R Z1153 u24 24)⟩,⟨Z1919,(R Z5409 u86 86),Z1919,Z1919⟩,⟨(R u63 Z2824 63),Z6455,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,(R Z7196 u82 82),(R u79 Z331 79)⟩,⟨Z1318,(R Z5060 u84 84),Z1318,Z1318⟩,⟨Z2135,Z5619,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6732,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4222 u84 84),(R Z7351 u118 118),(R (R u76 Z613 76) u80 80)⟩,⟨Z1483,Z5182,Z1483,Z1483⟩,⟨(R Z2342 u111 111),Z5836,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3213,(R Z6846 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z885,Z4466,Z7646,Z885⟩,⟨(R u88 Z1643 88),(R Z5311 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2549 49),(R Z6070 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z6978 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7117,(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4806 u106 106),(R Z7815 u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z1937 40),(R Z5474 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u88 Z2903 88),Z6555,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7235 u82 82),(R u1 Z415 1)⟩,⟨Z1355,(R Z5082 u86 86),Z1355,Z1355⟩,⟨Z2153,Z5717,Z2153,Z2153⟩,⟨Z3092,(R Z6753 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),(R Z4278 u86 86),Z7424,(R u79 Z660 79)⟩,⟨Z1506,(R Z5208 u84 84),Z1506,Z1506⟩,⟨(R u112 Z2376 112),Z5861,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3241 63),Z6877,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z964 u84 84),Z4590,Z7694,(R Z964 u84 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5334 u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),Z6130,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z6997 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7136,(R u65 Z130 65)⟩,⟨Z1273,(R Z4842 u106 106),Z1273,Z1273⟩,⟨(R u40 Z1978 40),Z5533,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2955 113),(R Z6623 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4048,(R (R Z7255 u82 82) u118 118),(R Z481 u12 12)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨Z2229,Z5740,Z2229,Z2229⟩,⟨Z3118,(R Z6777 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4322,(R Z7481 u118 118),(R (R Z718 u70 70) u80 80)⟩,⟨Z1525,(R Z5239 u84 84),Z1525,Z1525⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R Z5955 u70 70),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R (R Z6902 u70 70) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z996 u24 24),(R Z4652 u106 106),(R Z7725 u118 118),(R Z996 u24 24)⟩,⟨Z1817,(R Z5360 u86 86),Z1817,Z1817⟩,⟨(R Z2694 u100 100),(R Z6199 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R Z7031 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,Z7171,(R u65 Z238 65)⟩,⟨Z1297,(R Z4883 u106 106),Z1297,Z1297⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5570 u106 106),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2998,(R Z6711 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4172,Z7304,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),Z5157,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5806,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u127 Z3166 127),(R Z6827 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4396 u106 106),Z7611,(R u79 Z752 79)⟩,⟨(R Z1552 u86 86),(R Z5282 u84 84),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z6933 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z1081,(R Z4752 u86 86),Z7745,Z1081⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5389 u86 86),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2745 113),Z6270,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R (R Z7051 u82 82) u118 118),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30613 ok30613)
