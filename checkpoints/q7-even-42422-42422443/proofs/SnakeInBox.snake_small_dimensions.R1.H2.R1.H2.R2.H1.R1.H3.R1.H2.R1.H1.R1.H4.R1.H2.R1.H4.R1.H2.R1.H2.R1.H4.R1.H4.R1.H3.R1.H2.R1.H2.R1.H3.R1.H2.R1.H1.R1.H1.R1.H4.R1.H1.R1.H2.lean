import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1062977062656868400) (lf 57349)) (node (lf 26940786663461) (lf 1135007169977434128) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107241) (lf 765688907835981836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033517067) (lf 131954482479128) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 100063611633688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 120959097602084) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690716) (lf 972858889278455828) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 237589) (lf 963870386754863158) (lf 237589) (lf 237589)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 972875381952888868) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1135026965952036954) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1008908579166224442) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 74770012209160) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 1044928579018031146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 10938941456) (lf 1044936275599687736) (lf 1597579)) (node (lf 57728186064937) (lf 113257751363600) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 1004421473555382284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 7969822179145682452492) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 981874339434151964) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446953) (lf 117655797940248) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901657) (lf 1004418176765280294) (lf 8120901657) (lf 8120901657)) (node (lf 16980484317) (lf 990873288056635412) (lf 16980484317) (lf 16980484317))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 12886417576) (lf 981877085797302312) (lf 12886417576) (lf 12886417576)) (node (lf 876647) (lf 134155385487430) (lf 876647) (lf 876647)) (node (lf 3244315) (lf 118753162035236) (lf 3244315) (lf 3244315))) (node (node (lf 1564827) (lf 95660598820880) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 8707628889501600137224) (lf 7449960523) (lf 7449960523)) (node (lf 3211601) (lf 8707908131370195288106) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 113260637044752) (lf 1098997069488259140) (lf 10000343173)) (node (lf 3154468875) (lf 783712100156669976) (lf 3154468875) (lf 3154468875)) (node (lf 133605092909203) (lf 882810540257738772) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 8560262104693537964044) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898509) (lf 963877533915988008) (lf 44531361898509) (lf 44531361898509)) (node (lf 3422855189) (lf 6715398554930970476572) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 1044940128319766570) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 828753594659684388) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 10537361555) (lf 10537361555)) (node (lf 16980123835) (lf 8265006131814288850990) (lf 16980123835) (lf 16980123835)) (node (lf 1597603) (lf 134154512121919) (lf 1597603) (lf 1597603)) (node (lf 3391789) (lf 134156257165348) (lf 3391789) (lf 3391789))) (node (node (lf 6509830161) (lf 927827290380009488) (lf 6509830161) (lf 6509830161)) (node (lf 127557845942408) (lf 981902374564741206) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104396091627) (lf 1098993766926794760) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 1062950674377408560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 95668450738200) (lf 1044953867785797712) (lf 11208417415)) (node (lf 7315267597) (lf 92367030124568) (lf 7315267597) (lf 7315267597)) (node (lf 6241689621) (lf 12818186276) (lf 6241689621) (lf 6241689621)) (node (lf 8255135803) (lf 990873288056274964) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 981880387217866798) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 8043708243428550230044) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 129749620613168) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 1044928579017981988) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 113260637388878) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 7600923349557583544374) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 134155989672040) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1062940778772955174) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 837765192095219728) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463941) (lf 1004384089891045384) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 76969035464716) (lf 16175194287) (lf 16175194287)) (node (lf 3244397) (lf 1044946171204288560) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 1098987172675502130) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 102262634922000) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465414) (lf 860278797688422412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990184) (lf 828739301008605196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13624254603) (lf 138551552344088) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 981890277923356696) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571222) (lf 129749620613156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 134150351093780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10000416900) (lf 1008913531129298998) (lf 10000416900) (lf 10000416900)) (node (lf 8120705081) (lf 837761897721184296) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095537232) (lf 1062957271447494724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326217) (lf 972878680487821348) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 1080987068958376032) (lf 221199) (lf 221199)) (node (lf 1876165) (lf 8265069192104676802624) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860028456) (lf 972852292208590856) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293511) (lf 8707664936990316838954) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 92369915805712) (lf 8707836081472738623544) (lf 1089541)) (node (lf 101716168335497) (lf 117655797940240) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 134153237528588) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554908754148) (lf 7969876222341210996748) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 1080953531236483100) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 1135026961187029016) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1062972118746890278) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 8117513229723985657876) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846101) (lf 1080966176089964602) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924883483) (lf 1080956277599633448) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990885) (lf 1062972121162809418) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 972892974139195428) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 113254932348944) (lf 1564815) (lf 1564815)) (node (lf 15638143175) (lf 9298122896727891165262) (lf 15638143175) (lf 15638143175)) (node (lf 16846266603) (lf 990866690986606600) (lf 16846266603) (lf 16846266603)) (node (lf 3424597) (lf 972875381952888880) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 119857706909712) (lf 134153706799174) (lf 13221666949)) (node (lf 1053944579064422562) (lf 1008892084880637976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 122605479264276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295481) (lf 1098999264753451020) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361882121) (lf 92369916461096) (lf 44531361882121) (lf 44531361882121)) (node (lf 169328549183508) (lf 8043564128240474112028) (lf 169328549183508) (lf 169328549183508)) (node (lf 6510321755) (lf 105015708942384) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 972868784883023908) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 105564055994432) (lf 12550627475) (lf 12550627475)) (node (lf 16913006778) (lf 8855364992568851546158) (lf 16913006778) (lf 16913006778)) (node (lf 7047258181) (lf 1044957723592818776) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 891803990382477350) (lf 3506479) (lf 3506479))) (node (node (lf 15101075617) (lf 1134992876326060048) (lf 15101075617) (lf 15101075617)) (node (lf 58829174300683) (lf 9298167937122211463254) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175177957) (lf 1099005861554880520) (lf 16175177957) (lf 16175177957)) (node (lf 3473761) (lf 972885277557686320) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 102265520603160) (lf 1098997070427783250) (lf 1122313)) (node (lf 26941189349415) (lf 864786790262095896) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 107764957872164) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 8707610881700160389140) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 860288695843356722) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 101158828245028) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 981902379597906006) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 8265069186607118663734) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 630578717038575624) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8560280133385698639910) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 981880382318559248) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 860280996443275272) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 76971182948364) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 127550328799280) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 8707836078174203740210) (lf 1335429)) (node (lf 57727112241161) (lf 1008911876090232848) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 860285394758287372) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 990868890009862156) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 878301993364799516) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 963883575726948376) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510288983) (lf 16376389668) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 8707745989688981749780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 107214598504502) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 9298023796645367906344) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471083827036192) (lf 1004413780866187334) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3457297) (lf 945863679390810148) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 1135030264486920288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 8855401031261475225664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 747672308155727880) (lf 16175145189) (lf 16175145189)) (node (lf 3244363) (lf 8707691958588081111082) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 100066497314832) (lf 1098987173883461700) (lf 4630585349)) (node (lf 101166412513416) (lf 1135026961187029008) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513271053890756624) (lf 122605478903828) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138554908754148) (lf 1098987170125365260) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 131949449314328) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 122606955397162) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974943) (lf 1098997066267033620) (lf 974943) (lf 974943))) (node (node (lf 84628054252196339615170568) (lf 1135009371618508858) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11585104751532957843482) (lf 8855256906177794457646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 122609640030288) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 990910671452045348) (lf 3440927) (lf 3440927))) (node (node (lf 2214830105) (lf 131948911722512) (lf 2214830105) (lf 2214830105)) (node (lf 14564237449) (lf 9298140911126400680014) (lf 14564237449) (lf 14564237449)) (node (lf 16040943787) (lf 801715505831755784) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 882806686598234160) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 131952334995472) (lf 1099008064738918470) (lf 4764803079)) (node (lf 3288686629) (lf 819747494782369816) (lf 3288686629) (lf 3288686629)) (node (lf 5973368901) (lf 1062954525352886292) (lf 5973368901) (lf 5973368901)) (node (lf 13872528070710259286072) (lf 747678904554389524) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82209907356971112272592904) (lf 878301994572759086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 9297942725255005323292) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 6375997488) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 134151558971428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 963883580894396494) (lf 1286173) (lf 1286173)) (node (lf 16913006748) (lf 981880384332185646) (lf 16913006748) (lf 16913006748)) (node (lf 6778560549) (lf 134155385634904) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 1062940778772693030) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 864783491727163408) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 9298167939321234718810) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 134153572483120) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740061028098481635332) (lf 113260637044760) (lf 8707908156658962727000) (lf 9740061028098481635332)) (node (lf 96218744414351) (lf 1008901980485435416) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 111063492804644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 7969759133148945661972) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1044940128856637490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952513) (lf 5369102372) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813389) (lf 1080981571400237142) (lf 10805813389) (lf 10805813389)) (node (lf 17248559289) (lf 8265123229802647207990) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 801734195516145706) (lf 3473729) (lf 3473729))) (node (node (lf 100617059360903) (lf 1135002771930857488) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 909832137216704520) (lf 15906611341) (lf 15906611341)) (node (lf 62129722695761) (lf 1044912086343516172) (lf 62129722695761) (lf 62129722695761)) (node (lf 3252619) (lf 990907372917112880) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 8707746009480191049784) (lf 1335431)) (node (lf 31338833158153) (lf 963883575726948368) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 1004413776973873164) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 8707664920497642422284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946296333) (lf 878307490923020316) (lf 1946296333) (lf 1946296333)) (node (lf 4362477585) (lf 113257751363608) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348761) (lf 1004403883113906214) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050845) (lf 7748542319452104507412) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159251) (lf 927843788759089210) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 9298086847040151207976) (lf 105565532897448) (lf 105565532897448)) (node (lf 9445746397716005191840) (lf 1004423676470984774) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 1062957271447273508) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 8855446067257749012544) (lf 15503843527) (lf 15503843527)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 1062942977796210730) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 105557411520528) (lf 1062957271447371844) (lf 2483200005)) (node (lf 1044936279962468488) (lf 131949449314320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026216531) (lf 105013292957716) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 1062926485121794060) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 878304193193394216) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 8264898035527627112476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 891817740988891178) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1099005862360186900) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 963875884313002048) (lf 3959660571) (lf 3959660571)) (node (lf 12550758555) (lf 8855274920576303972398) (lf 12550758555) (lf 12550758555)) (node (lf 1925315) (lf 1004421478253002834) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1044956066809085988) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 783712100156669968) (lf 2214797329) (lf 2214797329)) (node (lf 118760544960648) (lf 1080977168320561230) (lf 118760544960648) (lf 118760544960648)) (node (lf 9224444023324234301610) (lf 882780299124572168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 945857082320945200) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 138549404860432) (lf 1098999268914200650) (lf 11208302727)) (node (lf 7315218469) (lf 963862685005709336) (lf 7315218469) (lf 7315218469)) (node (lf 5570600981) (lf 105014500835364) (lf 5570600981) (lf 5570600981)) (node (lf 2056315) (lf 882786895388770324) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 927837191689322542) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 7600923335263932383260) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 122610311200816) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 93463857414180) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 1008919577168183374) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 1080959576134516782) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1062977068226936936) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 1080956277062172688) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 1135030259722158176) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 8707529812508821061644) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1044943972181000240) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1812045835) (lf 119859854393368) (lf 1812045835) (lf 1812045835)) (node (lf 855780147877691534) (lf 864791188308672536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 115461539381284) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227553884) (lf 828743699055116308) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946361877) (lf 864791194952532022) (lf 1946361877) (lf 1946361877)) (node (lf 3825655833) (lf 8264925063722461151272) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 127550328537124) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 1008926176385433690) (lf 14832345237) (lf 14832345237)) (node (lf 614467) (lf 9298239977124063477814) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8707529810309797806088) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 909820588183650346) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 963870381587218448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 1062972116733624328) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991999184976) (lf 8707610877302113878028) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3449251) (lf 1062968266563715120) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 134155988697136) (lf 90117)) (node (lf 31338833174565) (lf 864793387331960848) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806795) (lf 1004384090159480844) (lf 61028331806795) (lf 61028331806795)) (node (lf 141303419347177) (lf 7969759128750899150860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 10939727896) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 1080966172666970136) (lf 3288719401) (lf 3288719401)) (node (lf 135804116066455) (lf 122610311200804) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438235534458972) (lf 990873288056373268) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 85771907383428) (lf 963877534855512118) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 8855256902879259574312) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 1004421477313478724) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 882806686598234148) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 1080987063388209187) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1080966173204283450) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 828737101985251336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 1062942977795948586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 13086425104) (lf 1062950674377605176) (lf 1335443)) (node (lf 57727649128457) (lf 1135020364117164048) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192783) (lf 1004423672578670604) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 8560117989505461846028) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771370446980) (lf 981891931620196380) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695639569) (lf 1008926169741606936) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769369) (lf 1004421475300212774) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131228) (lf 1044916484390387732) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963870385950048390) (lf 981891933633462330) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 8855446054063609479208) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1004418179181199434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 127550328799268) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 100059182202896) (lf 1826971) (lf 1826971)) (node (lf 14564253893) (lf 8265105228598277226574) (lf 14564253893) (lf 14564253893)) (node (lf 8255266891) (lf 828737101985349640) (lf 8255266891) (lf 8255266891)) (node (lf 3244369) (lf 1099008062859870250) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 113262784528400) (lf 1098999268511547460) (lf 13221568645)) (node (lf 102816082649227) (lf 819740897712504856) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 1004410478975811604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 8707836057283482812428) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854089) (lf 981891932425502760) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825508373) (lf 6862972507520915324956) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 1062954526829281322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 882796790993436708) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 16980074653) (lf 8855301942174068244526) (lf 16980074653) (lf 16980074653)) (node (lf 8929278100447367282850) (lf 134155385585746) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 765703199339659302) (lf 3359023) (lf 3359023))) (node (node (lf 6510092321) (lf 1008892084880637968) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 8707836055084459556872) (lf 16175177963) (lf 16175177963)) (node (lf 3375457) (lf 134152767078448) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 107214061027352) (lf 1062968266563715152) (lf 13355901063)) (node (lf 7315169293) (lf 1134999473395925016) (lf 7315169293) (lf 7315169293)) (node (lf 1531274456747098180) (lf 14965669924) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 16980599027) (lf 1044916484390027284) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8265069172313467502620) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 129757338239024) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 1062942977795899428) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361557) (lf 113262784872526) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 134156257165407) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8560235097389424853030) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 864786790262095888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 105012487553032) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 828739301008506892) (lf 16040943823) (lf 16040943823)) (node (lf 3375473) (lf 134153975185456) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1098989371698790450) (lf 1106053)) (node (lf 26940786663433) (lf 927847081589604368) (lf 26940786663433) (lf 26940786663433)) (node (lf 100948774286038799349235726) (lf 1004393985764278284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541484) (lf 882782497342357516) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 878294296783290396) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 1008911876090232856) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061472918) (lf 129757338239012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599021) (lf 7969795161945964691476) (lf 16980599021) (lf 16980599021))) (node (node (lf 85771907383428) (lf 1080963977066709046) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 106389051217826615441096736) (lf 134153573490756) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326221) (lf 1044936275599491108) (lf 3326221) (lf 3326221))) (node (node (lf 778267) (lf 123156242038880) (lf 778267) (lf 778267)) (node (lf 1613957) (lf 8855365002464456196160) (lf 1613957) (lf 1613957)) (node (lf 16175145191) (lf 1044909887320260616) (lf 16175145191) (lf 16175145191)) (node (lf 3342663) (lf 1098976177022189610) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 107213658325008) (lf 1098997068682952760) (lf 872488965)) (node (lf 128105521160359) (lf 1008926169741606928) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271053890756686) (lf 134149814607884) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554908754148) (lf 8707745985290935238668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301723147) (lf 1080971123422527516) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 1080987063388209176) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 134153237741606) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 1098993767732101140) (lf 1007735) (lf 1007735))) (node (node (lf 48932092846089) (lf 1080971125435793466) (lf 48932092846089) (lf 48932092846089)) (node (lf 11584834533905444192282) (lf 9298239969427482083368) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 134153975185471) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 990907372917112868) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 117653515730960) (lf 1826959) (lf 1826959)) (node (lf 14564253833) (lf 8265123242996786741326) (lf 14564253833) (lf 14564253833)) (node (lf 15906726091) (lf 1044909887320358920) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 1044932977064558640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 882786900221427845) (lf 119859854393360) (lf 1098993771087544390) (lf 882786900221427845)) (node (lf 1053937981793255562) (lf 1080949679992307736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 8707908114877520871436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44533509398541) (lf 107213658980392) (lf 44533509398541) (lf 44533509398541)) (node (lf 169328549068820) (lf 8264925057125391384604) (lf 169328549068820) (lf 169328549068820)) (node (lf 68725987057755) (lf 107764957872176) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 990883183660941348) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 107215269593152) (lf 14698111123) (lf 14698111123)) (node (lf 138551351525532) (lf 927837188803641390) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258149) (lf 1062968272133914712) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 91264834207782) (lf 3522863) (lf 3522863))) (node (node (lf 123158188531868) (lf 783718697226534928) (lf 123158188531868) (lf 123158188531868)) (node (lf 12175328519692063694914) (lf 1080981566367072342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 666609713080860684) (lf 16980517101) (lf 16980517101)) (node (lf 3490145) (lf 990899676335603760) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13745036271623) (lf 107214866432024) (lf 8560280157574954451026) (lf 13745036271623)) (node (lf 91276186993368266130636814) (lf 927837185984806936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426915254343) (lf 122608700391460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315739) (lf 1098969578475929620) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8265123215508996046876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 882810542271004722) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 107756703318052) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 1008923975214694486) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705503264) (lf 8855364996966898057270) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577798375) (lf 630578717843881992) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 8707908129171172032550) (lf 3375425) (lf 3375425))) (node (node (lf 127005338443943) (lf 1008901980485435408) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 860288693024784392) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 945832893064970252) (lf 16040714415) (lf 16040714415)) (node (lf 3482023) (lf 129749620490288) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1098997068280299570) (lf 1597573)) (node (lf 31339370061861) (lf 1080969471201902608) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 1004400582834143244) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1044912086343614476) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 981897974504865816) (lf 4362477609) (lf 4362477609)) (node (lf 8120901719) (lf 122606686961702) (lf 8120901719) (lf 8120901719)) (node (lf 17249050869) (lf 1098986071150592020) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838675991) (lf 1135014320695902262) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 8265069178910537269288) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890961569) (lf 122608834707526) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490065) (lf 972885277557686308) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 131952335061104) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 6567788562548890320904) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342667) (lf 1098979475557122090) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 107214597963792) (lf 1098989372906750020) (lf 1409392645)) (node (lf 127555698237606) (lf 1080987063388209168) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 16913440996) (lf 1098989369148653580) (lf 16913440996) (lf 16913440996))) (node (node (lf 13892706443) (lf 783718705078321192) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 1135039055815114776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 8560280123490093989908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1135014320964337722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824107) (lf 819750797746552878) (lf 12550824107) (lf 12550824107)) (node (lf 1892547) (lf 122610042732624) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 1044953867785797668) (lf 3473695) (lf 3473695))) (node (node (lf 2214830097) (lf 8053260304) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 8855446074954330406990) (lf 15637979273) (lf 15637979273)) (node (lf 16846250187) (lf 1098976174740488200) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 891813885987192880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 131954482479120) (lf 134153975234634) (lf 4765048839)) (node (lf 3288686605) (lf 837761893560287256) (lf 3288686605) (lf 3288686605)) (node (lf 5973368853) (lf 1062972117538930708) (lf 5973368853) (lf 5973368853)) (node (lf 13872496543862660726840) (lf 765693303332306964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 8855256896282189807644) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 14965932080) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 93461709930532) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 8855446057362144362542) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1044957723861254236) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 134151559053350) (lf 3522869) (lf 3522869))) (node (node (lf 417827) (lf 927833887449874448) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 1080983765390327898) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 666609716033650700) (lf 7584211023) (lf 7584211023)) (node (lf 3195235) (lf 108857020432432) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11342520455) (lf 113262784528408) (lf 1099005866923589720) (lf 11342520455)) (node (lf 131403384971431) (lf 1080959575597105176) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 122609103093796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1062954527366152242) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 115454224236580) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378013) (lf 117660831383638) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119008) (lf 8855446061760190873654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 828755793683021866) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 837769590141796368) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 105012487913480) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129722695729) (lf 1062926485121433612) (lf 62129722695729) (lf 62129722695729)) (node (lf 3375481) (lf 134154512121904) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1098986073566511160) (lf 1597575)) (node (lf 57728185999397) (lf 981897974504865808) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 122604942393356) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 7231952416195958210572) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946263557) (lf 927831143905607708) (lf 1946263557) (lf 1946263557)) (node (lf 7583834161) (lf 981902372551442456) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882073) (lf 1004410480183771174) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527069) (lf 1098989369685524500) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 927848738104918074) (lf 14429642899) (lf 14429642899)) (node (lf 12886417590) (lf 8855401018067335692328) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564941984) (lf 1062972120894373958) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 134153706717220) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 138551552344184) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 1008911877701107776) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 765686706665242632) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 8707836073776157229098) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 105564055535632) (lf 134153572581444) (lf 4630683653)) (node (lf 127555698237576) (lf 1135039055815114768) (lf 127555698237576) (lf 127555698237576)) (node (lf 63228026183699) (lf 122605479002132) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 134149814485004) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837190347636870) (lf 878307491728326696) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 8855193845887406506012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1004411579963850794) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 1099008061383475220) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 6107144219) (lf 6107144219)) (node (lf 16845856939) (lf 837765196256067630) (lf 16845856939) (lf 16845856939)) (node (lf 1925283) (lf 1004423677276291154) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 134155183292452) (lf 3309863) (lf 3309863))) (node (node (lf 4362346521) (lf 819740897712504848) (lf 4362346521) (lf 4362346521)) (node (lf 127556637982856) (lf 9298239990318203011150) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 945830694042075144) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 972878680487821360) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 138551552344080) (lf 972892974139195472) (lf 13355786375)) (node (lf 7315218445) (lf 981877083783626776) (lf 7315218445) (lf 7315218445)) (node (lf 6241853509) (lf 122606686879780) (lf 6241853509) (lf 6241853509)) (node (lf 8389615723) (lf 81369229459476) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 927848737299611694) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 8855301932278463594524) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 127550328922160) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 945849385739436068) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 1008919579315667022) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581247) (lf 9298239972726016966702) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1062977062656868447) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 8560172046994641551398) (lf 3506487) (lf 3506487))) (node (node (lf 335909) (lf 92367030124560) (lf 335909) (lf 335909)) (node (lf 14698504331) (lf 1135039055815180400) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 1098959682334261260) (lf 16175194347) (lf 16175194347)) (node (lf 3228009) (lf 1062958370958917680) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2885787659) (lf 123156241842200) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 927841584031383576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 122609640030244) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438235534573676) (lf 882786895388868628) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1946361877) (lf 878307492667850806) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1044940129259290680) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 129749620228132) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 1080983768276009050) (lf 14832345229) (lf 14832345229)) (node (lf 680003) (lf 864793391090106426) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1098959682065825800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 93463857463338) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 1008906378532012048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970471896088716) (lf 134153237495816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991999184944) (lf 765688905688498188) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3506553) (lf 134154914824240) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 134156257165360) (lf 286725)) (node (lf 22542605918217) (lf 1008908577555300368) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806791) (lf 105012755988492) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837160) (lf 8707628891700623392780) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403029131) (lf 13087211544) (lf 10403029131) (lf 10403029131)) (node (lf 4362477615) (lf 102262634922008) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571270) (lf 127556167467044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 1044916484390125588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85771907383428) (lf 981891933365026870) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543145) (lf 819747499211669544) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 1004423676336767044) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 891813885987192868) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 1080987066810892384) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 7896134310629814681664) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 909801896485879816) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211591) (lf 134151827488810) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 89620666875920) (lf 134152767275064) (lf 1597587)) (node (lf 57728185999369) (lf 1008923970718318608) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 1044940126306500620) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 8707691942095406694412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1008895937198424092) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 1080983764853276696) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272279) (lf 1004423674323501094) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 1062930883168305172) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 1008908582051905594) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 1008898683561574440) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 1004421477716131914) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 129749620490276) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 102258473893904) (lf 1237135) (lf 1237135)) (node (lf 15637995717) (lf 8855401038958056620110) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 74772159791112) (lf 7181262891) (lf 7181262891)) (node (lf 3375445) (lf 828760191729549360) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 117658683621392) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 129205167055019) (lf 864776894657298456) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 1004411578487455764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1098997065730162700) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 1008898686447255592) (lf 18143082815497) (lf 18143082815497)) (node (lf 1387139474911428628) (lf 7084333436405832597532) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9224371956382669815962) (lf 134153237774378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 91264834125860) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 16980123805) (lf 864786794020339758) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 1004423677678944344) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8707628905994274553894) (lf 3408175) (lf 3408175))) (node (node (lf 12953329821) (lf 1080949679992307728) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 8855446079352376918102) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1098999264485015560) (lf 16980484331) (lf 16980484331)) (node (lf 3408225) (lf 107757508788272) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 100066497314840) (lf 134154914824272) (lf 13356032135)) (node (lf 1351139265060569100) (lf 819750793317302296) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1531274456747098132) (lf 105015306240036) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16980599019) (lf 1062930883167944724) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 8855364982673246896156) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 16376127536) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 134151827439652) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 1135020366734786638) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238511067168) (lf 8855301946572114755638) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047274535) (lf 134156258107500) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 8560262118987189125158) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 927837185984806928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 122604673597448) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 882782497342259212) (lf 16040943791) (lf 16040943791)) (node (lf 3408241) (lf 118753162035248) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 972875381953134642) (lf 1138821)) (node (lf 57727649128487) (lf 963875879145439248) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 860280996711710732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 76971183046668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622097) (lf 1080969471201902616) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 16376127524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 8707691946493453205524) (lf 16980599005) (lf 16980599005))) (node (node (lf 10470203524) (lf 1080971125167358006) (lf 10470203524) (lf 10470203524)) (node (lf 8120639529) (lf 8855301938875533361192) (lf 8120639529) (lf 8120639529)) (node (lf 106390194929471084095537184) (lf 134153572704324) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375377) (lf 1062950674377408548) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 123158389522528) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 927847084408291392) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 1062924286098178056) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162443) (lf 7969822195638356869162) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 95668450738192) (lf 1098999267706241080) (lf 1409359877)) (node (lf 128104447402121) (lf 1080983764853276688) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791076880) (lf 134155385012236) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16913441010) (lf 1098986070613721100) (lf 16913441010) (lf 16913441010))) (node (node (lf 5301723143) (lf 107212853674012) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 123153356161048) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 134155385225254) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 8117540251321749930004) (lf 1007727) (lf 1007727))) (node (node (lf 84626873552489231146975240) (lf 102265521111098) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957909034) (lf 1134999473396580392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 134153975357514) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1044950569250865188) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 119852807421968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 8855419053356566134862) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 1062924286098276360) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 1062947375842476080) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 123156241842192) (lf 1098997069622476870) (lf 1543577607)) (node (lf 1053944578863022218) (lf 85769960259608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 1004421474092253204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417176) (lf 1099005861823315980) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 44533509398537) (lf 1135014319756378152) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 122608834625584) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 1044926379994693668) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1135012670153392192) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525532) (lf 8855401021365870575662) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693637) (lf 1062972122102333528) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 972868784883105830) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 819747494782369808) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 8855446081551400173658) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 666609713886167052) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 1044942872669356080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 105564055535640) (lf 1098999269451071570) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 963865983540641816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 108864469516324) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315707) (lf 765693303735009300) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 95668451344430) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 981870488727535644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 1004411580500721714) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050817) (lf 108856349163556) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813397) (lf 1008923977362178134) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268019740704) (lf 927841586850152502) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257863) (lf 6789032397843495747592) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 1099005863568146470) (lf 3408193) (lf 3408193))) (node (node (lf 100616656707719) (lf 1080959575597105168) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 891817738707189768) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 972854491231846412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506545) (lf 16375218224) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1099005864373452850) (lf 1138823)) (node (lf 26940786647049) (lf 105561169854480) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 1004410478438940684) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 1062926485121531916) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 878304192388087836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670225) (lf 1008919572671741976) (lf 3288670225) (lf 3288670225)) (node (lf 5973401625) (lf 860285396503117862) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653533) (lf 7748524305053594992660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691175955) (lf 864793393975787578) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719529) (lf 8855364989270316662824) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564942040) (lf 1004418178912763974) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522833) (lf 990899676335603748) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 131954482544752) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 8855419045659984740416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 6789149491433807593480) (lf 15638241449) (lf 15638241449)) (node (lf 3359055) (lf 8707746001783609655338) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 102265520603152) (lf 972885277557784644) (lf 2483134469)) (node (lf 127554691580040) (lf 123153356161040) (lf 127554691580040) (lf 127554691580040)) (node (lf 6107619411) (lf 1004393986301149204) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 819747502097350696) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 138546787581976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 1098999265290321940) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 927847087293972544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550824091) (lf 9297978763947629002798) (lf 12550824091) (lf 12550824091)) (node (lf 1892515) (lf 122610311200848) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1062968266563715108) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 138546786795536) (lf 4362346525) (lf 4362346525)) (node (lf 15638143113) (lf 1008919574282502222) (lf 15638143113) (lf 15638143113)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 909828284765110320) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9597689991) (lf 10939727888) (lf 1098993771355979850) (lf 9597689991)) (node (lf 7315267627) (lf 864783491727163416) (lf 7315267627) (lf 7315267627)) (node (lf 6241804357) (lf 134153237594132) (lf 6241804357) (lf 6241804357)) (node (lf 113643749955258445145505848) (lf 81367081975828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072136) (lf 864786796906020910) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 819740902141902876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 122609640030256) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 828755793682972708) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 981897979403911246) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 1008901982096457774) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1062972122370768988) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1098976176753754150) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 963862685005709328) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1080987063925211232) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 7969660049559096819724) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 945864778902454320) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11342520453) (lf 117658683621400) (lf 1099008065946878040) (lf 11342520453)) (node (lf 131403384971407) (lf 95665565057048) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 12818448420) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 1098971777499217940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1080949680529866780) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 134153237839922) (lf 794719) (lf 794719)) (node (lf 1157563658807279808) (lf 118753161773092) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10537312397) (lf 1135024766928781398) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 1008906380142968886) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1098955284019249160) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 882798990016774186) (lf 3522881) (lf 3522881))) (node (node (lf 6715398561535624495238) (lf 864791188308672528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120959836651660) (lf 1004418174752014344) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722499121) (lf 134149814124556) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408249) (lf 990910671452045360) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 8707755016679445807160) (lf 1204363)) (node (lf 57727112224777) (lf 1008919572671741968) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 1004418175020449804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 7305739392490930634764) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 927848736091652124) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703057) (lf 1008923970718318616) (lf 7583703057) (lf 7583703057)) (node (lf 8120967257) (lf 1004411579695415334) (lf 8120967257) (lf 8120967257)) (node (lf 16980549869) (lf 945837291111841812) (lf 16980549869) (lf 16980549869))) (node (node (lf 12282159239) (lf 963872585778118714) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 963862687287787560) (lf 12416630952) (lf 12416630952)) (node (lf 1153045214564909216) (lf 134153707708486) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473689) (lf 972888576092618788) (lf 3473689) (lf 3473689))) (node (node (lf 1269911) (lf 85763786211344) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 1080969471739166784) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 6789167505832317108232) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 1098997067743428650) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 105557613084688) (lf 7969939303522319876164) (lf 4630814725)) (node (lf 1400875) (lf 138546787581968) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 7969939272735994298380) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 927833893154439208) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825623077) (lf 756690507358601244) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675210) (lf 972882534281707562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 765703198936973348) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 981890282822516800) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 7600923345159537033262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1044957723190165586) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1062977062656868388) (lf 3326247) (lf 3326247))) (node (node (lf 6509830169) (lf 837755296490422288) (lf 6509830169) (lf 6509830169)) (node (lf 1044953874094915720) (lf 8265123247394833252438) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8389533805) (lf 972852292208951304) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 990893079265738800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 89620666875928) (lf 990907372917112912) (lf 11208351879)) (node (lf 3288637453) (lf 1008898681950502936) (lf 3288637453) (lf 3288637453)) (node (lf 6241853461) (lf 105014769303588) (lf 6241853461) (lf 6241853461)) (node (lf 8389615707) (lf 945837291111481364) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422773267) (lf 963865988708352046) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 864776898415689756) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 129749620351024) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 972870983906312228) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164980977407000588) (lf 1080977171206242382) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564859) (lf 1135002771931463726) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 134155989409896) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 972868784883367974) (lf 3522871) (lf 3522871))) (node (node (lf 303109) (lf 1134999473395925008) (lf 303109) (lf 303109)) (node (lf 8634058124478159274122) (lf 122605479125012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 747674506507878412) (lf 16175194343) (lf 16175194343)) (node (lf 3309929) (lf 134153706717232) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5033271307) (lf 123158389325848) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1008906378532012056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 118760074313764) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711438235534573660) (lf 81369229557780) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1677893637) (lf 927841589735833654) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558553) (lf 783718702192640040) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 134153237889080) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 16374956068) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 1080983770423492698) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 8265069188806141919290) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 747672307484622856) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 972870983906361386) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 1080963973643681808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137633420) (lf 134149546172424) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279995991998988336) (lf 6567806579146423091212) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539321) (lf 1044956066809086000) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 1098979476093993010) (lf 548869)) (node (lf 57727112241189) (lf 1080966172666970128) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 122604942032908) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 1098971776962347020) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476770955) (lf 138549404860440) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 927847081589604376) (lf 3288719377) (lf 3288719377)) (node (lf 8191327264458147414166) (lf 129755190755364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599029) (lf 1062930883168043028) (lf 16980599029) (lf 16980599029))) (node (node (lf 10470203538) (lf 1008906383028650038) (lf 10470203538) (lf 10470203538)) (node (lf 4362543129) (lf 8855274917277769089064) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800657) (lf 1044942878508122180) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 101160438923300) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1080987063388209219) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 8043708263219759530048) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 74772159692808) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227975) (lf 801734197529428010) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 107212852920336) (lf 1098993770148020280) (lf 7158066364012550996100)) (node (lf 89464347826477860678565896) (lf 1080981565829988368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 62127843434513) (lf 1062954524816015372) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 1098979473543856140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 119854821228568) (lf 1466419) (lf 1466419)) (node (lf 15034163414) (lf 1062954526560845862) (lf 15034163414) (lf 15034163414)) (node (lf 1056887) (lf 134150351355924) (lf 1056887) (lf 1056887))) (node (node (lf 48929945329673) (lf 1008913531397734458) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949035) (lf 9298167911833444024360) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 1004423676739420234) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 16375218212) (lf 3440925) (lf 3440925))) (node (node (lf 1564823) (lf 105557411430416) (lf 1564823) (lf 1564823)) (node (lf 13356277897) (lf 963883578008715342) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 972852292208689160) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 97861903990832) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 117660831105040) (lf 1098989373040967750) (lf 13221601413)) (node (lf 837765199679471754) (lf 927827290380009496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 1004413777510744084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1112522164304265398) (lf 8707854071681992327180) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26939175837705) (lf 1008913530189774888) (lf 26939175837705) (lf 26939175837705)) (node (lf 169328549183524) (lf 7600842270470639566876) (lf 169328549183524) (lf 169328549183524)) (node (lf 1810525) (lf 105015306240048) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 945847186716147748) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 14698127515) (lf 14698127515)) (node (lf 12886425756) (lf 9298023799943902789678) (lf 12886425756) (lf 12886425756)) (node (lf 7315726437) (lf 1044953867785855064) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 828753594659766310) (lf 3457327) (lf 3457327))) (node (node (lf 15100813469) (lf 85769960259600) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 1008923972329013334) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 8707908112678497615880) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440993) (lf 945863679390810160) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 134155183292496) (lf 7305658333200028598407)) (node (lf 1433647) (lf 837765192095219736) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 105015708942372) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 134150350995476) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 927827293198991388) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 16375341104) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 97859890708516) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361549) (lf 1135020368882270286) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705568816) (lf 864791192066850870) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 1098997067474993190) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 963865983540641808) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 1004393985495842824) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 909804095509135372) (lf 16040911055) (lf 16040911055)) (node (lf 3441009) (lf 120952453726256) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 134152364621874) (lf 1204357)) (node (lf 57728185999399) (lf 981890277923356688) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 105012756086796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663525096) (lf 972854491231944716) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11476885643) (lf 878297595318222876) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446959) (lf 105561169854488) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 16375341092) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 1098979474080727060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 100066497855542) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 864783495485456424) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929471084095471648) (lf 134155385471044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408145) (lf 134152767078436) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 1135030262339436640) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 8043744292016778559552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257833) (lf 134149545689096) (lf 15638257833) (lf 15638257833)) (node (lf 3195211) (lf 8560118005998136262698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 107214061027344) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 128105521160329) (lf 119854821228560) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271052884099088) (lf 105013292859412) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443654372) (lf 8707754992490189996044) (lf 16443654372) (lf 16443654372))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 1135030259721961496) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 105014769352746) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 8707836061681529323540) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210772) (lf 107214866939962) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751532957909018) (lf 8264961095818015064110) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 134155385520202) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1062964968028782628) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 123151744958480) (lf 1318945) (lf 1318945)) (node (lf 15638143173) (lf 981897976518230094) (lf 15638143173) (lf 15638143173)) (node (lf 16040943819) (lf 134149545787400) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 134152364376112) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 123158389325840) (lf 1098999268645765190) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 783718697226534936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853523) (lf 1044957719029415956) (lf 6241853523) (lf 6241853523)) (node (lf 13872528070710259417144) (lf 1099008060846604300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82208726765350394861289480) (lf 819750800632234030) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 783712105122873372) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 12818448432) (lf 8389369947) (lf 8389369947)) (node (lf 1827007) (lf 1062940778772611108) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 1135014321366990912) (lf 14698373275) (lf 14698373275)) (node (lf 16912957596) (lf 963865985822670894) (lf 16912957596) (lf 16912957596)) (node (lf 7315693605) (lf 134154915668056) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 1044926379994775590) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 837761893560287248) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 1008926171352268890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 6789068428839538032652) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539297) (lf 1062957271447273520) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061023700435124228) (lf 107215269134360) (lf 1098999269853724760) (lf 9740061023700435124228)) (node (lf 91277957943850287122137102) (lf 981880382318559256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215151174) (lf 122608834625572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 107214061633582) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1004421476105519154) (lf 16980353181) (lf 16980353181)) (node (lf 17248952545) (lf 111055640854564) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 1080981569252753494) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 8855401025763917086774) (lf 12953526433) (lf 12953526433)) (node (lf 15638257831) (lf 7969624018563054534664) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 1099008062591434790) (lf 3440961) (lf 3440961))) (node (node (lf 127005875314855) (lf 95665565057040) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 1004411577682149384) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 990868890009763852) (lf 1974385) (lf 1974385)) (node (lf 3539313) (lf 972892974139195440) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1099008063396741170) (lf 1204359)) (node (lf 57727649128485) (lf 1135012667535654928) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 1004411577950584844) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 134149814222860) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1080977167783411736) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769431) (lf 1004400584578973734) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050861) (lf 1098987170662236180) (lf 17249050861) (lf 17249050861))) (node (node (lf 5838921751) (lf 878307492936286266) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 927833890268758056) (lf 105565532897448) (lf 105565532897448)) (node (lf 1013431976714764448) (lf 1004421477447696454) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375385) (lf 1044942872669356068) (lf 3375385) (lf 3375385))) (node (node (lf 1319055) (lf 1135039058432458864) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 981890279936835648) (lf 14430101703) (lf 14430101703)) (node (lf 16175145129) (lf 7969741112153366380552) (lf 16175145129) (lf 16175145129)) (node (lf 3440975) (lf 8707755008982864412714) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630618117) (lf 107214866432016) (lf 1044942872669454404) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1135030259721961488) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7718232147) (lf 860280997248581652) (lf 7718232147) (lf 7718232147)) (node (lf 8121147479) (lf 990868890010124300) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 878301994170105896) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 6420223628153316507676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 8707908119275567382548) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 927848738507571264) (lf 1269787) (lf 1269787)) (node (lf 16845856947) (lf 8264979110216524578862) (lf 16845856947) (lf 16845856947)) (node (lf 1990891) (lf 16376389712) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 134154914824228) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 756690501989793808) (lf 6509830173) (lf 6509830173)) (node (lf 127557845958852) (lf 9298167932724164952142) (lf 127557845958852) (lf 127557845958852)) (node (lf 15772246187) (lf 8707691939896383438856) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 101160438923312) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 13087211536) (lf 1098997069890912330) (lf 10134560903)) (node (lf 2885984269) (lf 927833887449874456) (lf 2885984269) (lf 2885984269)) (node (lf 6241804309) (lf 134155385077780) (lf 6241804309) (lf 6241804309)) (node (lf 13872528070709319761976) (lf 828743699055018004) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1812111379) (lf 878307492130979886) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 837755300651417628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 122610042732592) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 882798990016725028) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 981897981551394894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 9298167915131978907694) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 134155385667676) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 7969822193439333613606) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 1008898681950502928) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 9298240000213807661152) (lf 13893197963) (lf 13893197963)) (node (lf 7449960495) (lf 8559955859918876213260) (lf 7449960495) (lf 7449960495)) (node (lf 3178857) (lf 972886377069330480) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92368171745412) (lf 117660831105048) (lf 1099008067020619880) (lf 92368171745412)) (node (lf 131403384938639) (lf 1135002771930857496) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 14965932068) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 801722100888240148) (lf 2072701) (lf 2072701))) (node (node (lf 172051) (lf 878304194132918326) (lf 172051) (lf 172051)) (node (lf 3825655849) (lf 7084333443002902364200) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 134155385323570) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 120952453464100) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1080963974181027894) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 666607514057605128) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 891806189405732906) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 927841584031383568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129755929673868) (lf 1062954524547579912) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129454063665) (lf 7969741114352389636108) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424633) (lf 1044953867785797680) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 123156241842243) (lf 972878680488017976) (lf 1335435)) (node (lf 31339370061833) (lf 1080977167783411728) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 972882532268441612) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 828739302619283468) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 10537246859) (lf 10537246859)) (node (lf 35737416572945) (lf 1080981565829988376) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288921) (lf 1004413778718703654) (lf 6510288921) (lf 6510288921)) (node (lf 16980549853) (lf 972858889278717972) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897448) (lf 8855419032465845207080) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 134153706922054) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 134153975185444) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 92361661284368) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 9298239982621621616704) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 7969759126551875895304) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 1098999266766716970) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 107215269134352) (lf 1098993770953326660) (lf 9463472261)) (node (lf 3959808043) (lf 756690501989793816) (lf 3959808043) (lf 3959808043)) (node (lf 120410953375891) (lf 860288693830090772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 8117540246923703418892) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 927848736896958504) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623061) (lf 9297915703657241051164) (lf 3825623061) (lf 3825623061)) (node (lf 8191345281055680184474) (lf 1004421475568648234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 91262686642212) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 981891934036115520) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953542813) (lf 7896071250339426730030) (lf 12953542813) (lf 12953542813)) (node (lf 1990819) (lf 1062972121699680338) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 134155988697124) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 864776894657298448) (lf 4362346513) (lf 4362346513)) (node (lf 127557845958792) (lf 8855419057754612645974) (lf 127557845958792) (lf 127557845958792)) (node (lf 13429788193594314408036) (lf 990866690986868744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490139) (lf 1044936275599491120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 107212852920344) (lf 134154512121936) (lf 13355835527)) (node (lf 7315267621) (lf 1080956277062172696) (lf 7315267621) (lf 7315267621)) (node (lf 5973254165) (lf 122606955348004) (lf 5973254165) (lf 5973254165)) (node (lf 8389615675) (lf 972858889278357524) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 7896134290838605381660) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 129755190755376) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 990885382684229668) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875768844) (lf 1080977173353726030) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564855) (lf 8855274924974350483510) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 134155988697183) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359035) (lf 1044926379995037734) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 819750793317302288) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 1004379691844468744) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 765688905285795852) (lf 16175194319) (lf 16175194319)) (node (lf 3342697) (lf 972888576092618800) (lf 3342697) (lf 3342697)))) (node (node (node (lf 5033385995) (lf 131952334995480) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176664227982) (lf 1080963973643681816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 122610042732580) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553884) (lf 945837291111579668) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 204821) (lf 927848737836482614) (lf 204821) (lf 204821)) (node (lf 66524816023607) (lf 9297942731852075089960) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 97861903990820) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 119859854639194) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 8855446063959214129210) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 765686706262540296) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 990885382684278826) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 100063611633680) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 134155384979464) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 6789167508031340363788) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3187075) (lf 134155183292464) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad60ec82b48573076415c424f83ae093a1d0c37f0741112e1c1844a890b140424244878a02121a28cc4fd0a3146ae2ef909e898b13fc26244c189fe130225fc4ff097d130e27f84c28a2f13f428b451589fa145228dc4fd0a3545ee1bf91aaa2cb0e0c8b2515583ae45522a0c54122f5435628090d4a1f3076487c50d986be4362860c1d5218146ee2f0860ca37304bc8dbc7c70e371fe438d427d83ea07ec2b9827ca36b09e405a8076a36714c4315473f8ff21cfa3dbc7cd0f6d1d663fc8758a36301740d651af8bc2181a8d6c6d104ee06b28d5c0650af20e828d4c0b50162009a8d3c4f50dce14328d2c295052e284a224c3830891468e26b917ea3431b7c27c915d086a1eec3de8813100e1f0c3d89135030211c28cfc6df093a135c8cb81b70f9e0564396c7770e5945fe0e1917ea2bb04f4330843509653c468ae8f111cb2115c78a451189ea14428cec4a1093a124c54e519b8bba176c2a151998f8e1fde3fc87f6a32f13d40db84d70a1946565c884351729464e2b78598a32301648c7c04100ed4636749904108a640fa8c5ceb52086116483651898d6e1afc35144498c4a11228c3cc571a86116468751859fa23a2422c8ff2889303c42245183919622140368856a3031ba487e91630a8545fe27a86e70a1a4414319517d870216dc2a1517b8a66006c0fd517980b201da8bbc0e7089545d6009801b00ed45ce8b19166a2e3005c03b516f88a6116463f83b118d545b68b68455089e3c4a8b6cf2908b63c428b4d169190545ae28084fd094d45a663d844f18fd459e02c81faa2cb13fc2808444a2c715dc2b986d0a2c30a445a2515f8706039c224515da2ba397422a8e60a2bb118422c8f2aa1fb1ba487e515b870611223e0c56300a2161403887dd0e0f1f0438351599fba3f8c2008fec9c6738c471984011c7540c68189033080240ea85cc1d50ade07da3a1d0b90e85455e053826ea2ab16dc049824ca2a71b5433e427f86c209fa8a8c5490b09453e13d914d8bd217942a1451d8dde14728a5ca4d013226ca6e7d14b0256049c6e7514b9c4204946ea43738de60dca8a4d1491b4603247045149819603346b64d9d9b3a39bc0938f8ca28f1b5c33e514586ba185c30d833c8eff1f043bf5143820e18b48a0c345064144fe2ac913d8d3a18aa6e2c69f0c5937066e284571b8144ee29385290ce942862bc90a0a27304040ac51378aa615bc3315135893a1432899c6f30a3544c62ea83590522029c136436b86a6070c1b5512f8baa16f42fe512d8db60da2895c4f50dc610a4287512986ea15341c351278aa63c62892c37f0a0614041d051238de6448627e81c90a391136078844c85ab0d5c16a47058e0a1dea88fc031070d44761bf805f01720e8288dc2d921410abe01390a7055e0bb288cc5012152009c0a081aca22f1dac88ac8130e85444e3e28725900e1c92888c4a32191443e85c87948cc7199433185429b4b3bc47a582051b4944362d785ec83f307540fc50a183aa4282885c35b06e544262aa8598a20f04ec25a441d8a0602e420e51058ee61f2e3e687caa207011485f8026a203198409e832ea1ff0d7433890fd8bb61b4287dc1c906e543e631280f1056d43de30a862ea1eb159c02983948e0b200438250f38bc2182a878c0e521dd436e86d902aa1df01140ba8102a1db1ba435150eb8f5e204c38b50e98df21de2873c17501454396051816102d606b2871c05700aa002c86f90e1867206b23f0c7f10fc1437e0b880a2a1bb059c0d650db9e121564814825f1f754366322812105d91e363c687ff0ef1435e30186010da1435632281210911434e38f87cd0ff543462ef860aa19f065c0ca827f0d8e0bba866c5ad0a86008412650cb8bc209fa864c357022218e416b86550eaa204c3f950c79362271407c81071cad043633384c0820f043400781069ae7431c12f825d1ae5431e6b482611b19431604380a2a18713f428e50c18ade08ac16f806103f5183e85f81028c13182435c860ea17f038c07081aca16b120c3234739a16a1ce220ec5eb083942f61b0827ca1230764848473d8a061072380c7010e7942ee39d87898f821e2285cc8130fc51e0e3ff878c8df31be43c150b7800a00042b281e2a16b1ffc3eb50b38f0a1e3a858c00700021f662b183928df71bec3ec47858df61e1213cc36104f142be3ff8738a15b039c08550ab8f921c463f58710a153046c08f8026a14f047408c8026a14b029c14680d4a147182c2a9860ca14301940fd509f89fe0f4c20e509d8ebe204c401463386a60daa316c6330a5218b25b3cb6706120bd41828b0496cf42745b382f7161d427617d830d160129e684e909f061e0bec53c509fa13a2d9c17c8a8ea13b0c2417a830715013e0e7028dfb04c63e0a702c25f04ba0944702509b9bc23bec12d8ed2a1333cd477a82611bd9425e7a08efd04c237d284ac26304be385a849c49f093a1244550502f8bee17d4817509181ca186c15b508f88aa409a846c2d90635422e0ea8531055a07f2844d089128e20fc14888d6a1134224475828d10a5422614782a5105d421e35e86bb210b017403081aca1070a3c15289eea103420424e8493177942065e78491178141fe022810aa0fb41f483f802b005e372a83fd07d1aee00d46b3507d805a00cc01c8d68a0f714fc29e807300ea009a83cc1c306d1) (ReplayFast.packedGroup 6 0x46dc09a52978aba18ba94ac38d081d4a2e2ea80a70f3a1e5438a874b0fc64a2a949c5d5014e1f0c3e491150e221fa4945d1312516034a948c63d0da14a3e2ec840c8c3f187c368528d8bb209b2945c25b0bf94a263b992878f9614428d0c0a70baa4682942c6db0c654a0e053828d01a54a0626c86d90a1d49fe09c865f066149f6377851aa4f716b41244e0184ba380293cc6ef241d49de36d9272a4eb1bc430652738c6619fc938c7f10ed949be0f382ef034a432a8fac6e923e949b611f833089db1bac276526b89d6071c40952698cce499e0a39216a3cb47942fe52658a2246dc09952638dc6473c89552618786103292bc09924ad497e034925d83be08d292dc27904fe179412652598b9648da90ac4e90dd6485292bc29d014e08fc069913124ab4454386525386d2478c0995251a14e0bba927c0af081d493626c91f8a49719cc26252498bc2491e2cb860ca48b03ec09751f9836e10a414e8099225647e43e481890e22034a921c11708e5490621482a523e547be2e991eea47f0a3405391fd8c6647f406942b18cda0524158833ca4771754147923aa47b090c13c523ba4061fbc2fe52398e4e1c6c09752378b2e182291ac3dd07ed203e396880ea25f165c897523384c63802918c13d0cc20cc2917ce0304c63e6a916c2ab05d148ae02c81f8a45309647a152278ba2182a912d1cf0a1d488e2b781f889db071c276851aa44313a428d521f828e130a90ec65d0969486e3b4880ca433024c1fa521787a6130a8fcc1b723f148560e4851aa4270f5c04a521187a610728f0c65f214a175411f87e3222a1d7c8f0826ca41f071c8e3520d87a6482e0a78673098548261cb841aa40f03ec0ac52058d8e122a901c1b524031b9431951ff8ba209b28fec7130ee547ee373863288130e3420451f9a25647de889815aa3eb172c86851f38dce18cc8f8d1050a1d47be054840ca3db1c4406a51eb8272056a8f4c66709851fbe3ba87eea3cf1c9438c51e5a3b614428f1c71f0ee547860c48330a3bf04ec32e84350965477628791db8f961fb28ecc7950e19475e2f090bca3ab17ac85e51d38bb209ba8c0d1810bfd1ca63888728a3a31fc43ea51cf8cfe47363f887c4a397084477c51c986b60dca8e3c4eb0a35471639b87c2a3870714885405780aa015c0d651c1898e146a8d6c5530b3146960c887d2a343034c2fe91818e2a1fba8b9c5df083d457600a8076a2af154c8c9514f8bbe181289bc645226b0e5c245513381520352897c5df0c1944b63f485fca23f178413d511181e2189415c51078016005c08550fd83aa460287dc3612359439602290e4855f0d7c15750e3802a438a873c04521cd09f60ea827ca1bf18dc8d050cf86c2453a866c1d522e5432636f9134a14b1b5c89750798606432240ec1d72199206e181911090330a4c8d2481789ee4572332c66521f920561ac9156902713f4899480783aa44da402c353225920061ba911e8fff1bc430547f989ee441a0ccc199219d1fae37790fa8fb30ddc3ec47cd807e437a1b6c35306d909b61ac826c8f7f06fc852450f89ea143a1c7c377071d0e561bb839485af0d5c16b41e583a207920f1c1d103c509be1ac826e84d70d6413543cf86f20f3a196c35506591dde1a9907886d30d4c1b4436786a60d9a1b2c35306c90e1e1ba838687230ddc1c8439386ee0e4a258c4f7096112d627b84b4881b13ec206472f8eee1cba3bac7770ee91d9e3bb87668ebb1ddc3ae47538eee1d4a3a5c7770e951c563bb871483231f340c847ab8f9a1eaa395c7cd0e551e6e3e6879a8ed31f343df47138f9a1c4a38fc7cd0e3d00263b480088e171da438547098ed21c223f4c7eb0fd11e663f587988e8f1fac3a347a98ff21ea23a8c7f90ea11ece3fc87b28fe3201c40247bd900e1ef23d3c8070f4d1d8640387608e9f201c3a74741900e1d0239bc8130e6d1bfe40986fe8f77204c3dd47af90261eba3cac8130f291d7e409875e8eab204c3aa413f8fe204fa3d1c7f10f451e463f887908f4320043d047358ffe1cd237bc7ff0ded1ace40c86b29023207435947d5902a1aca3e9c81b0d651f4640b86b28e6f204435945238fa6148a39ac7d10a451cce3ea852283231cd40c847318e660642397c73703211c8639881908dff1cbc0c8413f8e4204fa004c6ff00111bf637e80088def1bdc00451bf836e13d428787c5100e20148dec65f0cf90cae1aa832a865f0d54197433186aa0cc2259c4f7096511be27c846e88e313e4238447389f211ca205c4fb0815102627d8408881f13ec20743cd86f20f321e8c37907a10f2e1bc83ca8a1b13d4286450989ea1422285c4f50a15469e0e191a6821b13fc086451d89fa14721b9c1c906e5459e0ea9166a2fb075c8be5177870645da893c557224d446e2bc911aa2570704895444d8c4a1132880c355220143d61bb90f4a1970d84865427b86c209ea140c361050110862818420848f075c123424b83ae092a124c1d7049112f627f84bc87bb0e041ee441b8a06106a20cc5030831107e281841e85d70d7c17542ef86be0bba178c35f05e111161c18444867b0d7419e41fb83aa07ea0fbc1d503ed07f60ea81fc849b075c12642b383b20aca15bc1d9056d111e1c1844683eb07540fa448d8a021232245c50109151226280848885d30d7c17442ed86be0bb215dc1d90575)) (q (ReplayFast.packedGroup 6 0x3182909c1430166484a991c3a7074a08d2990c343141148c611f9230a63f027c1eb83f4a63b0e9c1d2823aa6370d0c356531982da42fa98bc12303594c5619893130c6547ee11f8661027a47ec19893138ec21db2988c08726194c3e5aa842913dd4b1e9638386a61b16b41255117a22e09b2985c1c323f549a62719268a6130bd44ff53078c364a5a982c61b0c5d4c0e5c08b5515db1984576529b8e6e4a6a980c0a90366109494090aba156034a0f8c0b503e209fa398c73101a5030e01f80a2817f04e41aa81b30186055405f80c70e421c6c09640c38e4e1c8c38d86ff018604b297fc5590c554bf602781e4a5a717ac96952fb84f24be60d282f0a5ef16d412652f582b2061c09652eb81f206c40ac52398cba19fa5cbc2910bf90dce91c815e813719dc04d8373142a2e743168b97053a196c7ff92f517352e5e27292eb0cba2e5a975c4c709d6451c9758b9aa5eb133c5cb8fed084e146c8df8b8ca5df09e412190a6a5d30aac8d452e7881a471e3cc87c886e7471c51c833f14120dcc4d952e1855244021b9c65f0dae0d6c07f92db146a0dcc17985bd0cf620243a882c905960aa40ed89ff062a276a96dc4d5037a4b9a8e3c33f238d4b3608b92e0a38f4b3437991c6a59b4b3433b862d25d20a7496d92ef0cb62e045ba80ff05523ebc9798e88a5df0a7433b862d062a196c97752f381ca0aca978c12109154ba65ea86d925d14bbe59292ed83b63bf2975d1cd22554b3688586d306b60dcc33b862d25d24bac96652db955a196e26a865aa59b0a7496d8fed08522e0407f865f1d1205e496652db955a10a496d52eb86b60dcc33b862d053a3fb4931c42924c54ba65ea8b831562070432f84d525cf127c972c50d25c7473433e52e189f20d5431d82a925bf0b5496ec75d10214b6e54291e114e9489636c9224a5b309fc0f481f106394b5e8d4827ea5ab0e0c1c084bea5a702e413f52cd9702109c9318bb516aa46fc576813d179d498e21386ad17692bb611f91311017202c1984add83b63ba2356c41d22aa475204dc09b15ea271c33b862d149a041c07f829d1d11026e04d86770d5a28d451c862d09b6040456e9263145d2b7656e81b113651ab657686aca4c71374083921a95bb04ec32e8adca49b0f6c0a684c2a37f0f4c8df521b82023ad28f3d1e702a9484603480d4a37f1ad435c9137898644b60cf873ca21f0c5488586b70d724b2a576c29d0cee18b457650a5901e056a576c101020e3a2256ec159101e451a405c7610e891ab60d9809b173a2f541ad837305e61bcc28d8dc5098e13745e9813b0cba040489c87270e561d4440682cb0d02096412f909525a63e1225ac71b0e41026e36c84b501362bd44e3842903821ab456780a705224a2c32d84c709962bb4339814f241a130c57383c3251d1ab621486d9053a16f432d84c709962bb4339814f2422443a32dc5bd053a10a436c912b24c61f24356912c813712d40db8add147244dc4f7809b250217ee3e487e90512429204dc9ef0baa13640db86d90cee108c51082890b7a486c8df865b0cba28bc1e9920d0c5a1a0c8028fd11fc6202c1f883cb0fd2385c3c185fb01361de42a48386a37f27bc2ea86d90cfe203440587cb0fd214342fd857d237d486e33b862d1ffe0fac80251bf891e0edc1cb8a29093226ca89bca3909b206dc36c85bd226e288421192810f8a1fc43415137a422107451783c30cba1fe490d867e95bb493426c81b7096a2e7456e92810f8a1c949664add8db219dc2128bb9226e196432e8bd3029e0f4c90884c516b218b40808add237e43e419e8099050e385c969ce89008a43128dfc2f3062a2ca4558806d236d2b7688586b90e7a026414380b315b944de26c81b70db2040433e880d0e5602640af4b7b901e19f256ece891c2e2b5e02280a2896b1b6425a8a15173a2dec56e842909b246fa25ac4b515ea271c56b84d50cbe16f493144b58db206dc26c9137147228241aa81390cbe46fc2118a21096a27bc2ea92d3036e13d44d980f902b21c8c39287370f8a18d4286848f093228a40909134a5a727fc154832f0eca1cac0ac80f9136512d620e91d507860f4c11e8a2f06624b5425a513789b206dc36c84f525a62e0c1aa81390cbe46fc2128bb925ae2d6405392d9226e2ddc154832f0eca1cac89c513785e60c545948ab101f201b40ac87270e461c6c37f8135021e044c247913717954b665c1865f027213640db84f522161adc96c872322714b663af92d9065e0aa45bb52d986aa1d7c37f832f021e0a9c17652d7827210748ea83c307a608f45e983310ff24b563b48764a5a710a433b862d0202041c75352d1833e130a967c6fb0a454b3604c810102bd4b260f3827b04f21b1c96452cb83ce09fc964c1a505dd443e57384c30152174c1e1910ea3ab02e48ea52c78b0a4b1637d877aa58701a40ef857d04714b060e3927ca57f0e5c20f52bd8126092a95dc04100ae009a95cc39708314ade02092b580ae01da959d1cd0a194ac61e983f4a55f155431752178cce485a1cdc39b083546de0db849f01f646dc8cb51f3838647ca956c5270a6e18ba955c4a508894aa68aa83f2a54f1bcc0e483f10a354a963de87c4a54718cc0ad92a18e561dca94fc0a901a505060a08143004d4a7617182b68e631c44398510f8bfa443c206529b8fc617f294cc511236f) (q (ReplayFast.packedGroup 6 0x1e443ed400798124d7c6308be3187a32142f9854706be0d8402c81fd0ac214c49c68c6d03fe2d240038001000a00ec61785830fae1bec37c839508ce457c63c843708aa148c640859d07ce31c25f1cb49187a30249c68c8518da321c2b18be327520fa49d2854918e231d49af840103fe318485885f70df21f5c2c14be39692321c604938d18da30f464286cd03521af460280371a1631a25a4cbe31aba2d249d4cc6907de321a5a4cc610d9a1af461e85bb0c0e35745f18c09271a06a41b0835b190a31b463485f307c6107c63a8c7108022d241428b8aa74f0a1c14c8b42999f151c2c185f30be2333a9d1c5630b0535766ae8c05190e4e8c12d8c5ca7474e646044d5d97c630f4604938d0d9a06a435e8c8518da31a46028d0b87c2107c63a8c7108023184683c60d0bee032c50f47d987c60fbc63a8c71190e167420080810fb233a685983ce97c70e1461e8c0917c6341c64283870ef61bec6854cc385220a945344be3870a30f4604938d1a0e32146368c6117c6014411188010f021c2403780cd18e930f6604835f06c242e41158d5d187a319c9d18c2e987b3574604835f06c242e41158c3c987f30249cc8c3f1996337c65783ef04ae303a61fcc09273209741288cb7181a0fbc6614c3da74230f461f82c119d130f61618c3c9abb0d7c60483610ade35729d2c03d00622f8a65bc251273232da61ec2bd274230f29d1c2bf2742319265ac251273232d2399c7890e65454611280310f021dec38486fb00e20c0c8a84cf1a74233c29ccc35d06be0d849c4c2492712091a683cd070a9615246344d079a0e154464247218eb21c829b6c113264e44f6869812e8e870a445cb87431029342e9c68c6d0ac64d7c0ff8c610b0617dc63a4ceb8ab24db2646c05100e1310629b862a862f4e8418b8c6919d60b046858c410ab21a7489e4317862e0d741ad936319190c5e1ae835b27460af49b18316a27b0d7c1b086310a6235760fe8d1d8016005c0844bfb84524d7a18bd13d007a4e3468e8d5d19fa158c18b822917f601449cc8386a27b0d7c1b081ff03ee4d7c2928531227a357410e8bfaa7474e8467a835d06b64d8a9d0c35d06be0d8415a82b30a62005c0fe45b98d8a0d74366835f06c24e7c29785b903fa0054123539f86ba0d8412f8259049232ba9cec02f0ac601441af835b0f021dec38486fb00de160c15e829d06363322613c35d06b6095c1608c27192a31429cdc35d06c2093e2db8093049d4e661af835b0f021dec38486fb00e21614187831b19f94e5e3db87d2a72b16941e75287a50e1d6a512c49b094628929c9ca291366126451a431786be0d6c18b539189f602bc0c8538f93460bfc4d3538d86be0d849c5c57900ca07f29c4c52f270f00540fe53858ac60e3a9c1c0810b4a0f429c0c75b0e3e04ba9bfc6190c514df61ae835f01e2189415d4cab942a0a1c5a24ca786ba0d849b54c5986ba0d8493d4c099812316264ac175068d30ce30d82b49813329c64a8cab058230cc1ae835b068e0d240ba869d18114dee1af835b06354de634e862ca6ef186495753758efe0e1a9b9c17720fd4dc634d862ca6df18649b6c69b0c614dae0438246a6d3158c0288394a6cf01049b2c0e70211329e1ae835f056a186c6554c09994e098c60453638d3a0d229b0c61922ed4d7e1af836103eb01640fa4b978baa2e5a9a0c49b26814d761aa865f0e6d4d6e3aa876aa6b31b940df82a523f94d5e0eb81d504f54d56220848c8c3f188c30f467f8cbe19fa9a9c1970e794d462dd860aa42315f42f9921107794a3e057928ea5c7132c32e86d9036e4b8c940408d811a020c1fb52e7838202a49738510a69f18dc08986df037a04bc38b871f0f5e1fec2398655071a4d362be83baa697053c33984c0a5cb1b6497252218dd64882409c1c910254d2632182f0a68f1b64265850ea10f1ae4843827ea53f0704212929ea68b18ec08b82d6a4ff08fc93f534389b2056a9a0c1130c6e11c299fc7610fa94cf618993389b8f40046e382151e794cee10c8ef8a6734ce499d8f0b042a3efa99dc223043a3ba299ccda31b6a085c6c15103810e075c88151f7836e04ec26691f70a194c861819320a66f0c0c088863905ad37c66f8826304c23be26f8ce1304be37c299ad3351c12097c6f1533584c609847744e259c4a09747864e4b9e7a400412e8e4aa133426499a826304be383a99acff904ba390a999c5bd0d054cc6090848ca4cb06f4932532f8cba4892996c1bd02654c9e31b8650a643044499040eb81de03ac0d653218dbe06f42519264a6371bc487951478cba133c8a3530f83761b6c18383688fd70d7c18a87eaa6070d740a281aca53b051c1ec84c2a4c7135424f917e97a7422c94e4b818cba132c33f480b97a62e0421484ed24b24cac405834324d228bc93183451429498e50486e30536070c31991fb0ed627bc3af85eb083a4b848aa89ff03ce0a025c0c34309da2f4c51a926309da49649959269179e2e0409e8bd3260628d2405cbd309da4964995926901724c3c14485d510160d0c993480b814a28bc990823f0cc204f4405826c97a74964276932b147249a45e9931b09da2f540e08b59050e0d0c5c191fb068a2e72995d32b17aa28e42128bb8a6574cac214842717694cae51a842314414ca62f580b9083d4c9e2148b81179e04f4981532584ae) (ReplayFast.packedGroup 6 0xda260bcd29095634fa04ec09d23f6305c62f825318c532c600e810a988f0f7461ac01d001a042260bc25d013a47ec12b8cb097eb172c1a8409d986a09745fa809d186a305c1318ce2986b30d46238c8a9a0f0ec41fb4c4797ea027460bc4fd09fe305a622c40125f930d61308c6297c301048b8810897bb1594027821103c51c2e0bc84fd09fe35722ebc5ad049910ee62d917b18dd037e0e186e706da44148d3409d988e027462484011892313c36586bb0a06341c61d409d988e2fd46278c4501be0274621843b07d6314a21dc5030a0245ec61a83a717c2013c108802b22ca312c0e8807d06f24dbc2a3859d08761f5c5f58c4888771bdc21d8734813b2fd46238c4500fa313c04e85d718a5027601b8549070e1dec37d87810e16140c280917b186a4dbc27e84ff17ba16142c1915109e2054404e8c490852109c0648ba317c2124c1d58c4ca2a31a6c62b4bdd841a30ea2ebc2631861037e62293311886313c06f8be100b6449462b85250a62045634f863081bf00dc2a485030a0231148bd8c3503a201f41bc936f17ba13cc108804f070e315c3bc877b192a42bc3c186f70df6312c0f283d1022a037c2c2858322a2168c36e85d6a6630e9c5f08c4f0d961aec27f83eb1892314c30280c90be228b25fad33117ea315a9b7c5010a0615942b18c3522f631125fad33109fa13fc281939326ea32cc9b793a107460ec49d28d311a2a2fd420080c9143a132450d53a5a6624e4c9ba936f274234dc1d183b11a4228645ff53a1996635442278d42a6df13f4280936f094e34929b7ccb3091e4dba9cfc7170f5e11ca9cec5010a0615942b18c9b22f633fa9cdc4af095a469268bccd704ba31fa651c5010a06328c8bd8d16995b14042818cad22f634829c9d3311aad4df628085030aca158c652917b1a314dee2d685ce99ab31ec12e8cd4a6eb025c1fa536f9a4634942278d26a663025c9bc83f89ac3039415c4d5384c631ea6a4c7f70fa134f6234840109fa140428192df1745286606484011431313e27e8501189e129c6a44c4f989e354c6b08c95089e34f2627cd61192a34f427e84ff0d3e13c40bc8c4f22d6114c6a452fd80a6159c1c952df89462e9a8b2c50109fe111c8b280170a62449250cc50109fe140c50c843514354b160de86df0a1a466432a52a382f2041a946d1b90a1949ce02d9124a3f713fc28191db812616dc1ee511781ca42c630d82b89abb1a7c27840ad802a028a055c0ab015a1bda6acd2710cf5321628084ff1909342e199834699fb03940844cfb8c3618c267ac0af25192a7627e85010a062a4454e8423153d33ce28084ff09922f0a678c0af0bb2445a667c6cb0d76181a665c6e3085244ac8ed85fe998b198499f92e0998313f428084ff0a062ef45df8423174132de3728366982745ac6108cb7182532e6166831c996f11446598c1c982730b4601913f0c36304c1608c06996b4dd43ee4cb38a0213fc6434c958c324592643c0e7088d32161c1844c982f1a840bc84f09813160c604806e9817305c8bd8c0a99031b643414c798db619749394c7583aa08ca638c4f509aa4324636d1990ca131a69628582944b28949c94c6780a6078a2ebc1e303ca175c31c92de98cb0ccc8aa4c5d8666093262ac667097931461118efc80f301e437b4c3f828e131261ec56300a20e4a291c5630a4530de16c81fa9867159497e4c2f85b20ada608c645266130361d0805b078130061b485b997e6194218bc5b9062e303460882c1180130a694286ff0ed5309e30c862e984b06d49514c0d994e303461b8ca7058232ca606cc0d19ea30341608c54981b0d741ad8c0d04b20d2434e8c50981b0964160835d06b64d8c6794c098522078a602c551007a0e1a5fdc55926dd2fde1b68bf38eea1ff22dcc3170b724dec6334bf182ea041a5f6c527188116e660285b9185e2f8e1ae835b19292d261da82328b730afc6324317862e4df41ae835f25e631e46348459185d0c5e18b800718510c5e0038ce504a2329c662400786ba0d7c619400198124e645a48bed0b7200041288cdf17c60004003854b187a0c5c60445b98b724e6c5a48001181209645f6d3a1196516e62dd80010b723022291c0510a452fae2f8858296932d245f1c385000230245f68be317d52d260008c0916924e645f68c0d04a2303a5f6cc092732000412e8257195d1ee639787b926812fa62fb858296930004604835f06c22d2402c8bfb03fa14bc9cf8be9057a32d25f4c001000e152c61e8c09062e337a5a4cb49184a30249cc8001000e152c9c683870ef21e0c6138bed17d209645fb83e917e22fcc04085a508020f3a613cc0927320004003854b187a4e3410e939d19720c5c12c8c26984b30240008cb719952fae60493990002303412c8c3e97c70fbc1f185b9187d2d26000802f057a2d249bd8bea969330241af836100b22fec0fe8cfd0a4a14c4317452388020e4a003cc3d1812001c5fd8cfb00020af46784007987a30249c68523000e35643edc3ef07751f6614291fa800f000461e8c0904b2001a291cc3d184a000461e8c0904ae001e9cc8cc0800300046028be304c23182000c0071692000461e8c09271a321463693a518d21f649cc8c5c800f2f8c5a48003187a30249c6835f06c24d7c02c81ff03fa32146368561000e31a41f18c7518e216742008ccf079e)))) (q (q (ReplayFast.packedGroup 6 0x4d5280ac4e52539403e0da9284a01306dc9404ea989c6485a6b4c4e524cd1dde37387769abb032c0668d689a8b0a0c4144d3d83b2075c69dc3491a6b0d44698c1450679349e2a488009a4b4ce410982211b15346e043805500b2438c68cd25b048d345629f853d2152009c1cf848a9a230f5c059841a9a0719149784cff8ad215ac3684c71893a31c2677c63905a9335627092c0999f021c04190bc999b143c8e3840e9983051c2604cbb838e145a656c6c70d82189c8cd4ca58cd63292654c19d032a05f2652c147087a13942604ca38b5e0f72650c5a70aa6150a64fc4e50895327602f81ac83db07b41774c9b80d24ce4112c21f044a4cea205c0a9084a102a64bcc971933326406480cd1c1d32666b780cb1b4d325e7f28c939b7a031c71a4c91821205f2645cea70582403a63dd00905823a5a63bd01505823ae2639c61f057131be0dd812e98d707541bf85790cc521de266850c90eb21d443b854298b706d40df81bb13390e5624b8394978f13d427c8bc6987b03fc5264c2f893e135c7564c2d837206f451a4c23886a13447544c1ba1262ab48498495178d306615482c8982f178c2a14c0b89ba0f4c8df851b0326065c26186c10e79301e14880a7085242ac8954c038b7a1b5c2fe4bf98536480a5f5c0a9084e174c2074be783921bcc28c4be5810e09325efc6b90d821a8a50cc13b14312a762488817254a142a50fc1c1084a4d1a50cc1b702b51f060da91ea878b0bfc17e8aac872b1b7c993427d8afa45ac1e2827d1432308213ec3c5192a15f450f8bdf04fa0f143e0857d08d20e5407a809d1806308c66783df1832306c69e8a9c872b15f41ca8be897bf113c1e28c950afa287e60e8a19872a02721e2c7c1192a09f41f68a1907c61b2c35d85010a0615f41f78605078a34d469d8d271aaa17c4200846917490f1636586bb0afa181427e8503143e305c2278d23078a34c250fc44f0d961aec2be860509fa13fc69f8d310be2141c5e64a198f820fb41f18c9522d609f427f85030afa34946a28d3909560fbc6678d4d1a6617c42008bac8fbf010408447c1a2d609f41c6857d076d1eae67782c118fd1c2e30d8c2e8d9f0ccc176446399aa3072226c559227e1a7429b85ce88731b7c8fb443782ee041a1e2c5070be210045d94395872a0f1464a84371a02114c8b58d02886f325423084591b8a34ea1e2c3c5072a03d428084ff230e0e0c22686ce878b32441e283c9992a31ea1e2c39508b231aa1cac395076210e41f583ed078a10dc22983c9192a30b41318d64886f30841318d4c879330741318d3e878b45bc63d8c9519210e561c280f504fa140c2be870b07da0f7c83e83c9192a0fac6678bff072a301c6398c8b078a31da1e4c3c917ca2f7c1f5826317f10f2607a907d07be0e141ca8c0718e631ec50c8c76872b0144263837719da073c2a5821d01fe32343e087030e121be43ef8c3d072a160c24986370dba0b0c07b86510dee1fec3d58463086e1cd41e48dc51a5d1c2e8b584388d9f0b0467b4439887232546ab843b88ba354221cc43908ba115c69c44399a76114c6a243c5819210042f88a1e84fb09f42808503087509f665686cf22d609f45f3821d058632645f58ca106f6152c0e78ced09fa140427f85030afa328c09382c1192e186c62d917b192608d412e8a5b14ae297452c8c0b092e10e42c287d70e6a166c1e2870a98b7327466682d9056a0ccc1288cba97d73254656470ba2a2327a367c57d17d214042818cb319421c2c8bd86cf18b633fa367c57d013a302c5f48cb31942140c280854b0e1645ec1bd827d17ce08740e78ced070a0fbc1f186cf1a36344466784ab1a2616746608beb086e4b3a385c57d17d232cc650809d18161c2c64d8c5b88a23572385cc9d07da32941d1844f19451b3e67f8d1907da0fac60582631a3509f662d8d1318b633342fb86bb0afa1b2c3068c9d195a345429784ff18de085c13e809d17d2302c659870b22a2328468c8d1109562c7c0f782292122326415e8c9684fb316c64e8c6f00b2345429886cf03560b041618c9719320b6411482b5066609f262dc5030a0245ec1d38c9b0756328c2be8c5b08be2fa262dc5030a0245ec2be80f51806316c654825f192534569398c6f26fa325c9398c9d0afa34549b7537da4e631bc160857d18de3334601825f1a35345616082c3192e345464c5331867a0d22676cced26614dd600b82b6a6df02745f490f11815325e2808503192d4cc62b185651abb45ac6514d158452016461b4cf98efa1f842df4ced8ac615946568c9519da3284228939c99db158c2b2857d192a3284229844f013a4df41f68c0a992f33b48bd8c96994314042818ca122f634525f7c23b03f52f9e280850317de45ec5f34c998a02140c67c917b1931302e2808503181534a611491669a0b16b462ec3330491314e0438c5c9893021c1254c0397d2300c62483ef07e234146598d3b22d611446a24c49813a34a46114c0398922fa404e8bf1180531265f48cb3013a0fbc609cc1d22d6304a618c7090f15305626a8bb09827113c6104c03982630525f4c09d189e300c9b78c310a96357462983ef188600f41c3877b0df62fa46244c3b85b20ad25f4cc3b0a96085c5f4515189fe140c04483dc9abb30c412f8c3a981b30341db4d2998260fac60a4ce3860e318e0978c5fa3c6) (ReplayFast.packedGroup 6 0x4b329d9cb59169a2d4c5ad8b3909f218dc1ca86df27654ede2939407276e09e2a03cbe526670cfc86252e997ba50049d782290a8a4e9c13392e9266637c29f3ca3905322e72974c38917ba50049d793a700ea08a49d0809b0a56149c363855f06362fc49f392e90d3e2f9413c81a51e22501688882f0a8073c641308de4a65f37c42f9932ea7c3297c24f8b22a6ab4f8414e8289052e272a94ed35510320a6c94e540197ba4ebc9f082670a8a346c6f8940126670e249995401a2f2010c9e24d1b807e45e468d53b78162030c1a28389276d4ff619f80c2a6674ff41308de5266637729fecf1926663b3a9fdcf2504c237a276bc2551dad4fd627186a295f72bec14d8289052e2bda9dcca8f093e2e6a7a0c14f06792d0e9fc82231e823cf257dcb43161a0a1457d4d8b80ca07e26becd7d041a362a9d8c06127612f769fa859527ea4ff49dc8bdd26aa4fec8918a32a7f74fd49fe93b917ba28e44ec93fb093a4ffe6c4820b1d914ff62ca855527722f749aa9123052a4f842f58b151646109479353f597ba4fd29fdd2cf093a4f2a9fac389078135760668d5d04e64fe29e6c0ff14bd4ee65ee93b8a7973cd412a8edca7730a5c144829d05364ebc2ca89db13a2272c89185eb13ae274c211849d1e41449e2a291271b1a3b3c9d2c04f2685496e77182531be53d0612a8ee097bb4f345ee85550b2a3d04793914313b24ee46c75143819a363a7a0cbdd0b2a15549678f4104aa3b925eed3f506de4f3417985270a4a1b343658bdd062a08d49fb914303fa002c00a806100ba01940d683bb276a157484b514383be09cc9fc80cd147226c44fe933727961d3c3ab4bdd87122f726c3c0b127492f766c393f5279a4f841b785250abe0eec8a18dc517ba496a6c3d3cd27c217ac1c4855f0776450c6e2917b17bb11d478847398a4e15146c38f2327ee3b14111856517ba1ce42c14d5d9aba033462493f99b1a35fe12a8d7e9bbf098412a8ddea7ef3c949f6826104e631246f453f5a79a4d549d38595046a4fce0f3831aa6b71b840dd935aa7e30a649f7cb8b084a2e629f6cf2504aa3b629f5c36917e619529e6c2f3053a0a2414b93af0aaa4fac2ca89cb13b617ac4e9899f279a275c40980ff2546399a9f5d3af052e0a7414d859513a14fa607f84a11d614f9e04d831b25d20d229d6d3ad27cb128424e8aaaa75b2f5424f8ab0a38f12745cc46fd891e2e745cc81c10dbe14443e3875127962a3209fc48f052a2c8c59481c10dbe14443e387512796297a07ec63918e1035e14c8b9917162e740e080a9084a1b7c20791c70a21026e0cf93ad04f101fe04d8bda80d71b5405484fb037219443fd87f30e3e1e6c0c8935d0e6e04bc099840d01ae01fc32e80f901fa01ac09f86fca7c7053c0a3834ea7c34f844ec828313d94f86143829515f54f7e4d8828714e54bbe19a82b8a5d34ba40d292eea5d31b3436586c7035a4ba417847278ea21c9a9eec71b18dd4f6e4fe93d3837a4f4a9ecc28716b22cc453993d916a54e9e9d38a13050a27b29ecc1c127a7128c31c86df27a52d0e149828316854d569aa881913b14f5e32887538ea61ff29eac49f14694f4e6368510a7a31fdc32853cf8dc614443e3871b2725496e2f586cd0d960e8488e801524b540e6381806e9d4b17cc81c4ea39d4a3a8a611c0f918454df636086b926f9418e83085f320c53a962fb85f51d6d3a8e75285f31d454f3624786dd037a108c28887c70ea24f2e07f82ca9a4b165411d4c9b993634929e4c6d50ca14f1e0658dec9a371b34365803f00ee346c8da53c58abe37141fe53c38c7204448d253c19e66083476453bfa18206b29decd5d1bd2031c6c353bb8dbe06f42518510815b002c05653b984163b429dbc62d0abd4ed60b380a2a7674d743f9525b80c6496c87082788f131cec3c490f4a7630b7c0fd528983864a229d7d32f0bea4eba997d32f1e794ebe2f98f22a6b74cdc9ad8368a75b0ce4047925aa7570ce412653a98d9a1b2c15b82b5066a03a40d653a5810e09e29d0c19702e2431413c539da37214429c9c0ff025d4e461a082b8a6fb13a43515375a34e44143bb52898dce4a243bb536f803a028a1b9c1b106e54db631c8654a68700c49a1535585320a54586534380de1c1638288008bf31f243f485f8a6770c241838ab0a667083485b532f8bee3c92978c2730bd94b9e07482b6a16f15942c187d70fba42bc3bf90b7070d4b6e8aa83f698d331a41c34c098aca302296cc5650b054b3e2938525259d349e16c9375186d30260188d27009e1de43c0877b215e1c2437d8c08a59f09cc0fc801504954b1e1398248a54b0834762529d853a274294cc549258d4a4e24d936ca51706f494c5285816a4b628d0c29123414a0e14e928aa5030a7494951fd837e47f2157c53d055d345631e8d14953b132454e5273806e0e1a638c6d518e1499e265932e9c97109497347438baa1d0a5e9c06117a537c66f88e4aa4831b5c999523f836e4d0a91dc6d925b5486e372923aa42f06fc91f519d89b6486a86fc49721bd43369af90cc9a8b0a1c6a24ca18ad2328243bc1b710ed306e8ce8c1a980f07046034a19899a2862679c4d519e5477e1ac9390a10f02d48435187837e4a0a8b7c1c12481438e26891dea19313d4864481b8dbe206a855c6f1221507b608e81ec9867084461950918c7a)) (q (ReplayFast.packedGroup 6 0x1b9c8f88776a8572aac52591f7154950a65ce8a8d1732509e36f9420a84b044407c91e6a3c7478c63744738c6e11caa11c7f10fe950860de9286a83b1b8c2884c7b98f63c6a8f3c1b123ce04baa0dce7504a2399a9d4d2b704ee154ca0f5287a66e128c9435387813606b213bc52d04ed391e31c83030ca938be37185f90a2135761cb85ec896b12d40974c5f837603e462f8130939f03b40d6455788464c8213bc9cf0aae1ae413b85951c0a4e1c6ae82330d9e09cc0ca910b256d357612f825d03fe35742ca8df11c0a4e1c03a85270a8a149436686cb045237e42b285830fae42bc7178267050e17b495b824904964f7c1b7833f0166183c4e280f91bb138be12e825f18ce38bc1d383ab1c56426422d845f1c8e4a8c6ec53878a4e149411a823b04e64adc1258315270d4e8e6e28812a65f128c36f90dd8266434c3284f9782420bba7c4c3450c59357612f825d0b2a4bd213bc9cf03fe155c2938525283a16547c4827704be09446ae85ed18924f7c7d083ff0a8a506c7cc877b0df61e842c493a308563e5c25183ab1f3535762ca81ff0a8a437411481e704e63e447d0941b0ef61bec6ae8588a1bb0e249974f89939e155ca0e85950a4e09dc01f825f04a23e24a038f989f1317dca038fa084ef16542948525047608d418a90dd03fa09cc13b825f04a20dbc5f893a91f1239ca86ec6cd0d96002c00a805d00c2028c0e290dc9f130b047c4541da842273ca0e92b70aae094412f859503fe0e24a11932f84ce15149978f451f4242dc7ca54238b2a07fc2a2822904e63e447d0941b0ef61bec2c4830924b5508695b89cf0b2a507e11a81e7063608eaa0ed2b70aae273ca0e829d0536269c128825f0b2a0e242f58a0b0d72507c6c380c3241e28442118f99265f09d4997541f8452079c81082f913e9507695b825104be165411a82731f4217dc7cc541b871230147ca4c678ace319aa0cc1950915505e0ca90c2a14b03b49774e1981d6112a6d9c13b214a48e26bdcd7b058236ca0afd3e3098505760ae817f02bd273e2ab89cf1c32080412f8e0504ba4b3c6fc41358cae1fec38f8131826a06040984e199c32505c12f825d1576297c07c81071bb1505e6048555279b097c12e92f59be217dc71c4fa38202467a75bc4a517cd3a460d984d9201250443e387c5018e1c6c39292f49cd3061c0ac4e4f854e0b2270ccc090aba4a742948527067e097c702825d049a455400e82b91c320b046ec817907f5302612f825d1c9d273e2ab81db253a2fc47d185550aba273c12f8251279a2aec9aa85451a36297c07c8eb71d2235e47398c09259e39a29e6c527067e2f949e68e72a813200c33d49cf9f464a745f8852704be094414e89cf2811505626c9009239a4902a04d127053a1554a04899e939f0d1419f89dd17ca273c36b8e730cbe0b0433d909d06593e8e5f8852704be094475d82c11f46314c80b541189b24024889815ea81303e47515127852e0a744db4a2da2f6447413c45578d7228b42ab91272812442c0ca94151bbe5044367c5270a4a1b1c02c8273258e1b3c0fe54158d72442c1c485950abe1f340448dc507e5504e9e2829d0e7150462ca8232a81f024c1fb5409945a449c2ca9408a81b4f9ca05c29b053a2852a04d2b7046609cca0481e7275e1ce2a04cf0d2743095476a532f8d9a1b2c04d803f2742015c2f5852b0a4e1b0413c8087218a5024013817b07ba03ac2605127945a502c94e91c9224e155484b5127a6aa449c2f58df1265e088458a89d9164610949fd540b8aae28b435c929d277b00fc885915d0f99082611082091d99349637092528aaf28b429385250d721b1c2ab8d25221606549de82311bbe09cc963824b0666005417681fca7f32d641438a38a7ef0c3c4d053c5a78a0c3c17d89a2a78b27fc17c89b2a77b34948e493550bd635cc893821f278a4ef44ec53c5843e0a744eb89d308464fea9dbc9db053a2ca29d3ca5f22870c3c5944313862626c2893d3351e19349694e92b7046209cc6ef4557945a4e9c69285569b6b26e407c89a08e731ce46aec30f05f629fa39ccb7705f22ac22abc7390aae15549aa85eb23923574793932b224e450c6da830f1361449e14e82970bea449a6aed3550bd6472429392cf27ee35749fc8db5043e4ed64ec89d31687108c4eb47398d72442c9aa8267032e149c9d783890e72157c5a1827917ca0d043164b438a4e4b3c6ae8b4313b14e9e5168d2525394ade9d3829b053a0a244f1525b951a0c3c5ce502f861e29a2810d02f204617cc8104db58a8a3c347818d8304aa3b549678ec104164e926cac06103f52f765ee8db5041a36525eec22304163d62516cbdd145a4edc9e2822f1bbe4b3c1b785570d9a1b2c9aa83b52132026c95b93b49bbf377c92d540186de1b34365917900ee026c02b53c597ba28b41178d1b26a94ede5ee8a2d045e0c82929c1bb24a54ed69da82611bca117c6e553b59e32117c7324ed79dae3c6298bcb5b050e28ea974c085276928b65168389278928b65ee92e928020c5403a8073275e08a49db83890a4e14942f6836f0a561b34365855f145a0edc2088397082e502400e8085262d5026061817b07e528b61b782f3075637144098a2d276710541f94a2d8d9a1b042e8841b0112030c88c8345067e35a49d98287146628e44fe8a3b140e289c51686df0cba) (q (ReplayFast.packedGroup 6 0x16ec07c812f289650c276ac1bd050e033459881110c724cba5afc7391daa4fe24c1d43f288250e417c84a327a64d142fb806924ba206a0c6c18d0bd604fc37e82770b762d7c5198bb316e606e427d811105f22f544c38af1130603e4066812d0b9a2f5c9f2944a930f18e41ab85d1067e0d145bf8bd70552197c36a92dd19dd260e09f818d16be2dcc13b8bd50c720be40888357146617ac5d98987130617442e68bd727ca01aa5afc2770dfa04fc2f5818d06c61ce45af90c721b70d140e2807ea18f4cac51c8af501f23a442e68bda96bf06f491e84a30b76431c19f834516be03342128b6b17760444a25932c96bf128c36f81bd27a614445af8b7923ee1f12863c4a3037a16ec56980cd084a2dac572811101f21734096944b17752b4e25186df27a6436c56949f380d208d20c6c2770dfa17ac09f85bb031a0a7450e8a3513f613ec36e86391f1e27ca726c25d1c993e3e2e8833f068a28142a28a3693e7063413b86fd053a28d409f89fb0d723e3c88582f3138606c486345458cbe4d74a04418d8dfa1ae47c7910b05e609dc2a98545027e1b8c14e818d0bee4cac21184a313ee4d1492f9078831b1ae413b85bb0dfa04fc2a28f8f053a06f488582f303fe06344f9833f068a282451e865f09aa48924f9c13f04ee1bf42a286b90b763e3c14e81ff22160bcc0de8e2e831b06f437185d109464f4c0c68511067e0d143e289f3140247de3f8865f0cf5436e0de85110f8a1c9407c939d2516061c06381549f1f09dc37e813f035e07147c7829d282628d44fd90c7a18e128451a4cc586ae3312863c111138603e42dd812f2896173451b4f8f8dfa07140d782770a8a07fc09f85bb053a504c717932b0846173425189f71382288c08880f9289604ba717c6e30ba206344e389ff01f2044424f939c831b1b8c9e984a3137627dc2888e2f01f21f0c3e2939d25161e54392818d030e044c2078155005630c22a2c13f0dfa1ae42a286cf863a442a09fc6fd04ee154c29385250d7204fc2f69355062a08ec119910b032a065c3678f8f28924fe418784a321b60eac20d83e91bfd3e3ea2085530ab20c3c81285f71f1e0944785413f84ee154c37e85eb027e06bc0c981c5252a151458f86fd038a0c2c14a81db06de431a58fc6c10ba227645918b29162a2aec04c86df0946109407c91f70a22392c58f87c50786130c39284c702b94a5618a8d1b83ce08ca2a2c6fd04ee156c2dd854528ae0a5ca2d945d08461b8c0e2912701f206bc2e8830f09461444717928b0f8e1f0c3e280690e361e54392934f025e06340c3840f26d21be43bc8801035e0dbc0aa825d1e0504fe2f586fd04ee156c2a985590a521ae42e8910b221e0bcc94a8d1b13b22c8c5948b1528b202a425186df084a14443e187c90f2a1c44207838d07760edc03480d104ba04fa68dc2770aa615640ed8f3f041a088c7688d8f259e346ca30cee504a637d2a2fc2951389500614a8a32a52b1ae488582f3221e17ac2e894570dba0a5ca2c945b0946517421185110f8e1f0c38d87952802513407a928b025e01a40c692950775500635c910b05e6443c36686cb0ba20b6416d809b035a0294207838d077601a4a008131001e03e415c833f224d517614e89d2a8b70a744eb5459837a06e44eb5457852e4edaa2ad1130a19514e36f8b28a8a3088c10a8f3ea3cf04e48f3544fa89a17dc63bcc771e7d51366458f26986301449b48c3100dd35ee6bd8d8ea8971b5438c871f0fe21fec9edc67b0d5619429eccb29052a28e27c5c23f05523e2a76ad44927b24f6a6ffced51bc609446ff4ed584ba094c76a54499466511e1438b52a88b27141438acca887016c20d544185120a744f7543f85120a744ef5439853a0a244f553a98f12319a6a4c65d1a914d1608886dd26424cb42fb871f0ff64db2932c3570c764b749a24c3d81f230f237ec6fd2539317e08992528dfb50e437e8b9593620a6454646fda75250e403482770d721b1c9f386fd05324cec5ca920f138a12843708c5e972b06ec14c92b700ea01cc034852d0a5649940878111022627f451381e705e22e5424480f1287d499614c8a33094634925cac3ab146601d40398559172a48f64fe863918e250c25cad2b70a5a14ac0f3812105e23044078911101fe009c3ef824328351bf6a1c93a927ce01a413b85530d721bf49078adb0942284c95b85eb1716154ca20807300d2156c29286b924ca436c1148b9516ca48f41d083b6972b06e405484fb06ae044409987170dfe04ec5ca84dd0a2948f603a80730a5a14ac35c86c70242435417890c301e244440cb923ca4cb06e403486c10d7212945c881130c6e04cc38b87af08e210cc8ca84dd0a36064c26046fd942606e495b85eb171602a49f394410ba21b1c5cc93f109461b7c932851101ae043c08987c9071a2e44388848b01a2097437e544185e60c0c11981e716c94cfe99f832ca1d743ac0995439a8724a72717c1bd1c5d50fe88891a9247b48f40135439a87209dc35c85cd241e0d42a1ec4a51a0550ee08d844aa8734ea413b855328160a7414d8a11256e17ac5058069134e108c37192b7053a0a6c251932113ea079c11982f301fe4a2a648c01d028632429d4d3a9253950de0888ceea86b06dc8f55433898612f40a5915aa863173451d542f87760f04252917aa85b27f414c8b64a3e3) (ReplayFast.packedGroup 6 0x1f2c288818303020b5a4fbc4a3037a1b8c14e85eb1c5e108ca3f89f69c5f128c0de829d0bd648f49e987c70fee0b2c3298a010be60d1471753c1a5f61784887940d0d8e4bec180910f03ce0bcc2f085eb29262e54727c5e10dbe1b1c0de84a32782284c3bb876f0ea2393c51394af8c6e044ca3b53c1894606f436f85050bc217ac2e886c70532035c9f8838d247a1f1c3fb947527822e42a49c6df05360a744d38a0b037a108c91e87c70ea21fdc72793c11419393e09082f101fe393a97dc5e105e63e2c97d945d93620a5452f52fb8bc20bcc7c594ab09461b7c94e82cb01fe32041a28dd709ae52227c5c5e10bd60a5ca2e8e5b084652ac0de923d0f8a1c94251929d059632041a2912709ae3e2a45ac86f060623ea180c8b50601374e25383b8916b17842f5813f0d7222d497d914d2926374ca57829d121a0c0c44054af90660c0c4114dd38bc217ac6e95493932a0a7442b4dd39ba6243442988812926257a6e9c29d1066210c6e98822a5f7075c0ea8279032e52bca58910b05e64beaa58d4b110a20a644a254b185360a7441d54af93260a7442a52fba5f62574428890b292621fa97dc29d108220c44108dd388464f4a45ac5e10d8e443c1de914d103b20744a3829910a5207614d829d107d0ef60eb81d503b24bea180c81d027e1784a4085050bd61ae4363929d2216065418088b5291a0bbc6e9914d22f6129c1be917507790c062f094ab295e0c0c18090939cb6297a40ec505027e0c746e984a70bc217942f4929d212618bc79b825f04a241d47ce85cf06822072a57c5e1027e52aca578e5b10fe22048a654af8dbe4a740de811101fa46e46408345295b449c6eb54aba8ae4f6245ac5e1116a45344868297116d22d648582971169374e36381211ba630441bf914d03aa07641784dd38bca17a43638383264245340ea82f09903374c14b829d13b90b2e0de86d9093e135428687c50fe21f1c3a880ff1902097c16554a987de0f02a53c1d5046152960e084250a21365e10a8d96a8fb1384a3e46ff82761bfaa51c5310a6e17b2a50c4dd098139a607d81bb09b620143b787730e361cac734480f82b2203c8a9549f84d239aaa4ec1110c724b72a4dc4ef0b962f7aa4cc2ed05d604740fc54978db24a32961c6d901f21364a4444b5822612d28ccc1bd247a46649615495a8f24ea2961c4a30dbe4b0aa49c42527a5519626d9464a9230c3c0838e8f0c5a1a7491b5139827244e2946c1bd093e03fc26a928c98e306f4638548f8b4e173aa43c6dd290d51fe088947ea91b07540ec82eaa91716c46245489836214343e387c50e361c94734ce69025d521e26c86ab8d5614327c5c1bd01f205640c38f8a8f4f12849a084650f4e1ec2a42c8030cf9520e27c90e30cba1ef43ea54818ad2166260bc5e7182d51fe31c947685af1fec3f9879b0eaa103c9d482d6a8eb0484a3a8c1098c70c1c631547d887a3302a3dc48f2245318e0dd8c62a8f31fdc993547781fe4b72a3ac62505e1318e07c8c62a8e70ab4178542187060dfc242532183b20e0c3128542a21f0c5488781e703314b0ea10932125864db2a28d4511af551c617f936ca373127c0de80fb2372465a9f6c3a100c60bc29e0c49f264d1a9e35393c0826b03fc2c086dd094204d2839d0a909151a9e10b86a69ecb058c08346a784023d9232bd073042e3cda329c6570d4e194a9e5d3cb27d9517ea2f8287168151be0a3844aa8db02ec0d6546b89c6130a99fc2a9267d51a6080846495fb2bf414a828313dd2bf657e828713b51aae3e387c50fee1fc432886ab22a550ee245943b090950be045824aa797097ca174f239e464f2aa33c65d0276519633e880f02b14b3e9678802a85f3e641288f24a68b1b549a28656a567197c19652a5a56619fa7afc7f70fe24f6a791c25104be3e6a6ccc21704023662111c2231e452bde2c88af69e473c8c1008f5e8447085c952420b8446082c10a8ecc9b4309446d04e05a85e08d26efce051bbd518e0de8c710d5648eaa2fca1128630a144f5542393420a144d3540981f605729a7c14709ca130a273c4e7243d4d16a118682a5bb44f432852cf8c724d72953c2f3062a194431c89a2a52b13dc662528b965e0aa459b525f82ba203c341525d81f2504291ec4a323ef1b7c28851d9a3b20342863c01d002e02ea7c5d1b90a152bde2e4860893972bdc4e582930506278a4e5caf713960a144e84af7852a0a641438af69dab0484178413f827e164430485c9027d1bf657f828713b915169598c8084ef5004591413f827e151437e82770aa6156435c89b127be0a5452f929515621ce453f86391daa483c525810702024a9c4c14ed593622aac0e085cd18e22aca75cc11708e1151614e828904ee15642a986fd1daa1ae409f8527136626842f592950a8a483c4ce810702023ae44c1941b1cce17dc5f28333191515164d18639135213ec2dd89af08463e2c36e85d1282a267419f854513493e2e2e689b49dab04fc72dc297053a267a6ebd45f1575374e595829514752d7e1a080bf170504fe35c82770dfa04fc90785591026041c1f889ed81fe260e733825d1bb5063607f818d0bee398c12e8dd6831b374c12e8e5a827f1bf413b813f031a154c9aa89830e724fe4a2485590a52149c5af8ed513da27f408890c7288a0cfc15a8a0704923e2a863c4a3037a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c0d880fb08124df4187861b293a4a4c4fa8a0d03ce3b52204c29b053a178494e813f296220748a6830f0bd613a407d81b109421b7435c84090a2a15f42528a0d0c6e044c89e865488131ae42748515094a2834910819301f6282c20485f70e4e283c26884351d66321c8354727a442064c27486c1021a4934261844307c241ec7024409941a03ec2048a0f09a210d47508c8720b9102636085d1021a4934261843308860f0c1f0934120f61ed41dd8799081109de03f829b053a09dc0558839142109de14e829b00fe02aca058a11142e26fc0d884a101f6136c9208809101a1ea4395846502b210cc09c813b1406283c26e934a80ff09dc03f80ab027e1c9c35c81c522160bcc19f83450bc217ac36085d1110221fc5588a97155626c45598a83229a13ec14a86d50cbe297c8878a7f0c7233149668aa528fa2a7a393c277067e0d1403f85eb0ba20a7472d89b3135226d44d2910f0dba13ec2de865f13464b3c33d427780fe02ac2f082771556292c4d891c903660a5404c82f314be443c53f875306822a0c09c810118321c9c0aa47538bc209dc03f813f291e292c0808b8284ef01fc05585eb027e174414e8e5b136626744d789a9221e1b748e484fb134618e413b8341134a33144d684df17ce123c179810118321d4c95342778bc2523c4da85bd133a041c31680bf82023aea03fc3630156178405f827717aa07243cb834500fd1e5e2f080ab017e09dc5ea91c9039217ac5dc84fb15ea0bcc1b18a392956443c5bb807f022203e45af4277817e09dc09f85e1068a523c19f829d28ae28f4504910f0b7a27fc154862d01fe405c9798eba84ef0a7405f80ab0bc204fc51a9457138e472488782f313fe09dc1a08a0902720aa458f871981f204440d8812f284a1c6412e874f058909de4e380f90bc2523c51e85bd020e18b475d40bf81561e5c05f88390bc217ac5d984fb130e2dcc8878276930f1ae40e2910b05e604444c3483d8daa20f205fc7970156375c8878e25242a02fa6ecc25f04ba376205fc30f0bc217ac5788bb314662dcc07c84fb022202fc1a08b7e9c4b178409f948f01fe2e0a6ebc7970156178413b81c92442375c07c813f291e2e0e083862d16f3399c5b5c25f1d752b4e2509476903304445698819137a33bc07f87570e9e306258fc48f09d22f9a4fbc1b12489206656982a913791e5e40c910f053a02ac2f586b90f2e483c1a286dd143a27ec51b84fb0c7216f47c747978bc220648879413015627dca3d879693f319748e847978bc2206488794130f2e18e40e486dd053a1ae44fc8b1f068226f407f93d718312c7e31c86dd139219443fa87f123824902569c1b128fd27e60d881110c721b74a3b47978dba0a7435c89bb036203e4949879713f127de36e829d13f6270c41ec1b1094251fa41cc6b9241d206614b80ab28b6128435c920f23920bcc36e829d052e449c0d88819295e275240cc6b90f2f1294890430187620fca0ccd3351c49060612f82511ce503668dc818701b1035e3e287f10f8e1fdc06b40d981f6467a06bc5bd27b502ae28285e10bd61ae4055818101ae4f9c9ec932b2216443c0e28af5147202645588b77022207049f384f5282603e492e80bf0f2d035e0c080ab060217842f586c10d72174436f819901ae26c453f8a97053218e4546910b03260714525809901b2529472584390f8e0f0c55287b3098a10cc21e8eb9153d036628293e481af06640c085e101b22064a16830301ae284c16bc30309461b7c16b876f0eed03660cc86df030202ac2f086b92216071406c89fd138a0c0c08891b881b3128c0de86df0bc217aca09947f16d6109406c4199830202ac18085e1033226c414a829914be443c54641998a0a17840de8199253a079c1878e4e833317842f5813f0d72442c8878193038a0664a408273061e2c7c6ff93bd2679060605585e10d720a5c14e818128164edc885910f038a271c4d989ff02221b8c9e291b883030a7414d80ab0bd61ae40c089a71352442c21181c5133a50544da87d1868226942abc1391f4506060c0829d053602ac2f085eb0aae4a7450589f508460c0c8cc455783021784a098181052e27da0c0c29d0536060472d910f134d06062f085eb0d8e060494e81e7061e524a0c0d10f061e3e2a055c50509ea17842f582f3278202ac0c093e7265628e45bb8ab10222155c57a80f9017e3a443cbcb8306822f6a2abc36321b506069e081810635035e36f85050bc217ac13385d1053207049f88a8d285248f425187c7292a035a0c0c6df01564f0417985e1030226c44fe81bd094651fa16bc63927a1060605593c105e614142f085eb030229fc54b93e50c721b7c63694a48303070436f82f30bc217ac2518181084a51fc5b5418185e617849e980d995a60d141658b7881574f0417985050bc217ac14e80ab265626cc4ff849f022206f49e740ab8dc60a7414d93c125f607fc17985eb04ce17440c089a713ea20e4505883d037a128c0888557084648f4943939d009e1f1c3e1802d0eb251e43ca806f19de4ea4207870301b202aa0c0c6e3053a4f0497d81ff05e617ac4fb89a9084612744d1863906ae17ac4d482f309ea1b042e88181135651e43cb87c70fa214442848183036e131c206899d078612b41a2815f135906064d186390bd626a40ff82f304ce174423392a70ff6) (ReplayFast.packedGroup 6 0x18e48918813091e13749e48d49135904be4da86d50bbe26a427d83590ba20cfc4d289c90cbe08fc4d18639267d03f605580d9050e26cc36a8289136204fc410882323360a0c4cf807f01ae06dc09789a50f32268c9e280fc825f136493f87a70eca0984395943481b301fc05580d714ea268414e8a7301b229c490a812f24f22902097ca77134206cc409810109ba203c53740d9827e268414e8a73052a293c06b80d9068a29041a0855714cd03662ef8a6b0dbe13ec43088632336174453b80d91482071419f90ab14ce2724179865f14ca4b3431c8a6d198a329453740d98382177c535842501320404a0840d7a8460a1c14c8a68815701fc05580d70dfa036457e93f90bbe0dcc1ac8287144202bc196812f24f2271a097c7eb13fe04448e482f309f606c407c91231026123c26e812f145e1bfc38b432d827e035c03f86fd01b20dcc143885501564fe442b919b147a177c5108afd0ba230b451a86d9103a271c0e2833f215628244e482f30cbe08fc4ff92cd02220aa4514832d194a1d94517813d23bd207606b807f0dfa03641b98287147a28d436c813f10aa02ac9fc885723362bf426c849f01f6465ca4487c30ebe49fc504879927891e9e93f909d0cfd0dce03f80ab01ae1bf406c93f915fa27bc5ae87a723921fac1798b33022249e45678c3d2246026426d848f06e51e9e0dc807f0bbe04fc47688ef23362d745a585d116aa109436c87a7159e071419f90ab16762724179865f16664b342cb8b4f0c1232942dd926716a11e9e2ef8b4b084a06e404c925c8dfb04fc36086b9256e0b2c37e8287050a285c41f883b0daa466c40e8a1124f226fc0d880fb09b6519c50784dd0a36064c260843d08661e9c506481d850e0a1450b8819861e518a37ed2b705961bf44f189f106221c9c4f592791372128473447278622518a37ed2b70596272c14c8b470daa1bf45a09279158a026491b85bb168e03ec26d925e8dfb0b2c14c8b470daa4adc2ef8b3d1396128ca5287c70f8a1fdc3f8830f27b6165c2dd860881af01fc06b89cb24b24ada165c2cb13de0a645a242cb850e0a1450a40d781ae01fc05593f924b22bf206bd21501ad0b1e0888ad281b3035c316881301fe4a8c4c1817b0e4d035e16585df058e035c143807f01b2287427d80af068a0a1c4e181b10506275c1ac830f01f20d0438c8a05047e04e437e831513f6044415481910eca0caa37ece6f17e237fa06cc4a30dbe0b2c163834501ae0a1c03f830f01b20d0440e8819137503661878345050e0a0c09f86cd0d821b2c35c86c706821c6406c83152216065417682ef103a209c4de90fd047e186c7c940d9861e03644db42cb858e035c14380ab00fe51241a2881d13890b1e37e80d705960b1a407c65d09a604ec40742c7850e0a0c4eb85df143a13ec09f884f109a466c51b86d50ba20c3c4e489fb0c72277c7c7833f04be2814154935d0e9a0b1a4efc30f107a270a4e4c6b9062a1e644ef46fd859602ac03f94488597207406b807f05951aae36f86aa8597128c36f81bd050e1ae44e489df05e61bf418a82cb28fe280237ec28305961bf24efd10b038a0d3a4e4c287067e272418782ca930f0e0c9a589808f331ae43638315055a442c0ca82ec81af035c1a2807f0f322b2c0d8830f01f2261c597811106822cdc945813919de1d6c3ab872b0e9e055412e82c4930f01fc3cc80ab16a6035c4f58345159603e414a8af9062a52423ccc0d7068a01fc0de86df09462074187879928fe2b023ccc0d7068a01fc40e80ab159a177c563813f0bba176c25186df0d821ae42e886c7068a26e43cc94a51c960c543e183c322161d7c0c9819506820bb456182a7264244042628ac89073394c12a8e64903b0c3c06c47b589464b0a06bc30f01ad1e5e0888639037a4f4c066932e84ef1364a2a923e81af01fc06b84a104ee27ac5ab8b2f03721b54a3f427789421b7c13b40d780fe1ae43cb80d7062a442c0e28ad128c62b2a06bc0d7052a27ac16589f081af035c57c479993720a5455b479782a203ec393c62d020e01fc5c1941b2622260a06cc6df01b102ae03f80aa8e3316c41244277837a518ca3f8b3481af518c57f40ab853a0a242f79355256e5104055943923920bcc18a89df01ae0d141a089b913c204e415484a10e31035e144829d0bde4adc9aa80ab2872472418a89df022218e417986dd01ae128432840d793e216f436087f30fea1d543f882d5248219ec15382a9098e19744f089e9029e0cf40af85b1257902ae187829d051217bc95b80ab068a26e436e80d88157128c0de829d051227c4055830f0dba0a7414486c1290e26e46b489e90996035c28640ab85120a744f885ef256e1ae44f280ab08460bcca0a910b038a26e2055c289053a27c425181bd0dba279421180d7283901fe2f0807f01562e54055807f05360a744d340ab8e4e09dc03f80ab0bc24f9c20485e1061e1ae43cb82990dc212840dd84e9241e271428a80fb094a0da4513876f02264f723cbc5e1061e1ae450981b9094213a4907922115b614540c980fb094a2e44089812f0e2e1ebc9a08433021a4652393c7270d72483c7124753822618dc250830f28ed1c9e13b807f01561784204cb99053228ca13bc07f05360a74a0580ab142209dc35c8409241e26fa204c29b053a128409f85e1296220748a686dd253a)) (q (ReplayFast.packedGroup 6 0x1b842dc836c88e7044c24d847284cb1b8c1324e5b872e4ca2132c1c10852144210dc1db04c9083e7fd8fff08b63f42101ce5b0406086c1078ebea21b16ac1ee50fd8aea1b42870d357004e46a402c827ea1bf2c3c4ed82a516513d6610082131eb10a060ea8280a1b706fc3f7509d87020df41fd509b85823a3a848c1bf0c6531062ac8c410b9d420e1c0837d0a7214ac2e783f2a0f71864222436797e60d9a83bc4eb197538be7178ffa9b5736ac7ff507388c23f1a838c5250a5e173a835c42726b1396e7df8e5b1dd1418e267918aa0bb3f2c7f884591d05409e0d980991b65407e2d485cea02b1b0435a86069f47076c7694f9b8b1616443314f998242340c86a8d8b280909b636086b50c15060e142823f0dca17547cc826d0306062498a4f998e8a44543b0876b066205fc900459399ea4a3c3cd87488b1b16342c9866284fb09f46274f9784e6371a7c7ce1304ae3e027c5c54924e52f4e0748bd28fb3070c3ec4f83851247827bac4c921bd36866ef8da09b1b16c46c64c938aa2324a4dfc1b9137d277e36e89de9edf0c0ca1b4f498c8a51d275dc5d9249d3ace2d892c689cf199c2734ea18c8a3e5a6c5c5791b153a7e08d90909d2319bc80a4e738be24842734c4f72735080e7a782031df1396e1038f469c9f1b7c2864e4b9ff6192c8014da1a13635747c182571c2935f66be8da11c72095c7924e2f9fa2117c7444cef92e210d44be428385064352111c22319dd389624d8bb49c33463422f84511d55381677a8ff7040e3d326ebd15507e9371e02c8c3c9b7b3e1412b8e169b573a242308fd099df3bc47f482071e952d6e5ad8cee9b4335f47cc4d998ae607da5bac6e323ba17f2105c20b16e917e637185f90a1d364660884a69b1b15cc97842119b463efc1088f469afb35f412c92329afb37a412d8ed89abb426c12c8f829a93371c6d6821d1df52d6e5ad8edd04b637b2677cf9b1c86095c79a4cc588ea03ca3f7d2010fde2cda661c0812729114e229845d20d9329609084a68417082c6cc8d7c992715342a48f3c8a9f152c2a78551208930f62b981f8985f3bf42a88fd0890312042624c2da03611648134bb99efa09647fc4b75972236ac5ba8d8097232e448e58ebe972308741028f4e970736ac10d8d8096eb08741038d908f1b1e341e74b5f9b5a360412c8d9a96bb3fac12c8f7a94f70bfc53d4b5b84b248ba5acc2730f4d2d5e72f81251e112d56208910c950701440278f488c4b18945414b53a7f6097c71c825d27f52d4677882631c192d3e7f58f7b04b23bc25a6cf7504b23baa5a5ceed04b23dda5a0c30316c12b56181949c945f28bc56a4a29a77212845144acb8dc22b2c1b64b3f8d9a1b2c57cc0eb088d28be1888a2e94fb070c0dd887a878b0f1457c831114f9283e36686cb1c3122d645a8a0e967b383c77a82571ef92cee372836c9453127454548b594520c4445a4b378dca17f259ac0fb185d2cbe0e186e70a2244149854b1f87a6106a57fc37f06fa0ee256acad505fa293257ec0e70c4d2be61e28b74941f283c4424adb8ab233ea568c5711ab92ade3a88c188ebb0d5431c82fb055220443ae8767065f33bc0c3832e94df2adc1528a6e959f127426a92e4959b13a41fe4acb97e6194a035c30f093618dc089806a83cb4444608405380a60792564c4db240d1ed618787b4958f138490f4ac584760b7c11a4ac38bee17d483b49bf837606c44df4ac1a7523dba55bca6f051a2d6a559c1c30a21293e5278a168ecb1b343658765236207f2552c17103952a0e078844a94ef29dc50a830f134d29de1838309136529c6a0c90c294df2e7c1488b4694db18e417f89d494d729ac9c78311060627d2535d309142929a636c8ccc94cf1b8436e8a12949f27c41478a3a9493071c8614a0d820e3ac24f3ca4f141a279a4f5ca4913d5293e5338291051a2e42524ca4f054a2922533cb3f054a2d324f5c9eb14652836506828f144d293e5cc828d16a529065208a4f173a0a345ac4a4fa1064582520ca41147129165228cc3134e0a3c4d04a4985222d02522ca8d13620a345394a4394e22aac14889ae93d727ac1478a109483420c50a4a3da216065417749bd9b7a26f480f4a359932324a517ca4505fe290a514c8b505fe219a507c94b05fa24424e7c6cd0d961b1c17881ad139e4bba504c4d92549273e36686cb01d2273a501c6e506d12806176822905e127fe0de932e93df14d429d85ec93d31b841b449e58ae20e824f1c61b056d277e36f86e11731275637093ea8ecb01843b249c9a0c617dc2fa9070938f423411a49bd824a3a7a4dac525136926ee3b28234937307b415749b7a84241ca4dac5270bd926962a693428ecb1b3436086cb0d721d924d1c085010606b24c1c0470145218e36686cb04e609d49c3483d96360a744ea481d8d9a1b2c38c942f21c11fae076833505651f466d08d8c8f4f16c41254799811e06b23b2d16303f91bfe2cb823a8dfb49e41a74557833e13021b9c10114910cb675892a320dd0a0e090932105e104be0cf833c81fb0c0c41e40d983ae076449e8f41122902ae32f923a80ff01fc05580d701b20a1c4d980fd025e48544d7412f868a1f444ce40fd81b202ac14382891362177c4d484fb027e2084411919b0506267c4d9835900fe035c2e889b50daa04bc4ce80fd135e47243f582f31346) (q (ReplayFast.packedGroup 6 0x5341db83c100b61564296852b0a2a1ad4261808907f9185e0a6869108261abc27d818b030a1aa427c861695a72f046ac4615829a138434884130d5e13ec0c581850d5213e456986150c2e2b7a270c4e11975185e5d48b71152118561c886150c32185c0a68489033a5282569c14d17861a4637584df0a29193e26086b50a29120626f810c829b13e427a84fb08262e8c3278ae309020e443588185031e1aa45da862f0c362a543488a9a829705340a54089807e022254dc0fb09424b72348c2f3060643645b4464f882613ec27b84f5175613941c8841309f613dc27a8bab0902336c3174481872215742ac85550902356c6848c8917fa3c6a240c3910aaa2c7c20983910ab2155427d84f50c122eca209c41309020e448df86910c59104e240864f0de6104c54d8ad3094a492a569c4810c9e1bcc2098a9b224e492a327c4811536104c27b84f509f22ef417986b90d6e0e5c5698aa30c4a339a209ca9b082612041c886b109ee06140c786a909f213d43278bbd072e449c2478aa30ca2437451592090ffa0334314877506da1bb45c9464f953613e424086ef09ee193c5df86f3171e2f041c88bc70ab215546b14bc789021bac2098bc38c520e425e0c6b1030a1aa42f885f517e52a6e54d84f709f22f0254dd09f0c9f120425291268827120435c86b7072218642098d0d0de6193c2478bc70d6213dc0c286a909f22e3c5e0924b1801193e2408d0d0de61bac3778413246613e427b8bbf17822e3c5e186b10d522a6c9258bf70afa193c3fe8775261d2fde25086b1030a1aa46a386510bee2fda919c4810722186435c86b7178d343620983910c32120435c86b709ee13e427a8bbd178f0e5c56944138722186424086b90d6a0f4c2094ae9a4e218ca209c41908261cf2569d233083d12062408bc71a1a13b45748d0d178e13a42408ad3178e34349209244a49713dc27c8b8f06222a6a922c81309ee063c35484f918162e3c6318a9aa48313dc27c848f0942145426f8a9a9ac72ff46ad4d0d8c5a0e42574c4f709f2302c5744cdb8c2e18646604bc7872218b427b84f509f212045de839109c613dc27a84f9177a199c1e994330c32358a569c48115a62f1a58fc5f50be2336a569c48109ee13e46058bc0890312040cb8b1f15a6343484fc4f709ea2f3a569c4f50d52063c0c284f70d620e4458f909f072e48241c886b109ee06140c786a909ea2a8c5698c27182148262ae8555076e0eec247806915460c3c86e509f8902065c686c4a521852fce1b68bf30c9d2c7e58f83d325712c7e3638481034a105c246843f072218641c18415225a02dc059819f19d63aa45bd8629004e15742aa83f7007e0eea240c481072e2c7a5bdc52d0a7e18a25b8c4db16f62b22240d209213e120424783910d6213dc0c2818f0d5213d41c084a5072e2dc44bb8bcf1546107c3128c170aba15541dd80691a1a437284fc48107221ac427b8185031e1aa427a861916e312941cb8aa3179e3044569cb7106062b4a240c39109024afc84f8619226b0e5c920509f8d8e0e5ca1d4c2b870215646154481a13e1b0489a819d07a6120420d51358d8e44d2893c6b90d6e449a0a5c14b004d0f661ec84e30b8a0fca209c19f08261312920c487090a0694363841ea47f1bac2748514a477106420d86c724670694246512d8832106c36092d09ac712f425f86c12259357e0a7924a9a5b138c25e466f8cd619bc2a14d1f8dd24342686c2f319cf0c0c86c8b7099c300440118104996300346584c8f8ad618f42a14c2b8b56150a5fec5f719c11e8e3c183d0885b129465d40898112009a1e5c087004d0e4691d8d0d09f613dc1c8879f0f060f2c615842d247e34b2216c3e11ac6098c64743cb87de358c1e583e31a590f2e27d84f70b3a0f2a1c8c39119ce357a1c8cd1f17fa13ec27a83910f0e1e8c919842c8723347c5fe923b1a1a13ec27c83909a3f48ec6869241248a1e7c37c923b1a1a493c1d38d1ea49f13ec27c9384a48b48ec6868ce724830ecc6af523f80fa0f321c8c3a50721339e27d84f5085617dc6734ba1894a2e8291ec6ef0a290e4668f8051072148ee6738c8f09f613d46028f1b0ef61e8414e842c9e3713ec27a8f1aa467033467343d18b3a0f42917c4d922dd47c60e191f0a10b4e4403f861e849f1c64127873c9c0f518412e82511c0d381684281fc8d4f1a9c70252118c82122a903c33b25ed28862f090cb144209ea900c61f056938c62948646886338c421851dda77e432a71dc27b217a02d40fd461d8c4218743684e338c7a1b44310848c9c63178427e86f106b6474c9578e2d8de246ea218c5e10de210c43064a2181620932218c43123920bcc2f085050de217bc2be92151026448c30584c707e2123c2dd83eb07ca10741d48e311c6638b478f8df50802032c5104e339c7609747934e2d84ba38cc7168f1b980a47742154e319e3609747184a2194464d1451051e18ade07ea218c6f121e617840e485050de217bc28e88130c1a0fc46e283b5075e385c7f68daf1fa230bc0648801086247763d1877ca3a7185c30a86d0a3a306fc2dc51cb836602640ad51c18cd20cf28d8c65d099e19e28cfc1bf053218ca8ccc0af23a507862ec81e1102946562cb9274a2c3174c21385fca27b18dc24d8654a24f0e5c89a81a5083d2cee1528b3aa2431bbc30645b98c6e) (ReplayFast.packedGroup 6 0xc6f98ddd1bea37ac6e58565175a4d842c18de709521e8c3eb4df39ac6390c22f877f04be0f2c12a93731ca51f763bd86fb04aa160c2b28ddd07963af23bfcbfb1c7217dc6b18549041a398c76785650b061f743bf92731be60f2c7718269216d398e5fd8e390bee358c2a4820d180a1dec37d825d04a2160c2b28df907963d1271ccbfb1ac6152410683ad1cc63c947b085651c72160c12e8ec325e938e63ee877f1c723b0e1e593ca9cc7152410685f304be3b142b285830fba1dfc12a8ed9079649cc6f44e43875a0eac4e48bfb1ac6398c79a825d1c860f2c7914e638a9208341d5825f04c23b246f690b704d20f2c76e4e398a9249cc71c4d63874e358c7318f95079638ac12e8f189cc70e9c6b182511e31358e1d3825f04c23b5c1d38de50797075c02d837f007e0f2a5fdc3ad1be20eb45fd805b06fe00fc731802703ae358a731c0871ac7097c1288fa098fb31f48304d5b93620c3c51c4bfb875a3cf402d837f04aa37c4770803f1cc508361d383ab075a1a9c6ad820d17f608046b14e63810e075c0134e2180b601da6b1c45108be3cb49b38e6297f708341d68bfb1c42097c766420d875a085c10683a71ab60eac353845f08b6358c7284ec18cee18b2720c17b21893886710820d042e3b3a710cf3d04023daa5fdc3a707560eb43538d5b08a2116c710820d04023cb479c8bfb1e7d388671082171ec63da45fd8f6c9c433b447638bfb1d9536ce01f80769afb04fca474d63a5463b2a110c5ad0441356e6ad8ec3041a3c5a6adc21704023d6a6acc03b070d355e24e8a329aab3d5c1348f8c9a9f0dfc1ce811b091211042a14d4b806e351e2a4856518d1343624e89d69a133364760820d1e15339e374860c99b3085c7ac4cbd8c3230aa644d06125b23d72641d123164531f60658e40985b1adc363860c8443175c124808b04fd084e11082131e65307e710825d1e11300e2128a969803444486c44738936044c875847297fb177c4f24bf78b96182a5f9c1b7099a143a5e3c5ad17c92f0e0e091f69783172c37491ae977f191476a4bb59f5e0b047444b6b976a0b045b58e88976b3ebc12f9016976712dc3124bb18ce20cf23b1c76322f52ebe0fd90b900ba42f25d6c619096e112a5d4c1e704fd1c8608887211edd2e9e2698db29743028c6be424f848e02cc1274b939726352c63e8ba1183e329c12c8cbc974b19dc1a44ba19726352c1318c7c97270d741ad93631a9d2e3e3b9879b084e174c05492610152109c3b987710e261fa40699161012e16ec1fc4b87853a26ca5c2c27d23a52b9e2809290954f1ba42e590f28fcb1f94547829913651f964d9829d052a2ac453087e523292a860838daa8fcb01fc4d985eb153217845588427154e1f945568aa1242a2a3a553c62d1fd92a863f28aad0bc22ac42f58a990d72174437289b3054a109c0df80a915ce424454280970ee61dc42dd87130ed21e6c3f480d517d610342ff8069071a0f0c2be920f149a0fe41df84e909ba129455a8aa721c62a82542c2a5084e1fba3f2cb87156a01fc2f08ab10bd62a6421186e30a0a17445c28a8f180616f43f687e50f961fc48048a4d067e2a1426a867e970f2e1c526807f0a0a0d145c28a8e970f135c0db85e1156217ac54c84230dc6143c3e287cf0e4a1dd45fc8a8f068244e45424b85955a17ac54c85e11562108c98591f30ee61e6c55684c70bd62a642f08ab108461b042e884d709922934553921f0786103405489b296e3048432290d905e2079c190448389060e825b4d0bf02112cee22e8e88963f3cec22e8f3695cf02a48354adf86420bba56cc1db1b012b4e14380a701a52ade83891ac953701fc9234a478a4a46ca3ccc24701161e62517c6e304ca10a49404a1b8366495a25cc4b90889280e6168e8e902f18946084805886a4d023fec6c71b8e0bba3dec3f5221a0ff23d8c52f0a4e16623d2c4010d211e3629a852d0b310a060eb82808ec74354850474d9a06362c75046b1837606fc4d746afa2a20fca354c09707f9193e6418d570c9e4de46aa46918f1a3012327c25f19b1185e36d8309100a1dbc7af876c8a8b1b642a2432f8cbe1b5415482fb065e200c33e86390fe61d3460c845d279118563788606865f1d543af832e8bd32adc3b144e189b206dc972443f84ca441459d4413899e205a1c8c435099e119440b87bb0f490db60ca910a831f1ef43d8418b86c217a43684185a33618320a6c4fb030a104c27b818b029a13e45d041858316123c0a684130d6213ec0c2818f0d5213e426e8813094a2e145d38a9106222a6c3288adf0ffa33543ba8a031749062e0a68391087e062c26e86910aba145c0c9937f0c9d062e0a684130d5e13ec27b818b030a1aa41b6443f829a104c35784fb09ee062c0c286a9087e0db61b684e1176213ac5708b7115251386274814c86db13ec20984f7029a448c5c386af030a1aa428a8a930dde1bac50d8baf175a2ec4152831115a60db221fc14d07221854295852d0ab215542708a2f0326065452385150c9e1adc35a84c30c2e10fc24583fd07820e7c0444a4789ba0532517ca2f029913860a684e1145f137428b44e1872218542aa841309f6053427083c100d2448c56c84f915be1ac40c2818f0d52064c5238b1f21aa28bc57384a121b92c7e27c814d09c2104c27d8adf087e13741c886150aaa)))) (q (q (ReplayFast.packedGroup 6 0x31f471a90350a9200dc65a8c888fc30a6458546a993b601fc93a86a88e2b268ca36458380b636ca1e5c07f04fd000e2f7935507960634001858300fe09ec1a082208b07063496983ab0796448c106838d0b062cb45938b1913ba10a45f587950f864eec5314583831a4b4c1d583cb224617bc106838d0b06276c9958b17164a174c05481c109aa29a22c1c18d25a60eac1e591230bde0834001807f04f616b42e78559053a274c4eb849d084641921e5c5ef25390a0e1ce8645050506361d68d8b031a2f041e5929c886f1c5486a43cb875a362c0c68bc100b601dc01f800f2322000c2bc9125271a0eac8918345086e1a74a2783ca886f1bb4842418d875a362c0c685e10c1a1bbc2f7805b00ee00fc00183ab086e160a0c6c05b00ee00fc8c8800307560eb40c689c9253a448c2dd8c81052a297c3f08b2293934a7489185bb136228ec51987e19472151624f8544831b0a7414b818d133d1ebe9e38f208f3b45342a185ad2179195e07d8abc886f362c21b85bb0f3a38b41a28c410f5e195c4ec47af852a32045918a5f28b2151626a85448f3b01fc6c58437253a1834374862d1e6e097472247978c261aa614a8299161d084e3548a11134e285c4e8821328c51aa614989d7133e1c9c4ee4437a75a38b451486a9086e0a4c6864715a6422dc2354c2991451160e1d685830795184e50a829313b5160e6c585e10c1a38b42a7c6e906a110de9ea87e487974eb48c883ab0796102e07f810114950f2e6ea825d1cbd0bd620e876281a3481c1b886d08007016c00180d11b662d4a068c00300b636cc1d583ad0c12000c94e9123213237c42fb94ab1836355c1cb8295000b2c542128b228007034417a83a70452000c2058005003a08a4061817b07960fca205c3ad07560e9c17a80d10452000c21b92d305e618241c6840b000b0eb41d583a705ea03441148003086e07fc133854f1be2001412e825f1c5642dc6fc440b803a01a404b80c30f9a05ec28b83f30786102c51989b114261b9c2c1925302260444513877f13f9102e14c8a8d17162e6451c80a9084a476420545839466127c4d84437803a4ebc4e48613279a030c0ba845f1d450f2e19f807f22aa09ea068c2f50fc20eb430483ab00b610dc001800f003a03449d789c905120a749e687cd256e2684061835b224629fc51240d1875a18241d383ab071a01a41e58583153e29cc52289b1072e029c8918a9714862ac42ec842503821b7c2078ccd0f3a131c38a86a901a1160e1e5858305ea10dc001801d001e0bcc3f083ad0c120eac02d87af06b6448c52081c514fe289c5e58bc50f2e2dba53fc37f072e02ec88c4a4185ea1ebc1d59123086e000c00e83ad0c124fe406190991aae128ca2347af875a182495b43cb88ce160c17a82f3075a18241d5838d00d20f2c5588a4514fe18dc8918c1b1486490c36f87af0fe619421e5c467022628e42398a4116ee448c31d8c1b079528e60dd81bd037228cc8918a128b070bd421b800305e60eb430483ab071a01a43bf8583062a279c5208a4508e606ec0dc8a128b070eac17a843700061dfc10682f3075a18241c6806914be2c6c2c1847316511dfe5df80f181e243522c1c1bb037a320c58644378452362a17ac3ad0c1210dc95b83ad0b0608cc0f382f515ea408217ac583075a08cc0f3843714f206645c3877f003a160c1d6823303ce28e421b860907560f9ca0680c319760bd25c3c77f003a160c1d6823303ce28e430483a707ee0fcc06184eb27591dfe2c180750fc20e9c02d837f004e46a403f877e96671a7c1fe4af5886e29e251cc437075629e43be47e183aa008c001477f999e503c85e47398c32112a2a7c54f19263c642a38f168c271ce42fb8ea4886f0eb42c182330756182430993af204210dc144829d2826079c9fb4739a06e17d48224437886e2fc49e646138b060eac89183ad0c12184c3bf93f9221e1ab439c932b0fbb3c1c12f90228eff0eb42c183ab22461dfc3048d5b1aae1df2309c3ab22460eb4304833f0682184c51c8a3b136228cc3da89c48c27160c1d59123075a18243bf8ab115ea2f545ed93f9037203e404c9411221e4cac30987a3872e306a3bfc2330c121dfc9d6877c8eff1ce40f38287061e29ca3bed02904be3c22309c07f075a160c119860907564e2c39c8c1f0b7f333c0614583875a1824710803f0b0651742df9143033116fe18581988b0701041d693af20420b0c75142f59aae0a648e34115822a0be417a8a8c85430be4599429fa1be0a7c15182a114290a7e51c829f173910de4e48ea3204204a45c343cba73e04ca08aca7f060e2d92002c003041a0e9c1d585bf000a1df493940058b7e0f2c1c3803b0efe001479a8e6508a2039c79740058076001400e858308a210dc0738e511cce42dc30c826704d2394c1258527022910de72e84371bd5160e1ba8ec91bda397c2b280e701ca160c7948f010fae184c39a859d07ce3c723bfc77f1cbe3cc4073916c8eff114422d8f2b01ce39822dfcf191e2609846f285bf1e2a11748b680e71cb11df6130877b1d9e1bec96c45bf803a05ec06143cb8ef61df437d87e10b0614842b28ecf0b7e3b047684003841a2fec6b18e390efe09842a4825f0bee390c22d80031bde3b2c1e590b704d23b7a001cd631c86117c2288e390efe08345fd85490bee097c13087dd2252) (ReplayFast.packedGroup 6 0x197456789948a830df41c1829d02f24612163c0bf026a22ac2a082f3115a217c31c86dd03720b1a2a0c1351156008429c80132392229c371854111620d04350824d0e3b028c6d04541a392229c42f811105f24a3209ac2cd017e2bd42188135113a229c212885f179622b209ac6f10bc214e40e2833f215628842a0822b0c19006e381813705760d8429e801b0a56008429c8533026a1c7442f882b02f60cfc1268da10b9e178451091d709ca49d40d586750456435c419c2e103f520ae0e2852b0a7242ac2e780210a7205ec19f882a8e3b04d41a2885e826b1c7409a8345115904d638e80bf0372131c1bf8383106630448878345113e222c1878113093601b4099871b0f8e393c4538431026a22aa419c34511211c7605f8af50a7a14ac419862b0e3a22dc887889111fe008429c837f070205ec19f824d1c0e456245bc30f22ea22fc45b831d00da076c6c148bf8daa06e41bf8383182222fc0368753118122fe29e80251b1e076c4458179067e22fa38ec30f03722bd41bf83810706259c48980a91822443c4ba9175119a044c24d806d03b60a5409984731b0a1c7420091ec906720cc8878910906702fc8ba918311960a5456c4703826e0aec4198702917f0ae46bd48b9976a3bf2381c1510042004c05180bf15ea2f6c2188c5511721c0c46348b982a2008400980a3098e22e438188be917302640d9842511720a5470648b987020e0c46690090f8a1c948f58a191172357c4614c5597b62fee378924890f321e46af886a97b705440108013014614ac29c85cf17ab0df41c083f6906704dc15d81510042004c05188328e531ca450c4833804214e44194b8186fe0e0c08881130d572424608896c817f1aac4278431017e13ac41340bf804214e40098151014602fc42d883386821a84415c24d1b4102fe009815110a614f4012852b0a7219dc2de85cf021618c405f46ab8d56008429c8013014620ac1268da10d420d3a415c6ab07060e046af8505068213c2411c8331822211a355c4c70d56215c1a2833f1702216a355c857221e20ac186837f070630444238497068a216c41181bd0d552e06419832f106d2dde9dd8822857704dc15d8b7696d72dac4c686e313292dae36e86df13110fee197890885770aec54b81c50a7a006c01085390a660d141fd85e10de20cfc885824d0cea28849d890bd03f6067c0d58b8087f714ac29c83450b9e14f4012837d070218c419f82b916d605d41fd42bb97aa2f6c29e852b068a18a48878025067e05d415d8b6b86fa0e0c5b58f1097b70d140e2852b0a72173c2f0927521560cfc1158a2097ab2a5c57a802106fa1ef25e5c30327a52e2e4488c11113d2e0617090fa96170e041c18c548e070a5404c81db1bc11bde26d84d5114d1aa637b870300e119361bf83830c7218dc47d8c11127504de326883f15ea24dc1be83811716250c21286a907e607042dd85cb129e1b6458587c50fe204dc44c8a97170224fa09bc4d9026d2c2e804934716152e7654b893e8d532bd449b883f0c9a2e2c4a184250382131c5ce85bb0b96253c36c850f0f8a1fc409b889909ca48e449f413783821b6428787c50e4a0e041c191cb204e1aa409b893f0cb213125e2c09707ed2e765ce864d09de253c5c58943107e0704272893f0cba2b3c4a54b9d80420df4009838101460fda5c5c83f0dde2e1c87984e9129e137449f865d24f2226409d84c70b76472c395880d0d012e1e93c8b7780420df4009838101460fd245dc10128c9193641f864d053a251a326c8bb128e2bd449b883f04ce2ddc326894b12861b8c0e085d3084e02a41be837f070621bc9dd84a30f861f248f287950e221fa45f585ff1ce6129c2338c1127524a1c47d464d80d22bd449b89470ba6109c1be837f15fe0eec24784a50afa252c49d86dd0c6e17fc3f387f70c992dde4a38b770dba252a5bbcaf5126e251c41f84270a7a14ac5bb86291fd92dde41f894715ea24dc2e9842701520df41c08b7712862f1427480d50e261fb452585fc96ef2dbc49f842701522dda45dcaf5126e251c2e9883f084e02a41be837f05462e2c5c3894f0dae22ec5e280d50e261fb49a685fe917707fc45d4b87971620fc0ff88bb128e2bd449b842701522e1c5ce8942978b06e44374b9d89d20df41c18db91b7611546df4b8b83fe45d25c3c2a316de24fc5bbc1c101aa1c443e484c922552dbe1c083830cce34b258cc4e5152d2bd62f58af4962b245c32e8d5f127d2c2e49f8a9711312bd61bf83810172108245dc83f10de01b445d4a73847e29ca54fc5df08312a5e0a392d494ff20fc14388d694e74a7c92a8cf494d349e48414a4b8b760fca521c37d07020fd2520d313220128e6858911101da04320acc139036e1b7c24b88770f8e1f0c3e287f70ebe1c948808159057e4c9a519c65d21c61b543dd9484945318842224a27894252723f0c7e113ad285664f817c8be717cc79f49c98ab21e723d7c61d08951aa626c81b72449160e04883dc841333641048d08842715642e7420d8b4e16a4368418d89460444181932c8007160c001818d041a0e9c1d583ad142a01fc30692750dde1ba44e586a904ce1ebc68682128f5f27243f084a30f5d272614c8a548f5f31f43d7854b1392032c71490b71bed285652f8b2913b24a749aa912325a62c8c58a84a3084a1ebc12e8e349393)) (q (ReplayFast.packedGroup 6 0x266c32f86d90cf2139445681b7027222ea33cc885131a142c5b7899b0db20e0c1c08d5f125e10841be8a97115a06dc5258a088a1704d44b18885131a10841be838112fe1324285870313361b6432e83f30b7619e440687cb294a215a33cc885131a1b6433c47038e06142e4bf853d0a56250c277862f115a04ec442898d036e132409a8963084222dc08089730e461c943dd87c5232e142c35287f9080228624b9c5cb06fa0e045e28156928722144bf853d0a5618a44cd84f1070622144c6813512c6215c212905f026a258c442898d143e1f143f884250cba1b64264837d0702250c0bb83f70b7619e24a1c13512c60df41bf83811d4e116481848858a7a14ac4a18b8709d21374314897f162a22144b94b15928649e4210802500260414252889894330dfc74b4885928649e4456813512c610d450c8b1501f6221258ac37f07020e0c74c8e9d08023a5250cc94324f222da4a1cb15128613744bf813b09d2266c32e8a19117606c44424b1586fa0e041fa90831617008400984ed01450566266815890ef1b7c43b4827836206e4413491786fe0e0c31b8916944337fc5104ad99ee63ba412c8fc0945f07045174a8586121dda46bc38107061cdc9ae865d11ad29fe0898c6e948714f429585390a660dfc1c186370c7221d4608886694433dcc77482571c111aae1bf83830c6e18e43554a198dae1b544ca49e989f213dc4b4494fa4f2266243cc381070621e247fc37f070623fc608895290470dfc1c18822907f0dfc1c18113022220fa49dc6df08420dfc1c18651072a245e31c883e91a30dfc1c188d11822237a2fcc37f070618dc31c8b8a89c3108427092e50a3306f442f4421922e123c1bf83830bf2121c0ca842128421adc28c887d0942263249bc345026d22062e98a848bf314f429585390a6622044a74421884213ac2fc47c1914e1f0449344218842008400980a2922f127c50c48fb86a60d6400d88e691af25e46af8926919b174c2ea895b15ea239a210c4211103124c49d442193d210842fc8937128517e62fc84a1093a21f22fcc98d093e2212210c37f091e508436383810706121c0d28421033a1afc26288d706ae18d426388cd122e17e44408b6b11f626344bf89631336265438284f50cba108c3e987cb17e523ee0d8837f070210841ab84a3060625e44ad8989132213dc09d85d30cba4f0c39b80af0ed623ec473488186fe0df41dc8a21076d17e61be837f070221f443981b707720edc1fb857d0b7617e44408a218b2e45d22fcc4230ba617e2466c4e9119a21f450cc49d110927a629e852b0a7214cc4a7c875094225ca49fc2a5052224fa4a5d2eb25424c3a4a3c4ef114d250e27588ac927f006c46f493b892a221249bc4a109d6217a48bc48f28421adc1bf8383282e121a488c5d512bd23ee4f4801a91af0dfc1c18c1110ce128448848cd8942127c274898c91973c3c7c982571c4d080610a82011b25231e32e86db0cf9230e14c8099184923067918bb91de922fe45f8e0304ba3df245fc25104ae383a45bc0250026042a455d3ff0402365a382c5d50ba6258c57a88ee80e31c1403840538ace014a44cc37d07064104445ceb108b241a2437c57d0c0d20fe4898c1112e920ae27783f28fab098404b82098b763572101c209040515063768bf6826f008400987d5014615044a1813709da253a2a0c137129e21bc585893f0faa025c00d882b2112251c46b883f014e07042a08c0701a613343868899222a44c411f888a90df1f5404b882b128e20fc00d88d7098e21bc60389428fab04dc4a787d5128613a4521486f826e13a44a747d590de1f52445c343122d1f564158947026e253c585909d127e16ec26487d490df20fc2a081c11056251c371801b11ae131c940912a905704dc4a7837d0702172c1fb8137129e004c010882b09de028a415c137129e1c0e2e582ba858f123c70c413790560b1c3818943026e226426384cb173920ae3818943107e15062148425128e04d449b42c78e06250c36c801b11ae20fc05381c10a1e1f2438882c7012e1502163c2c70b762f522a0ca7f01a50b1e3818943026e22644458a97127e132c16386d909ea150400d88d706b220ac39b88030cf120ae3818943026e22644458a97127e132c41586d90a8218d443791cf0a11222e38189430db215042638679098e20ac163870312861b6427a85410036235c1ac880d10061f2c39b85090c6a21be2478491284224ea415c82b128e1c0c4a18135126e109441f482b8e06250c41584c70fa920ae3818943026e226454b893f09961f5600d88d70baa17bc41f9089038210a45ba4703826e226433b864d89d629a215dc37d07020fca09bc5410036235c1ac894b0c9a1b5416382bb128604dc38187d50ec249fa381c4f709f624fc6058936826f04dc0d8886e826f15041c18381122e357c49f813b12961b54326801b11ae0d6416384f7102204dc3978703290624ea381c37f0706304447d811110dd15061c083830cbe2c5215dc2c712961b54326801b11ae0d641c0838309ea06dc26c82bb0a1a1f0c3e587d326ba2c52163c01b11ae0dfc1c085d10bb2106449b42bb894621ba09bc01b11ae029c41f413586fe0e0454f40bf912a22c41978890803704dc15d8703003604d416384ef0a5613ac05f853d09ca20ac3188540905726644c4897d0382) (q (ReplayFast.packedGroup 6 0xdf41c19043207e12ac45184db130d104e29e852b0c5202fc1be89331246133c82144058a7a14ac31480bf06fa0dfc1c083831abe44b4818891a872314f4295862906fa0e0c81f853d0a5618a405f837d06fe0e041c190310722100e2788d5f1236249c1fdc135106e10a4495439186fa14f4295862907020dfc81880bf04ee009400984dd01fa0fec21a88a3020a0e4443c43fb86fa14f4012852b0a7214cc009889f020a21d41c8c0fb1d2503f61bf83810706119c91d88ff12ce227407e887286d714f4295862906fa0e04819853d0a5618a41c083830722415422a836b09ca14f4295862907060e0482a845506d60e44275853d0a5618a41c083910706415422a836b08b23a6c0bb837f208e34ac210905706fa0fdc2dd814d04ee0dfc1c08383094e304491d83fb0daa101435589790806256a202c2770daa10144338905037a46c48e690c8880b09dc36a814d017e18e415d887310f2100e20289f923610aee31c82ba87f710844c8888912261b7c0de8ad4872314f42958629004a004c1c0838320aa11640828e9a86d70e0482c43698dbe142217fc63905fe19421aac37f0706247c60888f6831f16ec30240bf86d6063c326818f06d209dc2a0836b064610841bf8383017e30441a5889f10be03fc1c8881309ba228a0c7c3690cbe15040c788a70dee13820c7c369031e2a5c1aa8979099e0fea1aac18f06d214f4295836b0c520df41c0838309aa462c0ba83f485770c0c638418f898e13940c7827706d20fec15d80ab14850aee209801b09ca131c1aa82bb11c617642ea8957026a25f21aac4f50daa197c1aa873729090aee209801b06fe0e041c1840324760aec48888da880704f4263865f026a1b542108acf0cfa070440687cb0ed2142490e84031085104e32f81c3159d0fee1b482770e0a0fea0c7c70506d209dc210870312da1aac4bc89090c92063c209470386d209dc3828703065e240a382c37f070630444f4827706d21b5432f853d0a560dac314835507021c144b686ab12f2104c21a876920aa412c3e98407119a256c09a89888e0b0da413b837f0706304416686d50cbe1c0c4b4813d159e19f40e1880300361d7c93688d08e070da413b8f750cbe2b3c0e0884a86d315041b5827706fe0e0c4588369182225d432689911eea2c644c0436986d615044588b1906d6244c2a088b104ee1c5c4c8898106d21b744a7436986d223cc381813d09ee1c1448b835510221d9c9364369922e2bd400d896705fe1cbc3b5836903762222397c4f70e0a0d5439b85d3129d1c5e1b5898109ee244c2a088b10e0a09dc48b83550dbe132438b87c30f9e1cdc397877500360bfc3bb472f8e0623ca38bd0c9037a2222382c381070619643308c3f13011c0e2ec85d50cf3259c09a89988a830dac0a88323069d0dae5b7836a8a1711f4323436b86d610fe1be838109d22c2c1fa436b84ee0dac21f89790dbe04d44ab884b084252943e187cf222a1dd48cf801b11c608fc1438cf4887f0dac13b843f0d56172c33084f70dd20c8c1aa837d07020fcc1fb84c709de025c28586e10f821c8c91387368a170e041be85cb07e613bc1c181370a82041c03f869f230910fe2e5837d070220ac26482771eea1b7c09a85cb0cc213dc374835508420dfc1c1843f0bf2227444f8c111122142c00d888f0bb21cdc3e185192191142e36f91a70f8e1f0c3fb873728e21744437443f899209dc21081b70a1621da1b5c27706fe0e041c18b6b06d626244be8f75099225c4608890d087e19e400d88eb0bb248ec4af467988420bfc9ba443f86fe0e0c7ba89711822243431c866109ea13241aa87370f8643240e0885286d72dac210843f12f20dac4ab8af511c628bc425436b88420dac45181b709ae465c285c7c50e4a44e21b5c423126e0a6c2108ab30f9e1dd41b5443f96d60d5413b837f070613dc330843f0d5623343e986b30f6e1d1c2858679121230444b68435268221f233cc4f716d6233413b86ab0e6e1f8c38b84210cf221f4181811113ed19e64a3895b06fa0e041f9884f0b760a748b04649886a3ae2285caf511ce213c11f9130887f2dac21f866109ee0d5413b837f07020e0c7ba8847104618e428587370f862ddc211923b1085142e2e985d510862bd4417443f827a19841aa81c108522a7413b842104ca1f0c27b84c90a1624fc21f86390e6e174c2ea895315ea237a21fc42104ca1f0c0e087030e6e332c324843f145e006c468450b884209943e787c303820dfc1c1850b0e061cdc31a848d021e1cbc05380a90cf11c0e2e985d50cf323fc57a88d08a17108413287c3038218e439b85d30baa142c00d82ff087d142e1bf8381070648ec46d42bb8ba617644754277910a26341be83810a1626545b5827712fe132438187c90fd222dc15d88ef10ae301c33c8b9685772214381850b16d6265438288b70f921fa400d82bb053617f215dc50b132a1c0c3e78775003616f44cd82bb17f222b215dc4ef057522de2858995110a263421488568e0722144c6850b132a108438142bb910a2634285899508420aec381c26510ad0aee15d87c90fd216ec28589950e0a22145b5898d10ae10a414e85fc84ef09dc58c88ac84ef22144c68b6f13360e0c1c08d5f125e142c5b5842106fa06dc09c8a0904ee19e62dd8bc48a1722144c683810706142c6af8b6f125e) (ReplayFast.packedGroup 6 0x2392202c36d11aa04ec269894b10c1100e1b688d5060e21821c8cbbf119d0db61b688cf10c223b4181839111a60aa41978f6f11e21d5c1a2874f111a03e460c436d90c20e44469853f03b214b40ea81d7177e23741b682f3062a23b445986370936100c478862b0cbe1b549e487f50fe219ec0ed8ee504aa3bf2201c86103b207545df88dd06da23b424d831511660bcc089839111a6008c0eb801103b60d14446810301f2394c72a825323cd0db60ec81d505d60ba435b836c87f71e341014391868207640eb833f111a14fc011852d002218c4085810128362ed47334187829e061a1c1c6830d4a1a021c0c2ab06790dfe2b7822d22cd0df624c8a7e86d7148467c43698aa2152477c42c7a31a0b1c445435588b6113c81f42bb89a2136c26b8bd084ef06dc0da81b31421061e0ec81d70ce60cf20bbc1b5036620ea09bcc5b06c904d621491a0817f135c89c40258b962e82010c353027630a200dc6d90a19004e13b8013017e006c188813480370e0c1c080bf1abe05dc0098137037a09dc36f80250842006c2fc802118da432200dc0bf0686006a05fc177002604dc0de8277003602fc2108895030e2dbc49184c921921f1c38d93930026006c13b8311126d05de13b81370dbe004c00d80bf084205dc8cb8b6f0f8e248c3d9818723720c0c4028354830f004c05f811102260d520bbc277002604d41888277026e1b7c009802508420df41bf8383232e1f1c3fb91b9236e043c0348aff094e123431a934d0ca904d609a801a826f009400d8013170202fc493827708420d0c45381370dc2318a09bc025003602fc4938135868204da009c0bf002621aa07ec30923a1004e00d834300362dbc01280130043008426484d71145008645384d112f1004e0128277002621f421086df2192465c28c40138042004c21a80bf10f1008607e87c70fee09dc012887d0dbe006c210853d0a5614e4299837f0706008207ec0bf10d5004e05f886b0f8e1fdc012801b04ee108429e852b0a7214cc1bf8383002621f436f802190ea290c6088651068222d2009c01b16de004c45187c70f521084a3440138f8e10843d982770c6e11c40c387c30f7612c425985a301fa11bc2338025094e108401080130706416c794840101461a4403e8e3c80e300c403840fd8842119c012837d0706129c81e4025887e006e00d8135116203f429e852b0c5200940098889020a03ec75341358576006c3268990803704d400d82770daa0aec0bb84fb01fa14f42958629017e0dfc1c08383124e23ec3558d5f12f246c4824880311ae101c829401b87020df400d84c71495006e09a82770daa0aec0bb84fb017e10841c08383124e23ec3558d5f12f2197433e880910061fdc46b93c90bb2239c184801a8577108413b80fd057613541b487cf0eea1f1c3fb80bf07020e0c542813706d60e4447b8d5f120a4b8c19f8890872318e417d93c886d714141bf8383182214f429586290842009400984a70212226215dc0fd017e09dc2108381070624cc6af898109920da43e387f712760c3c4444177826a03f429e852b0c5202fc13b842106fa0e041c1903b20be419422a845920ce3a9c15d86d506d6246c4ad8d5f06d2255c27887c502ee1fc41fb85bb23610dae1bf8381070648ec25342bb86fe0e041c1893312ce357c91d8981086a25d209ac0fd0a7a14ac314802506fa004c1c1903b20be116422a8ea720ce13ac08240fd8a7a14ac314827706d60e4409a82bb098e100c22c83fb09ba101420080fd08261b7436a8678882702fc13b841312d221e44138752882714f429585390a6610d44ba889f10ea209ca33440588b20094009837f08090fee1c8840308b20aec09a836b0a7a14ac31480bf004a004c1bf8381070613c46af892707f6246c2008405820a3a5a201c2bb026a0dac29e852b0c5202fc1bf83810706412c200840304ee10141c8837f0a7a14ac314838320960dac2008135057603f41c1802500260414755803b0a0a09dc36a837f209610046a084c7017e1374270865d082612cc3dd8803236244a43bd87a1085617d47f944e1914603ec43c44138daa05341bf83810276197444e885f0bf2227c20c93410ba24e5a202c37f0a7a14ac314838320960dac2008135017e09dc1c089331162357c4c0813b116205341bf838101fa259c4ba8af5083623cc42d80a506b206cc444883f0f710aee09a83910a7a14ac314802506fa004c1c182bb08aa04148c542bb804a004c1c1906d08c204147554135882629a42098135152e14f4295862906fa0e041c182bb12f20fd40ba90628577104c09a8a9706d614f4295862904ee0dfc1c184d5209e41b42008405057610d44ab413594d2216c8418991084a04d44b3441389d60dac29e852b0c5209dc210837f07020e0c209906920961004253846724760aea209c4e509d60e441b5853d0a5618a413b84590826142421a84e088270dfc20081791d2d0e461c8841309ca14f4295862906fa0e0c81f839108260e041bf90310a1210d413b84eb09c3138409a82ba89c309dc27082bb92ce23fc4ad82bb10e513861bf8381070648ec42384e112d914261bf83810706255c2758135247625e442584e1885233ba209c39106d614f4295862906fa0dfc1c08383152e410c818903f0956255c202c13521050e461b5853d0a5618a41c884050826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42472a467f8cfa19fc10390028cff19f40ea8f528cf303d433e81d90cf231dc1038efc8cfb14fc296862e8cf70b047d5467983b2075476882c11ea919560ea8e6a8c9b135433e4649920e20c421288fc8c430c7c5b38a20877b0ef41fb44c189821ef2295c6c10c1902fe0db80be851700045c241e18516078228cc8630a550e0629f8518855f14fc157414982920e02241c575090512e631084b88c7717845d446058cce51aa2fcc1c30d6117d66a280a48ba3021c9034541829a334229ec01304ce02948d4453989a6519a299c1b1159114ae2d8881c8a3318fc4dc44f989f24992284c3111a490abe31f82ae89c315cc3b244b38b962b32207c2fd26b510368ea8a2c877b0ff427283dc86af02941a2834306ae14fc0ea823f03b6245441a81bf060a029c1b287730e260e5404b80cf17224abc77e439583ae0e462e58da086af07fc00c81d503ae00447698f43040a01dc6cd413d827a2bb2198c9411076109449a4285814a0a14143883a86530cc426c83288663228426588a48653134c4bb43278cb2197432f80d8864b1dac88a877306b2029c0df881505a60642168c79119850b3e53e8941037a21b2152c78d04150a0626e881284031b8c2e99181253d04be2358844822f04bc41840a586620b4405284b3065210942708850814b0b4419880a503aa075c9ab911f04f21b1c2e886b910a2065c1de8831022e442c179812f90424f4c42a411783ae20ec0e1829b1ef63bc412c87ee814b0cc416880a5022e4d5c36383bd03ae075413c81970d72447c097890b11f2442c1798865121e4eec3e1879517d60a04100853f03b2008c29681d500224ea4762862f0212322a140d3bb0f8e1fdc1ca412f86620b4405281d926ae1b040eb81d504f2067c19e911f050225140978914850307649ab86c103ae075413c819f067a065c35c911f22160bcc0ec8281132604bc496428183b24f4c43f8869025f0aa414e8fa6822f4d5c36383bd03ae075413c81970d720a0449a88fd22160bcc43893d312c1029616881c109ea0cc414081d503ae1b9c0978117054a11c4985832526ae09e436385d1014a0ef416788fc822f0ca427080a9038207540eb935704f21b1c2e886c1033e06941de890b022e0bf443f41178dce0d4c3bb91f125121dcc263848f0f36103c206838d0786122c261896f12f618ec08b8e68825f0cc4168832703b207540eb9357223e09e4360812f12510ca614081d503ae447c4ae43278dce070414082a523e64c2c1928919030e255426684cb11360d0c4b24325898e0a945c742d187220cc4140895909c226142e984fb03b207540eb935704f2213425986c70d8202940cf83bd067a241c492835710f6262c0dc86dd0eba0aa47c383290e410b3e1ab81d903aa075c15286e5037e3e9c7bd8f4b064a0c9c16782d1234913860ea81d7223d080619881d503ae447c10044038cfe31e420142a3a3820d1a100c3310502142410084b310a210944ae420183b20cc49ab86c103ae075413c819f067a1b1c1de81ff002246d46d284e1054620d441882a904023bfa270c1d910a224a448584e110fd142619881ff072207540eb8011130a213415184b3236a3692270c2a900da36c2259c39106620a04259846f88de2132259c39106620a04258c429084e2562238d16f23e611be2118840884307640eb8d308827104c4bb84d11149104e26b84c91141101e670853f0046456c44b886d1272308c49e440590a220ec4128859106a480c26d92712379100e424818710690a0605c85eb05010e4619893570d72483c19881d503ae447c13c8197003e004491080a306fb14b429d85cf080d0db618885b886630cc444684b106da23541be8391234623921c8c37d096211c4209836d11aa1bac274851511da218425283110b7223721bec471091e0df491f88e486fb127c430433190c211c4210837d11d211c4201836d11aa104c25883650ee21fa43b5875f0686234c202846f0b761a2c1c888d91ad223844168661027a10a41988e0d04ae3bc21c8c5d308462cda1bec40306da235420984b106ca1dbc38d81d903aa49e447286e7093e03fc1be8ce311ba04441c844b188e210141b688d503ae0a6c6ef85cb11d111c61b688d508e20a64416447186da11c44708187069111c647884cf11e219741b688d50db6104c319876d0fe2454c476446f880a101e0eb8da0880b004400f80a3080a101c210c4ed11c9101e1b688d5105a0a64209840508060d943b5875f0ee61c4c0ec834311a6059c203809703aa4a7c46c8ea911c24b844678bbf11ba347c4748429153910161b688d5105a0a640bd8175080e025c20988f1080a1b6c8cf87730e261084472929f11b20f4c6b486b50d8211bc302912d074a0fca237c36d11aa20b414c81d911d216f421fce871df60b047d6442188260db446a9279181623a446c85bd1101104e1b688d503762182202c8f111c2104c2de88e908421014446442191c20db446a86db24f220b447282992122132c3b687f1118d104e1b688d5105a0a642678c78880f025c1b688d50b76101c47886db082622341a681b5030e2e9c470441386da2354203852d0a76173c2dd9279105a23940df829911e20db446a83491a7a061c32c88e1099649da203c1d90d3a172c4748413111a05d4203944c8827007c00881510145101e276882d0852) (ReplayFast.packedGroup 6 0x13542384183814a20ec0f088250bf6402209ac12f0382009437180a50b7a04d404b86770bde0df2097c12f102904f60dc885c825f02940c18025052204bc13385ef13de14fc01181cd06b60d141a086ed114a226c44984fd027a08fc45085930cce137c1e186d117ce12f423b915a839b02940c180a7004a0a442ea81d70646073410489348647029405382910baa075c4a08209a1b61f549ac41cd814a060c0538025052204bc2ea84ed112e1b9486d9359212216ec04b87730f3647bc1e184e907f1060e09780250bde02944128841109a073442c8345068652c41938835047e060c2c986590cc20f0c5638848839b17bc0f094b103990786052833f1019073605285d5107616f43f781bb104104be0a8881c822f03e474440d982062ed2035c1510bde029400f81d7002221641a080a3296220ec104921a804b0294097811700d6209c258801f03ae00440f0832301b2225c449828723e6061c1948025115d03660e080a5039a0a1c04c8ad30e221f243b890092616253448a866901b10c8e0528925114a02640c381b315a625dc387813b0e4a104c0ad41e1825e045c03584b1014a078449288a50132061c1a081b315a625dc4c7870f02760ca439291ca83c3007c035801101460294097811703ae07040f08893050e061c1a088a1115e082493341e18382029404c8ad30e1e1c9426b810102b907360e080a501321ca4569412f822e01ac2588825109a20d40c38849099a04bc1a092e310b104be14291f31075045e035882706460d3c00f801101460e52035c0a503ae045c192833f068a01ac27d893080d70c9419f81170962007c0528267003202ec1ac81d9039a075409781e112b2207c49285d9047e33d43a2876125660aa44838bbf12d621ec035898a83c30cfc0e2835b03b2075428889190c6e24745df88f50cbe078431c892c8cbf07540ec8bbf11ea140432e8921028e06b4434810f05f2525a31bc33f0a22246431b81e10cb2197449084670a7e008c272915b198118de31b892c83c302942ec86d9038213d41ac873710221f4c3e1870d0e961e6c50f94a5253e44cc01581e08a2302940eb84fb847e3dea097c0a506b207640ea8841109a20d427d85d90db2197c11f8cf50e921d143a387cb0f361d843598ebb256649b4154817f106214445df812e864b045c41384b1014a0c94420884d10764c2c8f987730f364a3c1e1839109aa21621c8c0a50686139c41a87d910910c960528325064e0e444c789590686249411f859319ea0f0c3a284e70ec248c44bb4391814a075c3739217012e1c041c889648e030294373921726161dcc38987bf00561dac88a879b23e62cbc2ec928f1d7633d48cc8707095a07860f087008e0f4c2c3ba86e709ea02941ac881108d643d43c3879109924e0a193c0a5126a25341a18915047e164c67a83c30e8a139c3b0923112790c9605283250e0e13d436c882d126a0c9c47c85d910551c0603480a503aa4a3c75d8cf523324e0c3c987011b4a014a383c0a503aa25044ac86db242e42443b9876b0e261e6c88a87bf1d764664034802b1b4a07540ec8907177e25ac05285d9103e0d640e680530e76262c383806b19190c9605283590f0a25044ac86db09f6176490b90910ee61dac3b6879b222a1fc49478cf5105e249421081870cb225dc12d8737247212bc192482fa6ba18e44c54785905a20ba0f0d28f1d7633d48cc81e127061e4c3c787090f0a323424c90f4905f07040528935105e24540c3893d268e499c3e187c9222a1c4467a825b253d20be1918ba4822f045c142482b814a0d640ec81d5177e24e44a484970c6e47145e14117904e12c405281c50de217d488582f3062a0a1c08b884c904f12c40528851104e22a414380a512ba261441589970db220bc4a2833f1252197c11f8cf50e8a1fc4326482f930a25744158997105b13548f9482b814a0d141a1894512524c2c11f8cf0904f2144258898512ba209c4158997105a251426b91f2905b02941a08929013229ca415c0992601209e4288823850e0292258c4b1103b076440e8ce11f4e3bc41608e7c903b007c00880a303ae1a0a40acb7b03b2008c0088109289912c693c885112ba49ac4a284b1012e2052258d279038e14b429d81d71b4248842e7446f896211ba40ac0a5014e0a1c8fe91870db61c344cb9115068633d411f8928901b3e0c41a466b8cd6110c66048098aa6173a403c0631939201614c91fc8e5f1cbc0be4803828205f23fac0930b6e092a2f4c5e925c11fa605b80268f83109c5a147338e660e4a3dcd34b07ce357a3c4c0ff060e125408991e306c9162602493648b0f1e24029451f8b12147c2c345718ae243f23ced0bb18cd004e009879c8f6f004c4e447b380264b5a044c013011119be009866e8f53004c647414b8026052a0c2c01303091e5600990e08283004c0a0458d802616323c6c01324a11dde0098f9a8ed3004c60b4767802632b23b2c01319411d7e00991028ebb004c8a6472f80264aea390c01323351c5e00990ce8e0b004c403470380264462331c0130cc51bde00990a68d63004c85440278026009a2a1c0130a850b5609c80f9036218e408882a905aa1d6c3ab872b0e9e1d840aa82c504ae0caa355d44127f11a0e34182511c011a0e76c82531bd11a0660490968cff097412f8e2a8cf3008c00886790cfe)) (q (ReplayFast.packedGroup 6 0x107c1c6810b1292494c441410b821624e4239886c8217494c30b888681b3006400f80af8de244ba036c01905e602fa012c66727e9006600c81d5002201b4012810b1051009608b806d10a2215436e81d5004a036441d812f046a01a418d82f303b207545df8845015e2082097c06d10a2009408b82f310aa036441d8cb70ede1fdc36e81d903aa15f418d8bbf108a44f441040d985e60c54418882101b221641a08345106a0b5441240d98cfa07640118011065e036441a402580da009208bc06d10aa19f405281d503ae045ca538c75076a20841878fc31aaa52c425191c91099045e0ea83fb1051042e03b82a481a72efc18d40af8936317a036c0a5050e19f40ec8023002201ae77e810917690096052828910a1007e05788230cfa00940578117084a034c035810b003e0cc40ec8023002201b42cb898b0c1231d42e58315131e1924197892501b33bf419f80d880db00940578117084a0064069806b0216007c43d8011026a01dc0368dae822f04bc057802500d6034c085801f10460cc4438853f0046004409e814d0206226c07c913f022d0536052833f047e246209ec1d90046075c0088ed31ee20b040848e6c825f21c40118011021203fc0eb8e75014a19541348e88803f49e400f81b30279007e93c86ef0a7e008c29680110206007c409851b0a2a225c0c984a50c5e101c8ad919d021a253200fd27900460044081853f03b20064296801f0a7614d427484dd0c620f74097814d080231ec1d084a5224621b49f48948829b226c4b2895512c20404407412f83b23a6c80582c11e3d042e4ae8945084a261440984eb09d21374454899712f6264c20581b3101d034e057806b004a02940df828d01a625742128985025e22a4080810b09d213744cb897b0db614e2085c011004604bc08588a90a7e14b443f878912de129491f89970c624672097c1c709d6145c43f84a50f1225ba069c0af014a0a340df8363004a034c93c812f026a0c141ab83651a7a1dbc3b686b50d821cfc3a0860d0c1615f42dd821b03b60324113412f81a649e405780a5051a029c012814d068604bc4ac8919261608fc3b58597222a47fc673412f81a600940578363029a0d0c93c81bf084a249409786e11015053693c8363069234f40c386590d6a1b04052828d029a25644b286e7261649c4326414d814a0a340df8425131e25dc2678c790b2e063a09ac8c5084a22f208bc53f03b2395430492af1769034e1b180af004a076400f81d700220d441a380a32382064c069889b084a488445240d386c60d441a3801f0a76061c1ee80230022172c1fc869f021602640808dda817f165c63a40af817e209405780a50a7e008c29681d503ae00443158821020603e408b949f1ce902fe05f80a503ae0cfc41a823f01a617d47d1882881a7034c05f833f106a0714057885900d6214401290ab10aa0c54197864881a702fc03588510de2483a05fc0bf107602bc42c884100d6214406981c324f22132069c83b0db604bc41a81870842212435a86c101a6131c26592c11099034e41d86db050a18cc3b687f126a2100a05fc82502ee02bc42c883b0db60d2c0c388490cba04ec45d40af908201ac42880a5003e075c00885cb015e21340698341068a20d441280a31bbe02fa069c025108202bc426806b10a2172c198813501a620d209ac1c30dce04be0528285047e33c431940d3803e075c00883430e3902be0528841015e00940a681d903ae4854276923f244220ec4128821035e064c07d91c1106a04e424780a506b2129442a8845062212d2035c0250bde11bc03580d310b213a491f92211042204c24784a5035e2154a58883b06da2112069c85501a620ec2f794b1025e20942758821197606ec18884a1094a16e4422412f907617bca5886d70cee054480784050eda061c3f891471091034e4099123098e13ac26e84a5104a212442a8a33108901ae0528291084e01ac4b286d701a624d440984eb09ba226c4aa887101f606cc29c40d3837e42443b787f710e2034c250896081a7258418881d903aa16e44a882ff177e23f2035c4e9247e48844388813091e12940d78961126a0db44a84025814a00942ea812f00d60a44053813501a6436c9ac930b0ed6445412d9130826b0704371928281a7009409a806b030647bc5f580d3095204bc03581c1004a1b8c27a80a50a7e008c0eb8a2f2502143c25684af095607340f0826304b6112c76d41e1891e0e3405282910baa0d640ec81d50e8617f494d87ed0c6a11ac8ef810f05a60bc42458900839b070405280a705221b8c27a85d506b24a7c10087310e1a15f423691150e6e19e413782d30b0d034e0358025026a060c8f7812f014a029c14886e30baa034c3a487ed226209bc5cb85ff0aca15f42a393830f1e28bc37d8679093a16120c1c0a512ca24d41a283411136286c48c40d38382029405382910e26034c0c18965126a0d1404c889a8307070405382910e26034c06a86e30f9609948f78beb00fa124405382910baa060c3f19115226209bc9c190b321e9060e14885d5172e17fc1e890b326d101ae09a8025025e0294420885900d620ec1a28341104a20d414480bf847e33d43a4872b017d01ae09a8859108204bc0528025051e4c2c3b9876b0f3644549478cf507860e44412806b047e20d209ac025025e029409a8183051e) (q (ReplayFast.packedGroup 6 0xc3ca06452d84fe1ecc0d2808b245a0932042c085014514862bb88328a1f143c14d8b948a2304ac0928eae8a1f269c14e8a8c822b045414e8a6a8a13367c0928e708a07077c000825b05ca08342a1450183be00040d686f704d113fe00b879485cf11f41738122899b15e426644fd88ce129a10dc08704362b5a27dc5f7019a284a27ac0870b6e45543dc83dc89e70d842ac87b7097a173a113c3a90c06165c13e87628437021c10d816b00c2089a26fc1230359103e20789fc899b01948bd83c108ea18b431382ad211a2fba10bc2170ef5132e2e78c6b0a861bb457344bd8d1e09ba25ac563095512c64e58597256d12be624852f010e091c9aa8235062a07f40059332895b08a491544ab8a9231a224dc2d927151266183830f1955125e6588ad689270394013449180aa510a239c55d26fd11c607f8101133911be1618efc88db19bc1e7446b9dfa4254802446996a62d447f544638d160992225c63f022d10ee33784bc886b0b0c79b44218d6e1b1c305441385863c9a17ecb8d05fa2db2203c6c5098510165a58fda880706641bdd3351f810dde1bb837b1fa9060e2ed818287f71d9c30543dba7962d3a1e8c25b056d0f3e2d983dc879319bc26143c79dea3a041cac2c11f510e4675882c120250d4e1ed84be842f1bec28f421586a6085410b8dc88707136c1c1438d80c201740d6437d884626ba08dc489023604221bcc04103990db675a8eab08aa3a4a1b2c5df0e7a1074a1740b9817245ca1b1c4a30dbe391c869818c86b30d6c17082df06af034404781ac86a73bf4801821d1b5d0d2e2a98705203d0cc6198834b0256049c72b434b9b0604a46bb433196ae3622057c33f2276407a026c04d015d0ca6026880681b3013406c4327809a15c2192c04d0e5d0c8e026920085ff013438a420d809a083216ac04d0f5d034602680d085a701345b442cf809a1e620c5c04d03150a960268af885230134719428f809a31ca146c04d23b90a1602689a284fb013430e426f809a474a134c04d1c0909960268cfe84b7013430f4241809a4c6211fc04d2605089e026875e81d701340754057809a015a112c04d21f5086e02690e4841301343324201809a458a0f0c04d2199074e02690d6839f013487f41cd809a183a0e1c04d217d06fe02686d0835b01340d641ab85e6089464d8b82834714841e7419b80b208b4911418f88522c4a0c3c5290b31060e2e1860a809b45ac0c3804d1aa105de2ac80ce829b00741264135935e26ac24b89b2809b01346e2864e8013090400440fd8ada0e8207bc0410205033e2d6869d0b9d02762cb831c809b45ac04e804d04fa077c36581ab04fe061c66b8c7f026a097c0c793111a9902a62c78542809b013405480ce809b45ac026809d0aba061c62693050f5501360268106819f027426385550c5e14dc35783fc815302a434e809d8152131c36186bb0a0213fc28186a3013a44341f0801d088e350c22a8d0e8153013427e84ff057602a426484cf15e502a627f84fd05762bbc26a8aea813b013469b8d2f0152027426884fd09fe140c57084d7175502a620080a9089e11546908d510746343a054cd4322ca348204ec4fd09fe140c57184c915c10136054804d029a131c0d1819b013a05f464a845708c2348c1f18d00809b01340a68457079202a60a68177087501360a684fd09fe013426a84cf01fe2a8a026c14d098e068c0cd809d02fa025c27e8183009a02a407f8aae815313f41a280ff1515013627e84ff0a06070c0df8299009a2eac5db834305860b045be8a4106c9013614c845d09fa140427f804d177a03f45e7404d81520de427984af078e0a640df83530072073c16181db01ee03fc1b287730e260644067804d0d51070e27e80ff135d060e0a684ff0992060c07f89ac830713240a684ff0a06060c07f8a928307131c0d1819b013a05f404b80a9084a060c264814d09fe03fc54484ff068a2aa20c1c6e71009053604e850109fe0534625907b18ad05365f4844f08aa05346264177898e068c0cd809d02fa140427f8c5708ae11846a18d0f190a11148b283e307de0ec467b86111a420ebc6978d371aca2ffc0e9837700a2313c2ce84010a8e33b4399414d875e310a04ec175029a32cc07a809c829b060c0ba8177038647ec0a6868319a5070e0bb8cf302ea32cc263846307ea05341d783a51a6611a4689418f9a2e30820c3c50109fa306a0bbccb302ea03d40bb8183013b02746094183996605d42638187089e11540c783af0306343a0c7cc211aa21a746a6826322d1061e6598175183a350c34e8d531a7d060e34e83fc82ef32cc0c181770a0213f40c34183899e060a0c3c187094e34e20c3c50109fa2f242498bd8830713f428084ff210218b42538d5082ef13f428084ff179210d45e8414d899213fc281813d084a305209ec4d5146104d666b8cbf04a231fa097c1bb081e29b408881df0afa27cc28441178b8617242a1410b801a457206cc03f256902fe05f849d093e298205fca5d09422c92057c35b0de21872036cd8b1a0501ae035806d1532125c548406d89324b7a035cba31c4a2a5200fc1712189006633e81d90046004403585f500da007c00c80bf015e0c6a05fc0bf003101b6036801f0032177c0ec81d5177e03642cb912f0c1208d436986b70dd21bbc2dd806914020b3c60d810f034a) (ReplayFast.packedGroup 6 0x19f6075915a8813143ca068115081e102432646438d3206fa2f9cdcf1ad9144e0b9851303950ce619c8167069913ee0bd85be88134cdc3ad871f0536128c204818c860340b4230901a83d3117c22e90428263190c31f8542805b00b409881e9033213ec887941283d300b411d8075046607a427d910f026201fc2df834528260c042f94135944a04d22f9c62d0c610c0603f8ccf04ce02942df817b068a0cfc0e291c906c209c4a0391550e062fb4180850b983640aa016c1ff026213ec887837100fe00b4114836104f609fc05880d10a1619940ff813109f6443c1b8807f005a08a41b0827b04fe02c406883570a1701fc13f81a504f6026c1b08267007e2fc42df853d280e0cfc1a2817b0a5e14dc2db920f06462fb4323830101e6119c23f850b275a19e412f85f28cf32b04828450b9ece4ea4826402d89f604c4016866502620d5c016c4fb00fe333c016823503d6443c098850b068a05ec3168be7077e19e479193cb15864eb233cc33f02ce0dbc1b0827101a22f940d685372169142e03f8ccf005a028c02383c0805b13ec098802d0a1619961a2855f8c5a1a02285c131005a0d5a265c66f079f052c26143578baa041c130402d846a07ac27d807f06de0dc4887813103fe2fc4667835702ce0cfc1a2817b099606041b0807f064618b41e783a30a364f2c25384671af631dc63d802d019a30c21e7d1d506c201fc13380a5079e06fc1dd847922f50f3e316855f0cde0f3c1f944cb86de0d8413880d117ca06b429b850a86af13ec03f8ccf17e208d4942813106ae17540c043e795560a744d74181830220e21abc0a3008e003c0f5836f06e2443c1b085d104e2034432884cb07ce0eec20e835722f5194613786508997157c8c484cb069d16ce2d981be8cc3127c07f861f9d5e097c72f44fb826213ec30f82330332079c08a461f89f65034098850f0cba187ca0f807f045209fc05880750f2a04c427d831b0a1e03fc34082610c5a0394276865f96e2129a32ec4a12131187e287813109f6041c07f826089f701fca0f85bf02f6187c11981df03ce5034034850f022a103c3268639266e1d6c3aa871f0fe6063414d84ed09f632ec24793c88c3f5034a0f807f0b7e333c01f8795002e08a413d827f034a4b4c0bd81750262099c05283610a1e0c6c30f877f0cba0e249f4862d0d2609bc317465d87e60edc8aa83a106664d2230fc17b07620c042db915523b60d0c199866b0c5a4d242af854289f7285c14e8b9e88134cdc3aa87f313be0a6c9b684fb284d0a6e204829b0c3d196680e825f1e09195633f94028ca318b431783410a4e2f92265c267014a0d8412283390a8606b4573812284c337646e582611cc90b9e70f825d1e0d04c6173813107de01fc30e869d0996443c1a0941309e607ac694864e89e7088413d44cb80fe04c42ad83ef0c3a1a2c1b08697037e1a7417383b1281a14d42658267014a08a418d827b0c8618fc2d685428997194460f41318996099c052807f026208cc0f581e7282628842d6827109e6193a25ac3ab0caa097470d8e231c3e387401e84b48cab3c0c6f18f0b1e0e3c1401b84b58bee12d2328c64f0c96393479f4253917e37b41298edc8c9f3c3c12e8e268c9b27d414e8b64826301fc173807503fe099c05283610452026c13f827b0f6608840d280b1066604c4887833f01a20d04838937b0a5215643238467020e03cc23f85d51d2e4ea4735413180fe0b9c114827b04420ccc13f81a505e6132ca06850f06360bc431a86b70c7e44fc4f680690261192635083508c3f0a74508413181ea143c08384a102621c7c90787fb13be19422eccf8d04a23c22265c2e700ea0fa497483f100fe333c3ca80a30f9a05d4265823303be07ac0f3861f0bb20d1431bc62d282618c678782511f25176603f90bd034a0d8428781150bb21a5c1a185f5064603ca2ecd40d0692482c158913f0bb2145c25286308bb3103c2ec4631888a280a30fc07f199e028c0ba8267014a0d842d68271280e13cc07581151405132e173807500fe333c05181750f2a0fa497483f1045209fc13d8221034a0cfc1a1833324160c6c9bd80f3177e14a422242e789960b9c11a81e703d608ec03f861d0d161a5c350869d1c0e156c13380a506c216b42a183e1083a2b9c8bd83bf0636204c253461d8ab64dec30b440f85320a6c207428b851644fa265c4cb0781185e6208e06899708eca0f82e7046a079c0f584ca8ba728744fd8a051456174c94a460f84ce02941b0824d0d6217ea265c07f06e2099c05283610776183c138911d08f2083426585591c0d183e1dd8361217a0d5c8bd841d0d5a024c1a080d11c624dea1abc3bb06de14ec23c83568bff09040b6816309bd17f619c808f0bad17ee19c81ac8beb099c05283610d2e17142e6827d0a8504be14c829b025e27f22ecc5d9053a2e64a318b9e8bb3285ca318a10897f067c0d2853d198a4472173c3ef046a07ac11d941f06e20fc45f882e707d202be03f90bd033e475413380a506c20eec1e0917b08f211d410681bf097e132c34580af0ab2506c2eac471053a102a173c07f199e0dbc0f483610b5a09c45e3940701a20ce400781ad05ce0f022dcc68b0d2e06fa2cec0a1069d164e1818a8a8b0f022c05d45858fea0fda2b8ce8d1b6e049c814453b877611ec1e0453981e611dc32345358a1e)))) (q (q (ReplayFast.packedGroup 6 0x1c3434585c50b9a0a94376801f26aa1ccc1b781c90e0608e2399c2a50e1a1bb4345801f26aa17142e69221046a1c0e00f807f054a00641ad938b0402150c57387028e634f7c07c94448e1b007c9aa82a50d1a1c32397c9fd050e2cc2394c29d051236d2386c6c5095e18741ab4707a71608d2257c01f054a12bc34693548e07129c1df468d862a08ea257c2a506b6007c9aa86c5046a08ec1b7868d008e4ba427084af27162fc400c83ed07de0f8c40983db0302078420c80cd05fe0efc23881a5094e027c38146c5803e190c9aa468d80164ba41c64643846a4e2c1dd42a5803e4ada145c20104d108860a4802683c31f4412f8d7e815f1a34321402da732065c01640a5a8661112016d42f0a5e09a200fc02d015e007c11085e1223e0a2c0f0927501490786374871d0d160782145c609044102960168221003e475c0d2911f04ce029414581f30e0d0a2e145802d003e1882145c01f0442475c0cb819f015e00b4152422184421c3403f80af005a0d1400f85bf1bbe0a2c362470d803e02bc016870d1afa377c01f807700b246d2386c01f015e00b438690bd032e067c1b080d91bbd1c3600f80af005a185c85e8197033e0a961b080d8815f1c34716807f054a1c34057828b068a007c01690bd295a02c427f80f90ccb377c873818085171bb400f83610d1601fc13d90bd037e065c170910a815f00b427f807f003e42f405880af1bbe439c33240af805a1c346be82a5003e42f4a5581a509fe0c3c05786b706e20bb456d8630815f1c346be801f217a02c413d81df20e20a2c70383f107d20fbc87380ae8e1b08843048221054a1c3438ec5e104ce02941b085c10dd2171c3458715826206fa386c02d0442007c8eb81a5054a447c0f98267014a1c1e19083490dca1afc19b82ec8e0b1f84149829514211b9608b86cf86920ab469a46c58d8a1bb4345836104f642f402e86e48d8b41c46be8e3a8d6701740fd466581fe0602152c02d003e199403f827b217a065c02e86cf03f649d48388ddf0d6600b400f807f04f642f402e81fb0a4a14c433281970d9e18ac15a82a48d6700b400f807f04f642f405890a10cca0cfc38380a28ccb007c016929d223e428418f8b67144200b494e87db0c110b5e362813f852e500200fc02d003e0b5c09f807f079601fc30a8077001a00fc02082610cca0cfc1a2824d17da1a02332c4ff01f252b227fd093052a0a5c4d843cb802a13fa00fc2d7027e01fc30a82d7003e04fc1acc66506ad0c4e14a829706250bbe84986c50e2a320200fc02d0796021c16b813f04ce02941b0860905de011c86286f71c82007c9748345102606b464094ab04e2082c84988190d890bbe1dd83cb0ba20b5c03f8359034a09c423986b706e20bba239c361037e19143414359827e182401694ab00fe0f2c2e882d706c209fc239870519020d6464d90930d8a1c540e2833f02ce1acc29d81ac86b30dbc1ac470586c21bb41a081bf0c8a1aca239c1c906b247221e5c2d7027e0f2c13a8615034a1c14016820b010e439c04d870d008e4314a03853d067e0d1429b82b501e611cca268d7b18ee17de2fb80cd13b11c3601682d7027e0f2c13a8615032e1b3c64094ab0e0a082c84985d107760f0438686c50e2a0cfc0bd92a88e2b1ed4a56470d8de6129434146cf8dda1b3a1e5c3cb0e0b0b5c016836104e242843828707808e0eea382d0c5003e0cfc0b38be5035a14bc6ca46e18dc20a4c14a8a1685af0884304813f827e1a2c34b85ad005a173416b83410bae0054058807f0aef099c0528361037e09fc098857703f50b5e09f85cb044300b494e418d894e0e4209fc13f1c5a063209fd37b027e41c40c6802d05ae1c140e2833f0bae08840068015016201dc0fd835919351c1614a829703b64dec2ac94ad0e0326c407c81071ccd0b5e9bd8559027e41c41b0909305ae071419f85d7178e088400a80b103f60d64a5586e7861e193a16bd37b0ab204fc640834f295a0ccc19d81b1a12603e40d894ab0daa1ed418782a525261b1437981bf0c8a20f2152d413063a193c787900717e2426a0c6c5bb005a4a742f09121031a0a4c14a86d0831b0d2419d85fd066600b41a8929d0bc244843f086e10b76099c05283610c1a1adc190818d16e20bb41758195034a07cc08b862d094e189c15291ab09ca45ec26183e1076d06365b382d713a229545878b010946512c5e580cd03190b5e14c899f0c260b5c4e646e5840207ea370cb1105322772362c9d7053a2c8a0f5c25d1e6100b601685e124ea00b4304802d03d6172c1a4444188c20db2158c6c5022d07ae0168609005a1784220941f223e07ac8eb80b104ce029403a87950562045a36cc5a90d7719b42a14441805a2f0422044ff801613fa320cae70c82150a220c02d1c5a11021c8c3911e6d110601686090db208cc13881e703d61aec01685e100ea0d24121879506760ccc1a8912104ce02941b0811723761adc53c862d0c4e03ac22086c502e2306c60f46d98d7600b41a483330452432c0d291bb0daf1adc500831a8da328444d38a170d9706f42a2459396c6164c5cd46c58882129a361c0a100951aee01685e124ea507a359c3bb0d5f1ab48bd46a9a6ea04f6264813c8d3306f44d3425584aa39ba338c2b1067a19c42a1468386c20c9c88e45118a2235e40948dc28cff373c6b381291add) (ReplayFast.packedGroup 6 0x2c406882670b2a006412287a9094d099e096836100de01fc00f822b04f609fc058849d01a20dc4887858f21ce11fc1d2804707da4314a0383450a6e191c2338266821f043c14e86dd0ba5043e08785e884cf007c037822b00fe04b41b0826703fe15c433c825f163e399a23fc019025a007c037822b00fe09fc0d2849d06e20d8488780b121ce163c2ca84af0646026c13d80d117ca14dc323822f077211fc07987b322aa16741f9869f058d12be096836100de01fc00f822b04f609fc05880d106560064122833f0f52306c2ea861e893b007c2ca812d00fe01bc115827f034a09ec969832b0032503414d850f13be04bc1b1834722aa05ec24e83af07e51276096801f045609fc05890e70cc10d8e1228333059f04c4178412f8946007c2be812f0c9a391c1b187fb0f964eec0668a0b0846284a037c06f025a0664167910f0656504a150d32b289901be167807f025a007c037822d076616fc27d827b067e4aa2037c12d059e443c19581ff003e504c36f849d07520ebc3ee865905420334028803100de1c243c09129180a3c3221cc439053a17ea24ec32b025a0b3c887941300fe333c87384830efa1f9424e83e68813108c4d442cf86560a6ca06812d003e143c0e68535094608c41da877c839b077c0f38408826712bc95b412d803e0734117832b0e060cac00f81cd045e4adc01f812d0266091e355830f0e61073619592b706b618ac38d836f06e2377c38f834506820b3c12381a5001a073439482608e3f01fc95b835b003e15c4340471b8c560cac381c6ab0e620c3c0cc462b86561aac95b871b062a2fc4346862b03021ca4257c345067e1c0c257462b97e24adc624936b0a4e14dc19f83410c561ca45bc471b86561cc438d8bf102491c6e39886ab256e04b4624936b008a149c29b833f06821ca4315830f1d1d10e64d6899d087226ba36fcd8304be36da150d01904be3c0a143c1c5215508869e2828704420c3c1504221844229d236bc66f098a11fc0df4499893208c2231cab70d2e4a741ad84628da3340c60d446388c62ada367c5cf0d2e118a35dc26523591aa668a8d4f1d3d19b62a9825488c7118c8d6463984ca442230ec6d9039e0b7419e461580fe1ffa2a7c54f0c1517a65e68b730bd22dfa2fdcaab28561b7c55845718aaa1446137862a896b07a475a44998ade09a2241c33104be14442b8412583c204cc092818081e303c486c447d8ada48420e7c35d037e073c35d43798d92069c245432f8cda0cf2195c597003d0b2e2fd82ce854b439c18b41eb83d638fa144c69d0ab2095610685ce84430bec53241238b6a1aa2087caab01f22bc206bc6731e81007e06b801f00fe043c9aa86151395043e03f80d7021e048c0bfc6e90c0d048e08782a500ea035c00f92b70e621aac1a283410e520c3c091831508062fc409682551d19043e06b8609054a01d406b801f256e1cc4355810f061e100c096813382663e441288f0c8267097c9d0412da18a021c19f8246821f0a9400f92b706b61aac257807501ae0c541b7868d065e1b1419f8729021e3684340826117da50bc1bc410f97e243140c040d7803e035c08785cb26a9043e152807301ae1a2c34b8019003e01fc096810f06b606fc11982010a8a07f2096c0d705e6043c1a28341062a172c091c2a500d2007c39886ab0e521a3408886c505523dbc3ad87570e3e1d3c3b0812d058a05fc195410f80fe035c34b801f0c1a4ada06cc03f25d2036206bc12300fe448400f927505961cbc06b84a3021e126400f812324ea272c152823300e601d40ff860d0d7a14ac0998c1f054a0ec425a413380320d440a0834926220fa40b882211a6a4e2c5e9841905fd043e00f812300fe49d416591210e5e035c251831b024649d41a48351054a007c4e5822901ae01cc03a91210e5e183435b852b003217242e18221021e094c36783ab0af6150a087c5c305e606f43698069261a317400e86d7021e04cc38d87c70a1a131c3ef8ca884434c4404f82208247007c14487310d56048c1878a210c9e15649bd4123803e0a24152935500e64adc1ad8d7d06e20c541b7861d099a381c3fa85fd261a16b400e808b0d521cf40d681bf0246120c23e83b68513007c95b931107e2204c5f8801f0e621aac18782890c6331043184289803e12bc3558731061e0d6c9aa8d7d054a01a41b883150d1a044431c832f13fe1334a0d8729067e0a245bf45458b9a171409844cd84de4bfa24cc49901ad0a961528609054a007c266854513951336152854509991aa619d82488a8b01fc93a44cd84760bcc2dd8019054a007c2e585c306a20d2429592790e5e13341f083eb02be1cdc1df848f0d52035c36881bd050e15145a34737854a14ac1a48351047608d400f849b27160e8c69a8ac5285e08fc165862d01ae05b42518390899b14ac2e185cb047608d41dd857909364e2c08b8d3505c213343fa83648e670f5c39e46a985321aa2397d45f053250c2295c6b50a551c0e19786c58512281c1438b3885130a7414489e086570944195468da87e1cba257d317053a0a244f842a5854a007c9aa868d054a1c0c00f9355095e0cfc39982a50e060d14257861d0d891c0e00f9355054a1a343814731a7be0a7414489a08e1b300486a4703854a1c34257801f26aa0d0438187328e531ca43984733803e08d49c48dde8e07)) (q (ReplayFast.packedGroup 6 0xee41f58049247a1c1425181bd146a07ac10f81df1036089c0f8871d055e0d4c09e4227939a0a4c4fa421f8b5a0064279852d1156073c5b389d10c6a27520f0c5530b1616b42a1859706c2180430181e100ca09c4113857706761ab20f0c36109e6432c36c8ae70d0506c60cc8361025601bc00f8553003207841d985970b160ebc1d2812f0362087c18f85ad0e3a04c468181d307d619bc91e8c1b0e0a28d409e81ea83c306641b0812b00de007c30086030aa600642cb858b025e07848eb911f033e069405a91e10a061c7410f83b5009614f433880f3069a09f41588cd52555087e0cc91d7032e007c2cb87970256094c28e84a30e09078600f85970f2e04bc2c5819906c201bc30086030aa600642d6854304de0c8409586e683630cc412e867f0be504ae037801f0aa6180c30081e1065604ac66783f12582146c05181970b86002c8eb85d10aed04ae095801f03c20d841d4858b00de180430185530032087c8eb81a504be08340d8854284bf00640f0806f003e154c301860102560d84195858b043e447c8eb80b50896478210fc5ad0ba2150c57384a683c3007c095819900de165c1d4858b07e2204c300860303c2442c09f804d094e304418e41e186b600640ca811703630a4425341998962007a095cbf10255060601f915d04bd04ae03783ef02560d6c037801f0c02180c09f804d04de0b1a09fc01f0b1601bc096c019022d04ae037801f0c020cac4e58ccf07de0d841f8923d0c06154c00c8aa504be04b42c583b9063e04ac2e591d523ae447c20683e9033e11cc11386d70c3a16a433a412d865601bc00f86011396333c1b0825f025e0fc491e8aa521ce0fbc38286030aa6006419882510b160ee43cb84a3025614247c6412b86c217f42d685d10652150c2bb8ae72239049e6ce8251066104960d290c104fd036604793aa80df049c06c806f10263714340406f827e0bcc06c801f00de04b40958125075e52ac27f848f1bbe01fc09383610afa0b5c1fb83fd0126131c0688635258904fe06c801f00de04b41da8d7302562d4c066812507524ca4a5581272392066418993b4825b03640379099025613fc25094aa82571854093c06f0642036400f806f02560ed46b98125253a17840978199043e182c5a986ef0dd20334093412b80de036484c812b0642100a095c12500de4a742f0812f01b22d9c095812903e235cc8c78260824f01bc37087050c261c9c4e8412580de4d5430a89ca81b301bc03f812d199e0364332812501fe13fa092c127263604b206cc12701b20dc403f812d06b6007c03785d104ca4c6c3d8910917ca0ccc19f8341295a32040d881db052a0a5c38040d980fe04b466790e7024e007c03780d9076a04fc85e8125032e42ac27f413f803e01bc06c848f024e04b48e4931b09fe52ac3d88be5067e0d04a5682ef19020a5ca008313258504b6037807f26aa1ffc093c06f064201fc03789cb199e439c1b0812f253a007c06c83b50032049430586ef0dd22a9419c9087024e09c48f081ad0dee02841a8412780de4a7403f801f01b2272c1d480b90b22162c1d783b5199e439c09781250032153c0bd8ccf01420fcc3d985b707ba19ac8be40d980fe01bc096829906b60dbc06c829b199e439c14e84ff027e07844608127030104fe00f87b1295613fc1b8835b00fe17445f2826506660cfc1a09109295a320489181b10f6a04fa14ec07f053204b41b8860a853704b414c837100fe01bc3059354853301bc190812d80fe01bc0968361199e439c12f8483025e4c6c27f425f8f9a0362097c12f05320a5452a412f934e0a4c4cf412d80de4d543ff89ca821f137491a406f8656043c1ac810f1bbe04bc037812d003e0a6c11592d304bd0a6e087812f025a0cac00f8199022a079c1da823084bf0ebc1fb83fd09ba476a097c10f00de04bc5f384e90abd04be087832b281a1974287410f80de01fc09683610656007c66790e7021e1bcc8e4822b04f61944409817b0baa2de2087c06f00fe04b400c801f021e08ac13f827b034a165418d8363068e13b41a4410f8656143ca06801f025a043c1da848f0afa08c40ef81e7081e045432686df20f21f740668a66821f01fc0968ccf21ce01bc195801f021e04bc115827f032e448ca06850f0a2e37142508f3704be41d2097d1c90906143a087c5bf09f632ea037c32b025a007c037822b25a6043c1178d7300fe09fc0d2812f074a0ebc84c8b5318364cac06684871aae1624130812708120f9a097c01f065604b4037822b25a6043c03f827b04fe069414d8b53265604bc96d833f020d0a6e00f832b025a01bc11592d3021e163c03f827f0162069413d809b045e0d8400c804b0f660a745a9932b025e443c1b880d10536093419185370a710a6e195810f067e0d5a097c01f065604b4969859500320a6c28783f713be45541b1812e853b043c130865508be4262133c333056a14dc5f2410f825a01fc00f806f045609fc05890e7012e09ec903809b25a60bcc1b0832b0afa163c24e910f06e2034431a8267091e194414e8be522aa0c8c29b82a10c8e11dc262847f068a1a8c21c84c7258a043a23fc019025a007c037822b00fe09fc0d2849d06e20d84887829d0646026c05890e704ce09ec068858f17ca14dc323847701e616743d9429d825a0d8424e801f00de01fc115827b04fe) (q (ReplayFast.packedGroup 6 0x1be5b3825e80d70ecc122806b075a162c1da82430c02180c0858019022e060c190912300de092c05886d1063901be1ad825b04de0eb41da8553003204941e582a100ee010460d839080d70ecc12283b3075a162c1da82430c02154c301810b003202e41ad91232216064c0ca819722e6045c0c1804d052209bc12d806f06fe432c12583e7016201ac00f915887cf0f9423684c081730ecc1da82430c0602e452484b306a102e61d983ad0b160ed412186010aa6180c0858019022e060c05c83e7049612c40e68b6700f50f9e1b083cb04fa09bc12d807700820e441f38c1a8173180c2a986010032162c08b80b902160f94886846d08fe092c239447f86c20f2c2bb827d0aad02e61d6858b003245cc05c942f08e7073431044638e4215ea093cfd71efa3f947ef81e11e9901ee7748e091f623ecc7db8f731f6a01ec0934243848618241d9810b048a1ba430590d107ee0ff42718ca2877b02ec0d642a5803e395474382631b99090e30483b30486091601f8077002a025c15281808487368430483b30b0a18241d983ad263602e41a48351048a090c1de444b88b612d20f4d04103d23a4a221ceed1dde3afc77881e11da511067748e7908770b047d2443998363eea091c1232049088611083f6886304e497542e985da523437b418d831a0754174441388ae110481f440f87561d8a204d48d0f19101e13e848887cf18f424243c5878a164a1eec0ed035908465ee821086b3400c77e8f53044e3f420aed2a102b90d5e13e843a86a71ac4244434d8046353a19cc641037d0cde1af86030b86045c098825b05e10cc62f08d9886570cdc15a4313871a07e2182c5910a850bbe13792ae85470a8c1a8420180020802173cbbf1b163042036c06d177d06ee0dd878885af0e741cf84ca8343068420342c7a4f2129a162c19d012a1bda14bc673052d0ac660d80b08553135c26a8abe835706ac99c42a1852248442a1429d8076372a14dc30b060a0c3454742998d6226dc908863d022d0a5e8ad84c4852b009c0a5844302190a4e2f08dc6851b49d41a842619c2e3bf412b8f8484bf38247df8fb10406352c7a3425386ba06b2128c4c915dd091e00f92291d7d089e01e8565040e12aa110c3dd09760ff210fc551040a4e920f8cc1b118107ae00f8b5c83c31694040840119d231120e9c04f040a2692095c01f025507361af85430262096ca4c41b18b6a06fa0d7c01f181e337c1318c60833329541848a60827f298c1878b2c825704ac7e74133803e2d7a05acc59016904be2e085c70cc61c52095c01f1699049e2d287a4822b007c56c40b5803e32bc9928c0e8163007c59e409d8a92151c7e7406f85da063435b86c72145007e00f806f013a118c04e801f00de02c408a80b48247104c7534115845a026c96983b30aa6006403f827b09e6163c9bd86d904860d0c35085f50b7e130205ac09d003e02c411792b7239201bc2a980b50d56091c1da83ad1bfe176460d8d030d1a048c5f88114824702740998728819f0a1487340b1813a007c037855300fe02c409180cf045609ec279834126f5033e0588123221e027403f80cf217a065c88586ed0c6d033e04e801f00de154c9bd80cf06822f1ca09864e824702c41ad801f00fe027403785530e621aac05a812305e60dc418a868d02661ca4093812b06821b1419182a91ede1d5c3a782c504a209746fe412b813a01bc00f8553016a185a093c09d0e5201bc00f8553016a2fc4093869d2835049e04e806f003e154c05a8c412835048e037801f0aa6027405a86ab0e6202c4091806f003e154c04e80b50d561cc45f8830f022a1ca41a28630822b39bc1288e56816b02d49bd40b1803e01fc04e806f0afa4adc287940d025642f413d81970162077c11581cd03ce103c08a864d14420fc48738127091e41e4369851a8257027495b8361003e01fc0378553003216b49bd86970d1606fc098831b003e027400c806f0b5a154c95b836126f61a2c03f8697037e04c408a86a1019e5034287823103be0734207920f0c9a48fc4df8111266e123c1d78301270102d693d8341256d027600f809d016a0d6c095806f0c02180c09f826f1c0d048e1878dfe813b01bc00f8601016a00642a9835b025e048c2fe836f051a022c2eb812504e20d8c04e412f824601bc2d680b506b6007c30086030aa600648558195032e432c2b7854304b604bc0c6c13105d904be05a81232156007c00c806f032e432c2b781950aa616b42a1832b0862180c300835b03c20a4460d826f04b607148f091070319048e03785ad0bfa02d41ad801f0aa60064986927b285e048c00a801d0682074c09887a9025e0dbc26f412f816a0d6c037801f0c02180c266812b0442193a05ac06f003e18043018553003206642cb858b064204bc8eb911f033e069405a91e10e3a140c17686bf266104be00f8597036206640378601025e0f2c8c7412f80de16b42fe801f0b1606c40cc812b0c02180c2a9801903d6123c1d781f1025e1c7409881cf22aa0d340bc83f4825f077c00f8597025e1e5c0d880f503320d840958b6723c20b9c8a4838d044e06bc0889381266d07c600f859700de180c0cc83610c0200642a9858b0a8609bc09584f3039e04c45b3864e83d7007c2cb812f003201bc0cc81e10c060d8430085530b1616b42a1827d0bfa1e5c0d8812b0afa) (ReplayFast.packedGroup 6 0x4a8c0298125024646120f0c0df07560ec418e8053024a1f7c25381210c8a12340f08bad0c3244fc1fe41e19b562ecc45c40df8642014c89180df04460784121d12300d60e5c60d8e0f1dea098c7fc80b102ee3fea111d12300d600120f0c0bf048a0eda06fc32122460c740f080df0642448c02d839700ee010460d824281bf0c84891831d00a6088c1db80df048b0f8484c4223a246016c03580770082088c121c6a71dea3a0488d839484474cac9d6858103b63be20f0c3b70086037c8bc86a6824712dc223403b848600ec01b8dcc80a7048c1da801f00a6048c1d883f51b8a4a8c0c1c46f1d1101ee8e4806b000a0c34995405380f63edc09183b11f8a383401b8fe90a920e1c3bc90af07563f4c18e8ef1059a060c7a5822300a5060e8c882d91cfa0b047d3407b82460ec41fb812307560ec4035818300f605dc7e141838536060c0f0881317c2042c09183ab26e2091420c93291b8e4c341c7cdbd088509168ac8e8901fe295a0f0c10b02460ec41d5806b000a124499483f500ee00a46e2930d185e3f441c387790f0609120c1c12502462f840c183b107ea129426e9371088e46120c1c12307620fd418e83ab00d6129c9b8846703c210649948dc703062efa0f0cc2f2656400c7e8857f03c20e1c3bc86f91fba45641c741839a0a060a14dc01f02460ed414d8d0702450a6e09183b105350f2e95183f486fb14dc1e5418b83164ec4112429b86fa0c840cc8ee91f623edc60287790f061be47048fb500fa3324091812507563ecc03d8401188a0f347a384a923223e5c14d86eb05aa116214dc32103323edc7d88fbf1dd230143bc86f91f66158c7da840109fa0e3a0ccc29b03320c1c1878b0e86fb0c84091810b075610241be841b08324ca40d287fd16ce4c3403d440987ea13ac1a8437d80d618b47f683212656137c0024123803e048a150c9b106fa26a2091c06b05420ecc021807700b212442048be122460c84101923f0c5a0f244ed8b29162e109c09144098542010c03b849100b20ecc035843b040f0ecc06f84088307060c22182071ea50a861fb84cb076e0a8403584f7a47e2ada265c05b00ee0104717937107e90a8615083b700d6132a26fc30d1f85132e1fa8ab7235a1a2434a80b504c912ee002876304050a861fa806b05423fb403583f5054212ec1cb84c998363fea25dc06b096b4bb400244af87924caa150c69b188100f690282a0806b00f401a44a386be1c5224ed43b1835078601e81e0853b129c86c8bb3182100e601b829c806b00d401c8dd0890f383c7fc82631de9120e36386c10c4e1da223fd0e925f911ce3fa8da0830f14c40c3446b88aa41a222ccfb11cf211647dc443b8d4e00147f2442b96763ffa1e5c5290b9d0f267258fc286b3067c1e4429998560fd20c7cae5138a10945784005a76a00149da87c1031d097e3ae827e8487382c0198e7a83c300dc6f04185a1aa189403641839fb23d3c7f48f8103c23f82092c00f22e1045e6c585790819037e1d386d080df3a1433d8ef880d7042c2f7824300d630b406f829907c201bc98685e1219649d40d28adf04bd01be06f911f04860a641f083e500d614ac2e5810b0bde0d641db811700de204c93a85dd0bbe44349f183e107ca0494260411780d6090c14c83e106b20edc1f280df0b9200640c186f11026045c0c2418380d6037c121829907ca30b42e5818315be32a41a8435980d6037c00f824305320f841f285c30b9217bc1d5842b01720a0c21d429981be01ac6168243021617bc14c930d0bc2432c1e59275034a01dc56f804304bf0c7c5b3801f04bd0a6606f82430216006400f8359074e010c1d883eb024e0a6421dd23d18350d6606f82430b9601ac2f7801f0c5a0d62215c06b0bde037c88f806f003e0eac89180b908130c7410180be80df272c18f806e83e70b1c1a74183821601041908408822f3d2425340df80d6090c08591910526060c890930d0bae09c406f91730732396c8508003075604b460d82ad078d037e12180df07ca016403b804300d60a4c0858183261a175c93a91212322443408b934b076e04940f9831f16ce007c1f3cee91cf20ccc21d4125a21a0f9c09640df80b201dc021806b0a564d7c6168293037e1b4c085824303064c3413885d724ea44840ef85c30b9217bc1fa873d098e04941db848f08d607ec18f8b670ac2007c7748fb71c123ec47da8fb3180a01f420087790ef61a4437c87a10b42168c1c7842b09f2037c5b0446b83e604b4156865e84374e6410d443d8d0211aa202c01f080900860da802086071b5418140138032004a016c271005910de00c87168657188c195440f80ea01cc00c80268403077c100402189ee0082181c303144d03461ad80d085070a0c68143918c8a3e62092c3ab0249060e121818307ca0164035829324ea46442e5801f15ee0e421f3c43d094d0e461c891d703f214c43148227064211bc5104391833e065c0be8350822f00642bc917b081e10f408b41838526060c20c837f883a362a0c1c05900ee0e2c1fa81830756003c035829324ea090c2e5837f03f207d42988351058e327c608437f8b9614ac00c862103e61b92113c2271ca909167f1915919863e12113ce6d04ae37320c1c05900ee0e2c035829324ea090c2e18af7076e362c092c57922f610dc85040b99fee3bd47e482271e99))))) (q (q (q (ReplayFast.packedGroup 6 0x14e078802f00a608e40cc405381e21bc411c802f185a28f402940f18b2e010c01780531d42129a017c5ef01e2084400f8fb11b463d1c7df8ee9005e351a1bfc01f088103c6018858b003e03c21b5c79d25f90c061808e8e806300c420141b1994e06c45f2403180620dac374801f022a021c87383e706910dae30590f329160452018c6090b2e010c378910b032e432c00f8fb11b463d1c01881d11f8215341ba80190b220ea43058fb71f661c8489485670c221de437c8735188a167c7da87f51ee50b160d282c4861b0dac1868a8a86d70c3c1838b9a865b19a41a3430d86122ab217dc38706d612aa029c05305f5043e23e85430f52101a03bc27d0889010e03b810f061a010c8e483c1065a081e0cc8a2080ef043c00f8043239201dc10386ef1492192491e430d808652a418684f6821f043c02191c90335043e02191c9021e066408a410f803e021c021810f008e390465d80a2821f021c02191c921ce0664087432d865a0dee37586a10a290cb62ad937b07d648f2189c20106250c361f8923c86171bbc8d74219883e02dc911420384ca150a0e6c56f175d0566a4c90b880ab01541df413f8d5e362a076c37f22f502fe00f8632808702fc00f8043043202fc1d64043817e010c1d6899f003e3bd47f28c9905862fc474040bf803e03b40ac8199017e04fc0e6830d18361d3417d41cd87ba0f2209fc5910b160c340cc86f10032306c17d874d0c8a435486c85e1039e444205fc04302b229840ed80ed13662ab40cc86f1003e3bc428384251532177c3058d811dee03241f88de08087080c187813f04060c2c05f80ed164a0c2c4ed8043077e0f040cc86f100320e241c5832d084a2c5c2ef8399229e0f842e1841d03990cb679089bd057a0424072900c827f080c18780ed017e080c1858b250616276c1bd8425162e177c02181990de20c2c5c9801901fe04fc3bb8345037e041c31f92af1d6104fe5c9813f0ae21354196437b803e3f92101c3ad017f056418580be82b30dec05f40f18c0204b43018cc904de3f0a076c0ed02b203c4185830d1561056607680f1061a0c2c556819902b20d141868a4d1366135c8fc415981da03c4185830d156a16f40ed801f03562adc77d40f186f603b621a93a7086a104c17d8199017e080c53080ed068a28fc1e680f114b210e416182bf1e020d0434f815914a503c686c80f10c364e4221cca3f14c2066452c81071cbe0d0434f82bd14a63a2c0acc1591472296a1e6c199068a28fc0808a0c81db04fc2de80ed18823cd416182bd079a3aba076d07506fa03b479b82bd2026358487883331c8a095c7ce4203886a104c0cc80bf061e10e41a2843b157a041c101443b83320d141878abd01f2283221cc413027e16f43654435817e0eb2209cb25061e297217dc41314c20bec5284413861e010a1e6d011222e43c41e642199b4e086477a4409871a488a1eec6f106b61784303869d09990f361998b5a875b007c7dd437b803e2b72029c30b061a014a1b6c76908310c96592842913b5094615d84d504a10be622581e8851f0a3c5454187830e0be451b8427176d0be6211842914450bde347868509450bd62f589e4851f269c2128a8682e710748bd416982e605a40d64253854210a46014247a1f222e2122c01f1171090e1238f50840f1ec42a986ce84071a7c59a41838be23a1a0c0c17102ce06b202ac2f51b15000e02a835b0005015602a819903060c7466480038302000a0fac817094d078615c94a3051d061e51d8bd7084a2eea0c1c00306be06020bbc6b109120eac24640e981d20f72085d0d50756304203bc35f16ce332202ac003007e01dc02c8055253a432c4e540f7a316104c1b640ed886a3ac206fc559041a1a142e7407b9cf6115473f406b93c6186c07680e904a60ad2029c2f71501010e18582f9160900de1998da08007007c0018ef11c1a00dc0018ef11c1a095c7bd806b02ee3fb201bc2631fd5000e00f80030086037c0298077076201641f0837b090e06648e482068007000c1da801f01be080c03d8003075600dc994805308e60064085812507ca03dc9bc818281ef0d6c07b81c503c100de99483ff1f6238247df8fb3006e15241c387790df24bf47a3922b03ea371c292852f083e065c0d2910b031a1bb467d8fc280f7080c0c380df00f5061e06f82032392061a101c06b253a037c0cc8fb100a62f840cd8e7907ca11847de41879dd201ac0ed80048007007c001820304860eb4994805308e601ac0c383ad0032448c8d68765083e069423e913f0991090e1db80030486080e06f806b04062f841ca8223830e4aba101c003224601ac002812501be014c1db8203048a46441e6419b8332100a087cfbb1f62117c73c40038006037c08783ff00d6088c1d69329033606647d88ee91f663d1c166c47f1809043e06f800300d6088c1db8397059a066421c400380d64a7400180df00d606640c392af1f85000e092810b01be014c03583b700b6000c03b8041064a0f341fe923f021e2fb471743cd89760ff45d6839583063f0a192c245059b48fc0cc829b8c5a3f0a122c019000a12ec1018579197a12ba111c00326522bea091c5af0b65037e00f80df075a0ed418e8d03064201ac1da812283c3058c1924123a246061c60d92af1ff5037e06f83ab07620c7419081e1102650f46e283211026) (ReplayFast.packedGroup 6 0x346838837d06b60c5432382550aa608d416583bb0c86052c13980d107ae45ea0b9c12f26f6173c80f8172839b171419c41c990060d420b9c31b0ace34ea06bc39706d9012e1b0907107e2035c025839e81af0f941a784f101ae357c2d6847510120eea0b4c42327de10a4254414b8c8605cc11a414783821a62097c04d0b2e08d40268597077615e409683c100ca16a427d852b185a172c316847d07760f04266812e827f0064013846f014504be8468626823b0d741e84103803e461203bc4551fe5018e0b18102809b018c34e804d1882018e001801f00c60c8435083451541018e031801f0b4e1b0435c86c7009a2adc1dd844b00ee2b442528397023a082c0028fec823b0c841b7818b1eca043a03bc04d06420dbc18e80630d8e2adc1dd837d20e201dc09782f1023a0bd45aa850902632fc41e5412f8d9a0b6c85289cf0652105c4f24077a762146408b4063809a2adc1dd844b0642018c9518813094e0e5c00f84b51fd9018e026832106de0dc41ad8ab7077641c4225812f00c6129c28d84dd00ee4612097c32106e20d6c18e9355025e142423c82d9037e13cc19d827a825f4d5494284f7186e1422087c3bb094e018e23a9184809b0064026855900c6178430087210c36000c1dd8d8b063a1b1c5df82f1023a2ff2031c04d0032018c316404d8b960132031c6e90c1a162c097831c80bf2ff4306404d8006006402f85530b16180c300831d009a018c0908336809b0c841ad831d00be1804301858b0aa6006408785c3025a04c4026825b027e0ee42af851707ca0d5209fc01900be18042a986030b160c742e18131039e07ca087c31d0c02180c2c5855305c2073c1a7813f24f2374a031c55303be4ec403180010a86043c1d4829080c7077c00085ad041a0b840e6405f87760f04190835b0de2052c0e28c2d0a5649d410685df003e017c5fe8475230a4a8c5f88163186a130202fc06300be0ca40b48181028e160c1fa414b820e0c841e083bb0296204c253847501ed052e190835b063a0f041dd801907e2012c2e185c907ca04c40a584a701da07241a784c507390e7e25f8168873b0ca42d4414b894a0e741cf84750295167653d8a86859716742d783ba85530aa41658b268a13142445c45bf8bc230f22dbc3a3083516d664b813d1fe916ce11583be8abf43549f64407948e4dfc20340cb97fa49d2063c0c70196157a2d7c40d0c8513ee93a85e109f516a689084a517f9161e08493650afd05de61a936502ed052e0a584f08a0309c42c340fd81fa0ee2249c3bb1b1600ba237c14101e5089e00f8226825f0d7c09742fd88de0bf217cc48f05f1097e00c825e873702dc1cd41af813e484a05fc6db017d02d605a81ae805b067c01642758b6209d2221c1d909250cde00c833686c714a4354424b8c1e092a097c6e9025d075e0eb8362852f0754280414f829e0a5a128c2510885169619080428b47154c05445a1986a175a2cfd20b0cce49342eb459d8b1e0eec2bc823488df0c445a0443987ea0e8c20c419d833a0694237418f82de136c0c3416f831e10e4214818f02de10e2009d07106fa004a2c9cb490461163619f85d68b0b0fd42c0c5ab1011032e06680cb1ae115fe070848c8af70eac1d4823a8aef423c80d42c5858a0bb213ac275285d15c6298863f293110d635b84348adb0edc1e0805b231d14be07482b287332b4424243578832106c35c852e82870e642f38418812b050c04a41a18a6206841ab456786be0b7410645099af6142463b85f7289910ae2158ffa8ac7423445c45619b3637ec0648f7a8abf36a40648e108a733a9c82f845720cd13f629c8a450d9627aa09ec13d09f9155e0b6816300ad154602087df26ca039431341e58636034c0f284a686bb0d74159414b8296101a2a7c02709221cca211c423142515360cb90c28a930dc437a453994de293a29acefd1ea608146d744a389460c6a297c1970a3514b629684a68847108c508452d9e920c6a28ec20f254638ba28bc35f04b64be439e450f8d0a1a3c31c4409a18208942044215842a3cfc6288d8e8a13514445c45039d3e0aca27fc53d04f113665968b2509b22af227eca37099e28aa27dc3150e0d031e7f38e37018e36fa27cc315137513de88e827e848f091c8c2417382e60eea26fd05d08ae41ca1dec2e106350b7e1c682df0779133623a917a81a7034c25344cb83ce08d2227c44f1f8d132611a8320898b067419a82f0897709ec21b82790d8e1b0429e80e515f912de29e90bc895f3bdc7fe821d1b5112ae61a81090dee03941784423884610a450544a9884e2e22150c2a1152a109c555447f88fe06fa248c0b30fd105be21189c082cb05bc0b281ac890f0324238447f840217b2225c44b078111f61cb84a688df0254358446b8dee0bc222cc6671451112e8d6856d07710d56225835508d6410221dc6b70875112e837904308a241b2221caf3099e2baa21dc6bf0d8e0ce2208c3f508221ef221cc18f1386109c57144358d7e1b1c3648338882740bc5a24237846e010a203c66f09890f9e0bc918887bb0d6c1b089cb19910b2e26d8ab88473003c9b74211a85e0b2a018c0d70fea357a017c03104720844017405397fa4482018c0530062472493c8bf48063165c0188211842206621e6c58d21d908468e48052802f005c05d80e881e336046cd82571ad5)) (q (ReplayFast.packedGroup 6 0x996000826484b7000412d424180020902075c00101d5015e00080568413000410441c38002070a0dfc001037d06b600081ac862f0abc2a142bba3c200ba128c2bb04a107862308392802f00040f0801d002d02ee0008d1d01760b4a007c00f05560ba2105c1ff0006082a0e6d3290fea073210cc5df265208620aec3a7006104de0a8830701f2057409b42fd809201141fe42438e5a1eb20d3c01f0485040694b83ba816b040451f400785fa167454c4001865a0c5c00380b50002077c0d386c906c20d6c195823526460ec42458a45172612544f343178796001a05ac0b5012e0c5a1e5c36106b612c2003c3cb1872108c0038ce48847331c1608c6087972f8c05a431797c60c5a1cfc41f02dd05662b78158870b0f2c229845720d10d8e0f482f908c241ba1afc4ed094d06a61af864504110146028839e831314dc1b1411d8352062200dc4d50035028e2cb80a281a31b1c08e4039870a00e201dc03b0a0a034220bc05d0a011026115840885bf0d7c16f42fb8a8e0bea1bcc48f09390b16a4682c480230044255403d86f200f21b1c53f06c5104e271859e819f2f8c06742f78ab20bda00dc1bd093e006a054c59501510f76274881309da0d1c276810706661a7412243d7978e375a108c5ad18b208421e8c5a70bd902e60ff800281470ebc05c40298052028c83e413d830e1354267813d1756109c5e643cb88a641ba1cfc07d005603240d1903885e30bc409a439d857a0ca21c9c01f1d110e3e8ed808707e90dee0cf819702f90da69a9880283471e0c37c80510802068c1c942ed834a0bb435940f38d6203ca1aec5c908c604b2175d17b05d50d562bb902c86a70d4c2278fc886a7115422d8fee8677130c8bb432d8d9a1af4196860c86730fbc01843378d9a1ae436386010cd90cd637791ba85bb0b74230845f1fe90b76740845b1d0506260458188839b106413a841a80c7038c03141a18d7e1adc10081cc823b1adc16e811c826b165c05cc01f048e02e41d283b30b160cb430186010aa600642e585c307d60f841f7812d0a2248f40d0827d066a3fb409a813d1836326209acff5018e04d219ac43b09090cb62cb832b86be0d6c18c835b06be2d9c1ee421f8192087a194c01f1f5d0c8e378832085e30ebc05c42e1a1ee06fa16dc62f21ee18641a942cb88260c241838a74831b06340fd802e81b32f9406c42b383be000434392ad08fd036606c817c80ef3f4403b8ffe852308cc0014189a40e09d40df40c1831203040ad4273869e0a1c1a4422f8a52149469342038dd2155434285c10c0212f4101421b843608ba130c5e1291d091e0018042845f12941cb91270a9a107a10dc3970d721b1c2528a7081fb03f4371945281fb2c8c36e8b24804703f41e040118022008c08441f79f12041a0a6cda1006e05341594039806a00e20f9c229000507960df82dd06450756138821a839f067c02641cd85c207da0bbcde11ad6087470941738dee0c6a0a3c6970d16073209fc3330a5d04c6717812f87da10aa08cc4990475043e0ea8065004d040e19686a281e710d424640df8d7e1ad406f40d18bf2051a01dc5f9007606e4508404d834a03cc248404b8eee405201dc5f9028e2a2a018c0b9089a012c05c844d0076129401883ab003e013403a822901a20794069831b0a5a0cd467e810b055636ac35083f10a2628541a840d1862a091c61a810717e2163413040b9809a00c4117801f00760064616807502ee02e471785cb0c5902e6117807f0bde119c11481ff07564de47a980d10fae1be487a8fdc80ff0da4775854b1f99014e7c78ef8807700c401d83ab01ee014c018803b0756306c00f807f0d3a3fea03fcc411ff5014e018803b075601340398229045e014c60d85ef003e02e201dc03b089a0134018822f076e129c03f84ed0d42007c550407f809a00c411783b70076129c114837d003e01fc40992a309d60fc41f2834f11720ccc1c7407f80ea01cc114801906a20c6c1a4920f09d6071c35b84ab0206200c04f840f0dee0aac09f403b8b9618b40268031045e0edc25391210bba01fc2958c2d0dde17bc11481ff241e04b42a8835110260fc401d8fd11ea6351c80141038892456c08c8a0081a33d4c96c9002806304bc226803101a203de1bd912320ee0d42068c031025e013400c84a501a20c6c07b84ed0dd61a841a3851b032a040c083801f0ac608d2081c22b0b8a1514a3985a281ef00c4097804d094a03441a8920f0d6a0d240a281c709d641c418d81030b2a20249bd85ab176204c422480f682070d241a8814506be0eec19483a1263e040c98689c71a69040e0f392d281a3204c37986a101a100c601881030d42007c1074103820600c4026801906360d7c25386450b72043c1d4822b0a5a1d92087c12f00621a5c081831b094e19141af820d0b7201341dd84cb15a1040e018804d062a0d141a084a7020e040c00f88b90a060ad2081c475020500c6018804b803e1472018c04b069204bc37a804d0b76129c18d81730a4e154c1dd8235099611d41cb908d09fa00c40878c470261012e097804d06b6129c2a4804b039e165440482550b5611dc09880f6839f012c25383bb08ea03dc61a810717e216340a5c01f04c1012e026812f06b60c542a4836f094e4a8c025859504aa11dc081404b877614ec321823508f2012c19587eb0449) (q (ReplayFast.packedGroup 6 0x346484001802e0d1400185a501b2005c1a284ed06860004190801f0c12000c0d581991f6e001408a86ad049d00061a28001002e0364190869f0d0e1a4c1a180030aaa09941d78599005e182c0668eb300ae368206cc69d0001034e342868f0406108a057c18b0625005e000869d002d022e12f8190808f1a4c34381be802f007c04584ef002e00041a18047003a02bc8aa84e70d261ce4137862f0aba01ea057c09f1b41011e1a1801f011613bc00b8001068a13b405786930d0e0bbc0df804721ee157409580d9022a0c6c0f282290c8a034c0f840d994f2191425382dc815f0d0c00092ad0499022e0008c35255a022c1a1824c811705d46d0404784760ef411a4017808e13bc1fe804709de005c00084ed0aaa1b1c00c817f0eba18641d283af090a013660d9098808f00042778343009a005c2b48555003213b402b8555075e011c04f82db011607c202bc00100321ae4363809f07e6048c6518cdb0a8501360008019002e15543b4861b0c3203640ba8167015e011c1f183a5009a106a00bc057002e03662f58343016f1c646d04057802e000402b85290aba02dc0ba80ae816f05c40b3817b003217ac1a293b30302283c075838d09ce048408f808906360462057c01f02f601ea02bc019000217ac2f3801f068a1da430c861b02f605d40b3817100f6011c1f1804d013e16dc0c08297016e0a4411b40178c1202bc02b823b007e08cc35c86c7068a36341a1811514f205c468d809f002e0ba2057c05704660d0c7598da080af13bc1a1805707f245546d0408b8d721b1c08e8eb31a31015e27786c700320d14276834302ea05c402b85e501b20c6ca0f81e7007e361c23591110216129c0f8405782e2059c02b82350116138202bc17102ce0d1401f805705fe006405b408b846a2b1414282de8023165c11a400189de02bc2e580110002022c1a28146815f00440458001033600641a2918917be02bc0a3d2b707290046008808b02ea05fa04dc44305d1004604580010336006404d834324f61a5c0b1816d0d160044119823b05160cac1008041071208342e681af062d00462a9816d02c6022c1a1927b013600040cd801909da00443639269035e051c22581ed0231051e0a385890092110c241414782da05d40b183f50822105412081ad081e046465283b88023022c1a28011256e0d840cd868b02da058c34b808b000200642a2828b0232164c0a3409b81160d1400892b70002066c00c809b046208cc1da81478766083a04dc5c50d2e058c0b6868b074e1514145408b89de00040cd808b17be17ac1a1809b2592079c8aa85d709ce08cc11883b3071d026e000801f068a29e47e1408b811613bc000819b2596079c8c4834309e5022e045834514f2026c0ba80010805026e000832681170d1453c8001003213b42e68147094e142a000c20702e6022c000819b068a13bc5ef809b032e4fcc13f409b82fa4fcc04d420782e6022c277817f88e60fe20b9c01f00021a8401883e109ce22e431282d28023172c008819b0032526c057c0af079a05fa045c01f0686022c0bd800122220b4a05bc09f02e5022e0008244802313bc8c44001800213bc0ba83fd000213bc1a2831b01162f7c1f3819b09da01242c490d518360044114822b02fe507c95b8ffa81170d14276831b0116162425383a31821022e00084ef02ea0ff2000c031011601240b68000811700c42ad8049033600641a285c506861a5c345808b040e06bc05b84910886039c24184a2840f022c2ad8049032e30d405d93f30975022e04585d68337066c8a08363068a0d0c0ba85a1040d08961128312871300642a2419b868a0c841b18175068a066a1b1c01f22820e52193c01f07290be645c82d9072907a619581fa80f7137c03d905c83c30be40f4836303c23ab2176c5e10ae2366401742e18d6a1ba469d415985da42f40ac42958aaa09bc2a142758ab21a3c2e283270a85097e00f8540831714840c54219967e431c223410d89da18b2066c3a9075e08641da802e8127306c1e34067819a0e2427684e90dd6019c2e5851b0326114c8a78c27012604348ed844e80cf019c910819301270334276921507ba45141a3406780ce0ec491f4067819a1a1c1c486eb05c248fc22b80cd0d3a0e2400c84ed09d209d41c59221074643140ca8067039a0fe48ed87f501260a5412f445788ae09d45ac8d8d012616da22bc6eb019a1a1c100869d071213b4274826f22fa113e1c590c507f10f7694b80cc85a70b4c1c940cd89da13a490a86eb244214540c984a5019a112422c86a307ba0a8a066c6eb09d214541d884ed020e113c29c845708e20334169445789da1156083839286533c3c1c982c10651114e1d78514889f37041c94385870a0e4a169cfff08ae3fca000c00105a5112e000855685c3000417042038002080a0a3c001028d079600081e4827f000409f41198002046221dc0010a5d108e00086ba8813000428743cb800210221d3c00108fd0596000816485df0004177431380020c4a074c00101d10956000825481bf000406f438d800219f20c0c0010301048e0008122851300041444361800216e21adc0010a2102be00080ae865b00042ff428b80020a2a195c00107190c9e000832685ff000417f420d8002083216ac00105a90a16000828484fb000413e426f800209ba134c00104d1) (ReplayFast.packedGroup 6 0x129c09340b581fe02d2080c20b07920082074c23f087503862ef8100807318f40c44033807200ca007c01d001d030627c823a812f2dec20340538d8e0e62020c01f00a5001e5358007078900b608383b5186a439c0018041012e08cc02c80c10002006402c8041004e038c070844307564d9404b83b102f203a4253810b091a00b435b86bf238634ea074c0012392483c1a486b51a6a073426040c18032009c0e1816d020d025e1d88030804b0df483882988043007c0108b25012e0094594409780422c9404b80c1242a2cb2060c6770b7a008459280970de6472400f920f020e298455e819b01f63a1a04bc01f012e2af453080fb03320c84074409780422c945308b0f03320c8407f81bb03022c74951842c8043044c092801f01822c3c04b8020818304945968113157a007c09d8b2913b602649808136812f044c282812509b22cb40608097164104960898abd09ae04945948113157a47e44ed412593b6044c55e8099003e47d458b929f0e221dc43878725036e4c2c5878341161204e41148154822704ec5948113161e007c0008125165904ee00f8505064a02ba09bcb1701ab1bc406a4113826e044c5944137826e196c4ed411393b61bc400f8113015d04de0008b2c824b0494012d27900490496592926314c1044e21280d5162d03064ed81c10281025e59289db23e645fc2128b170bbe0f4c3d18418804b2af446486ef012e131c26d84d124fa14544098b2d1642064c2e58067004a12041ec83210c3212940ae915b061604942494097957a298407d80c102762c8426e8813161e051c26e85cb00ce0ff404b813681832af453080fb0dde276c0d980c11642137493e85151026064c2478b0f041a2cb42e5806709020ff4219809702b6090c23240c1957a298407d89db0366030459685cb242a019c2748b0f09660fcc04b83c302ae1c8c3dd87f90d4a230a060cabd14c203ec33b8146804308bc5968abd16520a7c0578b0f201e1dcc3958a61036a276c2138b170436302c58e8b210226134c0608020845f2ca45968b0f157a2c9491789da8453195c530420da01e4a842994207894a03da043c087130508061a48001068d03562ef912f01aa43420f5c3531fe23fd42288fca83970fac02a41ada676496a0cecfc3073a3bf20bfc3fd053a0fda0aec58b060902461ce9024806b0fd41fb86a109e100ce01a8de500663962046c08d012206b20a5cdab097246120a0c6db15d2231a09fc2f91ea5042600f80ae81cf000408340cb8aba309a05dc22f232502be7f680af03e239f2057c0f51de239f41608fa70c3600fc89f8bed08d2314c0f5408f8ae60f4202fc68502fd0156018804919fa00c42ad805f203e523c9bd8055075e0ec469d881306e2052c2534055803200c4024805500be156c80f8d1d020e05041f08c3506fa0db49bd816d1a7602ec1b88437015e07cc2d9405f8062012402a80a3011e017c67e8c2d003207cc1ae852b26ca18b4313405f8092017a047d2c10335017e1df8c2d0b0e129a02ac031074603dc0ae83390ab60f8402a837d203e017ca19801f183616d202fc03107460f8400c855b00aa4dec0248339033a0df416b917709121adca4783a502ba052a02ac031074a0e8c024855b0b8630b402a8d1d01960d3408440558b8600c41d183a502ba01242ad83e100aa08d4032808f22f6017c20e836509360b82047c019046a15e42a18c2d186a062202ac031074603dc1d2815d0092156c1f08019027e15e46c5805500ca4ec413080e7004e14f425b808f035a05b40e5413f803e00c41d2852b0b860e8c07b815d0672156c1f08351243e16d460d8283063103a6083818080d7094c1504061832a069403082e3218201ac19380e921de04fc5104061840e018410090c10b2e11342014207a182080e00f8fc28403430410080e106fd080686090ef06fd07be1d983af008501862b7806103f60b8c86081ef06fe07c60b9810683df15bc03081fb05c6430419490c1020e000400f829a83cb064c15141d981de51ba0dfd1c906a106be2a9823a8297052c1f783c1077611e412a414ba6f60d6c0a5419b80620fac0c8c81306a1062e2cb82468303007c73c417f8d1e06fa0b8c52308020b443c341478c5a1152096d2a31d6d03560a3860c814f1834178860a80770bcc143800100760d22034d0d9074215d4175403b82fe05c417981630c1214ac11981ef03be0a1c00f8a77185a49bc16580a7028a49e42e1803b061a04b4156833d047a1fd413583650e924454389876b04764c2c03480d5084a0a3c1878b8c82ff0bcc1438a78800f10940034173800218b20b8c2f3050e06620b1c2f3050e165c0cc4147826a0bc4066411f9f3e392412b8f3a8143028404f800f004d047616e8e7b08ba3f2208cc33124ea0c7a080c0190a9d03ae00f900504b23e1206cd08d099100fe34e9307007e2cca044c3d506d9015e995830902d100fe01f861b15ee18ba01fc00100ae08e41a083330d3e41fc983803f23aa483495b862500f500fe9828555260e000402b823920fe186c15b80ad06661a7c34981d9007e0b6417282b32592007c044804300f61334080408981120fca01fc23920fe186c15b834106661a7c01f804704f6191495b915b00f500fe2aa82390d8e26d427f8279007e069411a8ade80af000430d82390571005e00c8720801b)))) (q (q (ReplayFast.packedGroup 6 0x9c1d7801f03ee371403d4031a65605bc03580f9061e0602013c031021a009c00a85970042123c2be83db265605a402b89df0ca6007c1b34031804e00542cb85550afa011c0188108808f18bc316861b03ca4882018c48f265605a40b781b5003e2b2c188806a804f37149bb83af002a0ea40108026802b4ddc11180190b16005406983370c06170c14a401587520ebc00a8dc5004f0fcc1fe81cd09e900562aa862d002a48543758027221252042b58046804f006406983b5084208240ae860b0c360c8417640158032034c00a856b0842442200ac01901a60ed411186e90412057487986190c36005418e82e7094d0056298802f05da10840ac401382c60182008c01100be00c41f78015004e00041f581cb06f602543168ca90026165c2958067062a1bc40e28a9b01d222e2033c31b040234ec0a4840f01b1017e1f08030802b005401385c304924c4400885c9000200c40e583eb067e34146548001003218b418d82cf03be007c09f40158062156c01385e10026005418d863b03ce069427981d7223d00560138bfb0025004600980270b2e00c41f7805f00ce1bc48ca8e2d03962a6c057803d0c5a0ec470b8011018200545ac8227090e03c2033c35100bf172c013c0270211015687b805e804f00c41f0855b00aa009c1f5806706fa407c62081cb014a0e12033c03107d60244013c055004e129a02ac03107c2009c0338073074648ec03580ff089a00c41f5839301ce0152039c0670062156c00c937907d60e2c1c280550236171421a4067806216241f08027019600d41c980ff00d500d61cb803480a3422c19740278062019c1f5881307de015401381c7008305f40a28348804f00c4033819a8027004c01883eb10260c82009c1090062007c00983af05e22adc1f58409000201ca009c01f0062009c00983e107de0fac2e581cb19520c841b79275007a000c28c83a30c5a010470b4013804e004c00f80310ab600641f080010b9e41c4a4781cb1d220e2c1f783eb00a2001409e820b245612ba028c39b06d1009e01883eb003e009c2e581cb00a20aa405a8e8280a3009c009803107c20fbc00f820b1b1601441498c3d02ee00543d3804080a3009c2e5828c804f004c01883eb003e009c002816f04160684047836120e2061c25684db095d009e01883eb003e014436386b90512009c1d1807280a3004c01883e107d60fbc21c84190e7a0e5c0cb81a504220ac2009c01300a200c400c8bc107de072c1c583eb00fa475c88f819700ba072203ec013178200c41f783eb0396014431685fd06a2007c0be819721960be408c4013800600c41f0841d000a082c1f5838b07de007c2ad8177095e004c000816f09ae134404c815314561a2c2098605249a010411380e3021d004e20e801920e2004c1ac813c80a3007c018855b1c5a0fbc1f0841d000a0fac01e820b07620e8c0bb84af00824dec20b8d8d0002104c1cf84d709a202645154041803e03c402080511dde3bb40b88ed280a3007c07882570ac200c400f80af04ae0fac1f08f7f1ef201f40588f81074a3ddc20081a300a21e7c102842f1e8617bc8ab40b184ae08740288f77074602c407b850713ad01ce083842a807b01cc2e5803d003e00c41f581cb0c5a10aa039c03d00e600c41f580918002041c00f869d085501ce01e803107d631040e5801f0855018e3128384807b025c07d910b0de2310419380fb22161bc404b8c4106fa41c435b9123048e2fc401e807500c6041c0bc833f1ac201cc1f083b30ab608cc9bd82c5012101ce123807500e603f41168c41048e03f483883d7076e0244174931f00d1024613486ad012103f62c2823281f703ec0e2810681f7025c063c62d064d025e000869d020e0c9a01ec03d018e0f0401081350b02025c1fa8bf103c1025e01e8096818f00f400086a10d3a041c0f0403d835e529c89180c70b8a1a74376910b263a065401e8c1b003e3fea063c3ef07d60f840d7912304621bfc11d931d069631041be937b02be031c8e186b706f202c2063c10704a2031c2388392812f4a8c04b40cf803e040204bc6a122460f9401880cf0b920a1c378801f09e2442c7178193012d033e350801f188238ba055c2dd023a3f2a010c5970899006e0678a5f00362c0c4ec81b901fe0c0c010401b819e297c07f89d90372006c58686db261e0c1c3b7875105920a9c01083210ea6436458d401b8036033c52f80ff0cee27640dc80210c5a1b543a98393025a2c6a00dcb2314be033c00d87cf0eea4c3c58687c50e4a276405580fb160e0cfc55d40fb89b60264a0440cf965600040838a5f157603ec0678b0d060e0c840c040cf9656000455d81271646135c9f08a5f06822c1c07e80ce824f485452f80f902a2051a092c5270a6e16ac1b640cd8b2e033419190d08227165c190407ba6ee01ea085c55905ee173a067c1bd0a1a444c2184091812201ac995830f119502460488f26816700d42d5802710120edc1dd802d004e00c41934035804e00c420c85e3006a20241db83bb005a0c9a01ac0270062000400f841b032e1a841ab819f23d2069401a80cf0729009e00c855b07c20e6c0a1841d083610640e6836d033e065c05986c70d721b0400f838b07d6009c0858e9f0a360f842538c1b024e07cc1e583be821700641cd80271d3e106c0cb819f039a0d5c15782691836) (q (ReplayFast.packedGroup 6 0x1c1be801d22be01dc1f28011033a05e40728d61029e13c200ec01f0092015c0298033000a0e5c017800706fa36ac8c2814b07ca11248ad8445083a0074077934f261a0cf41a7400580a6000c003801103560012029c025009200bc00f80570022014c1dd802d0729014e02c8024808b02cc03e8212807b000424b869d1b5500d603b8dab190e125c9584025803e02bc0208025006a00f40bc8e2e807b001c000837d19d500d6003800106fa41c40f5820f0156076406f8061067500960578007008200941f483f1047207ac10780ab0e72037c0228052804b00d401e80250c9202bc020800707ea083c34e8580804b02bc003803d02de09dc0b48041076e01540f5820f01be1864033802480ab001c2dd86a1030e02fc3b687f1070500d6057804100ba00d410780070ab2310430c805b00a900d602e80af0082001c35083e506fa310401a915f1c5d017601e80af0082001c02e86a1188238bc0bc835080bb02bc02081ea80af0104057402f800e3102010cea300423a12009c18b000e00240098326803301442cb801901aa0c8200cc0070bbe1ffc02e802f247a16442ef8057183644d4893827d003201d202bc05d0b2e06641d6402f805e0e941ef8a9e805f16442cb805d0006165c02b802e80bb001c0668050801716442c5805d0b2e0c8437880a70bb64c84868826d08420dbc98d831d075e017c5df81210626488c03181670016021202fc4a70502086202ec0090752165c18e8c11094e165c190831d0de2164403980a7002e0ab42cb832100861bf2009c59700be0c841da83af005e020c02e8421002501761d780830b2e0ed401783a90b160b1c252808900ba01fc1fe40838b2e0ed41d7802f0b16020c377910721e607e2041c3af0106165c1da802f0752162c8838089875e05fc0fd40838b2e0ed41d7802f0b16011404186b70d72441c0fc81fb199e026a041c597076a0ebc01790f3220e488a02fc3af25460ff49518813075205d4022842100bd004e022856f0b2e05ac0b0801303d20a14195809a80ff004c0b2406387ee048c046806304420892010c183015d006600c802080fb006409240258032009203dc019021501d600c815c80e700641fd406980320282033c01904e9018e00c846c80c3006465e405b80321da2025cbe50b6206c2021caa706821ba40118007016e182a011c0510096000427183ed09d208e405685970b22000c01183a900860c7415d4043894e1ba400c8c11024206a40fa82d50b7e0b3a011c0010b2e000c02584e307da02b43748043063a0c84003931b21a20614011404b8076001c00c804b21da016c0288009048d016e00a80508083001c020405380320f3c90f80ac80a3001c304403b800e48da01cc0070c1500ce00183ba800f004400386030b8600640ae860104b604d40048060800f170c2e480190022019c00380330dfe08cc2bd807500b615e42a18039070200740708cfd00d100e62e185c9003215e42a1803d0b964e2c2f0803906a205b401d40398af207546678039081900ee01e80110b86014c2e58351007628841388179065a48641254033800e014c2b680670022014c028400780ce014c0088007006601460018493066a018a019c011048e001e03380530b86172400c80110dfe08cc2bd807500b615e407b803d0a8600cc00f80af00fa00ec04280c30472431404180e123ae303400380510e1900ce2e185c90032019c00882330af2150c2bd81ff00a6007c01985ef00e601ec03ec4410c360e5203dc07f0bde00ec03d83871f9a382c7e4864b0252452a03dc77b0df60b0c77a8ef90c96147a039ce810302373473d8e851f16192c10b406780a60eec1db802d0b960044063405387c2014c08440638b86172400c8011005e15e42a180650b96129c23d8059031a07ec156827280b300442bd405380b2018c02083a3153e0ec41f780a300221bfc0d5801f00a6385c064915913a5018e2ad930500cd01669bc80110082028c02c8233019d0166020838b00320fac05180590a560f3c03e806300cd010602080498022025a020c38b07d60fbc03980491026071c03e804080e70fac0c8804998820f842ad901f07d601cc90f83ef26f6523c03d873d06f6012403eccfd00cd01ee09e811e80e70fac2ad901f291e0f840398251226e063a039c55b26f60fac1f7811e80cf00449bc8061803e067202fc105215a15fc253405980b201941df40578ade062c2cc40538762363c029825d1b5d014e1f78d74808f0e54014d0f10339009e07f8372804314dc1ea80d6802b18b400a80090d26155498281730c5e4ab41778619020e48fc00f80af004217ac035932b09420f1a010c01f00a6024a00ac555260a05cc00880090b2e0c74190801f224618b41a0931b0722041c0494009801218b42aa8019002a0ea401380570a6e34449bb83af004237141fe82fd15ae03cc1af40098aaa006400a83a9004e015c30d85371a220ed49bb83af00121b0c0e780f3083e1ae490784a6801300541d480271a220ffc1da9377075e00840ff80470456007c0e6802906ee04cc0958405034e2a0c16692fd06d607447798ed31caa1e2c06d8008808f009c00a83a9039a011c9d193290b1e4ddc01085931b4202b46c881fc808f00542cb83a9004e4ca40108555039a12c402380af022a0c340d6842914ed015e04480a8804f) (ReplayFast.packedGroup 5 0x39b40438e7b00420bea002c011003e0014009802f008d004e1f880af008200f2002d379003e02bc00280411c2e3bf47e88f53043e36ba002c0110476001400f80af00820eec0328d8b022e03b485082f50b5a00c4632819c800f001c205400f80220e52006c00d20060e54009800f01720852007c0070022003c0014013872a3bf400988b8801b22e41ca8efd001a004e008800304c6004c70b400d800e0e5400880031dfa22e40068fd1002e0ed46d783a9015e3f7400c8f530a6a074c16684270035006600380ba802f38bc006c00d072a004400c80171c2e0fb40114013802203ac13383330025008e1d7842a802f098c77e400d872a0044006812f0879003600383950022000c77e88b920060ec4057821504c617c400d8e17046a03ac17c826680130ebc0068009003e0ea4002802500021a8401a400f8036002e2f880ae8007000c0f890048007003c00180172001000e80280030afa3524007843f0c36002c0158e87000636b4011809d1f9e35643bc90af0afa003c7a88235197230ca005c0290046003c0018dad1c2a00dc0058c3b1ea100a60079005087e186c0198029006e30ea019d005087e186c0078029005730ec16c870b06360cfc11c402980460274001857d1f9e36b47a8820b2749008e8029307087d00660078017802a4012001d0051d0e000c7e082c31df5000e001843f0c3600fc5f6801700320d441a4831b013e0aac2074019862a0dbc97382b5050a4ff200bc037029a004e18a8200801f3bec74382c31f81002e2b280bd018a0324015804f03a2337404e8fcf06ea4a644008d4700e21b743bc90af1866078c0888b970fce1fb43ac808b1ede037403c400780a200a401d8591001e010c37880190046001c01c801700260c740059123069e0ab484c806d1835006601d8019006607bc028403380a200ec00c83a5075e49e40038023063a340c0264019a4f2001c011801900760fdc1fe84e523b6004c028800b0066003c18e818518362d6a019c0510053044c00940238052008c0ba800700a2002c00f801502f610aa014c00700a2008c005801f002a041c098401380260142011c01f004618b40148023018d00c6003807a804b001c022400f800e4c6a002c207000900360248007001a04240088107037e00c2006c049000e0df497f810900820074008800d00d64cac1878202801b129493584eb241e071c1a486b70d6a05140128a790332003c0f6806922b6003426040258602457c1aa401d81ee001600f80af004a0124017801f00ae001c002855307521604404937b0b363f448ac8fe31f0a02043488efc800b012400f8057005e014c0198005072e))) (q (ReplayFast.packedGroup 2 0x4c220801500de1a7421f80010016001a009c2bf058600fc77340038002041c001801f0302004c72a82bd007e39da009c3270007000400f801101ce000c00980170472395445c825901a239b468583330dda012a00bc0110549004e00880e7054a039c00f80110006005474280010cee39540ee81db04b2) (q (ReplayFast.packedGroup 1 0x16000862d0879000e01680090009000600f800301ea002c00780030002002c0038471003e02bc2148027242a1bac27481028017000c01f801f01ea) (ReplayFast.packedGroup 0 0xf80050022000400e800307290016002801f17e20034000c0010c59)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35110 : (runProg 6 (evenMask 217) (s35110,get4 s35110 0) p35110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h42 h58 h72 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7564 u88 88),(R u1 Z3 1)⟩,⟨Z971,(R Z4837 u72 72),Z971,Z971⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨Z2886,(R Z6939 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R (R Z4989 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2230,(R Z6218 u82 82),Z2230,Z2230⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z7090 u88 88),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4446,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R Z7222 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4708,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5703 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R (R Z6750 u82 82) u88 88),Z2665,Z2665⟩,⟨Z3641,(R Z7408 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3974 u72 72) u76 76),(R Z7670 u104 104),(R u65 Z30 65)⟩,⟨Z988,(R (R Z4881 u72 72) u124 124),Z988,Z988⟩,⟨Z2029,Z6084,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6977,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4170,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1200,(R (R Z5045 u76 76) u124 124),Z1200,Z1200⟩,⟨(R u42 Z2258 42),Z6272,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u94 Z3223 94),(R Z7154 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5305 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2514 49),(R Z6600 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3445,(R (R Z7273 u82 82) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4736 u72 72) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6791,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3690,Z7486,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u72 72),(R Z7762 u58 58),(R u65 Z63 65)⟩,⟨(R u22 Z1026 22),(R Z4906 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2125,Z6130,Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z7028,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z357,Z4232,Z357,Z357⟩,⟨(R u26 Z1296 26),Z5089,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,Z6338,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7176 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1530 94),Z5460,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2539 113),(R Z6669 u58 58),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3528,(R (R Z7292 u58 58) u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z767 15),(R Z4760 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5855 u124 124),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2781,(R Z6873 u58 58),Z2781,Z2781⟩,⟨Z3756,(R Z7510 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R Z7824 u104 104),(R u65 Z128 65)⟩,⟨(R u22 Z1092 22),(R (R Z4935 u76 76) u124 124),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u42 Z2154 42),(R (R Z6178 u82 82) u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3140 63),(R Z7049 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5167,Z1376,Z1376⟩,⟨Z2378,(R Z6395 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3271 63),(R Z7199 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z4642 u124 124),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5600,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6708 u58 58),Z2594,Z2594⟩,⟨Z3591,(R Z7381 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z922,(R Z4801 u72 72),Z922,Z922⟩,⟨(R u102 Z1956 102),Z5960,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3813,(R Z7543 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7604 u58 58),(R u1 Z18 1)⟩,⟨Z975,(R (R Z4847 u72 72) u124 124),Z975,Z975⟩,⟨Z1998,Z6038,Z1998,Z1998⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6947 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4120 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1186 22),(R Z5007 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2238,(R Z6227 u82 82),Z2238,Z2238⟩,⟨Z3211,(R (R Z7094 u58 58) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4456,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1407 26),(R Z5256 u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2475,Z6563,Z2475,Z2475⟩,⟨Z3359,(R Z7233 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z4712,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5728,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2673 u36 36),(R Z6759 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3649,Z7421,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z3982 u72 72),Z7680,Z35⟩,⟨Z1004,(R (R Z4892 u72 72) u124 124),Z1004,Z1004⟩,⟨Z2050,(R Z6098 u58 58),Z2050,Z2050⟩,⟨(R (R Z3012 u106 106) u124 124),Z6996,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4178,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R Z5050 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,Z6288,Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z7159,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z581,Z4502,Z581,Z581⟩,⟨Z1467,(R Z5310 u124 124),Z1467,Z1467⟩,⟨(R u113 Z2527 113),Z6624,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R Z7278 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4743 u72 72) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1852 100),Z5827,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2731 113),(R Z6802 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3710,(R Z7496 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u72 72),(R (R Z7781 u58 58) u104 104),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),(R Z4917 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),(R Z6144 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3080,(R Z7033 u58 58),Z3080,Z3080⟩⟩,⟨⟨Z366,(R Z4246 u124 124),Z366,Z366⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),Z5097,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨(R u42 Z2349 42),(R Z6354 u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3259 127),(R Z7183 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4546 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5485,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2544 49),Z6680,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,(R Z7311 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z794 79),(R Z4767 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1887,Z5859,Z1887,Z1887⟩,⟨(R u102 Z2791 102),(R Z6882 u58 58),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3761,(R Z7526 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(R Z4074 u76 76),(R Z7836 u58 58),Z141⟩,⟨Z1130,(R Z4955 u76 76),Z1130,Z1130⟩,⟨Z2191,(R Z6194 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z7066,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u102 Z2388 102),Z6402,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3292 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4676,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1629 u30 30),Z5628,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),(R Z6714 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,Z7392,Z3613,Z3613⟩⟩,⟨⟨Z949,(R Z4808 u72 72),Z949,Z949⟩,⟨(R u102 Z1960 102),Z5970,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3829,(R (R Z7549 u88 88) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7625,(R u65 Z22 65)⟩,⟨Z980,(R Z4855 u72 72),Z980,Z980⟩,⟨Z2015,Z6050,Z2015,Z2015⟩,⟨Z2912,(R Z6955 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R Z5030 u76 76),Z1192,Z1192⟩,⟨(R u42 Z2243 42),(R (R Z6232 u58 58) u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3215,Z7135,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),(R Z4464 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨Z2479,Z6572,Z2479,Z2479⟩,⟨Z3395,(R Z7251 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4720,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5740,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),(R Z6765 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3665,Z7432,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u72 72),(R Z7740 u58 58),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4897 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6104 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7008 u58 58),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R (R Z5054 u76 76) u124 124),Z1280,Z1280⟩,⟨Z2317,(R Z6296 u88 88),Z2317,Z2317⟩,⟨(R u63 Z3242 63),(R Z7166 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨(R Z1471 u30 30),Z5440,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R Z6632 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7283 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4748 u72 72) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1859 100),Z5831,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2739 113),(R Z6811 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,(R Z7502 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u72 72),(R Z7796 u58 58),(R u1 Z92 1)⟩,⟨(R u22 Z1077 22),(R Z4924 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u42 Z2138 42),Z6162,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3094 u58 58),(R Z7037 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z375,Z4320,Z375,Z375⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨(R u42 Z2355 42),(R (R Z6375 u88 88) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3263 127),(R (R Z7187 u58 58) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4626,Z671,Z671⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5501 u124 124),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2551 49),(R Z6688 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,(R Z7318 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4773 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z5865,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6891,Z2806,Z2806⟩,⟨Z3765,(R (R Z7530 u58 58) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4090 u76 76),Z7846,(R Z165 u36 36)⟩,⟨Z1167,(R Z4962 u76 76),Z1167,Z1167⟩,⟨Z2212,(R Z6202 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3165 127),Z7077,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R Z2397 u106 106),Z6438,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3299 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4684,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1645 94),Z5643,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2632 113),Z6727,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7398 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z960,(R Z4812 u72 72),Z960,Z960⟩,⟨(R u102 Z1970 102),Z5998,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2871,(R Z6914 u82 82),Z2871,Z2871⟩,⟨Z3854,(R Z7553 u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,Z7650,(R u65 Z26 65)⟩,⟨Z984,(R Z4877 u72 72),Z984,Z984⟩,⟨(R Z2024 u104 104),Z6072,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z6969,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4148,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1196 22),(R (R Z5034 u76 76) u124 124),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2249,Z6248,Z2249,Z2249⟩,⟨(R u94 Z3219 94),Z7146,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4482,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5291,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2503,Z6588,Z2503,Z2503⟩,⟨Z3433,(R Z7255 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),Z5747,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2695 u124 124),Z6776,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3684,(R Z7472 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4005 u72 72),(R Z7752 u104 104),(R u1 Z43 1)⟩,⟨(R Z1021 u88 88),(R (R Z4901 u72 72) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2095,(R Z6114 u88 88),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z7020 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4208,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5069,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,Z6314,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7171 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4530,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),Z5451,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2535 113),Z6656,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7287 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),(R Z4753 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5835 u124 124),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2750,(R Z6841 u104 104),Z2750,Z2750⟩,⟨Z3724,(R Z7506 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u72 72),(R Z7814 u58 58),(R u65 Z117 65)⟩,⟨(R u22 Z1083 22),(R Z4931 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u42 Z2145 42),(R Z6170 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3124,(R Z7043 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4338,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z5140,Z1369,Z1369⟩,⟨Z2364,(R Z6388 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4634,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5506 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6702,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z7340,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5871 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6899,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7536 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4104 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1176 u88 88),(R Z4980 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2223,(R Z6210 u82 82),Z2223,Z2223⟩,⟨(R Z3198 u58 58),(R Z7083 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u26 Z471 26),Z4426,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),Z5218,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z7212 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),Z4696,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5651,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6746,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7403 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z966,(R Z4832 u72 72),Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),Z6024,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2880,Z6930,Z2880,Z2880⟩,⟨Z3861,(R Z7559 u88 88),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R (R Z7565 u58 58) u88 88),(R u1 Z4 1)⟩,⟨Z972,(R Z4838 u72 72),Z972,Z972⟩,⟨Z1980,Z6032,Z1980,Z1980⟩,⟨Z2896,Z6941,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4114 u76 76) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1183 22),(R Z4999 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2235,(R Z6220 u82 82),Z2235,Z2235⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z7091 u88 88),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4448,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,Z5244,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6552,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z7228 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4709,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5705 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6752 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3642,(R Z7409 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3976 u72 72) u76 76),(R Z7671 u104 104),(R u65 Z31 65)⟩,⟨Z989,(R Z4882 u72 72),Z989,Z989⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u113 Z2956 113),Z6979,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4172,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1201,(R Z5047 u76 76),Z1201,Z1201⟩,⟨Z2261,Z6276,Z2261,Z2261⟩,⟨Z3224,(R Z7155 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R Z562 u76 76),Z4496,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7275 u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4738 u72 72) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1846 100),Z5824,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2717 49),(R Z6794 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3691,(R Z7488 u58 58),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u72 72),(R Z7765 u58 58),(R u65 Z65 65)⟩,⟨Z1063,(R Z4908 u76 76),Z1063,Z1063⟩,⟨Z2128,Z6132,Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7029,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z359,Z4236,Z359,Z359⟩,⟨(R u26 Z1302 26),Z5090,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7178 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1536 94),Z5461,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2540 113),(R Z6672 u58 58),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z7293 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z768 15),(R Z4764 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u102 Z2782 102),Z6876,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3758,(R (R Z7511 u58 58) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4064 u76 76),(R Z7825 u104 104),(R u65 Z129 65)⟩,⟨(R u22 Z1095 22),(R Z4936 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R u42 Z2157 42) u58 58),(R (R Z6180 u82 82) u88 88),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u127 Z3151 127),(R Z7050 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5168,Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z6396 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3272 63),(R Z7200 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4644 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6711 u58 58),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7385,Z3593,Z3593⟩⟩,⟨⟨Z940,(R Z4802 u72 72),Z940,Z940⟩,⟨(R u102 Z1957 102),(R Z5962 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),(R Z6905 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3826,(R (R Z7545 u58 58) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R Z7611 u58 58),(R u65 Z19 65)⟩,⟨Z976,(R Z4851 u72 72),Z976,Z976⟩,⟨Z1999,Z6040,Z1999,Z1999⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6949 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,(R Z5008 u76 76),Z1188,Z1188⟩,⟨Z2240,(R Z6228 u82 82),Z2240,Z2240⟩,⟨(R u94 Z3212 94),Z7102,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4458,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1408 26),Z5264,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2476,(R Z6566 u58 58),Z2476,Z2476⟩,⟨Z3380,(R Z7235 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z734 15),(R Z4714 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5729,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2679 100),(R Z6761 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3651,(R Z7422 u58 58),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u72 72),(R Z7681 u58 58),(R u1 Z36 1)⟩,⟨Z1005,(R Z4894 u72 72),Z1005,Z1005⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6099 u58 58),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6999,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4180,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R Z5051 u76 76),Z1273,Z1273⟩,⟨Z2300,(R Z6290 u58 58),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7162 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z585,Z4504,Z585,Z585⟩,⟨(R Z1468 u30 30),Z5311,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6625 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7279 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4745 u72 72) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1853 100),Z5828,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2732 113),(R Z6803 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3713,(R Z7498 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4032 u72 72),(R Z7786 u58 58),(R Z87 u82 82)⟩,⟨(R Z1072 u86 86),(R Z4918 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,Z7034,Z3091,Z3091⟩⟩,⟨⟨Z369,(R Z4248 u124 124),Z369,Z369⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),Z5098,(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2351,(R Z6362 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7184 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4548 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5486 u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2545 49),Z6682,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3543,(R (R Z7313 u88 88) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4769 u72 72),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1892 u38 38),(R Z5860 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),(R Z6884 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3762,(R Z7527 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z146,(R Z4076 u76 76),Z7837,Z146⟩,⟨Z1150,(R Z4958 u76 76),Z1150,Z1150⟩,⟨Z2197,(R Z6196 u82 82),Z2197,Z2197⟩,⟨(R u127 Z3162 127),(R Z7067 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨(R u102 Z2389 102),Z6410,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3293 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,Z4678,Z708,Z708⟩,⟨(R Z1630 u30 30),Z5629,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2622 113),(R Z6717 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,Z7395,Z3614,Z3614⟩⟩,⟨⟨Z950,(R Z4809 u72 72),Z950,Z950⟩,⟨(R u102 Z1967 102),Z5982,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),(R Z6911 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3830,(R (R Z7550 u88 88) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7626 u58 58),(R u65 Z23 65)⟩,⟨Z981,(R Z4856 u72 72),Z981,Z981⟩,⟨Z2016,Z6052,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6956 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1193 22),(R Z5031 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u42 Z2245 42),(R Z6240 u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u94 Z3216 94),(R Z7136 u58 58),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4468,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5288,Z1414,Z1414⟩,⟨Z2493,(R Z6576 u104 104),Z2493,Z2493⟩,⟨Z3397,(R Z7252 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R Z4722 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5743,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,Z6766,Z2686,Z2686⟩,⟨Z3670,(R Z7433 u58 58),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4000 u72 72),(R Z7747 u58 58),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4898 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7015 u58 58),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4194,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z5055 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z7167,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4512,Z590,Z590⟩,⟨(R u94 Z1478 94),(R Z5441 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2532 113),(R Z6636 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7284 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),Z5832,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2743 113),(R Z6817 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R Z7503 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4040 u72 72),(R (R Z7802 u58 58) u104 104),(R u1 Z104 1)⟩,⟨(R u22 Z1079 22),(R Z4925 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u42 Z2140 42),Z6164,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3095 u58 58),(R Z7038 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z377,Z4322,Z377,Z377⟩,⟨Z1361,Z5124,Z1361,Z1361⟩,⟨Z2358,(R (R Z6376 u88 88) u104 104),Z2358,Z2358⟩,⟨Z3264,(R (R Z7188 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5503,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6692,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3570,(R (R Z7319 u58 58) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4776 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5866 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R Z6894 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3767,(R (R Z7532 u88 88) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4092 u76 76),(R Z7847 u58 58),(R u100 Z177 100)⟩,⟨Z1168,(R Z4963 u76 76),Z1168,Z1168⟩,⟨Z2214,(R Z6204 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨(R u127 Z3300 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4688 u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1657 u88 88),Z5647,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2633 113),Z6729,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7399 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z961,(R Z4826 u72 72),Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6002 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2872,(R Z6915 u82 82),Z2872,Z2872⟩,⟨Z3858,(R (R Z7556 u58 58) u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7651 u58 58),(R u65 Z27 65)⟩,⟨Z985,(R Z4878 u72 72),Z985,Z985⟩,⟨(R Z2025 u104 104),(R Z6076 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z6972,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z264 22),Z4158,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1197 22),(R Z5042 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2252,Z6256,Z2252,Z2252⟩,⟨Z3220,(R Z7151 u58 58),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),Z4484,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5300,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2504 u104 104),Z6596,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3434,(R (R Z7264 u58 58) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),(R Z4732 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R Z5748 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R Z6779 u88 88),Z2700,Z2700⟩,⟨Z3686,Z7481,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u72 72),(R (R Z7753 u58 58) u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4902 u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2102,(R Z6116 u88 88),Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R (R Z7021 u58 58) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4212,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1287,Z5070,Z1287,Z1287⟩,⟨Z2330,Z6316,Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z7172 u58 58),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4532,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),(R Z5452 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2536 113),Z6660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R Z7289 u58 58) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z764 15),(R Z4755 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5836,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2753,(R Z6863 u104 104),Z2753,Z2753⟩,⟨Z3733,(R Z7507 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u72 72),(R Z7818 u104 104),(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),(R Z4932 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u42 Z2147 42),(R Z6172 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3126 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4340,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨(R u42 Z2367 42),(R Z6391 u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3268 63),(R Z7196 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4636,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5507,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6703,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,Z7359,Z3578,Z3578⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z4782 u72 72) u124 124),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R u102 Z1906 102),(R Z5872 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),(R Z6900 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3795,(R Z7537 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4106 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z4983 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2224,(R Z6212 u82 82),Z2224,Z2224⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z7085 u88 88),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u42 Z472 42),Z4428,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u26 Z1398 26),Z5219,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6482,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z7213 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),Z4698,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5661 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z6747 u58 58),Z2645,Z2645⟩,⟨Z3633,(R (R Z7404 u88 88) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z967,(R Z4834 u72 72),Z967,Z967⟩,⟨(R u102 Z1975 102),(R Z6026 u58 58),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2881,(R Z6932 u88 88),Z2881,Z2881⟩,⟨Z3863,(R (R Z7560 u58 58) u88 88),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R (R Z7566 u58 58) u88 88),(R u1 Z6 1)⟩,⟨Z973,(R Z4845 u72 72),Z973,Z973⟩,⟨Z1983,(R Z6034 u82 82),Z1983,Z1983⟩,⟨(R Z2906 u104 104),Z6944,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4116 u76 76) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1184 22),(R (R Z5000 u76 76) u124 124),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2236,(R Z6222 u82 82),Z2236,Z2236⟩,⟨Z3208,(R Z7092 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4452,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1405 26),(R Z5245 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2454,Z6556,Z2454,Z2454⟩,⟨Z3352,(R Z7229 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),Z4710,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z6756 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3644,(R (R Z7410 u58 58) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u72 72),(R (R Z7672 u58 58) u104 104),(R u65 Z32 65)⟩,⟨Z990,(R Z4890 u72 72),Z990,Z990⟩,⟨Z2039,Z6090,Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z6980,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4174,Z300,Z300⟩,⟨Z1202,(R Z5048 u76 76),Z1202,Z1202⟩,⟨(R u100 Z2273 100),Z6280,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3232 63),(R Z7156 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4498,Z579,Z579⟩,⟨Z1464,(R Z5308 u124 124),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6612,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7276 u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4739 u72 72) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1847 100),Z5825,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3707,(R Z7489 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u72 72),Z7766,(R u65 Z66 65)⟩,⟨Z1064,(R Z4910 u76 76),Z1064,Z1064⟩,⟨(R Z2130 u106 106),Z6136,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7030 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,Z4238,Z364,Z364⟩,⟨(R (R u26 Z1309 26) u30 30),Z5091,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2347,(R Z6346 u58 58),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1542 94),(R Z5462 u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z6676,Z2541,Z2541⟩,⟨Z3538,Z7305,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z787 79),(R Z4765 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,Z5857,Z1885,Z1885⟩,⟨(R u102 Z2787 102),(R Z6880 u58 58),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3759,(R (R Z7524 u88 88) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),(R (R Z7826 u58 58) u104 104),(R u65 Z130 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4953 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6182 u82 82),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u127 Z3152 127),(R Z7051 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5169,Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R (R Z6398 u58 58) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3273 63),(R (R Z7201 u58 58) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,Z4646,Z704,Z704⟩,⟨(R Z1627 u30 30),Z5605,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6712 u58 58),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z7389,Z3595,Z3595⟩⟩,⟨⟨Z941,(R Z4805 u72 72),Z941,Z941⟩,⟨(R u102 Z1958 102),(R Z5964 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),(R Z6907 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3827,(R (R Z7547 u88 88) u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7613 u104 104),(R u65 Z20 65)⟩,⟨Z977,(R Z4853 u72 72),Z977,Z977⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6952 u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R Z5009 u76 76),Z1190,Z1190⟩,⟨Z2241,(R (R Z6230 u58 58) u82 82),Z2241,Z2241⟩,⟨(R u94 Z3213 94),Z7116,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4460,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1409 26),Z5265,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2477,(R Z6567 u58 58),Z2477,Z2477⟩,⟨Z3392,(R Z7236 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),(R Z4716 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5730 u124 124),Z1765,Z1765⟩,⟨Z2680,(R Z6762 u82 82),Z2680,Z2680⟩,⟨Z3661,Z7429,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u72 72),(R Z7684 u58 58),(R u1 Z37 1)⟩,⟨Z1006,(R Z4895 u72 72),Z1006,Z1006⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6100 u58 58),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z7000 u58 58),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4184 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R (R Z5052 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2303,(R Z6292 u58 58),Z2303,Z2303⟩,⟨(R u63 Z3238 63),Z7163,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z586,(R Z4506 u124 124),Z586,Z586⟩,⟨(R Z1469 u30 30),(R Z5312 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6627 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7280 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4746 u72 72) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),Z5829,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2733 113),(R Z6804 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3715,(R Z7499 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4034 u72 72),(R Z7790 u58 58),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),(R (R Z4919 u76 76) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,Z6152,Z2135,Z2135⟩,⟨(R Z3092 u58 58),(R Z7035 u58 58),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z372,Z4252,Z372,Z372⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨Z2352,(R Z6368 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7185 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4550,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5496,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2547 49),Z6684,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R Z7315 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z811,(R Z4771 u72 72),Z811,Z811⟩,⟨(R Z1893 u38 38),Z5863,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6887 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3763,(R Z7528 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z158,(R Z4078 u76 76),(R Z7839 u58 58),Z158⟩,⟨Z1153,(R Z4960 u76 76),Z1153,Z1153⟩,⟨Z2198,(R Z6198 u82 82),Z2198,Z2198⟩,⟨(R u127 Z3163 127),(R Z7068 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4362 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5185 u124 124),Z1390,Z1390⟩,⟨Z2390,Z6416,Z2390,Z2390⟩,⟨(R u127 Z3294 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4680,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1631,(R Z5630 u124 124),Z1631,Z1631⟩,⟨(R u113 Z2623 113),Z6719,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R Z7396 u58 58),Z3615,Z3615⟩⟩,⟨⟨Z951,(R Z4810 u72 72),Z951,Z951⟩,⟨(R u102 Z1968 102),Z5994,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,(R Z6912 u82 82),Z2855,Z2855⟩,⟨Z3831,(R (R (R Z7551 u58 58) u88 88) u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7631 u58 58),(R u65 Z24 65)⟩,⟨Z982,(R (R Z4857 u72 72) u124 124),Z982,Z982⟩,⟨Z2019,Z6064,Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z6957 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z4144,Z244,Z244⟩,⟨(R u22 Z1194 22),(R Z5032 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u42 Z2246 42),Z6242,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3217,Z7139,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z524 15),Z4470,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1425,Z5289,Z1425,Z1425⟩,⟨(R Z2501 u104 104),Z6580,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3399,(R Z7253 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R Z4724 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2689 100),Z6767,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3680,Z7451,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u72 72),(R Z7749 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4899 u72 72) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2084 42),Z6108,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,(R Z7017 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4202,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R Z5056 u76 76) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z7169 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,Z4522,Z591,Z591⟩,⟨(R u94 Z1479 94),Z5442,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2533 113),(R Z6640 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z7285 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4750 u72 72) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1864 100),(R Z5833 u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2744 113),Z6826,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,(R Z7504 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4042 u72 72) u124 124),(R Z7807 u58 58),(R u65 Z115 65)⟩,⟨(R u22 Z1080 22),(R Z4926 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u42 Z2141 42),(R Z6166 u58 58),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3096,(R (R Z7039 u82 82) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z378,Z4326,Z378,Z378⟩,⟨Z1364,(R Z5125 u124 124),Z1364,Z1364⟩,⟨(R u42 Z2360 42),(R Z6380 u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3265 63),(R Z7190 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4630,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5504 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6696,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,(R Z7331 u58 58),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4778 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5869 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),Z6896,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,(R Z7533 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4098 u76 76),(R Z7848 u58 58),(R u100 Z183 100)⟩,⟨Z1171,(R (R Z4964 u76 76) u124 124),Z1171,Z1171⟩,⟨Z2217,(R (R Z6206 u82 82) u104 104),Z2217,Z2217⟩,⟨Z3175,(R Z7081 u58 58),Z3175,Z3175⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u26 Z1395 26),(R Z5190 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6446 u58 58),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u124 124),(R (R Z7210 u82 82) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u94 Z714 94),Z4692,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5648 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6730 u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7401 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z964,(R Z4827 u72 72),Z964,Z964⟩,⟨(R (R u102 Z1972 102) u104 104),Z6008,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2875,(R (R Z6916 u58 58) u82 82),Z2875,Z2875⟩,⟨Z3859,(R Z7557 u88 88),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,Z7658,(R u65 Z28 65)⟩,⟨Z986,(R Z4879 u72 72),Z986,Z986⟩,⟨(R Z2027 u104 104),Z6080,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),Z6973,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4160,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1198 22),(R Z5043 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u42 Z2254 42),Z6260,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u94 Z3221 94),(R Z7152 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4490,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5301 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2505 u104 104),(R Z6598 u58 58),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3436,(R Z7267 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4733 u72 72) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R Z5750 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6781,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,(R Z7482 u58 58),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u72 72),Z7754,(R u1 Z45 1)⟩,⟨Z1023,(R (R Z4903 u72 72) u124 124),Z1023,Z1023⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7022,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,Z4222,Z354,Z354⟩,⟨(R u26 Z1290 26),(R Z5071 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2342,Z6330,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7173 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4534,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5456,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6664,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R Z7290 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z765 15),(R Z4756 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1868 100),Z5853,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u22 Z2768 22),(R Z6864 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3735,(R Z7508 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4050 u76 76),(R Z7819 u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z1088 22),(R Z4933 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u42 Z2149 42),(R Z6174 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3127 63),(R Z7047 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4346,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5146 u124 124),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R Z6393 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3269 63),(R Z7197 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4638,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5508 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6706 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,(R Z7378 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R Z4783 u72 72),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1923,Z5882,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6901 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3799,(R (R Z7538 u58 58) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4108 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z4987 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2225,(R Z6214 u82 82),Z2225,Z2225⟩,⟨(R (R Z3200 u30 30) u58 58),(R (R Z7088 u88 88) u104 104),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u26 Z473 26),Z4438,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1400,(R Z5220 u124 124),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6490 u58 58),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R (R (R Z7214 u58 58) u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z719,Z4700,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5683,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6748 u82 82),Z2647,Z2647⟩,⟨Z3635,(R Z7406 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z969,(R Z4835 u72 72),Z969,Z969⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6027 u58 58),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2883,Z6933,Z2883,Z2883⟩,⟨Z3864,(R Z7561 u88 88),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R Z7577 u58 58),(R u1 Z7 1)⟩,⟨Z974,(R Z4846 u72 72),Z974,Z974⟩,⟨Z1989,(R Z6036 u82 82),Z1989,Z1989⟩,⟨(R Z2907 u88 88),(R Z6945 u58 58),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4118 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1185 22),(R Z5004 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2237,(R Z6226 u82 82),Z2237,Z2237⟩,⟨(R u94 Z3210 94),(R Z7093 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4454,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1406 26),Z5255,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2465,Z6558,Z2465,Z2465⟩,⟨Z3357,(R (R Z7231 u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4711,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5727,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),(R (R Z6757 u82 82) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3645,(R Z7416 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3980 u72 72),(R Z7677 u58 58),(R u65 Z34 65)⟩,⟨Z996,(R Z4891 u72 72),Z996,Z996⟩,⟨Z2040,Z6094,Z2040,Z2040⟩,⟨Z2961,(R Z6981 u58 58),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4176,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5049 u76 76) u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6286,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3233 63),(R (R Z7157 u58 58) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z580,Z4500,Z580,Z580⟩,⟨Z1465,Z5309,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6616,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R (R (R Z7277 u58 58) u82 82) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4740 u72 72) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1848 100),(R Z5826 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),(R Z6801 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3708,(R (R Z7494 u88 88) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u72 72),(R Z7775 u58 58),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),(R Z4913 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3068 u124 124),Z7032,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z365,Z4240,Z365,Z365⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),Z5094,(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2348,(R Z6350 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7182 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5463,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),Z6679,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7308 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4766 u72 72) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,(R Z5858 u124 124),Z1886,Z1886⟩,⟨Z2790,Z6881,Z2790,Z2790⟩,⟨Z3760,(R Z7525 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),(R (R Z7829 u58 58) u104 104),Z139⟩,⟨Z1129,(R Z4954 u76 76),Z1129,Z1129⟩,⟨Z2189,(R Z6186 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z7052 u58 58) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R Z5170 u124 124),Z1387,Z1387⟩,⟨Z2384,(R (R Z6399 u58 58) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4648,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1628 u30 30),(R Z5606 u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R Z7391 u58 58),Z3596,Z3596⟩⟩,⟨⟨Z948,(R Z4807 u72 72),Z948,Z948⟩,⟨(R u102 Z1959 102),Z5968,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),(R Z6909 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3828,(R (R Z7548 u88 88) u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R Z7617 u58 58) u104 104),(R u65 Z21 65)⟩,⟨Z979,(R Z4854 u72 72),Z979,Z979⟩,⟨Z2002,(R Z6046 u88 88),Z2002,Z2002⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6954 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R (R Z5010 u76 76) u124 124),Z1191,Z1191⟩,⟨Z2242,(R (R Z6231 u58 58) u82 82),Z2242,Z2242⟩,⟨Z3214,(R Z7117 u58 58),Z3214,Z3214⟩⟩,⟨⟨Z512,(R Z4462 u124 124),Z512,Z512⟩,⟨(R u26 Z1410 26),(R Z5266 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2478,(R Z6568 u58 58),Z2478,Z2478⟩,⟨Z3393,(R (R Z7237 u58 58) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),Z4718,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),Z5738,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2683 100),(R (R Z6763 u58 58) u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3663,Z7431,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u72 72),Z7685,(R u1 Z38 1)⟩,⟨Z1016,(R (R Z4896 u72 72) u124 124),Z1016,Z1016⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6102 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7007,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4186,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R Z5053 u76 76),Z1277,Z1277⟩,⟨Z2304,(R Z6294 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3239 63),Z7165,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z588,(R Z4508 u124 124),Z588,Z588⟩,⟨(R Z1470 u30 30),Z5439,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),(R Z6628 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7281 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z758,(R (R Z4747 u72 72) u76 76),Z758,Z758⟩,⟨(R u100 Z1858 100),(R Z5830 u124 124),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2738 113),(R (R Z6805 u58 58) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R (R Z7500 u58 58) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4036 u72 72),(R Z7793 u58 58),(R u1 Z91 1)⟩,⟨Z1075,(R Z4922 u76 76),Z1075,Z1075⟩,⟨(R u42 Z2137 42),Z6160,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3093 u58 58),(R Z7036 u58 58),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z374,Z4318,Z374,Z374⟩,⟨Z1355,(R Z5100 u124 124),Z1355,Z1355⟩,⟨(R u42 Z2354 42),(R (R Z6374 u88 88) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3262 127),(R Z7186 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4552,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5497 u124 124),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2548 49),(R Z6686 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3564,(R Z7317 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4772 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5864 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),Z6889,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3764,(R Z7529 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4080 u76 76),(R Z7845 u58 58),(R Z164 u36 36)⟩,⟨Z1154,(R Z4961 u76 76),Z1154,Z1154⟩,⟨Z2210,(R Z6200 u82 82),Z2210,Z2210⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4364 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨(R u102 Z2394 102),Z6432,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3298 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,Z4682,Z710,Z710⟩,⟨(R u94 Z1644 94),Z5640,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2624 113),Z6726,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7397 u58 58),Z3616,Z3616⟩⟩,⟨⟨Z952,(R (R Z4811 u72 72) u124 124),Z952,Z952⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,(R Z6913 u82 82),Z2859,Z2859⟩,⟨Z3832,(R Z7552 u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7632 u58 58),(R u65 Z25 65)⟩,⟨Z983,(R Z4858 u72 72),Z983,Z983⟩,⟨Z2022,Z6068,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R (R Z6958 u58 58) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨(R u22 Z1195 22),(R Z5033 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨(R u94 Z3218 94),(R Z7144 u58 58),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4472,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5290 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2502 u104 104),Z6584,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3432,(R Z7254 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z744 79),Z4726,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R Z5745 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2692 100),Z6774,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3683,Z7459,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u72 72),(R Z7751 u104 104),(R u1 Z42 1)⟩,⟨(R Z1020 u82 82),(R Z4900 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u42 Z2086 42),Z6110,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3024 63),(R Z7018 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4204,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z5058,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R u127 Z3249 127),Z7170,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R u94 Z1480 94),Z5450,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2534 113),(R (R Z6652 u58 58) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7286 u58 58) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),(R Z4751 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5834,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2745 113),Z6827,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,(R (R Z7505 u88 88) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u72 72) u124 124),(R Z7811 u58 58),(R u65 Z116 65)⟩,⟨(R u22 Z1082 22),(R Z4929 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u42 Z2143 42),(R Z6168 u58 58),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3097 u58 58),(R Z7041 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,(R Z5136 u124 124),Z1366,Z1366⟩,⟨(R u42 Z2361 42),(R Z6384 u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3266 63),(R Z7192 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z4632,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5505,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6700 u58 58),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3574,Z7338,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4780 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5870,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2821 63),Z6898,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3793,(R Z7534 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4100 u76 76),(R Z7852 u58 58),(R (R Z188 u72 72) u76 76)⟩,⟨Z1174,(R Z4965 u76 76),Z1174,Z1174⟩,⟨Z2218,(R (R Z6208 u82 82) u104 104),Z2218,Z2218⟩,⟨Z3177,(R Z7082 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z4424,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u26 Z1396 26),Z5211,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6448 u58 58),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z7211 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5650 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6731 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7402 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z965,(R Z4830 u72 72),Z965,Z965⟩,⟨(R (R u102 Z1973 102) u104 104),Z6022,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2878,Z6927,Z2878,Z2878⟩,⟨Z3860,(R Z7558 u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R Z7668 u104 104),(R u65 Z29 65)⟩,⟨Z987,(R Z4880 u72 72),Z987,Z987⟩,⟨(R Z2028 u104 104),Z6082,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6975 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4168,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1199,(R Z5044 u76 76),Z1199,Z1199⟩,⟨(R u42 Z2255 42),Z6264,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u94 Z3222 94),(R Z7153 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5304,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2509 49),(R Z6599 u58 58),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R (R Z7271 u58 58) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4734 u72 72) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),Z5751,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),Z6788,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7485 u58 58),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u72 72),(R Z7758 u58 58),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z4904 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2122,Z6122,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7027,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z356,Z4224,Z356,Z356⟩,⟨(R u26 Z1291 26),Z5072,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2343,Z6332,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R u94 Z1529 94),Z5458,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2538 113),Z6668,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R (R Z7291 u58 58) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),(R Z4757 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5854,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2774 u38 38),(R Z6865 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3739,(R Z7509 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u76 76),(R (R Z7822 u58 58) u104 104),(R u65 Z127 65)⟩,⟨(R u22 Z1089 22),(R Z4934 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u42 Z2151 42),(R Z6176 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3128 63),(R Z7048 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨Z2377,(R Z6394 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3270 63),(R Z7198 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4640,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5595,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),(R Z6707 u58 58),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3589,(R Z7380 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z917,(R Z4800 u72 72),Z917,Z917⟩,⟨(R u102 Z1955 102),Z5956,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),(R Z6902 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3800,(R Z7541 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R Z4988 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,(R Z6216 u82 82),Z2229,Z2229⟩,⟨(R Z3201 u30 30),(R Z7089 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4440,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1401,Z5221,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R (R Z7220 u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R Z4704 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5702,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,(R Z6749 u82 82),Z2656,Z2656⟩,⟨Z3639,(R Z7407 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z970,(R (R Z4836 u72 72) u124 124),Z970,Z970⟩,⟨Z1977,(R Z6028 u58 58),Z1977,Z1977⟩,⟨Z2884,Z6934,Z2884,Z2884⟩,⟨Z3866,(R (R Z7563 u58 58) u88 88),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35110 ok35110)
