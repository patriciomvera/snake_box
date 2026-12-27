import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s35445 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9002812838871671652388) (lf 90117)) (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 761931) (lf 109963377180726) (lf 761931) (lf 761931)) (node (lf 7584194605) (lf 14966161468) (lf 7584194605) (lf 7584194605))) (node (node (lf 2885787659) (lf 3391821) (lf 945853783786094642) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 7379400270195359711248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038389123694614) (lf 8855247897879028072492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434528969722038816768052) (lf 8560090965708674318344) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 3539321) (lf 9003056051943247773766) (lf 14161207443)) (node (lf 101716973625493) (lf 14362001432) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 8043744299713359953998) (lf 8389369885) (lf 8389369885)) (node (lf 9445854496202495295672) (lf 118758396182540) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698111123) (lf 1008892084880695324) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 9297933718055750565916) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1004392886789505044) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 7748371182666264117268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3326251) (lf 909817291930681380) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1008913531397734458) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165199) (lf 136351925076026) (lf 13893165199) (lf 13893165199)) (node (lf 16040943791) (lf 14967046252) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957189) (lf 3490135) (lf 1044953872751984690) (lf 1140957189)) (node (lf 131953073684624) (lf 131951059927056) (lf 131953073684624) (lf 131953073684624)) (node (lf 136904298930377) (lf 1008900880974118956) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 891787500258377736) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237074) (lf 3539327) (lf 1044950569519480914) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 1135001672419213336) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 9298276029010826690656) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 990889780730806284) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 13422362659) (lf 121506572230805) (lf 121506572230805)) (node (lf 696393) (lf 1008892084881096732) (lf 696393) (lf 696393)) (node (lf 15638257863) (lf 122610043355172) (lf 15638257863) (lf 15638257863)) (node (lf 2105569) (lf 8117369114535909539860) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 972886382303821862) (lf 11074183301)) (node (lf 58827831877675) (lf 119859854393428) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069697294480) (lf 14362001492) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952553) (lf 945830694041518088) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3195235) (lf 1098997068683182136) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 9150404794865009737744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 837768492375031860) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 1044909887589253128) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 107212852920344) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 1117002666804314136) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 74774039224328) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 7248248844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 113261241024556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 1004418177033715754) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227913) (lf 891794097328144404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 93465736609834) (lf 13356032135)) (node (lf 33538124898341) (lf 9663873040) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771729391762) (lf 136354475212896) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 3457393) (lf 127557845188668) (lf 10805715081)) (node (lf 64325524332597) (lf 837755296490422296) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 9298140900131284402234) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775325369) (lf 765702099425329164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330428900450345598996) (lf 119859854393368) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 95667980976156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 14965768204) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 115455969345548) (lf 1007727) (lf 1007727))) (node (node (lf 2214797329) (lf 94568939421740) (lf 2214797329) (lf 2214797329)) (node (lf 1044953874296258696) (lf 123156980039726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315742763) (lf 122607492759602) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 9003056024455457079316) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 828752498637864996) (lf 155659)) (node (lf 10773132750418740527108) (lf 1008913530995081268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315480589) (lf 119858981978166) (lf 7315480589) (lf 7315480589)) (node (lf 7584211051) (lf 122610043633734) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 3457359) (lf 97863783120946) (lf 2885902347)) (node (lf 16040452267) (lf 9297861653864642740240) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 7896026213243641315372) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641320629) (lf 7748461248061741924360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 3391869) (lf 990910678834053194) (lf 1220629)) (node (lf 828761849185206420) (lf 16643981336) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218653) (lf 981902372551442516) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 93462515236876) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 11543085091) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 7379535384781250838556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 122605479100436) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 9002749779680795328532) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3359023) (lf 990910676283916324) (lf 872488965)) (node (lf 10847144912192639614982) (lf 109964249694280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174932169) (lf 117661166649416) (lf 16174932169) (lf 16174932169)) (node (lf 8855513644349823500462) (lf 127550597431391) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3020136461) (lf 3440987) (lf 1044932977333436466) (lf 3020136461)) (node (lf 32439150206995) (lf 7379472327789397770256) (lf 32439150206995) (lf 32439150206995)) (node (lf 136354006221000) (lf 8855446056262632734764) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986798647) (lf 909801898767892488) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 10939924496) (lf 1098999269853921372) (lf 99516339626131)) (node (lf 135802102669479) (lf 927837185984806936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 74773166129160) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 101159096745996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120957017759898) (lf 13826023502) (lf 120957017759898) (lf 120957017759898)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004403883113906214) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 828743699323617300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1044953871946678310) (lf 1543577607)) (node (lf 90068884532267569981440010) (lf 981902377450422358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026200147) (lf 16643981396) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 74774038544392) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3342691) (lf 118760543928380) (lf 13892706439)) (node (lf 33538930286643) (lf 900799095949033488) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410684874907) (lf 981883680853753908) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 747678904554258444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 94560953065496) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 1135020364117164056) (lf 136901614297269) (lf 136901614297269)) (node (lf 13060808272824844976162) (lf 122605478772748) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 141304224719069) (lf 1044943972181000204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 16644595832) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 123156845821996) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 1004403883919212594) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 8117513229723985657876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 7748542331546732412970) (lf 13745036271621)) (node (lf 59927477723179) (lf 819734300642705424) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 138555109113976) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 972867688592605192) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 3424627) (lf 120953527566396) (lf 1543675923)) (node (lf 33538661720085) (lf 981870486713761816) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369947) (lf 9298276008120105762874) (lf 8389369947) (lf 8389369947)) (node (lf 136905641238745) (lf 909817289648668684) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 10469269532) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 109961632350236) (lf 137451504287898) (lf 137451504287898)) (node (lf 8929278100447367282850) (lf 115455096930316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 14496399372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319069) (lf 1008900885470511148) (lf 1319069) (lf 1319069)) (node (lf 5302214667) (lf 100067638165556) (lf 5302214667) (lf 5302214667)) (node (lf 16846250187) (lf 1004418177973239864) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 6789167521225479897124) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 990882084149493796) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 107214598209590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1495254456089526284) (lf 138550679928886) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7449927759) (lf 111057922941002) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 3195219) (lf 8560181060790966075442) (lf 11476885643)) (node (lf 1071952929991475342) (lf 100065222246416) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 7896107278036934131756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641205941) (lf 891787497708158984) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944596496389) (lf 3506557) (lf 990902975944425546) (lf 15944596496389)) (node (lf 1098977826827436180) (lf 819749693805658136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1135030266232520860) (lf 1117015860944044116) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255135803) (lf 1044928579017981964) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 13087653934) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 900805693018800156) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 122605479493652) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 9002758786880050085908) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 990882085223497764) (lf 1409392645)) (node (lf 819750800901554310) (lf 1135017070347386952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174932113) (lf 136352864600136) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 666607512983797768) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973575) (lf 3375457) (lf 101162318004280) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 8043555114444149587984) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 9298276000423524368428) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 945830695786921992) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703378) (lf 878301992559493136) (lf 1044956067077619804) (lf 98966516703378)) (node (lf 135801968320663) (lf 1008905279020367896) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 1004393985495842824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558077) (lf 101162317971468) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270359) (lf 14362632278) (lf 270359) (lf 270359)) (node (lf 12027736546106405347334) (lf 9298167905236374257692) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 1004418176765280294) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 828743702544842772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 801734196187250730) (lf 9597689991)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 131955757547606) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 666607515668217864) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3342697) (lf 945866977925742652) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 8265123208911926280208) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 8265123228703135580212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872496543863466164280) (lf 81367887151116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963870385950048390) (lf 107214597963800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 1135024762163740696) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 122606686879756) (lf 1876163) (lf 1876163)) (node (lf 140754468946140) (lf 118760812396556) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237135) (lf 878297596391964716) (lf 1237135) (lf 1237135)) (node (lf 14564270279) (lf 98967723868206) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621465828) (lf 891810587452366898) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 990910675210174484) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143287027277828) (lf 3211591) (lf 990885383758381098) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 963849490866044944) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 6715425585324827770924) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867123) (lf 765686707470549000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 3342709) (lf 972892981521170502) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 11543085080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 8043744296414825070664) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 1044925280483049484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107127827) (lf 878297595318222876) (lf 6107127827) (lf 6107127827)) (node (lf 33539064504349) (lf 119857237147676) (lf 33539064504349) (lf 33539064504349)) (node (lf 860261) (lf 120952655151116) (lf 860261) (lf 860261)) (node (lf 2105567) (lf 1098999263142838284) (lf 2105567) (lf 2105567))) (node (node (lf 1843361) (lf 878301994572759086) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 12080283700) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 122608834625596) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490077) (lf 972870989006585892) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 8560181053094384680996) (lf 1204359)) (node (lf 810742502000967812) (lf 1080971125167358006) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893198023) (lf 117660227125306) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 115455969452114) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 3359063) (lf 9002920932959310135346) (lf 15944059559947)) (node (lf 1974447) (lf 9664364560) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 9150485875051465343020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863540) (lf 74774038937608) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46732801155093) (lf 3408255) (lf 118761349546066) (lf 46732801155093)) (node (lf 65424633258023) (lf 963864884028997656) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 891810587452260364) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 12215148598) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17181376672) (lf 9298059818845317169180) (lf 17181376672) (lf 17181376672)) (node (lf 7986798631) (lf 1004403882979688484) (lf 7986798631) (lf 7986798631)) (node (lf 17249018081) (lf 6789203541226405904404) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 172037) (lf 3309875) (lf 801732000385220646) (lf 172037)) (node (lf 8486322024707295297670) (lf 1008919572671741987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429406408) (lf 123159127523406) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657395039200723048) (lf 828737101985054728) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 3490145) (lf 8560181064089500958776) (lf 5301723143)) (node (lf 133603213631667) (lf 6715425569931664982032) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 9150485876150976970798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 1098997065461956616) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 1135007169977434136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304993) (lf 1004413776705437704) (lf 15101304993) (lf 15101304993)) (node (lf 68726792364093) (lf 115454224334860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 15033172003) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 98967589650476) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1099000915765919782) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 1098959680723976212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 891806189405831210) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1117015865977405536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12470512453668972421138) (lf 131956025983066) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111830139851395719213236274) (lf 8117233999950018412552) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 118761349333052) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 774704900767711256) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 9298239977124063477814) (lf 1810525) (lf 1810525)) (node (lf 136905775554777) (lf 990873288056143884) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 18143619751945) (lf 113262784528408) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 1080987063388209176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 122607492284428) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 1098989367538040844) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 900814494413422636) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 113261375242286) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621449416) (lf 118759201955890) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277077) (lf 8560280123490093989908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 109960357789828) (lf 3162443) (lf 972878686527619122) (lf 109960357789828)) (node (lf 11611234469) (lf 1116971880478343184) (lf 11611234469) (lf 11611234469)) (node (lf 1761367) (lf 810742496564248620) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 765686710691774472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403094675) (lf 3424633) (lf 1098997069622706246) (lf 10403094675)) (node (lf 134702591025331) (lf 12482723864) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057693) (lf 9298239987019668127816) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 801731996492808204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 7248535564) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 6272631656766815633428) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 963877534318641198) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 131953475846196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930661) (lf 14496292924) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440927) (lf 9002776810074652622884) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 828752495416639524) (lf 155653)) (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 893003) (lf 113261912113206) (lf 893003) (lf 893003)) (node (lf 8389500973) (lf 134155384815676) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033271307) (lf 3359055) (lf 118759201669170) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 702640712344371216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 9297969755648862617644) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 801715507710803976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 3187075) (lf 972892981789605962) (lf 12013756563)) (node (lf 134702591025317) (lf 14630469656) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 91266713174028) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 12550627467) (lf 12550627467)) (node (lf 11658617006051033448476) (lf 7379508363183486566428) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15638241445) (lf 1004393986301149204) (lf 15638241445) (lf 15638241445)) (node (lf 8658067577) (lf 972867689397911572) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3391789) (lf 972892979239469092) (lf 1335443)) (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 138550948364346) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 134155385634932) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3539287) (lf 118759202062386) (lf 24740957921293)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570696) (lf 1116987273641623596) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 9002902895471056437256) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 107212047581200) (lf 9003056058540317540434) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 810743593928343576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 9298276037806919712880) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 1044932977064558604) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 13423108168) (lf 121506840682645) (lf 121506840682645)) (node (lf 827477) (lf 1080949679992766492) (lf 827477) (lf 827477)) (node (lf 15638257831) (lf 122606553235492) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 8560090972305744085012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 90169886703749) (lf 3424567) (lf 972892979373686822) (lf 90169886703749)) (node (lf 58827831894059) (lf 123158389325908) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429357200) (lf 14630469716) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952553) (lf 118756382703624) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3228003) (lf 990893080339775544) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 9297978747454954586128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 9298059832039456702516) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 9003056017858387312648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 286744) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136281) (lf 113255335444504) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 122604674187272) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 134148203708428) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 11543412780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 93465736896554) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293449) (lf 972888580119150612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1098971775351881770) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 774698303697911824) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 138553498501216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187977) (lf 3482023) (lf 14496399420) (lf 1187977)) (node (lf 31339638464533) (lf 927827290380009496) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869909) (lf 8855446063959214129210) (lf 6241869909) (lf 6241869909)) (node (lf 141303956283625) (lf 828752495148040204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428896601853558792) (lf 123158389325848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 98966515908636) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 108858027065356) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 1098993765584617484) (lf 1007711) (lf 1007711))) (node (node (lf 6509830169) (lf 107213927120940) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 1098959680724369428) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162407) (lf 9002839860469435924516) (lf 9518673074317735018500)) (node (lf 10773348927599370608674) (lf 1080971125033140276) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 893021) (lf 123157516910646) (lf 893021) (lf 893021)) (node (lf 7584211047) (lf 108858899685446) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3490127) (lf 1098976173398392882) (lf 5033517067)) (node (lf 11745419407) (lf 94567664025616) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 9297978762848117375020) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 972878683709046792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944596496403) (lf 3416479) (lf 118760812675146) (lf 15944596496403)) (node (lf 1098979476296319140) (lf 16912449560) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138553499295962) (lf 1008923970718318676) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255332443) (lf 891806189405683724) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537051025421) (lf 11544059948) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734476825231388) (lf 7600896313666168111132) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7449944167) (lf 1004411578487455764) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 7748380189865518874644) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 1044953871812460580) (lf 1409359877)) (node (lf 100617059360903) (lf 963880284506996808) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181585) (lf 119860189937736) (lf 13893181585) (lf 13893181585)) (node (lf 1974385) (lf 127558314983528) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 1098976173398786098) (lf 80999653353768227677749252)) (node (lf 63225878454323) (lf 7600833256674315042832) (lf 63225878454323) (lf 63225878454323)) (node (lf 1117015867454570696) (lf 9298167914032467279916) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 9002920909869565952008) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 13087408144) (lf 127557845221480) (lf 99516339626117)) (node (lf 135802102669463) (lf 1008901980485435416) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922204) (lf 122604673400840) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732084797) (lf 909828284765110284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120956816408724) (lf 688163) (lf 120956816408724) (lf 120956816408724)) (node (lf 47834058006599) (lf 8265123215508996046876) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 122606687060006) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 7748461254658811691028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 118758396756006) (lf 2617319431)) (node (lf 102816082665643) (lf 1008923975214694486) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033483997203) (lf 16912449620) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986913395) (lf 1098953083653816328) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 3178857) (lf 990900775847247932) (lf 13892968591)) (node (lf 31339638579237) (lf 9150485859658302554128) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855771) (lf 1008905279020630068) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515496) (lf 765693303332175884) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159239) (lf 107214061027352) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 119852807913496) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 90166329114636) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975708) (lf 108858899480588) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 16912449571) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 131952938975276) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 97860763222066) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408145) (lf 8560235087493820203028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 990910676686569514) (lf 40133852274697)) (node (lf 59926403964941) (lf 837748699420622864) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852433491) (lf 6641611587432091074604) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 8560027915313891016712) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 3178869) (lf 127550597431356) (lf 1812111379)) (node (lf 64325524299813) (lf 1008892084880637976) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869853) (lf 7896134315027861192776) (lf 6241869853) (lf 6241869853)) (node (lf 136905641238713) (lf 945846087204503564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 10940022812) (lf 3959660571) (lf 3959660571)) (node (lf 137451504222362) (lf 113260167282716) (lf 137451504222362) (lf 137451504222362)) (node (lf 1876069) (lf 122609640030220) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 134154915053580) (lf 2105595) (lf 2105595))) (node (node (lf 15100813469) (lf 1008913530458210348) (lf 15100813469) (lf 15100813469)) (node (lf 7181393995) (lf 102266661453876) (lf 7181393995) (lf 7181393995)) (node (lf 16846250155) (lf 122610043519032) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 765702100633337892) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1044925280483246116) (lf 1335429)) (node (lf 99517413499013) (lf 963877534855512118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 109963645616186) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 122609103372362) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3277139) (lf 891810590002561074) (lf 13624369291)) (node (lf 1433773) (lf 102264245534736) (lf 1433773) (lf 1433773)) (node (lf 8191327264458147414166) (lf 8043681230626878980140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 118756383096840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004497941) (lf 3539325) (lf 1044946171472969802) (lf 29139004497941)) (node (lf 1098979476296204436) (lf 900814488306286616) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138553297944732) (lf 1135030259721961556) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599027) (lf 93465736462348) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 12080930868) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515681) (lf 8043681221830785957916) (lf 1515681) (lf 1515681)) (node (lf 7449927751) (lf 1099000914557960212) (lf 7449927751) (lf 7449927751)) (node (lf 17249050849) (lf 765693304540315668) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 1044925280752042020) (lf 2483134469)) (node (lf 1035927981531652258) (lf 113262784577614) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079625) (lf 138551887888456) (lf 16175079625) (lf 16175079625)) (node (lf 13577380161132323242088) (lf 738665108095467528) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3408225) (lf 1098979471933276216) (lf 3154255887)) (node (lf 102816619602099) (lf 8264916043329066860560) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694811) (lf 9297978763947629002798) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130743) (lf 990910674404868104) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966046916740) (lf 878304191582781456) (lf 9003056064037875679324) (lf 98966046916740)) (node (lf 828762948696850582) (lf 1080962874132037656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585337444088922144) (lf 1004403881100640264) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329366109) (lf 1098979471933243404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 12027736550504451858438) (lf 9298239962830412316700) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642343) (lf 122610043371558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 9002839851673342902292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 801734199408476202) (lf 10134560903)) (node (lf 129205167055019) (lf 1080983770423492698) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078758055954) (lf 136353804124246) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986896947) (lf 7305577260705321746440) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 1044946171204288572) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 9298167898639304491024) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 9298167918430513791028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 909808493555515404) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 107214866432024) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 1008926169741606936) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 93464864047116) (lf 1876131) (lf 1876131)) (node (lf 139105000128732) (lf 990902974870536204) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1826967) (lf 878300894926897196) (lf 1826967) (lf 1826967)) (node (lf 15638012103) (lf 100067235512366) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 891810589130145842) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522833) (lf 1044953870738718740) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79174032212100) (lf 3260743) (lf 1044928579286925354) (lf 79174032212100)) (node (lf 59927477723149) (lf 981863889643962384) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820693) (lf 6862999537914772619308) (lf 6241820693) (lf 6241820693)) (node (lf 68727329415253) (lf 7305676339897124077576) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570453523) (lf 3252619) (lf 8117513257211776352326) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 11677319192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332555767837) (lf 8265105225299742343240) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956054201) (lf 90167201529868) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107127819) (lf 878300893853155356) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860085) (lf 123155772080156) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 122610311200780) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 127550597431308) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 878304193596047406) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 117659824472116) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194667) (lf 111057050353724) (lf 7584194667) (lf 7584194667)) (node (lf 3522845) (lf 8117333094534983532580) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 891802893421166628) (lf 1597575)) (node (lf 1026919682631049378) (lf 1135014320695902262) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16040714443) (lf 119859250413626) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 122609640243282) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957195) (lf 3408215) (lf 945853785531105330) (lf 1140957195)) (node (lf 1417361) (lf 117657408552976) (lf 1417361) (lf 1417361)) (node (lf 123709622509769) (lf 9298059827641410191404) (lf 123709622509769) (lf 123709622509769)) (node (lf 1117027414004498612) (lf 1098953083654209544) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801187861) (lf 3441023) (lf 1098997070428012626) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 981879282806915096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 909824986230177804) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 13087719478) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 7896134290838605381660) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 122606552842276) (lf 6912794663) (lf 6912794663)) (node (lf 2105593) (lf 801722101559345172) (lf 2105593) (lf 2105593)))) (node (node (node (lf 303109) (lf 3326259) (lf 972878685722312742) (lf 303109)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 123159128375440) (lf 131955220676686) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200706664) (lf 74770817318920) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 3514795) (lf 909828287046959160) (lf 5301985295)) (node (lf 133603213598867) (lf 7600869285471334072336) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 9298239972726016966702) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 8560280116893024223240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 1008913528579162128) (lf 1677910035) (lf 1677910035)) (node (lf 1107986125593821334) (lf 927843783054671896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821465) (lf 1004418174752014344) (lf 17248821465) (lf 17248821465)) (node (lf 114852675792889672658419804) (lf 14496006156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 516123) (lf 15033720928) (lf 516123) (lf 516123)) (node (lf 127008023109831) (lf 100067101294636) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 93464864194602) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3383707) (lf 7748524305053594992660) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 118758664798250) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1117024662070427760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 8559955857719852957704) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 115455969345596) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 783712100156669976) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 9298059835337991585850) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554745) (lf 1044916484389896204) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338296188949) (lf 13086916632) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124557991190806554) (lf 1135030259721961496) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892515) (lf 101161445556236) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 118761349333004) (lf 1056879) (lf 1056879))) (node (node (lf 2214830105) (lf 900827139401121836) (lf 2214830105) (lf 2214830105)) (node (lf 15638143177) (lf 11677630510) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 122610043469874) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 990873289130475540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 109960827576454) (lf 3260747) (lf 9002839868166017318962) (lf 109960827576454)) (node (lf 11611226276) (lf 1134986279256260624) (lf 11611226276) (lf 11611226276)) (node (lf 12617996332616565440534) (lf 7896017206044386557996) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528305913909) (lf 801715504489578504) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 3449251) (lf 8560280150977884684358) (lf 12013707411)) (node (lf 99517816152213) (lf 13422362648) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812229816) (lf 91263491948556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550643867) (lf 107212853379100) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 6641602571436743295004) (lf 33538661785629) (lf 33538661785629)) (node (lf 958565) (lf 14966161420) (lf 958565) (lf 958565)) (node (lf 2023647) (lf 6567779561946705330196) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 981891932828155950) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 136351522422836) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 14967046204) (lf 7584194661) (lf 7584194661)) (node (lf 3473695) (lf 6789203550022498926628) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 972878685588095012) (lf 90119)) (node (lf 29140078338053) (lf 963877534721294388) (lf 29140078338053) (lf 29140078338053)) (node (lf 614413) (lf 12214501430) (lf 614413) (lf 614413)) (node (lf 110016824881924623630630956) (lf 1004413780866187334) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885804043) (lf 3408207) (lf 990889780730888242) (lf 2885804043)) (node (lf 11745452199) (lf 8264843985735028801552) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415315) (lf 7600878308063751618604) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187076642734132) (lf 9002812823478508863496) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161240211) (lf 3219847) (lf 8117513259410799607882) (lf 14161240211)) (node (lf 134702591025301) (lf 15033171992) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 8265123242996786741326) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615731) (lf 801734195516096524) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 1080971123422527516) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950124) (lf 8855247889082935050268) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443547813) (lf 1004400583371014164) (lf 16443547813) (lf 16443547813)) (node (lf 8658067569) (lf 8117306064141126238228) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8117513238520078680100) (lf 1597587)) (node (lf 56628540203047) (lf 1135014320964337722) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 113263120072776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 120953527591004) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946296333) (lf 3359067) (lf 1098997068280528946) (lf 1946296333)) (node (lf 32439284441139) (lf 138548129792016) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159866687688) (lf 1135001672419541036) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147447) (lf 7748542312855034740744) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 878287698908119056) (lf 1098993765584830546) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 819750793317302296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 122606687084582) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 97863783038988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87971467575444) (lf 13423370312) (lf 87971467575444) (lf 87971467575444)) (node (lf 696325) (lf 1116978477548601372) (lf 696325) (lf 696325)) (node (lf 16040911047) (lf 1099000915631702052) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 801722104780570644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3506487) (lf 9002956955159259398182) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 131954482479188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 15033172052) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 990866690986311688) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 3260771) (lf 9003002001051137835064) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 7600896307069098344464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 927840484922605620) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295481) (lf 1098953083654602760) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 1335320) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 1008919572671741976) (lf 66524279119897) (lf 66524279119897)) (node (lf 843811) (lf 1099000913752653832) (lf 843811) (lf 843811)) (node (lf 114852675792886373586534460) (lf 909835981346619404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 16643981347) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 117659287601196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 122606955888682) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 909808495837659156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8560181056392919564330) (lf 1122313)) (node (lf 59926403964965) (lf 783705503086870544) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 136355548954736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 738665109706276872) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319057) (lf 3506545) (lf 134154915053628) (lf 1319057)) (node (lf 64325255864357) (lf 85767544340504) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605909) (lf 9298167921729048674362) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283609) (lf 90163980304396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330428900450345598984) (lf 131954482479128) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816283967642) (lf 100066027552796) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990819) (lf 122608834625548) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 120960775323660) (lf 974959) (lf 974959))) (node (node (lf 6509830161) (lf 981879287706239020) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 136351119769646) (lf 6107553867) (lf 6107553867)) (node (lf 16040943819) (lf 122607895019576) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 747687702123823140) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 909817289648865316) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1135014320561684532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 761869) (lf 131953610063926) (lf 761869) (lf 761869)) (node (lf 7584211023) (lf 122608834936902) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3539279) (lf 7453376416366379712562) (lf 11476787339)) (node (lf 16040452263) (lf 95667175669776) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 7379535393577343860780) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 8560117987306438590472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29138736029715) (lf 3441021) (lf 1098997069891141706) (lf 29138736029715)) (node (lf 1098979476296319124) (lf 783720896249823256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123160135155868) (lf 1008926169741606996) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255332411) (lf 945849385739436044) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537319477269) (lf 13087637548) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 122610043224084) (lf 7986815079) (lf 7986815079)) (node (lf 8657969249) (lf 972868788909555732) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 118758262538276) (lf 2483101701)) (node (lf 127005875364007) (lf 981894683016511560) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 123158724870216) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946281) (lf 134148204101727) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3490139) (lf 118759604322360) (lf 1171471)) (node (lf 63225878437907) (lf 774698306382430224) (lf 63225878437907) (lf 63225878437907)) (node (lf 136354476007624) (lf 9150666019036560490540) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712130803) (lf 972892977360420872) (lf 16712130803) (lf 16712130803))) (node (node (lf 810733704834072708) (lf 878296495001272336) (lf 1099005866923688040) (lf 810733704834072708)) (node (lf 100617327796375) (lf 927840484519739416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 1004384089891045384) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727732019261) (lf 118759604289548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120957017759892) (lf 1597524) (lf 120957017759892) (lf 120957017759892)) (node (lf 12027736550504854519879) (lf 9298140883638609985564) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15503777959) (lf 1004411579695415334) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 972878684514353172) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 1098997067475222566) (lf 4764803079)) (node (lf 102815948431499) (lf 1008923977362178134) (lf 102815948431499) (lf 102815948431499)) (node (lf 63227623530515) (lf 119861129461846) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255348851) (lf 6051198663690790535176) (lf 8255348851) (lf 8255348851))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 1044943972181000252) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 7896134284241535614992) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407790235) (lf 1080962874132299828) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950943288) (lf 801722100888010764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 107214463729688) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 123151745450008) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 122606552645644) (lf 1925349) (lf 1925349)) (node (lf 140754468946164) (lf 1098987168514752524) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269903) (lf 16912769148) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 136350985551916) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 97862910705714) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440913) (lf 945837292856688660) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 1044953872215113770) (lf 9740205138888510980100)) (node (lf 33538124849165) (lf 927820693310210064) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 7379481350381815316524) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056519836713138) (lf 738665112927502344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 3277173) (lf 134148204101692) (lf 3422724115)) (node (lf 64325524299797) (lf 1080949679992307736) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 981894675970031688) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 118758261948428) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107144219) (lf 13087506460) (lf 6107144219) (lf 6107144219)) (node (lf 1126002723126591642) (lf 10469670940) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315726437) (lf 14496292876) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 1044956066809085964) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 1080971124496269356) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 109963242962996) (lf 6107521035) (lf 6107521035)) (node (lf 15772246187) (lf 1099000916973879352) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 7305676355290286866468) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 90167201726500) (lf 1597573)) (node (lf 125906229502117) (lf 981891933365026870) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920488879339945998) (lf 113262180548666) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110620845065368920025317422) (lf 1099000918181838922) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624500363) (lf 3342675) (lf 7748542335944778924082) (lf 13624500363)) (node (lf 11745468561) (lf 109960827043856) (lf 11745468561) (lf 11745468561)) (node (lf 9076798002144061571222) (lf 8265042159511796252716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863588) (lf 990866690986704904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190542357) (lf 3359103) (lf 1098989367538319434) (lf 46731190542357)) (node (lf 1499191) (lf 927836086473162776) (lf 1499191) (lf 1499191)) (node (lf 138553499295900) (lf 1135039055815114836) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980599019) (lf 1098971775351734284) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 13087703092) (lf 51131384569869) (lf 51131384569869)) (node (lf 2105529) (lf 8265042150715703230492) (lf 2105529) (lf 2105529)) (node (lf 7449927719) (lf 1004393987374891044) (lf 7449927719) (lf 7449927719)) (node (lf 2105597) (lf 8560054943508725055508) (lf 2105597) (lf 2105597)))) (node (node (node (lf 106501) (lf 3227955) (lf 1098968476817391652) (lf 106501)) (node (lf 1035923583015338118) (lf 963883583041880142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101141137) (lf 13825114190) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171752) (lf 765686706262343688) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301739535) (lf 3440993) (lf 7748524324844804292664) (lf 5301739535)) (node (lf 100617462112403) (lf 9150359758868735950864) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 8855274920576303972398) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 1044953869933412360) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 107212048072720) (lf 1098999263142969436) (lf 810733704834072708)) (node (lf 1107986675685277862) (lf 837769590141796376) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305049) (lf 122604673794056) (lf 15101305049) (lf 15101305049)) (node (lf 68727329366077) (lf 108856349261836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 14631067738) (lf 778273) (lf 778273)) (node (lf 12027736550504854511622) (lf 9298275991627431346204) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755017) (lf 91266713640998) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326211) (lf 118757188403220) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 828755793951522858) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 1135026965952036954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512451469814947858) (lf 138552827412566) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8255332403) (lf 7748299118475156291592) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 111057922768956) (lf 1224988445433233416)) (node (lf 64325524299827) (lf 9298239956233342550032) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 9298239976024551850036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710125199416) (lf 945837291111350284) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301653) (lf 109964249595928) (lf 31337759301653) (lf 31337759301653)) (node (lf 67623924949035) (lf 1080983764853276696) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 122606955347980) (lf 1925351) (lf 1925351)) (node (lf 140754468896988) (lf 1044946171204288524) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1826959) (lf 837764099630121004) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 102266258800686) (lf 13490512009) (lf 13490512009)) (node (lf 1117020816129425608) (lf 1004411580500721714) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522835) (lf 118757188796436) (lf 3522835) (lf 3522835)))) (node (node (node (lf 900799099506311300) (lf 3293511) (lf 1098971775352274986) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 1008885487810838544) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7852433429) (lf 7379508371979579588652) (lf 7852433429) (lf 7852433429)) (node (lf 64329148440629) (lf 972870987127537672) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 1044953874094161990) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 12080021528) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389402717) (lf 8265123239698251857992) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 1098968476816801804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 131951865233436) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 127550328922124) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 1099005860212703244) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 927848737299611694) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 119858847760436) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389501035) (lf 122609103093820) (lf 8389501035) (lf 8389501035)) (node (lf 3359007) (lf 8560054952304818077732) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 972888581192892452) (lf 1204363)) (node (lf 1026915284114751620) (lf 900827140340645946) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197967) (lf 123157785346106) (lf 13893197967) (lf 13893197967)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946263563) (lf 3424599) (lf 9002956961756329164850) (lf 1946263563)) (node (lf 1974445) (lf 119856431841296) (lf 1974445) (lf 1974445)) (node (lf 136904298930391) (lf 9150512896649229615148) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135041812513980596) (lf 972886380290555912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 8560280157574954451026) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1008900880973791256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 9298276025712291807322) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 945853783786012684) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663780156267462668) (lf 12483584058) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1004411579561197604) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 7748434233061047418900) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 118758396362790) (lf 10000343173)) (node (lf 32438747504683) (lf 1080977173353726030) (lf 32438747504683) (lf 32438747504683)) (node (lf 131955221397648) (lf 136353267253326) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194345) (lf 891787497707765768) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 3539297) (lf 1044953873154637880) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 810727103401459728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 819754093865517108) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 990866692060708872) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910023) (lf 1080971122617221136) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 1008908577555300376) (lf 1515577) (lf 1515577)) (node (lf 15101272225) (lf 122610043125768) (lf 15101272225) (lf 15101272225)) (node (lf 114852675792889672658419772) (lf 120952453562380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 15033983072) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 102266124582956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 122606955495466) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178761) (lf 8117459186528457113620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 990885382684377130) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1135039060579942512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 138553095848026) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 666607518889443336) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 3408241) (lf 1098993765584617532) (lf 9731956873)) (node (lf 33538930286629) (lf 810733698323546136) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321755) (lf 8855364999165921312826) (lf 6510321755) (lf 6510321755)) (node (lf 136905775456473) (lf 81371108376588) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 31337759285257) (lf 117658683621400) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 1135039055815114776) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 122607894986764) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 990907372917112844) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 927836092177694764) (lf 2214830097) (lf 2214830097)) (node (lf 14564270217) (lf 117659421818926) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 97863783145522) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 9003001981259928535060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 109960827576452) (lf 3293515) (lf 891810587452342322) (lf 109960827576452)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 8043591158634331406380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 7305712368694143107080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 3473785) (lf 990900776921169990) (lf 14161191059)) (node (lf 134702322573477) (lf 13825064984) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820701) (lf 963883575726997582) (lf 6241820701) (lf 6241820701)) (node (lf 9187586568371679461560) (lf 891803990382395404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 7379472334386467536924) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 134148203995148) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 6789140490831622602772) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 138550545711156) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389533805) (lf 120952655151164) (lf 8389533805) (lf 8389533805)) (node (lf 3490079) (lf 801730897652367396) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8117396144929766834212) (lf 155655)) (node (lf 55528894341157) (lf 981891933230809140) (lf 55528894341157) (lf 55528894341157)) (node (lf 6241738765) (lf 117659958689846) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 3440975) (lf 1044932977064640562) (lf 5033287691)) (node (lf 11745452175) (lf 9150287701274697891856) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748119) (lf 819749695819005996) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 7305739390291907379208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 3375485) (lf 945866979670638666) (lf 14161436819)) (node (lf 134702322458773) (lf 16107044888) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766813) (lf 9298239990318203011150) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 828755793682972684) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 819740899725983772) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 134155989721252) (lf 1004403881905946644) (lf 134155989721252) (lf 134155989721252)) (node (lf 8658067553) (lf 738671709997269012) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 927851487487967304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101190345) (lf 13422461000) (lf 15101190345) (lf 15101190345)) (node (lf 16040714415) (lf 122610311331932) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020038157) (lf 3391835) (lf 990889781804892210) (lf 3020038157)) (node (lf 63225610018867) (lf 6641602564839673528336) (lf 63225610018867) (lf 63225610018867)) (node (lf 136354476007638) (lf 9298122878036193493036) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986896951) (lf 8560199052099731406856) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371656237060) (lf 9663963152) (lf 120960775454812) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 900815587817930776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 122608834625599) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1098976173398310924) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 13825761358) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459221260487163908) (lf 1134992876326518812) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040911015) (lf 1004400584578973734) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 990910676418134054) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 138551552344148) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 16107044948) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105585) (lf 1044909887320064008) (lf 2105585) (lf 2105585))) (node (node (lf 11745222791) (lf 3309923) (lf 1098979471933669432) (lf 11745222791)) (node (lf 1482805) (lf 9297996761853464100880) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 8043708256622689763380) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621122665) (lf 738671705165299724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 1597464) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 1080977167783411736) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 81370235961356) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 118760543928332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 16644333688) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 119858310889516) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1099000916034355242) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 972892978165727252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 891806191956049962) (lf 13745036271623)) (node (lf 33538124898317) (lf 810727101253746704) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820755) (lf 138554572243056) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 7305649318299359805448) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3539313) (lf 1044956066809086012) (lf 1204243)) (node (lf 64325255864341) (lf 963856087935844376) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 9298239979323086733370) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283577) (lf 891802890870751244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345582600) (lf 138551552344088) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 137451504287914) (lf 102265050841116) (lf 137451504287914) (lf 137451504287914)) (node (lf 1597603) (lf 111057050353676) (lf 1597603) (lf 1597603)) (node (lf 909407) (lf 127557845188620) (lf 909407) (lf 909407))) (node (node (lf 10805813393) (lf 981891932693938220) (lf 10805813393) (lf 10805813393)) (node (lf 7181295691) (lf 138550143057966) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1004411580903374904) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 118758262145060) (lf 1138821)) (node (lf 10773348927598900822020) (lf 927848737836482614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 892941) (lf 136351656640566) (lf 892941) (lf 892941)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3162451) (lf 972886383109128242) (lf 13624270987)) (node (lf 131403384971407) (lf 98965710602256) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 900814489111822380) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 828737105475076104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46730922074131) (lf 3473789) (lf 8560280153176907939914) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 810742494416699416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520860) (lf 1080987063388209236) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255266907) (lf 118758664650764) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537050976269) (lf 11678277678) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 9297996768450533867548) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 81371108990996) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 8117315071340380995604) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 73733) (lf 3506479) (lf 1098997067341004836) (lf 73733)) (node (lf 127005875298439) (lf 1080973874818842696) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101190289) (lf 131954818023496) (lf 15101190289) (lf 15101190289)) (node (lf 70926084186217) (lf 134155384815724) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973579) (lf 3318163) (lf 990893079265771576) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 7895981161854204739600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 9298239971626505338924) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 8117513223126915891208) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 878297594512916496) (lf 134154915053676) (lf 85771907383428)) (node (lf 135801968418983) (lf 981883680853491736) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1004392885984198664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558125) (lf 990893079265738764) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270363) (lf 14362001443) (lf 270363) (lf 270363)) (node (lf 12027664488512367419398) (lf 9150593952646429409308) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9076870068535266164902) (lf 1004413778718703654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 8117396136133673811988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 990883184735125542) (lf 4765048839)) (node (lf 129205167038635) (lf 1080981571400237142) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026183699) (lf 123159664394326) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 6567707497755597504520) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3309929) (lf 108858899480636) (lf 1187857)) (node (lf 64325255864371) (lf 8265105194513416765456) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 1135006070466052148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515448) (lf 828743699054886924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 100059182293016) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475188) (lf 138546787287064) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 91265840758796) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975708) (lf 945866977925742604) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826971) (lf 16913031292) (lf 1826971) (lf 1826971)) (node (lf 7047028745) (lf 138550008840236) (lf 7047028745) (lf 7047028745)) (node (lf 9150666052579048063176) (lf 122607492366386) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457297) (lf 9002956945263654748180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 118758665191466) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 79170474541072) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 7600842279266732589100) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9002749773083725561864) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 3309941) (lf 909835983628353606) (lf 5570207763)) (node (lf 64324987297813) (lf 1134992876326060056) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 1008916274136907848) (lf 6510321749) (lf 6510321749)) (node (lf 141303956185305) (lf 990882084149297164) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959644179) (lf 878296495806578716) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 117658213859356) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 14967046156) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 120953527566348) (lf 2105583) (lf 2105583))) (node (node (lf 15100813457) (lf 1135014320024813612) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063694858) (lf 113261777895476) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126030764498567338) (lf 108858027065404) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473693) (lf 7748398213060121411620) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1098968476816998436) (lf 1138823)) (node (lf 125906229436549) (lf 1008913531129298998) (lf 125906229436549) (lf 125906229436549)) (node (lf 12322920488879339913230) (lf 12482936890) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 122610043732050) (lf 16175194347) (lf 16175194347))) (node (node (lf 909820593553129611) (lf 3424597) (lf 909824988512075826) (lf 909820593553129611)) (node (lf 1433745) (lf 113259361976336) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061472918) (lf 8855337969871575646252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040563618513076) (lf 1044909887320457224) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46730922074117) (lf 3383707) (lf 990910679370924114) (lf 46730922074117)) (node (lf 31339772796967) (lf 94563637493784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1135043453861691476) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 97860561813516) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 12214255651) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105505) (lf 9150485866255372320796) (lf 2105505) (lf 2105505)) (node (lf 7986798663) (lf 1004400584444756004) (lf 7986798663) (lf 7986798663)) (node (lf 17249018097) (lf 765693307761541140) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 801731997163995174) (lf 2483200005)) (node (lf 1035927981061849222) (lf 981897981551394894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174882961) (lf 117661569302606) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200723052) (lf 801715503818178568) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301723147) (lf 3473761) (lf 972886383511781432) (lf 5301723147)) (node (lf 133602945179827) (lf 9297933711458680799248) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 7600959373956556062766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 118756383490056) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703364) (lf 963877532305375248) (lf 1099005860212736104) (lf 98966516703364)) (node (lf 1107986675685277846) (lf 1080963973643681816) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 17248821469) (lf 1004411577682149384) (lf 17248821469) (lf 17248821469)) (node (lf 68727329235005) (lf 111055640952844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 14631329882) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 95669054717996) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 122606687453222) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 81371108704276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3244349) (lf 828755797172748330) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 1080987068958376032) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512453668838203410) (lf 123159932829786) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7718199347) (lf 972858892499451912) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 3211631) (lf 1098989367538040892) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 10469212184) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 837769591886659638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 118757188075532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301641) (lf 113254932439064) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 97862910623756) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 111057922768908) (lf 1056891) (lf 1056891))) (node (node (lf 999887088542466190) (lf 878304193461829676) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 128107668906183) (lf 109962840309806) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621465800) (lf 1004418177570586674) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178773) (lf 1098997066267262996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900799099506311300) (lf 3342663) (lf 828760191998033970) (lf 900799099506311300)) (node (lf 11068532865973856059404) (lf 1080943082922508304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262509879316) (lf 7600869300864496861228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867093) (lf 8560054936911655288840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 3408249) (lf 118760544239686) (lf 10134659219)) (node (lf 101716973740181) (lf 12214255640) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321693) (lf 9150566955237920948296) (lf 6510321693) (lf 6510321693)) (node (lf 9445854497302812360920) (lf 765703198936973324) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 136349911810076) (lf 68723570860077) (lf 68723570860077)) (node (lf 893029) (lf 127558314950668) (lf 893029) (lf 893029)) (node (lf 2056415) (lf 134148204101644) (lf 2056415) (lf 2056415))) (node (node (lf 352291) (lf 107214061338670) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 123157382692916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742765) (lf 122609640030268) (lf 7315742765) (lf 7315742765)) (node (lf 3408159) (lf 765702103854563364) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 8117477209723059650596) (lf 1335435)) (node (lf 1026919682161262724) (lf 927848738104918074) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714439) (lf 131953878499386) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 14496399455) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3473751) (lf 990910677223440434) (lf 15944059559941)) (node (lf 1974417) (lf 123154966773776) (lf 1974417) (lf 1974417)) (node (lf 136903762043081) (lf 963864884029325356) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982748852) (lf 8117459179931387346952) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 9003002015344788996178) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 1116987273641295896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 9298240000213807661152) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 118759201587212) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 13087752250) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 981870486714220572) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1004418176631062564) (lf 16577798375) (lf 16577798375)) (node (lf 2105585) (lf 972875385979420692) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 91266713354278) (lf 11074084997)) (node (lf 32438613270539) (lf 117660831105108) (lf 32438613270539) (lf 32438613270539)) (node (lf 131956429406352) (lf 138552290541646) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974511) (lf 909801896485683208) (lf 1974511) (lf 1974511))) (node (node (lf 9731956871) (lf 3162467) (lf 118759604715576) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 8043591143241168617488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 7379535397975390371892) (lf 121510733439131) (lf 121510733439131)) (node (lf 9150697582724241866934) (lf 9003001974662858768392) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 85764256006168) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 1080966172666970136) (lf 31339772813337) (lf 31339772813337)) (node (lf 9445746397716005191840) (lf 1044909887320743944) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 114852675792889672658288700) (lf 127550328635404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 516111) (lf 16107044899) (lf 516111) (lf 516111)) (node (lf 7896134315035445444742) (lf 109962706092076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 1004411579963850794) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211529) (lf 8560181044298291658772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 1044928579018129450) (lf 13355901063)) (node (lf 1417261) (lf 702640708586242064) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 131956428636256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 6272631650169745866760) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187983) (lf 3441009) (lf 120960775323708) (lf 1187983)) (node (lf 33538930286613) (lf 819740897712504856) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 8265123232001670463546) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 1098959680723648524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330320810210796666888) (lf 117660831105048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 94568469331996) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 6375833612) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 1044950569250865164) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 927848737165393964) (lf 6509830173) (lf 6509830173)) (node (lf 15638012041) (lf 119858445107246) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 97863783407666) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 1044916484659019796) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3342667) (lf 909824986230259762) (lf 1138699)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 8264952087519248678956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187077582389300) (lf 972875385174114312) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 3506553) (lf 1044943972449714246) (lf 12013723795)) (node (lf 134702322573461) (lf 688152) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718556701) (lf 1008919572671791182) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302006923448) (lf 945847186716147724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 774704903452196892) (lf 68723570810909) (lf 68723570810909)) (node (lf 827429) (lf 134155384815628) (lf 827429) (lf 827429)) (node (lf 1153058960071049438) (lf 738671706776043540) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 7248535612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522847) (lf 972875387053162532) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p35445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fca930c1750e22111c25b525f8e320d9a92ec0a32382065a92dc25306cd14ce28c85328947149429084a2a4b3186430b8568a4af14643c5852f0d96495645a88f991f623e2929c51903be13cc2974e519ca2494c0c981951c61494e72c818f1c8949462d185d09ca3394471d81911d293d66201840f1eb1447e7ee846d223d493e01c8123249b47fc1d344618cd61182925c179034941163c8874c9f233e442369044a493364c2368e1ca1bb3ee423690dc88c3041c23052478f2246c491885689e733ce42368ed0a48b0e742f68568a487156400d8236a48300fc02a80729043217c410523f81fa118a91ec015003601ca91dc03d025e48e600c8072a46f149429084a6a46b015411b52338a46149422e52318b56169c3bf42af83f20aba917c39f01fa1182916c71906d140968128f8108ce3e12812c47308da40928d8c791236148ae3ca8398a4530e7c23052278b1e01342df806f244b233c3e1c8af0f8521e601e8078905307f42d182328ca721e4414459981660a0a18cc5990ca60c642a482290f6e2322911c71906d548860bd81a8a43f17b404a825aa43b1424221521b8f0619e439f422183f6161417e8220a43315c42df47cf8f9e2c12312c6250c4215a290bc1f70102091a90ac3e1083e0f12909c3cf079643d2908cf2d02ba3b5a7a9cf532422100c7b7521188023d4a907c3cf0ae20e9a906c41b07fd3d4e7ab840b1ea5482e020812ca4131dcc3b586fea40f1e1439f52058cba19841b3520383ee022c123486b915e21aa3edc8af0fb54806321863d0efd47fe43687dd90be1f728fec40b081a39228fdc5550aae1c923ddc5ad0f7547e608d819890371e840f883988f9f0a4c579829b14c20a74583825f128614643c681e5028614c43e7817b030a2b5c2708b028f9f146414d8a6103ca0a74583878d1286097c1498af3028614c43e784d9101e2c2c27c8ad703d206a2407c7950ea11f3e38c87231616137c581414383ca1e3428c860f072202cc1a888b1116e245c47187f5105224543e788e123ee0a0c06b80d90c6e18e411d85910096020401485e10ada091c40f881b115e23cc3d888c3101e002c2a4822902861a9c0e0876902d21c0c1b551f78c1e0e440598280a3eb18dc8f9c909121623728f8c60f0bfe18da8f7c5190f1a14c28edc1fb060e476a8f6c817100147ae41887d6a3d347243c7877ea3cf0e6c29385250789479636f86f10efd478e148808f01960fea8f0c08b048920c64818830a3bf18042fe8caaa3bb07ec18091db8082087a8ecc10708c90c6e1c7831a8f7f1efc43251d78736016c06583c4846b07f4030828d046947560be817907f1474e48b8828a3a314642988197239f22cc8e6c90b0fd5472e43c8882a3931c543898568a38f07f411a47bb83fa1eea8e2c5e907f60fdc00f871b0ad1470e2c086eb0ba147060dc80d6a37f1c5c2838750a37b05b425c51bb8c1e18e28dcc5070ea522e645d88b8a36f1e6c38986870e9946d6388817506ad46ce39091b18c2e1dfa8d7c5230e461dfa0d6c66b020e0b020d5c1ab038606b28d6c2db08ea46ae0768124a35315cc10751a78b36013c1d951a5841a468e03691a190061efe48287be8e031c643bf46fd8e021db437e519f9132245c3ef519d8f4a218a8cdc0e300e5235613990ac90cf219c47988d4a33318ac15051979f5a0ba48565195a00a42fc13790aca32742fc2078f2ca32301341d847af8f5e23b4341518f8d7a053c19b518d81c601da8c5c8010419462623780ef0249461e2be82ef0421461635e814f0929460e0ef81c10a5e1fd448b88b0a30304948bfc8050fb323643ec517d8dae1b8c3bf517b8da604de3f388bb11fd04c62c1821a80fb04dc008813080f701f4006807aa2f31b74377877ea2db0e748b65177a29204b28b6c5ed012a0fea8a4c0f901ee075a405d16d10153fce293862708491d561348ff28ea71d4c3b58754902b080417f91488f6f1edc40a5175902621d64578874a2e71da431c891510f3245c46d486f920621e23d2c7a510dd45c607d8132a2df21bc8b6c9031195205e481881691271ebc44948cd8b1e0ec23d4c7a9119945ae07e812ea2d3007409748378f5e20da438c7a910e108660fd8301043120ce2c1821c901b20344828832a2cf0f4c2e95165920a20328b1c6450ba545860fd821890fb03ec09a47b38f6621f28afc7890d9d08760fd821ca2bb240c4054835906a456e479881aa2b307ec110515781b6455645b915391c61f3a8a8c149029a009a0a3c14b028e009a8a7c71702fa134a8a6c0b301b11eee0308236837f06fc0dc870906b21d044248917120d1ee6307878d0a3602cc0f28531116222dc3dd87b9114a1f3c47084b901ae102431b514b811a0a1c12e469f85ee03ec16046998d3e153c34c514981f619841605147838a072c0d4513f82f205f41fe50bb880a103c85d513d838e07340d44f3d9e7a3d0420690e89e7b103c2058f3c9d3b0f241e78e9c841b07cc1064ffb9ff644fc89e51459e2e3b9416c8f42a27f44fc80b82cb21153fee7fd82e105920b7480051438ed645060bd8368a27f0b3c1728ffca27b44f47fdd13f05aa0bac7fd513fa0160b4483d513da00641dc16c90b2a27744ec89e8029005a3b1a89ed13b1c9a00cc718513b805600c401b8e32a27344e47b4840d224d44e6207840b1ec9) (ReplayFast.packedGroup 6 0x12e297ec14706714bee05d8416a5f313e496552f78e46135a97ac11502c14b2e0ef80a324e64b2c45b81b925e7454c06b52f18a2a1352977c6ab028a11fa976c16b09f2077c45991cd014a066a963c60d258d4bae3f687e302c14ba68e687f6a5cf1d043f9c7f312254b96787827120dd4b8e0cd92ab01ad4b860ba84b8a5bf01548e352dd8b46471a96dc14102c94b660be84d4a5af183420a52d58e0e12e2965c1df25954b4e3c292d324e54ade38489030c1e08f446d91d310924adc14041bf8e121d040df890723a60a0231dc115033118d631d875b0c694b4e45988b711b22384968c7410ec218da967c8b90a654b3601f821ea59749cc8e7819aa59322e441752c7816a1052962d15301b14b0e0b5819aa583066c8e79298a57f1e8c43152bd807e499295dd1cd0fc14ae69598532a56f06e41ac52b582da1c1c22384b6a56722e447248e791ce0362958c8830f914abe071807aa55b184c14152aba2a61fba954c89310d14a9e38384b6a54b4a64951c74125432364459529fa4e64a768aa80d8a53722e494c5291808249962c1821ea4c305040b0525d918222c2923c7b51161455e0f280a722ae4a62913c05100a6075a907c7b10ff1209e4138912a41b06f406c51c1a382066a8f8d15724e5478e0e088c4a3c3035c31b88e78fa6239a8e8c01700e547162bd9280a37b02d406c51b1807e45828d6c787235313e494c485390a622f28d2c1070cd60b0a8c3c00d003204d28c1c73f0aea1d02490c1fd248d247e0ee925c923b0e74906491b8a32460a3dcc4dd0f7124660fe9290922f1a8c932431983ea0c6248ac3cd244d242e0ef91d092130e748f14905805a4692297c78b0a5d240e3c291f091f7146c93048f3805e483a476c715236116661c8859891d3178c8f048e38a3646f245dc037230d22be0f991a8915b0e748e24861807246b2104c1f304110a061c88280848f07dc123424983ee0922122c1f704890c761c7831c845307d4114422783ea089a141c39105050c7e1c7831e841f07cc107420b83e6082a108c1f304210ac60fc82b0896b146c25a44b98a3612e220ac51f08291fae43087ea81eb218407a485390c2214a423c861108d20fe430883e904f218441347d390c21f4a0e0c8bb03811fc645d87f0911722ec445485f917622b23e8c8bb0fa11f9e45d87e68017217c005485d90be2172404c85f10111f1642f87c49077217c41d47b1915e1ec2470c8e311c122264718888905b238c416482591c6209232cc8fb0cb1225e47d8896907b23ec41e489d91f6227246cc90b1211229e48588a69103242c440484b9216212a411c90b1045230648b88c08f6b245c3da48a5922e229244cc9171131220e48b88829093245c4244841922e210246bc8d911d9216646c885890af23cc42b47c791e61f1a30ac9050c291ff648187fc8f47240c3d1488f9206223a3b4c91d0ed123264908768918f24643b448c5923e1da2461c91b0ed1230648a87688cb323a432c461591ae18522a4c8c50a9122fe46185488fff23042a447fd917e15223fdc8c90a911fe6463854883831ff40e047f58ff607023f5c7ff03811f563fc81c08f6b1fd40e040f58faa03d2005c7b500151ec63d8800a8f5b1eb400547ab8f56002a3d3c7a700151e8e3d1800a8a63077c28c85311166242c3f5816b03322424384873f1162245c42482db06ad0d6e1c6835a86af0e341ab4359871a0d6225bc51b096d11f628e847c89031474240447b8a3a11ea23fc51d08fd105e28f8416a5331464297452b8a3214aa296c5190a5949ee0ff927aa46b07f491a524583fe491291fc39f247d49ce0f291eea407178c90151d5873a47528ecc66b23b146d61c691b4826307ec098514f8a0e453a10cc0410431087e0fd821e843707ec10d44258a4e109212ac1ff04a909660ff825884af07fc12b44cf8a46133a1ffc39d07fd0fe61ce83f887ef0e741fb469f84021a7a22ec39f08b908de0fe8236846707f4119423983fa08e212dc1ff04b5452e0ff914a857b080415e42c184020b02232c39f08c9117e1cf845e846307f411843c387360f0a24cc5250931125e2928496892b149424a42c584020b1215fc201057d0b0e10082c284bb07fc12e43c587360f121e0c39b07810ef61cd83bc877f0e6c1df43fb873a0fea1fec39d07f9118e1cf84628923149424844938a4a124a29fc5210a7d135e29184d689a7148c26944d18a46134226ac52309a944fe1ce913ea4870e6c9395233873e48ca90fc1ff243d159e2b39242a3b716148ed51858a4a46120d6c201035904b601e923902594a5e07682af23d6049294ac161252722d43f1c8fb0fc54a463dd82370b460f8211ac5ad04691fde3fb81c0a51f00e41d3528da49a0492945c845114322ec450484391f6210a944c17b03494a1e72e9285831e3922941c231046600342a5821ea5031a0493fc3a724fb21ac4774f9181da493a7c5cf8b1f2149ee143808d04b149e60d2817d0a1549de3ed88eea4eb16ac2d186f8a4e701842d683c4818f080438c87130589030e06380c3004d49c600a8551043949be2ac801b238d49b623584751f8d49ae38b85070e9d11861cf84609f1711ac23a8f8aa4d307ec01f92350a960872933c16b033149963c5851d24c2111c45288a7122e242c458889b0a5e06c423e526383be22f40cc87f390c2)) (q (ReplayFast.packedGroup 6 0x12ec91f549d91ae0ac443083790d05526e2be8651041e0abc672c8311001002600482b099c31bb434d4b8f8dda1a6241dcce119ca13845c747fb856220ec3fd549990ea216aa4bc3c7289952562a6855d0d291ede3db886ca92714d4288548f82ba523aa48d15d044d523e1e7924ea91b17f48f0548b80ae01d2000c353000152262c785bca90f157412e47bf8f7e0e9aa42c02f074e1efc036548390ea1fe2a40c02f10da21943e287a900de0d0c90c547f8b0a0c1c8ac547d801a087244fc889113d51ee29a843ea8f305049f29477826e0582a3ac62b0b7951ce25d845c9f2311d47c8546f807651bc10746978aba1a5aa38c00d003204caa37c8030f5250caa36d305041d4c6e98d820ea8d701340ae806ea8d3006411c54678a6a110a98dc02f081e100c2c783cd009a200440388030f4a1f0c3d488cd00de01b42de81e1016a18b498d54658bda025412e47ff8ffe16faa31d3270b7951862f087fca59f15541fd4845a59e2112994c573265222ba8d0d1a10419517e28f80bb03811e9e43887a6a87700dc171815d2875517636084aca8b7191421c54598d1e12b2a2bc41922d90eb62c783aca8ab14d425354538a6a1292a28c5350a29513e083866b0589513629a84ac800300040018247106a0ac2a25c4bb0a2551262c2821ca88f095c12a94458a9a003c10e5443831e2d7aa20c661057d50fe13c9158a87b0d4c2f09216a85f50bc107528ba5165022a1dc12322fe22baa1cc3cd0b1e50de02683b2a86b048c8bf820ea8670f242c79218a863120c917542f8d02235c402542d8022087aa15c6510d0150a6945847ea84f197c91f5425807e508e2c2821e9987183c31b4cbf871a1c244604b839706330c1bc8cbe8ccb19a433254218e121d02a0fc0a503ba066aa0ec6a30d954cd605d9334a777079405a93bb0a65506e016857d05ca01bc8d0820ea833078ca0bc1610fc622d429953b5830a1c8c26940bf8f0e4ed205ec0bd017e009aa0ac16b28271c241ab54118d760ceaa07c1eb0a7d50360f2936ca817079429954098d56051418e540782821a8c23e5405854619bc1885403961617fc58354018afe0e9a9ffd2a10e894b9e1bc92e6a7fb040401353fb908e22f29fcc147004e0ad419b53f58c1a18da654d3f523be32a29d1c1df27454f8e1a193e2a7ef0d0c09f86a506394fd68ef86031a3d4fce0c981951dad228635193e511fe22e44508533036211f29f8c5b918d14fbe2ff8744a7db053c24c53eb89be2bba9f4c70725494f9e0f18164a7cb1a8c3674c89827e050464453e3827e4f5a9f0c177034944467a98405081e4442080c1050202075a885d10b080a3da29efc6010bfa32c29eec1a9244205e412d53db87be175a9ecc4f509ee13bc5d353d78f164c260f19308a7ab05ec0eb53d382f60daa9abc06b26ad4eae0a293aaa6570bec99553d182f648b29e7c6610d354e8e0b5871109c20d649d1819aa69307743c280a526d1176646093488baf175c2a585d8a38307743e887f123814f2e05293caa79b02d49e5c1dd235b46b49e4d15501ad4dae3c681e526d54f1e0a286ab0382211418d534fa69e035a981c1e526060362923c5190282491c29953c5809608a29e1c06b02c94f060db8358a77f077c8d652eba5d6067a9dec03d00e94eee20a93b9911222da8dac2a523694ec627881e32769244e0a293b0907f20fc48953b7829e125a9dad29927674a8439f53b18a3a0e3435582a5275f0c6c42388c8837f08f40df52a58f0e4a929d6c39f073a13429d5c6ab06354ea633e811b1fb94e9e3c281dd0bfe028c8f05311a622221a446c7eb11194e960a286ab23c506060c081d6a55703649558198a7471fc442852e782d61c24973819aa7431f8c3ea52d38bfe4b4a9cfc04b0b22483a9cec7f30e7d14c627c85308fff1ea43ff539b8fb6207a9ccc16f06ad4e5e123804b272b1ec440f53938b7e1ea443253918e42093c1b5538f807a489c013538da1ca11d47da538ba44e01ca9c4d2a125314e1e2d483c2a5774aec0cb538582fa14140d453838a9a157434d53818b0a086a9bfd1610436003c9bec54d04b14dee44e88b4a6374c6c20a53798e2a096a9bbc5810d354dd64708634a6e704540cb5371a2aa4c629b7c8a711654db605a80d6a60b4c141d3536b8c1a02d48f053698bfa4c729b3c041043d4d9644c9363916214ca9b0c5830ba94d7e09e813b055e20dc3d6531582d64c529aec17702f2009a9adc60f26b3180431b531586f24c529abc13f02c94d560be81a8a6a749ac0d3865f245d4d460eb832d05214d3e8a987f4a69b088c19c534b914e22129a4c8db0c6d4c1e98380d8a68f05ec91153458a664a4c0b3532d8c1e02cc45888b723a6454c47091f7265a035a9a1c1750e221ee29a0c76d0ee61d4299fc25d04f54cf63c987190ea14cee07e8132a6731ad43bf533787ca4cd63098414a6671c741b486658cca1dfa998c61305014cbe0f49220a65b09ac31b532b80824562994c5bf264f1ea440153258bd60972991c72106d54c8638b85030ea14c7e1c08f40a63b02cc30791e0a6374ac406b52ed86f24bb298cc0b301ad4c5e3c39298a62b1c241ac5313847a0d62988c89d08fd4c3e03580d8a61b4ae431b530b83ca01ac984c53325260592983c7e30f994c16404886ca60745542995301a3a61f2297fc71107ca) (q (ReplayFast.packedGroup 6 0x163c2c885890a4a149c2da947f28da0f1c1e783bd1a6e36b401f9534a8db50bc01c858f0b2238242a0854329e1349e01c83a710c620c407682af27ee493a692c5250a4e349c9218d248b6b15042da542f8b1e1644704815b0a8216c441d93eb28fe53cca30803b1b62383c23585b5a8da15042a185b5285d523e41d947ea50336b4703c055296d360ea7b8db082b7163c2c8815b1c1134c66ea92431b4d056e2c8858f1b521504698950b02b634dc6c18db101de11b4a474db18a4a149c6d892431c0d360e2d8955527d5056e698950b0b22163c6d485410a861dc429085250ef616c4a828e072aaa360c01c846d02b6383c37c86c909560f1c940415b9a62542c2c795051c0e55546c1846d007216446d485410a4214940ad880710d654ac1d3415baa16163ca828e0708da00e40778d270b1a15042a185450a2e54fc1e383a7249e218c436815b02aa223c3ee845708aa049423f816d11461fac05b955705fa083ca3f55578a4e33128f3c58505fa4b32698c5910b1e36a4aaa8d831a6236b40e9877b066e162491a85910b1e36a4aaa8d831a6e057469887710ef616c491b86f915fe163ca7b846d1c0d34c62c885410b121494291852724860ef48f395051b4e34c41e3801901da0574927846d08be36c269bc5250a4e34dc9218d30aaab16442c785b10212554e6d18d64aaa31dc429085250ef61be42534dab9be2149429392431b5536a629285271bce490c6d44d658a4a149c6b2554185ee45c2a87d15d0f79539e01d946ca8ff14942939540a8c31bb491b4e138a4a149ca734cc7998e0b2c16e8dce998f37941688dc887d71f1443b43e78a46149c1f583e7198d20ee41d8da31a92543c70987710ef6476c37c9460a3e307948f85461a46e35ba68ec1f70ada518241dc7770ee21d446d1883b1ae635ec39c8d6090774fac6d18d730ee21dec020883b28fe086437c8d770a4207240e785231afe35740d486c91a4234742708bb4907701043bb85210392073c29182791ae60dac6aa81a91ac220ec1a98d5901f60bec161854f043d4fae6d18d48a65703cc32b87fa9b47103c6d14e138b0a47726e2c0291229368e8c58d771b22368c6e2856f2aa137166bb8e131b22462c6d194f31c3654346e293eb1b6e148c29383f70bb6153401a932b10c60e9c2359551a3b638ba995c1f72aaa1ff412f8657265637828c5ce131aee554c2078d911b6e462ca798e1a9b6f149429385910b1e36da8c5d18b2a1a55442b981f30a46149caaa85db07ed462ea869551006615cc8c55555902e1ff490b86570c9e0d446f095271c5d4fae1e393eb1c1a0f346a1952d1c41554e709950d081e3712aa8c27104c63712aa7c0f3056116ee2dd8864a5570774955554d83121432aa5c0e32a9300f491c81329c27103c2028e12a87f50fc1b54db79c1a490c6db55478ee207241cc5481879e5202aa2c339058154c61759530aa8715cc10655418b22163ca7acd9524863672227c7a3089e1ff26c5c5210392073c29194f49b07149429385910b1e360c9218d8aaa7f148429284a49b5f149429385910b1e36bc9218e04aa7b0f74957488d911a1052a82c5250a4e5412a9dc0b5260554e636083dd095554de69e804d079215c429085270876033ca424e098a4a149c6d992431c1154d602a80789c1f14942938db92486383aa99c0fb058554c616c8dceaa5f1e34a94852caa5b148429283dd094954ae1e384a4aa534acc31b45bb8f5216eaa93c66101f60bfc16155258afe082aa91c585007e4562a90c8f91185547e45e852caa3b013c2cd83b0aa37193c5a991888f5b224c3d65519a4aa1b4aa8bc89d0fa954560a081e30f0e544e94a9298aa23015c8f3550f8eee1dc429085230e9a142a3d7c7af10d154362918527012a17b41ff40b98cc20b0a05bc0b701721e8aa85c5250a4653aa9f5c5250a46149c1de83bf0aaa005c1ff4b5782462d4e93b868289db4fac2768b5309f22d5a276c4e109da2d6aa84c6610d394cc605d9330aa0f0104a3f550587b2539aa81c1df1c5753fc94c4d779aee103c71555018f1a49cca7fd2b30c7153f602a803d233553ce292852329e5482e07d920aa9f71b0491b54f988ea11b46bf8d6b29ef197c91954f5834a1432a79c0fd08bd53c62908525250253be36084a6a9db1bb4253549d8ca203b41d3886310da21a441887dd293953ae1cf91d8a9d30bbc1074d659aca490c6a854e780ae0efaa72c7870e892e9e3c98509281d2e7e5d384df173d538e391818506d5538632a87090561537e28c84f10cee14bca6ed2550d9d4fae57493eb15d5536e3cb86fe8e031e4438051eba3d60ac2a6cc04f044d535e37a85d4a9ab098c73c4835856220d4a5c518184da4602a69c2eb04da0842a68c2ed031e4622a67c717099d4606174818f23020842a66c2590aaa471aa65c5ed07f953261378f42a98f14d421c54bd8a1a145438b94bd0e995316285817d0a29530e2858515298305f426b54bf895a1ac425254bd8f1e12b2a5dc5910096089a8c8c58f079a4642a5cc5e104d6485aa5bc321046d52d638c874ca96716449e254b18b1e0f342df54af885e0f02a56c535226952ae19082c0a9531dcc3b694a78d261d329f6c6bd27d952962a6854b08320f04a51c01707f50936126818306c9339607982d10562339410853cf85fe4f3aa50c65f293f) (ReplayFast.packedGroup 6 0x245410e45b59a6a16d46954b4b969a11ec08685710b622d2c6d1952d1a9a35846bd8d5500760b7498d4b4b821a0f242b883e7007203bc1d3886d0fba20245a58d9b1a9a16d616f85b48f7f00bc08683c90ae20f9c3df946a9aab04341e485710b6234ac6978da300622d2c1f39304969b51845a64d518b0a0c0c10d491581de00e46a88d4d1b3624542da4d51906201c413c8d511b9e38046de86571a39354607780391a6e195c16982b1024a0d4c0c78d549a6f35642078de0969b11ec08683c90ae21ddc0e785b11aba368c01883e701de0e9c43687dd169a36642c28de5031e049416382d3043e086c6e480111a6319841618d2584f20daa5a6c5b11aba368c018857107ce11ec07791811bc916d60c7812488f704341e4857129ee16d42d88d6b1b4600c41f383a710c621b440b8809169a11ec6f44ce1a7ca226447a447b8b62368c2b894f708f6367c6fb82e904da082a23dc5850606086c12f847b04f2375c70d8df7287a37025a6c5b11b4600c408683c90ae20f9c1d3886d10121f143ee803128d634ec5a58d9f284a479c1638df71bae063c8d54b4b85c6083a259c5850965245648a8d9705d2373a48ac2d705a6366a23dc777039e198419082c1057e006423d48a385d20b8c6f245b58b6216d46d18d508b6b0f9c08683c90b6216d42b883a710ca1ea46d992370d8250ca2dac039007620ec6ca447b84620a141b543e78b6a0f9c23d82e929ee11b46fb447b87ce16d408688a329ee00dc2b985210a4a11b470b94ed08f5228e1f394f70b6a15cc08685210a4a11b470b953928dd0f9e2da8573040607cc08480710a4a148c2938475249236e41cf91d908be48cc6f180e7003a00642ab86490aba0b5c1ff8e1507ce0abc18a823687cf20dc2a4831107cd16d62d885b5114611d46d248a3821214842928523114611d49248db91c46117c91980110032155c2a78d83043d228e23a95511c4516d623694f70b6911ee6f4847b1a7516d670d840f29f1159e0c78b628a8b16141818ce088f748dc0ae86c11229115643a8806861f1d34287410d8b620c3c22a883b0b6a38240868d3711e621943d485210a4a11ec25344b38606087a23dc10d1a6e0f3c03886c124311156292852729e90c3e2d895530b6a228c704810d1a6e00b42b984b3041e20044028831111e235ca1d9435169636a40a9830f0a8a11546d8856708f6526ca7b8e0e8acf1494620447ba51611ea22ac657055e1154a0486ab28510c3e190856728c2383c18794fb0d01228e07780ed114636c43358544969736b41cd810d1a6e00b42b9820f100a235c403886b0a421494a1d8da9074e0f1c25586c10dda383c187868089670ba46d5410d896637c42598b4b1b3a04346b24b4b896636b45a1c0e32481145ea31820e821b043428b85570b6215cc8c588a3006e4604a7b846d1b61228e292852301ce03bc2328db0821b145c2ac8e0f061e0434259c3d51c250c3e29285230c9e19446d891d90a8904362d8955311463674707856f0ee21dec2d88109006e0bbc0868da90df21b245fd820f061e2014a8588d7096636c2086cdad00aa383c4518d9d021a20c41778dd5046215bc28b855500e20a146df81f30a46149c3fe85e307ee3812086c56f1002043401b94e8914736b402a8e0f0ade145c2a580710b6220ec01f92cd058e2d0c6d482f50a8a19440768df1007211d45a5886311460e9a5a5c1f910621ff415883531b7e543470285df1c192d0e16385b110760424707856f067a1b24186950b1b62193c237868111d62d0ca868e051c1a10246b24b4380e236fc68e8e0c91470f1c03c4517aa2235942078e0c896711bc340415b86065092086c5b12aa501c62d885890b22163c0ad80711a6e5444086883b28fe145c25985448a2f16242c8858f00e234dca88810d0a2e51b46d44517aa224a02086c5910b1e01c469b815b058e16246d6851728fe4b34a12854f1c1e0b9c16d8da9021a151228bc2d705c615147038da889670b446f8411f831e2b5a086cdad010f0c841608019296d01c60ad858f0b2216c45a18e0f00e220eca3f82eb1b5501c62c785911686383c1e7802f02b634942c685410a86145c23a82db074e218c436888f0fba1f142a2950b1b62021c0778455023e115c0b68070810f16442c78b431c1e056c16d85452a1636c41e7802f0a8211d41d38863111e150c086845702b2163c2c88b431c1e056c1768475021a021c69281530a2e16342a183cf005e15041d38863111e0b6c2a2950b1b62115423f88a30fd6227443287a90b1612cc46186c71b6e18bc2e145458a4a149c6984087879e00bc2a083a710c6151402387a3010a021c6d7950d1b792d0e2c785911c1251845a1407180e201bc0ee8049008e545c23f4b438b1e16440ad81d30a4a1dec29385b11b5250bc7078b4310764faca3f82cb28da490c19c88151b4d2d0e2c785911b5205742c78591285e383c70483cf005e34942a085450a42148c29394f7246e36c4360846d01de0e9c5a68b431696218c4368865016e1f743e287a9023e01bc2e1816d09c201243c6891aa8db056c2c785b1107651fc16e8df0a85f056c2d882e505ce523a6c1c2370692129a0adc58f0b2250bc0ad85b588ea11b46c18e0e82b7056c2c785911c1216d470786ed28d9375618a83211baa03b4157546da46e38222dad42f0072)))) (q (q (ReplayFast.packedGroup 6 0x454424b46d59faa103c76b46d18daa1d6436855eb82fa118aaf4c7872bd153763c5867b09de5372af4c4f50a55579e33d86791895486e45a88b311f22364367875f24352d365a6852cab3b125cace8490abcb023412c55e391064cdaaf0c1e309de11d4ad955dfa5fe4d2c99b55dd89ae072c24c55db82322db2aecc4ef0232575e0f1813f2b6557560b591cd173d105e05d8145082d574e3f98198aba319f45fd55cf8cf219dc5f847f790961fdaae6c3e326694e269c49420ab1302a4ac455a98cf256a220bc3ab0d56105aae5c13f0f0e4c22ae4c1e31c255376a6e852aab8f13d40f18cccab8b4f8c5dd55c38a6a1bdaae0c11503394b6628392d8ab7f564436755bd9ed214d47b75477a8ee1b3a55cc113157156ee3c5837d0c0619e427a8744ab731e2c29955b7814a2df2adac01d00320332ad9d2950a59565e08983450f16565ca0b54e5829e0cea9ffc11306fe4efc27c88b511661f8c8e6815f036e2e7a55cc37f157133369c494e49747051423e4b8589f24efc1bf93fe96ff2e8c5bf8b849747044c08a8ccc96ff04645d14b7bab662dfc5bd55b38226045463c55b18ede1de41a686f8a4c7498c94c55af86961be2ad6c1e303c22a7aad5c78b18c92d368e78b4c87d70134a1c83eb00d956a639e875f0d9d53462dc94d0ab4f21d4a6c55a58fce23fca7a55a39cd60b6474053118f0e13c494c4417a622105aad0c44708f9567e0b482a3245904de09f8343026e53d2318c7890c6156760a48462ab3704fc9845599856648b2acbc1b71215565609f8e1aa587077c1ba92c2908b1e2c42255938d4611faac8c8d911ed21160f18844ab1f1e34299558d827e0582ac5c78d0a5535560f18d54a7ef210c18e5213837a105a422c84527ed3a769098e9cab13044c0ce5225809a4894a445587a2920542ac2c77d0ef20cec1ae81d6ab071a941a186d2a74313d465250bba742058209bc13702c93cae85d8f3108063caa862c7390e6a4312ac0c72911810ed62cd83b4aaff06140bf8462aafb1e2cabdc165026e1b3aabcc8cb22ba5362abbc14f067155d647c86caa923524440055738cee1b5287fcec1079643faa6cc59b29b155c688984051ee555bea5385352adb3d4c20291130816443aa53d12b081e3d9a0d7ceb7079643da0cfc6f50bad06760ce81af033d059e3ba876f294d058e0b381b102c54fbe0db8198a54313e49df92a127dd2b064218e1a957313e49df91cf033d14c63c3853094f329e455c8a67068229a255cc343068a2ae253ccac117f60cfc53c556b80ba08daab4d033079e39b2ab3d1a50675559677984052041558e5f6956195f6044c5b4555f888e1efaaaec061238d45ee352917b26ad556e2c894bb1017202c2de55598d4a50a274ece9d1d693a8e75183c91d85555e02f848b078537866f08fe0aaab0eac1f2860121dd0bce08c867b05e5554e3c186790d9d550e3529539827e478aa9bc78b2a6b078c29951a7868a2ee243ac81310ea469aa95c41f00c20f02a68c78929a154861a18bbaaa3717f4641551982320582a8bc0fb058154465dd8bcd06862bc2912d22500d9543e364912eaa0b31e4652867919454bae0ed92eaa9f754642994b7f82322dfaa7cc6ed095953d635286d2a9e30f7c03d54e9a4aa14caa6fd5210da5534635286318c621b4ca4dc8f911bd523e2018f36a8ff103c2018ee8a8df10147a0546d8cfa19ec6585115a22a10147bb546b81fe0b02a31c02f079e012ca5d950f00d9517e0f381a4a87b2f2c3018c66a877194407682b0a86b0d4c5de42af81da0abaa19c01704b150be237951a99cb195c67253c78a3a4f1a9a2c1e32689491e0f19246923b179448e4d5589b63552a14c78329bd4fa626f93e8a82b15c4a3753ef8f0a4fba9d8c78727614d5e0f09356a56f0ddc95b53a989fe4ea2298c3730a6136be0f28dae9ab313846ac43e78ae20f9a9f5c03129a14ede1c8945ea70b09a4a1e533781764cda97fc17525fd4be61c092f8a56b139c95a528383f64a0a297c5190a5d49061359240a6cb00b4aa1531b86f25052982c1eb2709496e390925a91d307dc47448bb83e622ea945c03f10654a06084883aa29f148c8a752418102178412251d989760ff243cc03d02650f6602b83d910f146ae35e93b6a31716742cf877ea303198417c869a9c371a9418d4e13a5324ee420b4e0f80be0efa706c5e507fd38262d283c09c0f016c0eb4e059c0a3e7c1688f829c0b0ba41698ffe9bc311c423a8fd89bab19941614dc18a4e03040eb495f83fa0e6c2d691c892bb25744af85689b7f39a473f82d11d2536e622384e71f910bc615282f09b6f17b404a850707f936c630f85689b5f02cc9e492729b5b17fc3c286369b5702d430684169b5307c43d0853e9b4f18ac2204d958126130c1fe4d838f1e1bda0c0c5230301359626e92729abb07a41cc4d5982da2d326aac8fb26de14b25cfc1df03312d360ef819a96971e2c9f249159c2a54346e342af8ca20aba3dfc78b03c64d94a0343e787924a3a101c5b107ce080c6d18d6e8b6b0b746fd43e787ce04341e4857100720e9c43287a90b6a01c42de45b58c5616d4290852701c610fa2dac203021a0ea42d883e107ce080ca9b810c88f72e7c5d04203969a11ec08683c90ae216c45a58203107616141f3803901de1efc1d3886310da1f742da91e7007e) (ReplayFast.packedGroup 6 0x2f245e68789052e57c457880bb2b911f1e1388ef684131dd43b782090f8316748e1874c84130394b5a807f078e0b1c06796ac81cb1dd43b795f280ff0f441ed843508560f1c10482972c1a593403f80ab8eea1dbc943407f867a0b1c06787750ede5ad407280df069a0d1c3a68305094e44ec021847927fa01fc0558e5f17762f2457893e3179902ae77e8fe725ca01b43e087c72cba2eec5e48af1178602acb18c13f03be0454b18565d84d609cc7f555f1976e18045f152e59de257c4b554efdad52103c77e420987a20f6c21a842b078e1dd43b782972c1a0824943c5e72c5a59740c14209ac9a0b1c06787750ede181cb5a80e501be0d343a68305094e010c23c93fd041205e4a2f4e5f9cbe5aba80ad2e51fe209ac7764e5f84d609c472f4fc1a0de3da4131902c841344ecb6582091f824a1c1f58f73031e3f7a7e0cf4b031e3f02104d699207e405474c804b04115b462d2841f0c515b3e6168c2f261a2bea880c1df03c62b5a71ece3d0792391a7fcc3cf079644027f7cff908d63fbab66c40520195b2e56b8b73261a2dd2b55cee71dfa5aaab64c1ed24555ad62d381ed2d693f9e025804d1fcd493e077846d249d5b1e189832106215b1623591c4ad8715dc2b89032ad83169c14691c6acff00bc8e2477d8efa006402f967ea04f11b481356bf8c9e1a0a5a6c1df1699059e0b3868b24b138ae3c68e2aad7b30bcb5dc601177d5ae63ba876f245653e43a65629986230bc6138b6915f658a460056b78d1e360a9fed15127f95ad61468233068e48aab57ce3504ca38ca77bd6af04ca3bdab59c26320e5535672494d51cd95ac602591a2a5cb099497256af80965aa2b56d12b209640b475b804b2d5715cc8d156a98af2468ab53cf8302ba40128d1c02d2346083a88cd12f08d6446277ec04d00963bf2b52c03908ea4712b2ec2f90e9919ae335965cac531e24b1456a38bce18a2b50c7750ede1d42b06c42b2c195a7e3c694feac9f077cb2753b9a7724cd2b4ec11503b651de1a19476ad2b1e34b4a530d8f1a078c986569b9e7e09c480956999e8241841319014ad2f040422f56958c024c32b49c23d26615a463008f68ad1f563c2dc94fead1b16e431c568b88d63f227d0c3171f412e7e0b684e1173d5776aee84a6ad13562c959d2b30c695776aee850c9e930f2c7a456878f1a4c32b42c1db26e55a0e34786f8ad031a3c37d567f830e075a0c1d25f030648b2b3ec39b07c1574e12593d28e831c240b595d30e8157f6208888111654c563ba876f2bfa1d32429d3bf10a64c52b3dc83d05e15306a60850aacf31e2ca748b4aacef1dbc29f85032ceb179420d83f6ac8f1df42f3825d2c8e02340eb56739c3606dc1ab566f83ca59bab38c67709e202fa888cf6b081244327a9cf53081a4442ae6c88b2b9959be05284f7258159b68d293ecacd7013c114463b89fe18ea8d4c783235159a61a29614accf17f4a105665876e1262b31c4e32c0152b6a56912eacc3236439d565f823219f423b56458eea59140b39258a9f71e2c35194faacbb041c2315637856658dc1b443b5809e0ed2b2dc7871c2546868d0806eacb30dcc5c45657838a0ce2b2ac7892c55553e328954eaca704a40d255dd8eea1de4aee565187925222b27c16b16994e2627c9388ac371dd43b7961aac8f0244b23557d83c655f2b26c55b0ac218a23a5c69b0e95592e33082c0841300b48d18208a08301340259040ac9343841e78e92ac8f179c12e55fd8b0257f283dc2d320f541de8598fa905b641da6d8d0e1201e36c474956458d1641123acc9eb0eb1590e2c89040a42b48542d283e0a7fb1df43bc806309320e7c9fe560d8ab25832b20c5e507f543ee1e590faac7f003400780cca427016c1e043ab8d460eac909847eac7b179c12c563b8122075ab1cc46d11e5495e3529256ac6f072c19b5635879e390ab19c00f04b158861a19620a7df045427f878727dd4ec6384837727615876b0e87deac6313ccad9521b8cf21e2c90d562f89c205b448d46d1a9361b42b16c5e704ad58a608a9628ac57050435195f5868a57d2b14c1db0eea1dbc1a194772c4f19bc3a65625a1c614d487456218f065882b11c11302322e1ab10c1db022a587e33b9476aa5704545f849db89ee242a4ecc9db13b215a2a89c7872a2519b62d2952a88b7116c336561d82da1ed2b0dc5090ea158662ab855d0c51580628f92ff0e225802a3bc13f0d4a51da490c16b276d0db63ba877d0ef2496449081ff04020db2b0bc337066a052c8e3418383060962b0ac787022613e49f74ac195821f521b6c36d0675584e1e88498ac2304fc94a560f8d4632fab06c55f0c514cae0fc932aa3f305ac1b891f8aa27078c08c84f12a250db60e5836cac17078ca1455a5ab4a0582b04c4df017d581e0fe820106694fbe0ed9299116a22cc3f191cd27de058290dd21b253158163ba876f0e99580e1d483e0ac03229c46355ff8b3a1742afec59d0b9d36c601691a326c9188e3118db0abf71e0c33b86ceabf313cc08a852d2bef4a4c0af546fa8de4352afac1190cf651daaf9c3030e9957c601783ea901b203415849eb873e0e6c24849e993d227ac2b442b7856e0cdaaf7c2ed205d4a560f18115252a494aa0bc1410f7e4f942379416abdb1c440ba84b6a0330f2c80c4b7b8b722f2a56ccb7b161e2c5c08d8ad88eb3)) (q (ReplayFast.packedGroup 6 0x22dc296574187a21092b9fc719101d599e3c29666ae7b1e6cb9dc1ed07315ce612a8257003a5c9ab80c79b2e0152162b883cf29095cde2a585570d3950ce11982310aaa50cab9ac37d25a55bde3cd8d5ca5674acc9395063a1da09ac831567386e659cab1dc79b2ded4a6e3c6929aa7830954046963a863b4f0418e5733868e4f8ab98c34d0d1e1bf2b97c34b0d661bfab96c60f0f1a53fcb4f572b8f1a4cb4b4f5729897a1172b93c5550aba0b0cb0b55cfab9e2ff2b92c66b27d95c8e7b986c91eed561eac381d69e273bcc1308f12ae4307fc0fd827a9dc709cc77153df8aee15c42bd91369a2b18043018d14995b4f7c65686031a455c7e2aa854d0ba15c762ac85510ba158a60ff9628ae3746ac9af93e2ae331acc19b5717a6ba0692b8ac5351ea5105e3098416ae270104419571183ee02043d1570f8dd212b2713c645087d35ce6b9840f1c4d5c3607182a0999b1e1c666509d81de11bc22bc64f08ad3e7684e8fa708d63e7284ec47508da4272993c57326ca4c9ca585491a9220832b85cb7f160d59ce1a082a50d4a1c24b3988f52aa559ce42088492ce559eeb3d884c817f13e40ef80beae1305f40f58505034d5c1e27288faa69f02cc9a757058d621242b81c8a711355c061a68398ac3b58740b052c183be4b02b7fc5a107795bf604783faadf70bf41b456f9868e01f2b7bc34b1ab95bd619e881aade70d1c40d56ef830a4bdc23096eeade30614b77c72306d15bb62368e18a73b13fc9ce863aadd7160434a517b868645eab74c71709ad4bde0c292f68e371c6c38f8568a55315ec95440238026008c0975169801e45a2b73c28526bd5b96020821c85f70bec8b84dd98cd63762b71c6b10ded5b8600c812ea55311ac1d392a908a3146c28e864f08a10eb628f851d07595b7e2c485d288a7146c28e80ef08a55b763d29438adb701341d754818b22012c431948122ba4f12a81c60d09e6540a9bdd58f26f611fa560c7350aea1812093c0bb024d03a607580e901da2b0202ac03f00aa01daadbc6870d1a188aa65c6b30efd391e04a94ca8b93018472345c58b9217142b451ed8d621be2069c1bd01a5406605395b69ccf399c1e790189d4f2a3c0358af49c8f16b41e048e99cd63a9c7238e770afa00cc47491ed0421399e73583c91ccd5b6664d8c750cf23262b6bc6b9092d5b562aa854d0ba95b4e33282bead9f3f6c2008fc4aba319dcae856cd8cce198c3bf56cb8b4608dab61c65d0cb61dfab5ec1dd0702028c0cd56b98b0a1a72b5bc70709ca1ceab5ac1290256030a9d9c78709e219f438493b30a554ab605d92ac9bd737ac0eb519f822a05848cf847cad671abc3568568ad5f1e6c1a68d5cab271734a6d52b98282564a8ddd2b923754f0e0f093c2ad1f171cb4756ad8e2e1c4c3b9849f1b061a34ace83b923915aae3ca834d2d055aa60209160ad3f1e34a05569987e61092b47c5cb23915a363c4940b116a22dc47c88e10d961d9431c567d8d62125ab2ec57b10c219445a955f3abe6309aaf3c5a90efd1d2e2a6855d0e95448eaf3965c9fc3119c23891228e971c543a54de19fc211d46f0565d97f6312433e8c68ac9b16e45fc562983fa0a42b0dd21f05211b462dc86d12bed526e30795f6a83b16e4307949b2839194e30782830ca657dab06c60f0c6e194c14155f78f125a328bfc23d2aed049e3099335024e0a0a1d5c60d0f1216e431c88df11ca22741d5411d806e083c8bf811c8757222c1d550138cbe11722e7c5570b9d3fd67fa82692025526ea4d8638abe731242dc8c46abe317a41fb55c98f125a3aab3c14f235646149af9566ab8b1a3c3a955958b9217148e45577a6624cd4093c88b105d04861018d768007049c0018120aa071e34a81555d8372105248bc4db122d54a62bf96c2a4170bec90542b78d6e0adaa1ac3432b294bee30992faa7fb00b445752d98e2e4b629f1c6bd2aed4d7e2d6955c911b147c44647fb83f21fea98ac13f26bd4856b3e9214a5cb5a7cac74e09883e3822884cf65080a4422943c1e32bed495e77096989fe3293c529844714893b867708ff0a04f17941fb5015a0665acc7b94ee184e609a41378ee09fe33fc477282651e113fc6138965c8b3b16743144fef876e46aa7f3c0930992061a03fc0e300fd3bae7f38fef04ce3bac2358ef49fcf09b41308f0d08d63c527f0d12308da3f827e0d6cd1dc93e067c090271f113e0623584751f011a162bd803908ea49fc342407f8c7e01fa77ed0151f8136c60b6816b18351df63c695292b1503962d3823280ff0a6c03f40aba7da129a03fc07f01ca5b2203fd6c90eea1dbc3e3877d2d4201fc3ba876f052e0d1c055874d0cde13646d896bd0a6a3bf26d8cdb1177e2f2c5e68bc915e22eec2dc81e324ad3bf680a8ef787422f0a6d8c4ad20291df6b50807f0eea1dbc14b81ed069a0d1c05593150e9a0be492f80df1b62586c281842f0a6a58a43be8e9c9b634c5430396b92d9e3f048958bcb0b722f323e3c68f0e991f061368f128efb382400b877c8413160caff407fad920824072807f086a10ac1e387750ede1f043e3829701551f1e3bc96b701ca1f1c72f8bc9179a0d1cae28af08f8f5a8426c80e50ef25adcb5a82c7019e1dd43b786070f8e3bdc026874d2d520be47ff925f1fe250d46d847c7858e1f1cb2e8ee504d23b8277bcbcb1782) (q (ReplayFast.packedGroup 6 0xf8400a88331dfa00842af97df92a20962beec39f24db49b47eb846d22355f5e3b9874cafa7273c4c889c312062632be5c38f072227c2ba9c60f2d295ba60f38025002a04cc94453c989ba577a96bc39d073e5ba295ac0b31dd7079406b4a5d83ca282e9e49298837f0ddc0df4a038c1e1df24f1c4f903be1e1c95a936f2531277e28194ce93a71294a5f849892a30a5cbdc97af1256277c4a897d3053225b44f18a031416297447282931416280c30689d31b5a3bac5064a5d816a136445c888b24e64b5c50485052f95278ebeb892b0ac6154428482930d3a278c52e8a47148a17fc05397dc94bb278c1ce975314ba19f43019114aea7180405397de93c70e741cf89ef13da278c2fe971522313e9eba98fa6afaf5ee421f57d385325f9c4a3896d1256078418a84d92f720e6cb578293247a5c744e189a9139e263430685ff2fa654bc1f0853513794ba6beb81a49dd7142421f495193be5ebc49597b925d22544bf787952fc60d1c7758398afdf266c1a3829913865ee44d481e10c1a273c149881b131a26f4bf6c5ff2d0d5f968a988b725313bae0f4896c92a35ebc4ef92e92fca25441a389df2f5e24ac26c97b91dd625e44c38299130a1834bf6829312dd5fb66d688e5117249cc40d89829dd70d1c010855f2d5e3574149876d0ed649c4b1b825b131a158c2a8839f24ae1a547758afea5d34ba44a357eb865208dabf4c1e52a5d5f96bf28940afc75f8c4ba52e9a5d25f9e4b697e5af725f8e28493a7853210fa974c92b132a4ba44e7899b0f0607841cd839f27da26ccb1589aca5d325b44e4963b1335277ebd792e9052624ac9d380a52f72277c05a89ef03ba0a644f688ab8c1a22aa9d3c299274d254e4b092f712a528761ce839f143a4bdc51653a79256028c0ee84d92f720e741cf93a7147a297405a80d70f964734b5e819b02da288c97b8a52a74f24acbdc89a9274e273a974d7af05260a64bf1892b09b25ee44de898d0146270c93988b722a650344d44a4d83ba28ec51089631486147c05a838d02d629349749372949b0e6c1cf813f0282285e50b93ed14995f8e49597b905320a4cbf0c503073a5f844ef89e707ca0294bf157e18a060e7405197e114a628f41f297e3ae2a3d42bf0c0a30c025f7e29a8f68afbb0e74b8a8f68afb717fca10493192624fb449b57d983860e62a7fc4a11b51296ea7f852a94b35f6452c878d14b55f663c4878b14ad5f5e0bd82c4afab07a491557d38bfe26a44e489471336269430694d0afa325d49f6897caf9f0d3440d54cf873a0e7ca6757cd8c1a5a1abe5c3e5140d4e9e05a860d274d5f26be484ff09f2290abe4c97b09e2260a757c97b1d5e25da9a5d2d72696238a4f5c49f0d6227aa79bc26f1e6d5f1e45b915328195f1633b96b6af8709cca0657c18a0a5ecabdfc0b5080a103c96b91cb27e95ef6358849d13d55eee1bc9420af73189c1cd839d01961092879c39b073e5edc1e490f308da3ef2bdbd11d08da3f62838c39b073a186c212505da22e11ac89447558eaa43a482e826520211d56838875520615ed61cf911708da3f42838c26104de41c2980c23d26013abe4a083c700360054492807500d63954233846d1cb139561cf8e5508e63ababd9c17d27595ec61ce971494ab13ec2718a54af5f0e747a95301a81a4c0499857adaf4e2bfab60c39b073a02cc05a96c0af5748b438c82ff0e9d5e9e1cd839f027e0504bd34ff381963fcabd4c2b32e315e9e50893ed147d5b065198ff313ed3ffe1758ffeaacb0d2c3598337066a074c0a596c10efd51fe333845ca7f717f4a9751a983c646a49fd9434a00351fcab24f7b9ef60bac7d34f7ba0023e2416a8f7aa0030b4c1769000898f1dfc2639764af4b14447a952c182d613dc1ba80a925815e8e20284b8af4313e40ef92a4af3f1e3c25286feaf3b13d42778c4aa7cf04fc1a193e6af3702ec3098e12acd30dfcb3457978cfa5e5abccc2e505ba4392bcbc4f119995e56bc38b06af271a442c346978a9a1a5a083c10723095de60a49778af23197c231578f811a023c2f7578d8ef21dbc37f578b8d0e1a342b45789a0561b24817550faa1e44aab97c79b2e5d5e1e632834517f15e1635886bd069d5e0e3ca94b4af033f5423a912eaeff096412a977d8bd60da2bbdc547056149fe93f8682aef31ac424a577789761442123c651056100261a98009048d539e2bf94e6aeeb4dbc29555b98c0213dca9751bb8f1a46ea926c1e52b7118ce39d91f30c65000e9268002aee72efc545806b15e1539635e94e4aee312ec335576d820212ecb4b9755090e1574bb651dd8b06477280cd01915515dbe8c8917529755db66ca81d6aed717a426083fcaed310642e4576786d25192bb2d6cd08c55d8e047841d07f15d8626095f0aebf130c0d0850caebb19142eb52cf801a003c96783c0aeb710641e057598c8a110ababc65f2eab12ec231575385b20bac1778f9a9f4f3e9c16b82e921153e9e7dc82d11f4d448e1639122aea30dfc33c8744a9a30d0ca68419b82d60de40cd566dacda463aba7c54d0aba1a72ba6c5910ffd52362ae8462a673149499c52ff8cca0b12455c785291922261f2871102ea4bfcba288ab0366222420a574b8516471aa69c48f0789036e2be94d281ab03540d980daae930e3c09f87eaae8f072c1b45745a5324dbc25c5743a2a6) (ReplayFast.packedGroup 6 0x24f44fe81dd014a1fa49b9896493cf104c4f349fdaf7227fc1c88a53130a05b428d839f127a077405280b30f6a04e44fe8a251fe214d47ad4a2587360e7c29a849293fb294c271839d221229341d08ff1093628ba4fac3eb073e0e743b48a2325ee294c4c2816d135a138c4e485290f16494c28688b1110625444ff9337147a27d449e8a4d014a11b448549f5935a0fac215893b874228ba1f5c39d073e5ebc885971507d6143497b8769133d0fae1ce910b2e2a5ebc26c876907d624ecbdc89f514425fdc4f98933081e36ba4fac9f50aa24f4438c87952faa46043a6493b87d618041ce910b2e2a27d43b480210abe10fc14d89d72fbe4d1a1f5c39d13ea4b6488597152f5e13644d6893b087e531c06780e3078e0f6c1f5877d0c1a26a21f5c39b073a0e7c51d8a5107ca43bc88391131d520e9422383ea92770e74885971513921e243b497b9144a1df431b8a2113fa236c9a396e923a608ec8fb893a944b5ee4307899093eb26b44e485630aa20e7434a89f50cee29124fad7af0ed20e741cf8a2525ee290a4bcc97909f627d44c34a4d873a0e7c88284051eb9069ebd581a6948f1dcc3a749f789de138c5284769935a1da44fb89c90cee158c2a88695073a29167ac9114948728d42854a278686582a50bc9172e065c1a4fdd3ed094e5c724fbc769139d27d626c97b314a927461c6878913a125e628084fd148d1da64fa89790ed2277c4e489bd0f160a6c960898c93eb1da41cf914f12d925e63b494cf09b24b5c0b4839f229e277c1c689c913ea260c492878b03ca4a6445e8979128214641cd839f248e5d24be849f58ed2533c26c92d7039a277c1a889c913ea1e2c52c907113ed27d61cf8769229e27d4a6784d925ae07340e1871713be148c1a889c907360e743ca8399067a48f449695dd084a1dfc4fb86a124a622d447c96270d9d27de49d80a5149927d63b494cf09b24b5c0e6816913be0e344e48a43126a5b043c597ad123527c63c485b922f5279e21a842f144e0e845194769946a1da24e8c60d2c011da63b4829f137a27243b48951053a26344c8892b1263079492680a726e124be21484ad2e39245e2238ba29113183430789f92f7227c23b4c88913920e6c1cf89e713ea5ee43b48a4514ae294c4ff893d122e14640ba80b303ca293c92693ed117a2864ba489648ed3279c4fa97b914b20e344e489fb0a361c444978a17148627f4bf8893b0ed2231c27180b322a62384453863725c210244e880d6925f05d4388851b2f7229641c689c907360e7426e852b117a22e449888c50c0e183c21289f7125e02b448b81e513e25d244a549318d461a944f89343126127ee5208a5113f624e42778a378c1e07946d7840f2a5d279e209843e91135fdc4fa89511112183430989fe911329644448a4114a2294c277958b116e238414d935913cd222651b84dd111128de1c689c9142e598c52149f594b20e344e48a33147628f451b8519122e136c38889f90a561a9445c88c50c1e25444fa57f788566012b74d7f700fe5ba2c02c4ad2e8d52c67ae846b1ee145be8b794b09d3f3a7c1e48ebab007029c98c57f787360e74bfb5293a52614ba4bcc0b5016625e4bdc8970b003183c306894b2f722562b37d66f014a0b7c485541d8f125072ac4c37b2b115ffe0ed81e112495cae0f2972aaffb183cae4555d8f3e357250bc39b073e1a8c3528a16a5ab222c42f83e52aba4b52933d7152215254e1ce839f12a528d61ce97152e39283e1bc926693f30e6c1cf8a0f27da28d2498c39b073e24c24f8c39b073e27c49f689f8aff70d941b381c30ed60e62b30d66111655fe64a8894aa5374a6c47257f781821092bfac0ad2d815fce8fb823b04f55fc6306860f14765ee44fe50d7880a435a7a7cf4f081e441abf7c0a51b5d5f8e35986faa13342642028f26af6b073c3bf44cf84e2403a258c4b108e65ed2258c39d073e3f0c7e38fd10962119c26757e18d660cd2beec17b06c95f2686483c921c1116628e851b08b14eb6005887f07dd133e1ce839f1482533c9d697b3099e291c0e1876b0a7e5f2203bc92d01c624b400d801500ed595e2b185510d3a5f728b1c2eb05d23f5a885d16322154426b2b9108a0f341e416c90c0ac5f1e1cb1751638806458ab8ed71d2e8f038c496571da47a24b2b2bc401081a3d428b1c40f1ea124b649685510ab20e6cb2b91631d395a06159833506661dccba34f019e0209cc81e5657925a269280ec39d073e11ac8814a5b8ee61dac37d49ef8f1e5a024f6c5151ea524b61cd83e100360084322892d0a42109c21a8951019a07c43d0971d2f7a5bd44f789a91256264428f80b513da0e441cc89b3004a006c1a6834b132a251c0a8899b03c205040eb8169278e0b5c85d49ef8aa20054be7821e93db0e7480e8403205927a6b2b8398925b0e6c1f08645138624b44de49d183c2258a496c39b07c216c432297e3125a1e344e8969f0a66078c14d892293a31e341cd83e10b621914bf1892d116e454c47086390c6a181c307860d13a210ac14a89f493a30e6c1ce843f2f72109449780ad03ca25be20780d6925b25442a8855f13da158c2ac839d13a2183c496843513d23d4c3c684d914b524b64e885510abe27b42b18559073a24b47a9910b2e5a17f44f489ef084e1424bf0896eafcf2544150566b8b3659aabf1c25f0736))))) (q (q (q (ReplayFast.packedGroup 6 0x5d1cbf34021928e08e4056802103c601dc09f814111125a5203bc1e3015a563c45a87e312e9008601089bc80eb02b402783a30f1a566c98481390282284c1a58228804b1e349814021874625641d197bd058e013c012801b002a01dc099839d00ea14d41cf8021088212c449a97a700d64f0cbfa81e1260d0e7e03b83a3073a14d4bde84312f8224aa1cec42f002a009416383a3047201dc09997bd015a0e6c1ce8535127200841d08a411466555451f40218aa208e412f855f002a0b1c8ac8563004a00841ce839f25ee533c161825b0d3a3dec92b4939815a08e400a8025058e04cc1ce89551452046430096ce926f079498e492d8f1a506211cca35047124ae00a8025058e04cc02783a3073e28ac4aa8a29145a04642238fab1f921bb43f2c4711f9d12c608c84b10fca01ac49b844712711f962338e5889630e6c1cf8e5507963eea220c3a30ac615442af8559073e256c4ae8961088e259472a86f50dda0f3c6f04431874612842188015004a0b1c09997bd009e0e7c515895514520504bff81131b7205845168a1d0fc2277c2588371239a18ec5184239937a08e44a980ad0f1a013c4a389b3135a050408c941884732694056862b078e08e422097b9125a24ac056878d009e5a7c0f288b722a61f9406c80b3129524b61e389788fcb0794035920d261508e614d898c815b25ec11c89c313360a7c495892d134a251c027813f278607843f2915301b246f40569071135124b64e1829f247a24b24bdc06512f624b6496897d8746128411c804f128e266c4d689bd027e078c27795b3023204544ca96af12d925ee4d283a1135925e64bb894684730e8c1a5823892ef2694035892a92eb013c0b08119135925ce74383c91d1925c61e583cf21712596027839b073e42d41e58e88922f1aac48b495989425c72027c947009e0cf4b9e83a2809f48f4027495393d60e8a027c04f125924f63c79682809f0cf4027823987461e6c4a88238927707141cc404f867a0e8c4a896f7009e24ec1d184a1093e5ffc4cf892b136626b44de899b132225b428e80b302d613ccba4951e927724ec010804f0abe254412e801b002a01d41cd82a1133e24ac4d28991131a01ac11e8e730792191473b493b92a20cf4499c29d125626944c889c303c201ac05980d922a622dcb4f881b1379249672f94d491530f3c83244b182ea05ac51689772f82129223ec5fd0ef9013e19e83a312a21e6c1cc81ed08fa013c49580b3132111f61d1879b04730e640e2926f0451013e19e895112660e8c3cd8d5d009e206c4bd97cb142204fc4de839f073a4bdc4e7962f136d08a63598338809f0cf449983a30f3625441cf839d25ee1b04012801b0ab200541cd812f12760b1c40d83991152143c0e284b108fa04547e48fbd08d6447c37497b721e615c42c797a904723e3c02785bf282a232c7c2915d05fa3e84114447d804a00540978933073e0e7497b881b0a1e12c41d1879b073207b40ec8951130e25c44bf898308622494988849f116a22c44be889d23a6111c0a0847d0eca1aac2cc897504465a0249dc025002a04bc19e8933073e0e7497b85630aa20e6c34e893b27da24f408c8953130e25fc4be867d088e3f3a4a9c025002a04bcb2b85630aa21a744e79493275124f65068973140e28144f1881b141124ee2b1833d1266154434e8025002a04bc4a8801b0ab20e7c16082391f1624ec18b8f9c9277158c012833d1266154434e8015025e0e7c50d8975140219f41bf90dc92670e8c3cd89510ac6009438c8399038607141b4971d24de1d3436c868f2a891da628d8768915322a426d84f312fd22a64c184e714a11da608a961c8863009400a812f1d5d0fae223847d036e4a9a1d2c6a5144d0e8e4d683eb0aa2158c1d1869b07490e8e4d683eb07460e961ce839f1e9e0e742358a4487470fac1ce839f1e9e26b41f5839d08da0e8c7e2840f1da50e8e4d683a507460fac3b48551073a4f3c183843121aa425c8108ce504da3d5a218c3eb073a103c2188f371dd110c620782c707d61da41ce88a901e6195c21882b1201a20dc402952491530e7478d4431881e26b41d283a307d61da41ce8ce51dd10fae51a89ad07d613644fb94cf12f10fae1f589ad0ed227241ce839f115212bc97b8a210f1614ac45b91530862287c1d08405143a10dca06893288630fac21897b90ed2272449989f312620a744eb492f8f2252d2454c3eb0ed224bc454895907ca254a454c9c907d624bc49d89ad115224f41f2955f13f124f61cd839f13f6285249dca5107ca28ea454c9c906861a944d6878b0a56575c45a88f908ea1b3a1f5c9c9135a0fac4548a5914ae0e7c1ce876914464bdc49d8ff114a6138c49e493b87d60e7c49d8a4f1152295c52c89ad073a1da451192f714a6138c4e4893d8a5622d447c839b073e4fb450c86a512ca04fc1a195e10d9d24ee1f588a914ae27243df896491530fac4548a3d135a109c49d48a991520fac1cf839d0ed2288c97b8a53135a158c2a883e5127a3fc44f38ba7203a1a54886493d935a0fac1cf839d0ed2288c97b8a5309c6441429a9102915326b41f5839f073a1da451192f714a6138c4e4898502da27d452b893d147a0f94b8e89e71fe2293c25a88a9113a501c4b249e7893624ea49ec3eb13ea295c1cf839d0ed2288c97b8a53130a05b44d684e313ce) (ReplayFast.packedGroup 6 0x69ebea833d03d21e54393818917e61104b808b01180e314c09f86a5034e313c0f1878b13a23144ac793d72832256c45a88b100560bd418188f9114a4f4493589c907461b3c60c8c4d0b6e05d4388942f096d27460f49701034e313c629829f053a0a6454d8bc512622f720d3cb0103d25c043ca8ba7111a2a6c8df81a703c2313462889c7053210b43e48bdd2bc630da446c4350951069e28487950882301c0f4970118a61a94580813f071e2a6c8df81e113e231346148427188230dc27180b507ca18344e8888d183205a40d340c98192009a4e6c795237e31344e680a7178a0a741498c5126862f724e6c4dd02ea1c440f280d7139a1f248a98bc5109222dc1b793131aca2f7414c8c50939f0dbc98949cd853a0a6c1498c51153636bc5ee49c989b213743a787171899271e14e8299178a600c5ee49c383ca59c23e3c78f0f8d270632f957f245926f60b681df2e8926ee0f2929e892312448d586b505810ec6a4183b08ab7156c2d185a100c6009a4dbc7170e9926d6274860d25a926ce0ef95b893631de43b786f8935b0b7410548e789ea4fea43ac1e100d6239cafb45c390ea59aa2e0d42d017115062e185410b8116962d295e6935345d4a6c47458e8a245a00ac0152f151c6e00a871a934f0054b8b49a5802a4d724d1c0152d1d267e00a96ac933b0054aca499b802a5aca4ccc0152d69265600a92fc93230054adb45c5802a17120b3c01502cd263e00a96448c470054311436d802a0db205ec0150179263600a93f88c4b00543124987802a4e3a4c2c01524b1260e00a91e892ff00548e44147802a051a4bec01522a1009e00a80268ad300542b4497b89d218342fe87850e0e4b54488873a88cb199c25e846492f30f5c2e94201840207f41a497e092ef13e4a80497581da19443fd494b83be252a4b7c78526d115461bb855092db1e6cab245a98b52534a06dc6672e5100ce01980da92d700fc10e40c3802a09f400f80c292cf0e3caa149658f0656a24b1c1e3282d1d061bc874092c3077c931494b8f0e4e224a3c1db2bf125060ef93fe926b1e1cae3493383c6565a495c1f9262918ee0ed863a92530dfcb0a48c983b62ae2450c78717090bce1a282f2908f1e0cab947c187024a822b0c78b1141154e0bb9652804707fc2a9802303f6495a2a9d7211315008eb9087c10ac2154c10081ff1266497c4ea89470046079c00f85650ab61f4c26c850713c22794aef89dd08560e844ec47c1908e07ec30087c104c2099c779484793820a7c01147d3835244fc7a94023925224cc4a397d5067a008c3c891bf053a252c00f83910166262c4da823d06de146c0ba8993088225144cc81e1027e07043da882f0fbe4cc49ab89a70852268a011c02312950d5e053860123c1008e49989470f2a46fc1ab8441004627044cc801f0c1e0e4449489c7136a251405987890d4a258c0ba871103c254e21abc9c11252251c49997d50f2a46fc4c987d30d820d3c3c4801f0166183c1c8820103fa53941ab894503c226d44d881750e2225023e9c94712661e548df8935003e02cc49989472faa0cf41c882a50fa6211c4e389b502ea4d0c9e389bb125626c2423c1e112891f4e00f860f07221e24352896112c61f4c46481b1108e386a4b1c51b1369258638889b48fa71a943c4801f0166183c1c888c911821f4c4aec8db12de330a49bc78d126d256ea9b895986860e7c45a495587b62e9a4a3c96b12965c844c58947003d24d64e389351331254e3c99320928f08f44a3495183be47ba4a6c717101d252e10081ff1266497c4ce47c183f607fc3e08ff6928f07fc1ba80a91e112506351814123c50d5e28e851b1491090e1ab824306b1000632b800119c924d610081fd126924e60f4935492675c84499493586965f82499c98b139a07ec0ff893324ad0c663c385328487090c18c4933840207fc4c5838106ee2674bee896a803f263c14b801e80475abc0114825a9ca129a011c20103f60d340118308803f263c412801f274d24ae24e8ba691d323a47614923a6ea23f200fc01f131d23ee0e88290803f1584412801f11130fec93348258196189cb144745ae0623ea3a1c6ab142d18861f2934a8ac71c5c3a74335866a0ccc3b6893a8abf1e142ff873c8ab319142e845518f0a5f6a273c621052112c63a287570e8511061a38d5c88631dcc3b697d906d10e8e3c594f4873f1a9409f87e3108623e40b094350d9e0424a02439d82ea1c441ac8277104a213a1cdc6d90dca1dfa056c5910ae616fa03cc7790ede1bda03bc6af0b5d01d600a871d0e421712027c4e709fe13cc68d402189ae134438b851480370f2c1e48e96802b005400d829b002b00544c6401b92a200844ca83a300360d344998946803725f4b8e4015804202b402783a3073a01dc3c6801512a626544d989ad2d5e050494a896c802b00841d18015069a265200ac39d00ee078c056958f116e23844a8801512ee18ac12f96c92fa5005612f9271004202b4315804f07461b0400d85510ab200541cd839f00ea174c03c8e871cc65054746407592a249bc1ce807712a601d21cfc39d00ee02b43c68021009e0e8c1a6834b2b36280203bc9bd2f6201da1cec077073a5ec44b1439d80422534056980107460e74491834d2d5e5b244a0896703be5fb21cec0ad2e565fe211cc57b074d01de12f80ad0c56)) (q (ReplayFast.packedGroup 6 0x3bc0fb8081021a4afc47949158b6a056c2078e2e8b831ddc0e7808306d6228c6bf8221858e16142e040838442228c2da8a23058e07240e781a5135e35dc41d80830b0a09e410d408384760b1c48a8d7f0106289c6a24083831e16d4511810d0062020c70e80ef249223cc43189690f4526be16382790261088645185b514460b1c6fb8d891c0603bc33089af14423584a868df5010616d45118d891146380c0ad8d35005619841638d77024201c408681f50f62204c9e283150582004413c82209443228c7018585058e1ddc0e7836b0b81228e2da8a230a4a148c51094eb114620ec1768d610a4614942da8a23144253ac451883b05da103c7004a2784f246c2510c4a31b9e0bb46c248a3858e160c2da821f001a28ac09892bd144628b445182ed1bee34d46b08df1144203bc237857b009a0e9c431971104f236f2451c5b5144635242078d908b6b16d416388a31bda379417582ed1b32361c948883a942b007412d48a38b6a128c6e481d30ef6289c09082230672205445185b50946372433082c70ef6074c513812104460ce41608011057e161450a9158944f16d40ea81d30392073c5038dea942b1ddc0e78d24894716d41638a2705aa0b4c1688a31094628546c34a319b2636945189280894728fc37584a3147e160437582a303a61dec6d08131069e0cec14e9250947f20ec51ecda31a99289e2da8a2705b6379470194611bf5289e1518a26946337b48ee8da4944f16d46f28d891462289c6cd91dd107528c65188a339b463582518c5b51bca0b1c2acc6eb0b024ddc2ab85588b6b16d451991db14620b341648d8894630b1c2da8a310b06087c0088a330eee073c10d827906d602e48ed8dcf05be3612519c5b5058e28c451982e705c24a446c44a3b801a471a519c5b514620b1c9488d9305be380a518c5b510760b9c16f8a310242380a518c5b510760b7c1738e030b6a20ec16682df058e088c19e8dcf0b0a1dec0e983390eee073c33082c1057e0044a1f45b5946628c40908a070b6a3682518c33d1462228a51ac5812a1128c619e877b03a6088c19c8a31146728cc6d282e11b3528ce17282dd1c0528c619e8815198e365c1648d9a945f0b6c7c84a2d807200bc69648a3945a228c6c382dd1b1128b66cc8d8105be366a515c5250a4e16841e24a2981c653c250bc1d503a607240e78a16944f54c470182d11bc528962d185d294474774940400186a60002510cd35079637c2001c0390005287e292852707ae5bfa50ec64f0ca2367ca858d9694370b6cb2e4a198b722dda50bcdeb1a7a05746c64a15a3b63662509c00d2dc128463c68636941b02d430685ff23c12826324864f0ca248cc6eb4a078dd2128e1ed84a2940b1bd425347f78fee4c4a500c14128310436025804d021927fe205840d1af527f6231865f0e261d3a42fc00d0a960f02406c6ab275627ec23f8657101a53621f5c91110be243444e83ea93f71aac5d149f9868e10c4b1b83370ed624ea4fbc79b12765c624fac34d2d9127ce00791d093d7129c87149e78d221a242b449e5a6be46aa4f0c0fb05fe04ca4efc6510aea1cd42f0868311d6205c418800893bb45bca1c44918afe00ec235927e829312440a4849293b3061439194e306d2081c0d692f693ab028c8d649d18c1e239a4e7c7850bfa330a4e6c78d0c71272605989ba935f1bac9bb495591625a7a427c4f72fdd1ee635183452aa50e8e09f81410b850e768e696bc86af160434e42ab80be381a154c5cb0b8e15a2120c0a5238108fe0c28723276a11841b44207812a17b412c42058f1e46fa0d9c6f907b612920d3c3a3189a1ee40d98bdd2faa0cf40d383a3189a272433789cd0212275460c89d113ae301cb1d89cf174d06cebea833d034e0e8c62689c90cde273408489d5183227444eb8c072c76314ca9391db03662a6c42782c7135e0a4c14c8bc518a20d5c30080a7189e0e745d3823f04823104aa484a909c625541e890852022439c8658e9505560aa410382050b66013490749d7acf646d24eac84f2e7d27464e483a3189a069cbea836f178a0a4c5ee8357189e2e9c37689cf8952109c6208c3709c6577a4e6c84f035527264278752938f405c16d8ffc836706cc427c3a3189a14243dcc357189d06ce14f8c51052e2f74307829b178a0e8c62681a72faa5cfc60c81750e220dbc11e8359109a213c3f1882d050206cc0de87b9021206aa3dcc33d02c22c021d1c1e90f2a05f48a7850726a50d5e1ab81e316010d5e26e83570f9a22d48f78c51053e271c54d4357834e5f5419e87e306ae1e2c629834b1602301c620813f2a310d5e42187e309ba069cbea833d135e4a6445888b7114a0d5c8a988e107461ee454d89c718a227245ee8293178a029c300915701ae54bc31a81b9008e02bc017860b0c1215c41e784b7089e1ef4431806f2a320e9a4e4c9af26864cb40a18c188f730a7c14d829718a22f149ad8bdc8747069cbea833d0eae1d7c3888c1927a20a8c18d8c072c76314c58081e32bea31021abc84923a606f40d883a318321c649a3823b0f721d5c3b0828117ba574c14c8297178a31441ab8a9a8f7321240de83a318324d1c11d817b036e06c409c88a523a613740f484b907ca30dc2938dc103ae2a6c0658bdd0f720a04628875b2fca271a1d1c1a702ea1c444e68a9b05360a5c5e289cf17b9) (q (ReplayFast.packedGroup 6 0x1d408e4a4984de290e1368f6894833b9c80d826b1fd928fe0bf8026891f123c9c34a3da7724efa4fcd4e30cd5271e7d389c71efd0ace15989f894671e4c281853e946319dc27f84b0945f1e0c3af872b0d9927ae06182908f8b0a14103405d80ba016408647bd879e539a037cfb71d32433c03787bd0f8a1e94468943908f228bc2c78e99079a4864360962513d528be74c806f0f8a21b423983e680df01341e6815d005601ba516c35d021928ae376854b0d35289e9f18460944700fca244a218af64a3a157c2db055d287e23a886123fe08e250ec01d02651f9650e84670fc92876b458fdc942f02440864a098d6656ba05fc70906f202fa503c1e9251128164ff8c970bfa326a4ffc6010c0633e24d6c3fb07f217a4269465d8d62127c37f465b87aa0f7424b45cfad4e39a2155c6950556196c32e857e8557173c34a4007800e0aaa4c3c0072715169600385a48737001c1cd4983800e5b4a263c007098d2456003976491db001cac348a3800e45e241dc0072781201e00392fe8eff001cbb6477b800e5a5a3bbc0071ba91dc600396cc8e03001cb614665800e532a2dac007231515fe00392008afb001c3804527800e1992292c00727a9040600381008a47001c4c34521800e4d42251c007266512460039226886f001c4764221800e48c2101c00723c9075e003898283a7001c8be41c9800e46ca0d9c00722ed04860039148823b001c3bf410d800e075a041c00705560f02038c799093a5b8a003c2032a5a001a019c5570a9e174a003c0071a7a48dc0e4800700e200cc36080830dd235dc0908d350ae602b46a188d104de20244d640838d82072400380831a8a0434a79950b1a5a2824b52410d800e35140e48d3b0946193c2da400780661484003810d067a1dc4292877b036648da003c033067a0434038808313fe35cc29085230a16143471181d3031215f41108a171b1a506c003811c84431c9c04194f31c2e193c248410d821a080e710840f1add04360388a07021a35da0e4c5210a4a0f1c25281d280e308846d082211a5e00cc91b807102ba1b0404184371aee287c3748d9d1b4a0f2c50e96a480e348dc36082211a5e020c6c0820300e235dc50f86e91b3a369450e846b079659fa038c2210b62042451e4033844201c46a68d2f0066072404185270d821bd43768d771b4636941e78a1d08ea59fa293d237006501c63bb802d0066072404185271aee01c491b857f2a7d1dde3bb810914411dde69580330392149c6d1457f878e1b049944437810615c41e7924f1b3e53dca858da50966365a086c57f010604341e791a3019e10da293c6f5246d00ce0e481d31a7a08846d085210a4e00cc21b8e271aed10de2bf80830a42149c03893fd10061ea4a3a843e839f200c3d494888067073c21b80cf03a634f41108da1005a020c29285270afe5ac46d9924307c2168c8e18e231ade00cc403886b280211ac23a8e1729e63632019c0331bf5073e0e98d3d044236842908527039e020c290852700e204349fe85732346200c06787a91b4e16f20e9cd3d03a60f3c6bb41d3878e074a2dac2211a5e00ec2da4567850a09ea187c54f0ba1080e6cf94f31b010756016932883a71484293945a839f516c6bb41c983aa074c0e481cf04060f1ca9f8dea840707240e985670106075429281cf0a4637ac1018a071bda48dc360830e840735dc10195508acf08846cc8d3303aa074c29085250392073c6f584a71b0e53cc6f4802d01061b042b386e9143e37b46f3864f07965b122b3c02d010635dc03883cf265112ce2bd8a2e894735142358d3a861f5a94324864f08ba37a2110c30f2a8d080e101807129ee148429280390ae2128c69d8d3d08da129425383c70441128e01c80710a42149408683cf0946129c3609219119e1f0c435806f11e605742368de8894707540e981c9039e37ac70b94812c710c3e2518a23061e34ac2028d39122a148c29384b30a8a003c2ae83fe861f128c451883b1aee288c04181c9039e0c3c502830329ee35ac0d285671bed0c3e01c808313fe35cc3bb87710a42149429180ef08da23cc43684a70fba1bb40928189061d28864ff8d8b1ae5128e45187710ef6288437b83030b0a086c14d829d094528860e988a30eee073c3bd8a050606161409084b3069e086c11180111a620cea502ca23122926be1ed85d6922b07240e781a5122925a62bd83cb145d228e45181c91446073c0d28303122b27fc6b987770ee21484291830e9147160c51189ff1ae61ddc3b885210392073c2918131034a228c375830e914707240e781a513fe35cc3bb87710a42148c187829d0ba217062ab869a8b6b020c8e28d4489471484293843e84431b049c983a68107128c11085b5010617046d194611add170611085b50a42149417494ed1bf5020e11080830b6a148429294ed1b41128e11085810b6a1bac251918128c2376a110c0830442369470182e91c4616d491b8d7f0dea368a110c5b50a42149411085c1140a37ea2e0c0831b360bbc519422181060bac1768a3d01060bac2da85210a4a28146d040838946228c04194f72a16378a041c083094634da041c8a3058e1ddc0e785230a4e020c1b582210b06087c0078011058602e42ae8d7f07fe101470a42218eee073c041836b1146170441d8031122a35dc2da8a23044238746e38d452492) (ReplayFast.packedGroup 6 0x46f6307930ca03f2f0c5e78af1179a2eecb108b5e943328645ba494b96ea319c62f894b183d1d060ed811509fe1d0235bc6b710cd3bbe8c2866b13c93ba600892388b7715c42dd83a688033ba420084051ddd3ba6774840d203d46d60e281a49a730f2469c40758f2e01d24dec4e11379277e16a89de87d713941f551b383c654628bdc78322f5269e01189a6a2f3076c8bc51ad8c02546a702c4f71c09287e01c8a1e933f268c4cf4a1b88ea286a6fac7891be9468e3c5925293ef0d2c4fb4fc98cd23f222d4c05f0b51467e2d5811ca31714749d2476983b61da28c0c1db273945f627b966ea2f70d0cb0f40e9871e03a28bcc141233d258e3c58962a2ef1e0cba8516f86e64eca8a8c6bd2acd2636b03898c931f008c4c751499c0a13ec5d8511fa7b238145d0511585d20bac7d942bb819a04320bfc17f0575443619b9607028d44162aa8995802e471a433d6071329181643386048577008c15d836aa207008c05e4e8f881e3a3a702c4fd0a02344a16bce051f6a403c16b9082a1ff1d4c879c9b70a1943565fb8c6306fe2dca15dc24f05760da2856c4f5215926764ce90449d533aa4865ce3f08063922754c40f080a3aa285cc09104b942d60808914a15b1e1c95195e8a0e31e1cb30929881c32bc45e68bc9108a2eea06ec0e101ba04326cecd9d0239252e1bc894a9d0f08cc7438230a0cf024c1fc50659fe2328282fc52504b5415e38b811ca0ab13d4590502b83b64bd2810c1290256009a80ec67b1785405608c8bc2a01b185c30c89e71361383e1108232877b383c1de4ffda9ca4d7c9f643bda6be50441de4ff78f2e18f436f80749feb130428549e593ca53927f8c4ef27413fb66198c2d09f22da27eec1cb012e051a7e7c9a511d93f261b0810305893efe6b5810c9f7b118c9f64fbba5d20c427d5cafb186630045f68c2d184e04fca894fa7824204ba7c8cf911f4313dc2778b6c9f23315c2758b729f1f19dc6134ec780723b1a7c5c6b90b5d0ee635c83b8802b008c00a874c84cb3fd41378ff504ca417a5d6c4db1759202e2c8880b29653d6e82a900304ca42c27acc00d002e4df410e4f578a961554b19821c9e27495c789826704da3fda524ceed14923cea51dc21b22c2152c51d4f079e0e09a47944f4f8a96155c34a4f499d8a11ac7584f378656054278dd05704c242c2788c5eb04ad39c6738826b1c75290e8718a4320593c2e1368f309de709bc1388f289dab103ca474ed3a1c6103c79d4eaf9dc240525c2c2551ad620ea003c007170a0432750d4a5259e087274bc27304d23a241e78e349d233a641e790ea9d1309cc1348f109d0f152ca3e4e779cee09cc13390569cef42c413590549ce736e4454826b1a75398e28689b70a29397e10d91611cb3153400783fa9cab0fdca2283f89ca736e469d8273003538f65fe8b0b068a31a2516c14f145a463a717ce671a7609c46dc4e2780c62692711c7010a4e0c42710c6b102a138760f08a849c2f0d0c5484e1594fa01ac5b44e07954601ac6184e038d6e0cea390c09104b51c76390871d055138062da91c29bf730743848c629bef1e243694df58f161e0c68f4df19d060f2c8494ded8e021a6a6f5d26d15fd37a63bc876f0df5041e083918e9b3f1684b6b41c9823a07246cf45ef8ee617bc35b4de795220cfc5304d6b802e35aa6f2c7712451378e0f1921a810716940414de1a26a10347bb4ddb9ece1b247b54a098f3628226ebc00707853756380869b0a961afa6e7c05d04613726a3482c09b8f1adc08e4dbd8692279c37c4db99c7a0f3c7a44db39d6e0f3c8954da78f1e1992699d161043600346994da5844208da6d1c329023905260d681488fcb11cc3f24da18fca11d488f4d9f8e3a15a26ced3390d7215a26cdc55d04b536668f684a487730ee42d74d9783c65e5a4e1c1e513861d7ca144d93802a26c2697cd2f1d6d36469088e4288b71c6c22d4d8d9fbe0f3c72e4d8b88da11d47b14d898ee2361e08092289b0b3b7c2358ed49a2f10147e24d119dba100c7694ba59a22345c27c8ba4975f2ed42788bae9b0316941e04d7f9afe396c1e58fbe9aff0f3c1e48e528d6f1aec35b85689af7096c2ae82c49aef17a408e4d73a50e54d2373c6db0dce04726b7ce69079e40aa6b5c01d02a13586293869e9a9b1b84379811c9a9339241e78f729833306479f4d45804625fc3e3448f80be123a6a1d0ad21c21b248724d3d883247525a9cb53024934ee87f83cf07923a8269cc02f0ae24892454cd39115239ca69cc3c9079639da037c06f216131364cd86f8950302a40538a808037006c6264d37ac6a3d9a3a7c74f0ee616bc4bf493d8f8e1dcc49e4d3582ba3a62699c54b046d34c62d597ea94df29bc79f4d2f82ba3f52696ce9302ba3ed2037c06f21d534ae010850c89db05742764d258f1e1d3267cc7730ed61be2672c57d235e142a663c479094d313686683cf1d2130de85982ef1f5130661e78e3a85770aec2b44ba38e0215a25c2c48b077d2ae6173901694df1b247a14a5994b229bc533811b14bd29be08a811914fd29665378abd02262a0a1ffc71b07fd295e30993ba94ab024c0864a5381fe0542528c97d0925293e17790e49483149c16042639482293c7a5826320cd293e13282711e150ffe2f483fe8997132cbda436386c6096a26ac71b09a929361b1825c80eb)))) (q (q (ReplayFast.packedGroup 6 0x173e19f8c110c0624d2165c2270dfa4e0403682cb17ee2fe44a28af50dfa28d45fe97d517e22d8c03e81150b9e3ed41378d2e946b17fc4c983812dee2d8a4c9c1e30cde33342788bf0928b1bf49c086c1078e42f4745900503aa012c2c7903b216e0c5eb9787ba8597089c37e938124125e3418b82cb2faa01f43e08aff15ae0dec08d8fb48f83369cbea807d067e173cb1182dd1f690b2e18b82270dfa19bcb9793090df60b2c5838b0b06fa1f046f3969f03ca4d4a165d38105951bee582833f26a10c5e11386fd2702401418b97d500fa465a18bd2f5217d089e03685b10b9617342e386fb146a089c5fb899315ea2fe40f189450dae0c5c0eb8b4d8c0e4b9218bc5cd128a2bd42e68bf917fa17fc6978993062e2d34703431782622fa440a90a3062e412c41482851df9251652d879b0e9a2fe457a8bfd0bfe34bc450d6f700f9089e51a806d0b8e17342e581310b6239a436b82272faa01f44508945160a2c1c56b8aff03ae540c4c88afc9143173c16e82e31f69089e03686fb146a39a4337879b0b9a228436b85cb0b9a171c09882cb2c0e089c5a6c6d72c0e172c2e68b4c85974c248168d2f059620548514fad86fa17fc8714e698262400a51ac6fb026246524c5c2892c7925b694d863491432c145838b0b0bfe228498a46fb80da171c2e685cb0b62262c5dc8bc915e22f2c0f18e6926161e6c35986fb20f21e6c35986fb0cde2ee45e78fad146a25b27d6c98b0b8e172c381871d0e362ef45e383732c1139a65e48af100da17345e58bb91316171c2e581310b62401473486d71f5a41e6bea81d713222f0c5af950317813eb65e789292dee2d7a734cbb914b637a4860907905de3eb407d879b0cca2902703c5c70b96089a5a6c77512da198431287c3ae7a0a821abd2dd00325c9a113c6e30dae0d5a036c06d0f8601b45dc919326165cbc098973d26b901b689c84d91cd201b45fd8bf717da2bd43c581e3253222dc8a98227053e4532113caf517ee078c5f68bfb0bae2fe49378eb52b9201ac3079355151d01b6734806d227213648c99333044e0a7c7038b09160a29843c5940b116622dc46c91532b7638f4bea8ad706f6028c5a681b91dd5089e7349193264201b42eb822716122c1c2dc912d05ca0b9cbc496a91fa5089e73485d700da464c9999321068a381c931822722c2086c14b8e9d001a152cb8d83c2844f464c801806d9cd244e426c822717f62fdc5f68af503c6464c297806d116e0a7c8a9914d951e0a64035914d17a1089e7349243044e464a921d321232539a689c8e6914b61bf42d8924317ee4d2c3228bf8a6971364b4485ff1a4a2ff298acd5d15ad490e73486fd0262400c8c94e69a702133a629d31517d91f0e8d3934b1d1519b65e88bfb17ee24c4547422780da0a641138b09160a0a7c530893115e5089e14f93811c0e39a2036c66f00da2fec5fb8af524de2fe43c581e32a6a572445a87652ae901b6337806d044e2c245828b07068216e4b468af726d22982113c66f068a5e1c9318c610d7a4f8c8d58107231e078c33680b92b1e22cc45b88d911c2157c9218e3c80db01b45848b05160e2c042dc968d283a298414b8af280db0d14bc38c6118a6078c3c681412b1e22cc45b88d911c2157c71e87952faa2ddc0898d732e76381a025c02d015a012c2c888cb119e45743e182272e5601b21abc1d70e020d5a9b4c2972e35157e1be855f1b594d76bb98e68a6b717fc31a4e699cd20b747495355852e2f423e0c29f160e1f04b7b8ad6a6a722ccb4388d90abf1d842af5351ae5e302a9a5d773179a2efc14f8b7b0bae42f299cc60f2d0d381e1a28e06a6673ae417282e71cd25aa472b5321a52a30c298acafb067e3002989c79b0cca4c365dc930b95e20cfc5dd5309a6120cfca015309981a17fc6085003af32403c170902e986f30dc80152ff81fe0b0a97ecf29200609c485852f58c0250f293cc4f50ef92eb693c81aa809f013c2788baca5d31c741b352e1a2164b5e8b6827a949309b47b94a43ad3643aa267ca43099e2922952c3772549145e2b985910a2d4b5601e81a30342261a267c273099d3dee37b877105513c4e7708f12938f3dec4e352cf82da12d28dac1cb23694b060f189d0a57f1c6c26945ef8ef217ba951cbfb17d20d0c57a52a1ae4a129a946c03925194a7e1dc897e9b43048409947e58fca3682947cb05251e2b5a94acbed068a2bea947caf515f214c45854d119a22345e2078d16a50f163c3288d1ca50335dc1fb527f899642d20c0c147030204340bb8510a4e3592c07fc10301fe0432937cbfb2c9a2fb2935cd7707f9498e19f8c0ea34f2f348d38af08bcb17942f482032e3d49663c786f8a49300fc93292cd0b0a1bf282bc79520ad35de2f28d76a4871c643ca811c82c7044c0b1523d8976117a4b2c8f911b2259291cc1e7251136963328da4a46f008c0eb52338bd6179c3735039a2da5c5277ccef9081e40e23ccc7992b8548c6b788e46a44f59041fd83f90e3e1b9a7b2cf65031e3f42912d22924d9486eb20976b0239484628381aa897f12fc231520d86ba521c1625201894e463cbb893eca3ff30cc6098c2d017e2da28f4c5550a9a174a8f2cfd308ea44b2763c0351d8d47460bd90b8a3931dcc3b586f6a38b391cb789464a3871a9409f957ca383063c50f430f8aae0c3a88dc4672235) (ReplayFast.packedGroup 6 0x38281dd50721e5402624294c08f7f10a4323863f22da0a643df83991aba070c7a985152076095c2f59009086d40ee2be87192013129c286848509ad0bee02082faa00b153c8ac4f9985aa0bb47cc50038ee616ba4c9ce71132524c61a18e17181624c45e94fe983ba29d27c9c1e503be297a365c8f50d953d6e5bb8375184139c61c0837716cd33a61ba8ce89a6b02b47388d34971b0e041bb8b8c9ce302b40ae8e709e37180c38490ac9e170e045b1499397ce308c5528c3f2602318a494c92916bd1f063e089931eb51efe14e87be9de7005cbb54ee38ee21172697c7012dd534b6872846b21b1093e1278568844f089c95146058aee18141d349ef979617f45e749cd8152029c54147258bd61c924a3d6211861242607f82c08dff206c002448fabe2442a056cf931da209ac7db406d891e1092002c06d015a00143df8bc90dfe2f0c578972f2d5e2eec5af813f128e5cf4bb946ff95e21bf45e181e30d1e2f3c98888b5113a5cbc3cd8bbb0dfe197409f86a1178a580c23f47bf87620014056806d17922bc45e58bcd0a321e343df8bbf0b7254d485e8eb511625484bb982b32d920a5c5de8bcf176e5c6c307960f17891efe0568bc915e2078c1d88bcb0f1a146403691932a420acc5de87bf2d920a5c5e78bb72e36183c5e286a3197e4d8a46ac6271fe6032cb0d47bf815a2f241d88bcb15165a7c45a889d15e200141f083a9257210fc1db8bc487630a7c036800507621bf434780ad05325abc5e48a8b179e2edc5af80b3279515ae5e48a8b16be2f3c5de92ed277d10c6059929c87631e7c6ae8299053e02b45e48af1151656b45e68bb716be02cc070c29f151654dc45b80a525e5001600286450bae0ec4056806d177e2f2c885841901c206ba1d8d45b000b16c4056806d000a17345e48af117961e340f18533116e238431a80e18bfa0c5c5e7400581c20f1c2d880ad00da10c451a864524a215ac5e6898917922bc45e28bcb2a6e1e2c3df81e302821a8c45a88b726f623e447086cb139a193c306860b0c12183c45f83b122b6001402682451ce910c607080ad0b6201b45e68bc915e22f140f186452e3e2f2c1e9958f29f622dca9088e105662734303860d0c1e2f045db8ff3243e2422070c0e100da1ac44f780ad0b9a16c45e48af117962f3c0f1958f116e23842fe863481c302b4218822307a646ac07047c3a4fe0432218c5b1015a4f8c5e68bc915e22eec3c581e32a4253a4a7a411f8b6a15a2056c06d1dc6047c21880ad0f863bcc13e8f0a815b047c218806d11aa133c18b97131a5a438c7b48d2f1faa063c0564d2d9a5a500a77ec0a9014e29f208fc06d1dc6047c77e8f0b04fa3c0688582071cd13bf608f8ef39cd23bcc13e820722153bce7808ef3079e3bf2785d12b1d6e3da48258f07814e518a780c5771de63c0477e86012ab53bf672182731d253bce7b3827321c13a2e5848b0514c22b5c57e924d01465f1a696cd9104e634b2104c3fb2215047e218971f099e20cc00785830ba223542cf9713041239a412d8a071d16438c6978fd5023e3da2745c43122164bd482b8e4691ab3cb446a90be9c0f189c70344319d161914a6d86af00da1bf42678e69053210c2771ca351cd13a2e32284cf00da3a2c73491931dc636ce69b8db304e65922771c299288e0acc6f3cde715f53a2e734864507c239dea2b910a9cd339a473b906f04ce438a73bc27304d6416a734cf0f1ed209a479d4e0781960a426f3cc01068630c2666d3230ad110c6a2386470c7e008c2c282fd0862072251ac285146a0acc12b910504a910c62189446946b0a14a19499384d209bc7f449458552074e2f385eb03a524d6513944e900739dc7838f308f833c6c80442cb85964bf478590088df703fc162431793de1e3c34797d685974bf47798ee281734fd48e58daa815b5abc56b406d815a0b2c18b80b9015a01b45848b050f160a7c53081e5085214cc37d8afc862f02e414f80ad00da464cad68429062e0d145fb8a8f17de54dc37dc0a72f8d0c5e6308aa3187a029ca069153116e14b4af484f7062e38f22e7c0b52cb502e605680b90597469c8c94107aa663fea05cc0ad00da464cbca810717f62fdc57a92a303c60b2c3ca85cf0cde02e45f986a302820e640f68a8f26f65a341d485b107c1173ebea8b630b9e0dd4bc18bea8b9f5f545b18af517e201f408a8fb485975e5471e86990bfe438c8978bfb0d921cdcb444107815a464c16588032faa2b5c1bd85cf27021f04171900e81731e54b8d86bd27c6463c08380b90e320a3408e45cfafaa2b5c58485cf02362bfa2e7c6fb0b9e3f5cb54902e8b9f1b242e79161026201047e946fb85ca1bea401cfad1c790b2e0569193068a0b2cbea8b7706f6044c3e0c07d1f691bee03e8fd68b9f0b9403e8f8285970b2c1a28e3d06fa17fc6cb8c48862f5f545bb42cb98c20d145824227844e2c241a08af6844f0d1493140ad80da0f1c36082270dfa5e34904938105964c4c85e8e8b200a4d949938803216e1ea4056831720750b2e11386fd05960a7c2e78bf715ea2a3c05386fb17fa5f5403e8d908df7180c4c983812aba2d8a2e7c06d044e5e3416595930d660a7c37e93810cde48248c98de70df6173c3e097d515fe01f456b80a702363b5a2e7c29f1bce07942e7837b06fa55745bc45cf8b9e2c2c30184f51999)) (q (ReplayFast.packedGroup 6 0x42642004f7d961e31fcaeb8c709c4f44f48a38e27035130de23596be957330dc7dc8f7d15723dfa7bec2e105be3e2261bcc37222a402c1768f7ca3c30f4c21251638c4e10fa7dcc2e305ba0b947dc50779c8211ac72542cf859e41da0bfc2c102fe0afa1e2c3e1084e0f12807c0ff0579293e52791632bde3e0a68dc5011a353eee0ee80a523c1293e7da8a4f201d33863dd8ff31f7511fe351814119c211fa9a8c011269f52ac2ab94b68f87121c24287c2a697538c1fe53338d4a04fcabd509985d60b4484c531583d60692847c3cb211d40be817801a9cfb0f2473e43bda9ca0ef2989c35f1a69346e2758d1a80b7016c066530b8e3a0da2756ceb908d63ab2852c12b12fa4a8a4ccc99920fd3f5e3b0952e9a434c2c8728fd705a642924d3c1e9134d2ebe0f09478974b2e945d784f309fe34824adc1e312b54c360528b60a6174c2c17682db21054c2e7cf82d51f693f3e0958fcea487490c6ce4ced8f1218da5c9c78b0d9d2e465c98ced09d62e425c9c4e309fa2e4a984cb77014a2a8a980c2f72de14bf60d49221217145169518a128577017419382baa1af5d0421f47b78f6e52ca83fc1cd038e06927e0c42107c1248e2dc892299b70c8c19283612f6a04325c1cb8319b659645cc4cdb86fe0dc466d4fbba6be08c4072805908490b667e09145080a435c16c907e9beb183c46245538aa63eea691cdf50f0e1e3469140c9818a0322979c0ff100d291e3b68a46a5db0f1c25652dd8c1e18345ec502f9d460bac7334c199b2a3062811d02308d640ba86bd0d71e854a8e0d181a102194a7e1a584ac943b003c50e529b812e25f26e3c7bb046a371a947d499071149fe33493d286c304341b092fea4df1c5ca3f52639ca23a541e78fd9031e3db2921c775253d1d162718744a45f312c5b6837f17e147fe15e8983057e03fc2119618877f128424e83bea3971dc49174e959d2a0f3c8735133a7e2319a88dc4fd09f62de24a3cc0118662da44a38afaa0bb446c82e511da26611ac88e51a989ba33228cbc07d138d446e238911a9247248c6fb508b8eda422a333d4e30cd60d9c1b286672afd46560be84d097632ec42728baaa2eb284c118514d8e32260a889d35f0466373c07285ab0396073493f849899a313bc2718cd0a20b06ac9109532a1e7268c22150d987b6067a7e4c2331b9e3f241104fe7820a3f9a730ce6f05aa3982865c391269d43161ee853ea187029406a50c187ba40ea85fd6191c4542f68ba966aa16f42dc7ffd0bd05aa3ffa85ed0a505a240ba85bd0e521060b64807508b8ee61de46ce503b853601ea4fcc9f9289d40e6202840f22253fe61ba838119b53a8e7fc8ea286c702441b14a158bd60d7c50a88069f372efc7aac6031865361689195cf17f533366c58d8493ab100c7aa42e783ca2752167cccd05ce0b3c7cd4ccd9f720b34845424f8946093c66650198c061a0a806c3f10a1936664bf874c942f023450b4ccd8946333269ac0fb0eed339681c827a950334ec2078db892e71554a51497192e225ca49dca812031001640d800492531214263474395fe30141a18c488d232eec5e78bbd17862f1c3a18bc481c3302c5fb833f160901de1738af4800b038449d829d000a24a403b864501c21e5c9c096a919f226c4672829907323574989937f03860dac9478d351e160dec348400580ee24a4322829d261a001414c80e11e2618fc6cc8ce50db20e6c2be8f109b33081c3cb8d5d13d924a6070892912771e5c49d4d939b2615f260cc41d021924a632280e11252364c3cb8ce523263cc436c8747023924a614e892900ee0a7c14c821b22c24dfc795854d001e200c1fd8429216d24a6070864512521e5c14c829d000a357460c492980ee03843cb829d1aba0b2c5e48bcf15e224a45dc4d938046185c30c8d9298333064672ccf92089306601186d90d0e1a344c2839b0afa3c443e08bbb15e22f245af9631178524ee49d822896fb30cc6168f1b1825264e86290c70e6e430a392c35f0e4915aeb78850a8393339478840778c8a038414e879700ee07246cc800483931914070829f2d5e0a7414c893d085214540e48b5f1516029481d41c99ea6081c4c940778c8a038414f8023201a5abc14e8005053224f4337839b00ee0724788856b23fe3bf460c46919ce22de21ddcb7d06f232320e4c29d000a038425286d90d22191414f8023201a1e5c0e48f8b077610ea03bc0e1000a1a443228023201a5abc49e83d10852145403b88ad1ea542de5dd977315e22f24ae58bce80eb1e5c01180750eed3a5e9f184a4935326a4a8e4e8f9d1e38e260ccc191d2e3522856c4f520e12e060c78b808763023c1fe40e1853a038425683b081c30a740704ded8b0a37b27eec1d11fb941e65bb834316c93c2e5dc8f0b17f9416e5e68bc915e22d7c5e791a9177540ee5e48a8b17822d7c9e68bce9eb72dcc1c08c629e633cc4206840f21853cc6798840b1e5d3a2e82289b72be124c69e994e32be11efe91194e320cd03863df864708520a7c14c83991aba07640e181c520b624c4214829f01c124c67898993244640ec83c8efd1d1642b472a89b727020bf419989311eb542b6688815d219540eea83903b0ea541e669a8e8a93273c4c83c94e3215a3bf44c950ad8a2a3cf283cce552f49416e214829f100603865e68bc915e22a2c5e08b5f016a) (q (ReplayFast.packedGroup 6 0x2f34578895b179107be162875303de1e5473142c583de0a6c19e82c505ea0d1c14b848f08562e041e3829f25ea36f47ad89ed1caa5bc4738894b17ce4b8c5bc4dbd9e823edc87690890152287a5c0c29f26e5123e247829f26d2394c6de8b81143244cc1c09130970312b4a53448f853e248c9b443bb9e0e40fa162c1ef05360b1c14f80cf06220a8c0f68347052e0eec1e3842b01be0e5407f90bf1f920b14247804f0a22416c7898207214241ac97a904e891f538c3918185040e4bc21ddc34703de0a6c19e829f2172248c25684ce83df10bc2478297068e10d4217829b067a0a7c0f782f5170228145df8ed507765bc472a92669dab43ac7a080a914312e0621a829f1702394c6de8ed52e2a34dc1398d8d031e28648954ed59daa3a425c0c435053e2dec5c08dbd21a65c548368f591eae4e9a0f7c0df0f420a5c21a842f03de0a7c18890bf01fe0b1485c89231e2638bc6bd835f010542e65028c33177e2da4054931e92470a7c5e68bbb179e2f2c35285fd1245123e3a990b90ac614d42474b819b7235fc69d8ea31702006a9e3cc1d18722f84aef8c56a1a7434c79f840921d54f16870906da256479483643bda6be0ef29e1c13f03b61e24ad2514184b209542f59140a783183c36851078bd609627dad147244220ea7b2cfb527e63d927dacfb51e76064486f4f619ec21014883514d8f1e58148a68d2482a302a40898ed080bf017c0a8504f9d7a40c4b58904ea773078cba953b5a36a20ec8da85249b370c8c6cd53b3a9ca053c6cdcd9b02194ea614f9402a74f10d4a5753a58fca14d493653a18e12183c28c925c86774bfc19d539d890e361a392c5270e4a0472824c40f1d31166e2c7859b209138de71b840f1d0545660089158a72714d4731538f861e4dda9c5d23f2c3224522b5d3d10ad5440e88192a29f7b42fc2a94d3d82fa05dc89f8d3d0aba3ef2755c2951d554e265229131270f0bb4688537d948a11d468846cd8ebe1b329b8d5e52efa20ea8d4c71921731e4c3a65065a01e545c334855d04b20daa638cc7120c92e265c48beca00b171cb5182029f73008c2c38d988127024c9b897b4949b1bcc37084251a9a024c8d444c5898a1432048c0912f6a17ac5264a1994322da2755d0b904f53a9673d83cb20f9320eb92918e904f5744a368c828963004480242778962209c13b4db18e921d1cbda4d1b9d5611ac7524cd39b622db2030c1fd00c2009a643cc871a363ee45af4b818e6a2e0226bc4d70eea334a732c2731cc94dd604983fa93c7278c5e35373979e2f045e48b5f179618340ef88e6a6e313341fe45c18a9617028d4c4cd24d5422e7b8840f226925d62ef89749af7024407f835d1af5368e1468da29b3702441ae8d9b25fd3fe684584989d0b03fc9b84e619cc20b441758e84973346a45dc4b89977e0dec5b443bb87763fe45cc837717110eee1dd8c9aa6e32424b0c8a40a6d32f5c5b48c2f185a4b8c5df42e592e2399c1728ea2a4ff49fc78553638986419a9aed57113ab40e44ea5355a26229141759000a2633b54a3747af8af61eba88bd1171ee6102c7b65117881e1034898509fa1d63f7c1769136a0d715cc2b7856d2069000683590df213e449c81491170bc20002850d0a11ed9443ead18ec2a14344c4204910ea0db41b489689df21413bc61398ef096f72f345bd8bbea6a730bc2fe8c32a5c7183c4d9518b821a03fc8c552a58c5a5602865cc5f0bfa318a805cbcf09f22f227f4c1db1fd104b696a812ca0070dbc1be8c2299d3402c5af4bb5a35e0c94b7846638cc615fa5c6cb8d19d22ed247dc555045a504412d88fa9fe307848654ebf9d7e099c1398a1f20a53afe50f8f0504d23c92655c74d2006366263ecec508163afa0a4d1ab029131de85b869f149d31ce63b8c6b18fa577c6394c719fe213ec65549ad98e22c5a268c9ad09a14a6e7c88754955702cc05d8aaa8cdb19b45dc527fa0160df45bc520d8e124a928d4cbbd179e2eecb398bcc9a370dec1b78b669a072edc5de8bc12bbe2f1a544c5190a3a147c6814a3f950a13d454446898d120aa24c6c7830e7508be117898c809f346c027424d86ca093451f519f846603948fd919ea293097485c808d1f7d447e88f93d92291334e08e85af0e35333e6678ccb09f6334a667c4ef09ea333a88ec78d14013f867f0911c97631e243c28bb4820f041c55c420184022ec2506c7851419378e1a28de28003098400049998046266268dc4f71a3524c68b689308f7f45b43df518b812248324efc26913bd348e2948d229f57191486c428f8bce0a3a406c4d91ea505160a2880c84871d7c1214c5398a63eaa1cfc343073d37563b68dd49d4307749714dbd88323a825d8c6b31b790aae2c082aa92eb0b6c4ba447b871e462a000c2d1000100563c78014809f11ec0278bb098df4ce4be68c6ea0f341e456b51158396074494d51139f5206540c98ecea1330e541499112a0170dfc1bd8bce9f730dc45de4a6f94de3ca27d4cfa9215e06447944f8981f63e227c9d18f094d3e26a8b927f05793dfe6308cd198160d0c5824ca1939a2f0a50aca150239321e5b18bb906ea2faa63dc3d11fe50afe0f18f9282070b0415f8103244531c66508c87108a328a2b1c7930a06158a53fc0a714fd0a3e14795e48e8b33448d48cca880331cc63d8c7918fa1d1463842d985b2) (ReplayFast.packedGroup 6 0xa5c1a6834700920a7c14d801315f630bc5eb8b69180230c45df860f03b61e241cf88df053e4d646174013886a0d3414d83bd017a0c0417b8347012e004c20b916b00460a5c0f69169025e25f409080f901824dc4268929b091d0ef604b80bd06020c1417b834d068e004c19e916b025e03dc07c8563092a0ef22b1cda9053e1d3c3b98a4705360da42b1911f091e39c486f43bd812e36a414d83bc817b0c0404b80490179105e44684a6817b0a5c1a6834703da4cbc49c9147053620ec05e8f13091d02f621a8c27177e30ac2718754812f01240098109067a13641df834d0602105c09491030272227c14d8097099e2f345e4874515e1025e20b8013077e04a4881834d00920c0401180bd113e129c243897d095a068414b830505ee025c3ca93d10e9a10ac78897612229025e1a68297068e025a247c29f0e9e0b1204bc29f0ad6123c04b8f112985123e3a780951e26123a44fc29b0a6a10d42678bbe8e9f1d3c3c695aa8e9f317c3c48c608e8b078c94981608da30a7c5838c6518be30340f189590a5d158e6318b0b18962de4b088c10882f004c0f68563025d0efe00981ed0da10ef6084833d053e086426783be8093004c0f686d1077a01241e3834d28990ef61e3801303da0a7c20b87a1085e1d142eb83bd060a0a5c180829b01be048409793051f6a4e2c7898bc316f63f821dec745078e105c024842f00260a5c99d834f2a8212a41de93ec8e8b004c0f6834d0da304cc2b1c0df0241105e06f8417069a128e00981ed1b41105e9768048877f2bc488e8bc485b30a7c5788bcb17761d3c5e4404985360244024801302120cf414f8af117962f243c68a01125a2f1409f8bbb068e4cec8c240918432133a024c219078e004c0f6833d053e038c06f8121026604bc1a3834d174e175c4f789228027024402084cf00260a6c14b8109067a0a7c5788bcb176e2efc30780491792078c49695c9027e2f341a58bba8093024414d803d052e2edc14f8bcb0c1e01245dc8013177e010419e82d917760d2c2eb8bcd2c9235bc17586d085b30a6c0488395085e2f0406f8da900922ee40098bbf007a0a5c5db8041001e07b414f8315082e0d3c7428bc50d6236fc85b921b0dd60f3cab740918092004c14d803d052e01040068109067a0a7c0cf809115e22f2c5db8bbf1772183c0c2834b0dda2eec09f892d179210bc1df902e830b2efc5e6829f179640743684091853e004c0cf804905360e5401e829700820044007800d02120cf403e818506961b84376856309460244717889e812307b4060807d052e2e0420c841f1b824a8c520809102fa1d5416c874489470a5c48b84a31c5d245e14f889f95f630bc6008c2d0e9f04fc4964563885e12743a793051c5e30ac5eb8c291802309c6129337113e245a0c2c07d053e0d3c25484ad0d7a053c217874f260a4e2c24c404980260a6c1ca803d052e0104007800d067a0a7c1a3834d060a04ac2eb8049095a10bc0c2874f1c5e2bec5eb8c01184e2da46128391027e251c05d85630ed230aa3a7c42f094736048838f12830b12b414f8b7b203e158c87a4049899e3bdc5df401385360e5414b8041001e07b402480df00263c4c0e582552c7a5dfc25182f706462422009c1ed01be04347be83db086a012483283c705360e5401e82970082004c007800d053e033c789952904aa0964b1e94cd0a4a06142a6807d1f2214341638305209e1d3c0f7404985360a5c5db829f17962bc41e38041021207b419e80cf01be10d45e4911d0f1a078c5e2933928324d142fd8139009204fc48290bf021a2eec69e90009efb10ac832803d07c23df47e7506585360a5c14f83a920ca2bc45e58bb7086a2f243c681e308562f04bcd84ef178544765e5911d179141961e89064a1a7441c08e50658082133a802c3d30bad3df601e800f053e10ac1f090d3053600f414f83e1052e10d421581d10396010400781ed067a0d341a590050dd64194789810900fa451c26c90b71ef931de7898c77177143d629a83f92ad93f3e007829f1f563f3c1a590d3ae3e08227e7c29f03da037c0868fab086a3f3cb3e8d9f092e0d3c2e894a9298a44e27e7c0df1f5610d402084cf072a004c00681ed21a63f3c1828e632271434e0f6810d05360e5414b8041053e01f41a78e850a4a05f437590b70801401612c85eb200942fe5788b5f02120cf421a8bc909ee575cb7c8bbaa173268c6924ec780763b1a850c1e32ff941b620784031e89416e12f86fe8fef0e3405987f69f9301ec37f46418de219042eb4fbd8a0a503a7adc11d064a260a7acc02d23412b2e56580a3172d3d5e29a94c708770a7c21d4ed58dd20f6c1554e558c8a26ba513ca2713f1394e16d943a99170a1451a937e9703122c02f49f189063e2a2cdc59b2c8643d24adc78b12b527beb248d3704da35ba4f6c9f11915252e0ee80a5032d07be97a89ee80ff0d1c0f781ab09b2517c0be91b520fe079c944829b052e0e549da894b13da01fc3a690b50ee61c0c5c08e691b7b12b4b0984a697030a7c5de8bc717922f345e58bb717760e3428d878b0a56183c352925c96fb2df46098377186527b6a2f94c50355248e4918bbe929707bc83f829b03ce0a5c9da839503560a7c21784350a6a3ef417a8e69053e2dec9e2448f97762f3c5e68bcb176e2ef45e4838f0d4a4e84af442c59776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cf280ac34d2e790b66217829b17920b6414b829b053e2bc45db8bcb21422f3216cc42f052e0a6c14f921b03de27d45dc973d05362bc419e834b202a0b6290dc29f15e22f245db91bd179547fe14d80e3052e5cf410c834d1d7e4dfc0988e729d7f07b41ca80df083e0cb420c829726be0a6c6a8813122c2086c006854b07865e14a72811d069e472414d8d5102620a5c8ff937f01c60e546888f5326ba29147549131272606241e78ebea3ff4e245dc51a1858e0a7c4e3928923fd1b363ab86cc92ff25fc3a848958af22254447880911d6084430196be96af03b43288b56a2cf141c3355019aef2461416048bba97a11be28a87490e8e52fc08e42ef85de15d4327846f213a2254447880911d6406445d4dd58ef23752784c5e71e1115962b8965088b7159422d4fe389e23f8a520c779148113466a884d080b30164ba5406d8ef201b2062c0c52d313fa60ef8fe8a013359445891d323ee13746d788b711c21e3466193432972456c2f9860f0c7215b42cc81f50b2220648b280b3137652cc1c885191172231435388be828b0514a044dc78ee640220c0c01103010d5e1ab882883fb07f46e3492992523792127c023049d3a2e3c88e8a8cd3008c98543618cd20d8222dc55708b53c6e1bb8f1a9b33008c6cc511d80464ba285ed0bd2a39444e45891d3117a0e443f5828302724d327f1c1e3262d238e05a816d07ca252c3f48883114a10543b088e2837706ec9eb4faf9dfa2d7c0528a8a99f71e243c28cfa9f53444c7d48f2f031e3eba7acc23d06ea4e8a515c5571455322e1e884191ead241613c8c8a879b0f344824edf9fc6103c76f4905809a00b47ac820d120a4c9c0e781e110021e24a3c96dc8f4f228c10186fe8d6b01343d3943888b71ad422d5115860a53e403e8509171d441e40d8442a207052c19950f5800a0a82879c54b238d42ce40d84a69f8336f47e0844293272c2c608834318d1248e6ae955d0ede248a399c993216642bc39990b0a1af429ca3d90a28e1b1c341569398a18f2efc6178601186614047b750bfa4ee50aa85cc721034942ae046828f220e080a83dc17b1f120d9281fd73724e93c26144859c9df715ec3414a559e6a3d0c79f8f17250e3c222b5c01305ae2ee2196c5270ad503fe07f827104de3bea07fd03f04da3c0a013c1fd01fe0cb452a8026a0d308dc2ab86faa0cb13bc3be504fa09e576c5b1504f822654aa490c1db1241407627d9666a00b0a7c54780a7053a2ee27f0c7790ee61db40068011087535ae6b58a168d771abc35d834e9fbb1b842544a418eda0c945204fcf8f360d2cbf14fb38d1e074c49e47c78f8e5cc27ccc78f21fd3df638a933e8bdf3f742f78338944311d45104f3388ea0f1c5104573938e2ee20e7c57326ca0f340e7434986925c62793c0e702693bde74380049d573c9c20790aa9c5f12ec7234e278b0616841eb94d6903b4e141a9881d10b20e22710c5e10bbe41a26e0cf431e2a392c7ba8f271e9a0d4c94791909adf3c9450d8edc9a8b49ac00e89148eff07a43bf4455a32211549b24d3d887e10dc1fd4cdb9f3241ec7d94b53a7c64d7cb364a0187a212b24d7ca1d2495269e20c83e0934b435c22149a3a59247da2adc0e325a90a56951875283cf1db4beb41d3804642e2031c0630b06074c32285d703ce26bc21592e083cf018c2c186450b0258140e990050529074e03185830a9a152c00a871903ce074c755945e83a7018c2e581d283cf018c2c1827b0a9a152c00a8719229616043a992a32372172c72396050a120efc21295572215018e32289a303ce018c2e885a12bfe0a56bea864504f65c7c2848a012372391c21f84252f06452a0f3c9a304f61914031971f03ce0a5497e8db7135e442a031c063134609ecbea82932d5e1bac50e8d252f061c5412e41d38c8a142422140638c8a142403181d301c6336c01189a483a7268c02180630f1e46d483f802304f6269c0f3945f2472492c9f08eab0ab6074c6cc49a780c61914bea80230a121bac4d2d0f31a49018e8da907f2422268c32280230a12174492895ff0b4209ec9ed8e470086109403189a528be10fa4d1c6451346038c95e93db0f8e01ea4d1c645134635144d349a396a61914932800f002234f44d18d458b42459a69ec645271e336e37597d49347336c3c797d720fe4844284878f00465814692926b134610941df4cdba36a484432285092e3e174418783fd0b3e118c24c84a72215269e5a982130c8a269c92885a31a89269e8da907f00c6269a5d3c7490e8e1a3c2da85d096a74774bea4a47a18e103c79947c78046268c3e3411f8e921d1c380811e94034e3c18281ab0e921d1c70049ef839a05dc2ad42bb8576373a4acc6ed2fa924b63a987510b8216144bf492393d60a82484d39d021914264848ba70a7a1e4c28487510e2a44fc0d449178046389a484d715174d227e12d85550bce075a2e2c5c5239101b60e8806c8aa711042a9488d802606aa43ac12b008515ae66d8908810f153c2a580868ac706ac7b28b5e8677149419d44d194461bfa21dc6651c4110e625e90b4882f0a7c03d43bf887610e21dec3e5258d06ee45b81bd258904be32880ed16a503e609f833f236503063c593d7037a4c0a05ec0b30c1e21d204bc6a30e0e111ca03889b113a229c46181bb254d01263c587871961004e1df80bd0602) (ReplayFast.packedGroup 6 0x317c00981bf00da10d414b836505660d1cb648be118c64adc60e43658782004c360806d085610d414b829b053e2c141b296c919524b7461c8be11efe33b479595cd11c90d9619e8013078206fc036842b086a0a5c96e8c3917c2302c05d8601027e33b446f88e511b6210c44591d31c364cdc14082a318ae08f4b788c1c80270f0400981e3052e01b421581bf0ad65b241a3836510774b74b4a4013852e01b421581bf078215acb64834706ca217cac78afd107623944458af30026440499b92111605217e45b88e115fa20ee306860119d90d9614f8b071076078ca9b88b1117a474c1b2483b853e30ea1b2c29f160e2f8c05d9331047608f4606851912b65d2417a8c1f02d20d922b5c3c1037e01b4215829705360a7c2b581e31076194c42f8889196a3c6c65d4889aa6e22c48e99331047a307a42fcd071e363372329c1ef0ca520eea9b88b11106474c0f181ef0ca630ec5f19331266e08eca718c588ca74b74b43456b837e01b42158297053e4ea45838b0b25ba49e2247c23b29c50f061e090151611101e14f8b3d16b62cac95b8b58878340540df806d086a0a5c14f8c6518c24ee45f241bf85360a7c5e5829b052e01b421581bf2d920d1c5789015086a038c5e4848f00264b740f18d5125ca16c403f41bf85362bc41e0829b00da10d42158297037e078c5e443c185360a7c0f741bf837e31bc5e441bf853e2f2a0c2c29f03de486a036c1bf030a01b4b9e43ab9c663994736406d880e0a5c0f681850f360a7c03680df06963a1414d801307562fb44e391610436003c2a6888910750eae0098407052e07b40c2879b053e01b406f834b1d0a038c14d83c117722bd45f783ab1e262fa409f8bd104764ed49988b63105e076c49093b717d605b44ec8bf4875704c41d543c1938e04c48b0821b001a152c1e0801b1d460bb46bf4407853635440c286ed052e07b43cd829f00da037c1a58e85099e0a6c2b543aba6fe458410d885f1ce506fe80a818593ea240c0df806d052e0a6c96e8407179a2bc45e08bb70f1257dc1d580bb11be2f1432988f90446560c5dd97331772469c0c24407852e01b40df92dd120620ec50295f711ca236c46e888b23a623645018a4d080e1e845b5850924ca30fc95b8c14880f4cd4998933707c608ec11e8b7d16ce101c60d4b7d8f424994a718b70949b1e8414b8b610a1249945f38bd506ee40745ed4a03837e27d4bae8601140528161d08c4893eb27d4481c1bf00da0a5c14d829f120628145bd8c250c0218345268bd715f630c405d878919da583446f88e50fc6222c97d83a32056309a526c90305360a7c5028b7b01c620ec054833d0dfe5b2429a90c6940b06fc14d96bb12065d7414d8bbf140702a47b949039076240c2848b6892072da40df8cfb053e0a6c41d8a0500da0a5c612860d0c6e23944458bd7266e4cd461583e3080d06fe14f81bf185d101e3d097151f7906fe14f8c65052e20ec481806d053e30ec0df829f05365d7441d840713eb0a7c1d095f2880f3d9c29a8f6d080e14245ba84fd188d101e0f78f72837f184c14f829b17961e840548b7524ca142460f8c6703de45fc3c18407037d240e14f8be2911b5a4c57c483b877e01b6217883b00da12b216cc90317ad01b63cd829b052e10bc16c829f00da2814446936924ca2df241dc29b052e3c0441d46f78262354437b483b85360a7c16c806d140a10bc14b888c80db0b642178297053607b43ca89f51406293441d806d1cd1293614f8c951626325c6368b7b03c646ea501c9f503da48ac0118a0313221b9c3a39138940707b4915834b069a27d43ca829705365e0c0f3874d00da1bdc389813118ed27d60f682970f2a48ac4fa86ed2c0a1d4c1a5834d05b210bc06f8e63002606945268ebf23422fb24fac42f0959223614f8c951626325c8de8c6c907707b4915829b2f063544a7c84ce8da339249da8e9904ce39e216cc83b05b20a5c14f86d113ea280c26c84f5111a2f9c63393b91615223644697d493eb10bc36889f505b20a5c14d81ed053e07bc3ca806d1a923b82501c42f0da227d441d82d9052e0a6c0f6829f14062f545f18f1b2d122f9c2dc879517ca01b48ff8f12940720ec501842f0da227d441d82d9052e0a6c0f6829f183e3c6c633879500da3c4c6a4ce6923fe12b24fac0e3053649941ca879b095a1bfa368c83b05b210bc071829705360a7c830923922025d4c5ba8b07015213dc29688b3239a56249618bf9183e1b440f78d488da30acc14d829f13ea5b24bc1874f1aa21b4291cc29f16c22f8c05486011a91428619f95d6a0c30a7c2eb879b05b25cec8ff8fab099d20ee16c842f01be0a5c14d81ed053e317c3009239107649748f4906116e602a48508f68a0c31e6c14b829b2d5e499409882571e2520ee0f6829b052e037c21782d9053e317c91c879b0c022f84933883b2d5e49945fb8c1d047a0dbc830483b885e0b6414f8c5f0c02038c41d526783da0a6c14b80df085e0b6414f8c5f24721e6c30080e300da499441dcb7301520f3c724406d840e20ec788962d00da0472932cd5d0026281a92ec2d9053e10bc62f8601052e0a6c7b9925d040e40e292ec42f05b20a7c62f81ed05360a5c06f923923fe3aba91ccbe10c1e1804582975d18c216e4a688f732256302c05484ab029e2dcc2928c1d107608f483950a19f56)) (q (ReplayFast.packedGroup 6 0x21416383cf0d0a1b040f680df0a6a1b420f6c07306060c0403f40df85ea1b4405b82f506063aac056847500560b1c1e78575074e21943d4873503da150c43187a50d0a1b1c325864d010a13642de862b0c5a110c21f83d1082646446e98dd1118222c42958c44816f0bd41818eab00e602b484490871cf602dc13f82af0b22163c81b80df20f90abe3388475079e00ac8448575074e218c68e9051078244c213fc2c708ea0f3c0158575074e21a446b86810a8617f42dd40b7815a01cc17a8e7b00560c0c75590890aea421c04282c708ea0f3c1d3868510c61b043d290830a6a12b41e8907d198e50e2042c2f5010a42242059084810b0bd41818eab010a1cdc39a90a6810b0bd405683031d560c0404290a7032610346b740858816103c7904047943e12cc0ed88311ca605ac157865101da07e423a8039016e0d642f087fd008e12442c58966808f011c04287a2816f1a941c7813f01da07e401c884d10a2212c42188f90382231c6939583016e162c31685dd04fe185241dc479090650e4849480d9062394a0c8c1910326063c7b741919e82064487447afa112063c7924653a26630ca2cdc47521b915ae06d926c899307a40d24491ae922404ac142478f1a2972104c47508e644a2039c59b041254f401f83030602091c071926d00e627cc774839309221324a4683fc841309e410442478ca6091c2b5820905ea3d0405683032076015c51483c714aa218c510456b848e54f420790e2848f194c104953d015a0bd416382470ad6277c368c40f1e3d15ae39a840f0ad63c12123d53d20de194c104953d015a0bd416386d11e4a03b41a98247107221ac799903a8da3428c32dc18f006203b4328835323d60492329c20905ea54f412f80ad06060b1c75580ed0bee194c83a8f7706a600c40c781250fae205c418977b242d194e329840f1e29194e7b580ed0062063c9c2939b024917de7a1840f21d9166ea9e910a8ad7194401c8389078e40ea203d097080a3c92104d53d04120e541c980570ad600fc10e854d06064a2c9ef834724d202b417a85f70782038c4f9825904b63fcc03d829906a20f1c21f90c509b2166c2038f6921ae470489745f79cd2082601f821d0a9e15341a3926906060c0495785f701c627cc32984290411194e071807300a63ba415089eb0ef2196c9128bc28bef0bd41e0910a8ad700fc10e854d251602b4181830100ae038c2b5807313e60114864938d27be00e41d388630f4a4384466841307f644c22b5c0e30ad5015e01f8057233515ae1e3948b2f91101e1398f511e3e25d47b543898f5e08e21b2c4bb2cea35120dfc56f071102b605683011dba0bd40df83c11a2d06fe18081bf06ca02b46c68e5d06060bd41638edf0052101c11c840d2f0211ac68b8fdb0a6a3f3425d850d2ec61dfa203cfb71f4a3e5c1a98edf10c620c4aa78fcd04ce205c9018fc510da21741c1838503120654393944b1fb50e2639b847103d906fea9e81be86cb3eac0dfc0ad06023f52056c40f06020bd4766836506063b7c0df8735015a0b1c2038ecb0bc2277c1a980090816333442a8ed91dae0e2429a84bb2a99101e17a83650783391cb788279243d0d961808d108013205c41886510011098eb6f87fc837f0c0406e40ad860202b406ec40f1da102b6139830306023b7c17a80ad0ca23b32056c30104e60bd476680ad120a097c18183011dbe09cc2ba80dd037e0f3c3008ec92ab609f41038d1083db1a0c93e88f2837f0c041398edb1f563b5a06ec27304be0c0406e81bf251638c20dfc3011db50376056890504be0c0c1808edf0e6a09cc17a82c703f638c4764803f12d616442a6854f01ba061607189f281bb097c12d96f1030a3334abf845d08c625f406e8ee8830b07e42ba868311d617dc3fe40ad860202b206fc3470f7502b6056826904e63b2a03bd07f276901be1c093ee80db4fdc415401380de004c036842b086a037c14b829b03da0a7c03b8395094606fc0f18263176e06145e08bcb2b1e22c48e9888326624cd499b823b07c62f1c89894e3237e321a131c06f053e07b414d829700da10ac03b80df0026128c0df81e3086a20ec61d8be304c61d3c29988b123a6220c9989337047608f462c94e3183d098e14f829b052e004c03781ed00da10ac03b80df094606fc0f18263067a0d2c60695d9188d098e5dc8bf92ea62f420dfcb0715e22bcc57e878d25ba18044d9863715ae236c94491d3111901de131801300da10ac071829b22c2003c10d854d07f65aa49c081bf1a223cac03b8a4484c701b414d80e30dfe0f6c1e8806f08560a5c14f80cf06ca2c1c57892dd0c02098c3be820710190d9614d829706ca081c1e04263924a098c757804d1a72521496e860120c90f0614d806d086a0a5c0f6922b1e2606121b2c06f03c601b414d801308560a5c0f6829f1e5648acb9e86532f0d06feb5491610436396479583c11d5101be036829b01c606fc37f83db07a2004c215843501be0a5c0f6922b2e7a5cec3b6806f17925aa478982cb044e5ce451684a680df0a7c654806f21aa4a240d581a5276a1a649b183650da2101c40183c182ba34421b2d38918fd06fe009806d086a037c14d84a317ee2c145e481bf16e605461bd8150837f01b421a80df00260e54251842b052e07b493281ab034a13640be93c6802701b421a829f0026) (q (ReplayFast.packedGroup 6 0x56623a857b2939048e1e385d30bae168437a81ae8013037c2c1800300fe194402381f9015a0b1c2ba8735001218ac09188eb03260f1c2f9826282470b1c001804700fe15d439a86510d0601fc23a80ac80630e3c35294de801301fc0238003058e00c413485e100120562018c2c7015a000c042807f0aea011c39a80df0ca211d40c98efb143600c41e383cb11d620c4729837502461bd42eb829f031b0a74bb941239e1e39dc7a340df800601fc02380ad010a01cc18182c727be037c091818f01da11d4946865b1a760f3c81c945720e5048e328802b01da3dcc23a83cf037e4a341d382f5031a218c39892e71019037e001807f0ca2011c03980ad058e1cd406f81ed1a6e064a06fc04700fe1cd40018073015a0c04163831d02461cd432881930816286c93180df1b710c76023807f0e6a000c3288085015a0b1c17ac3cf032507b639a812282b3234c5604123831e286a03fc047015a021400180ed06060b1c03f812302b244dc7bb818f27be29141e7928d081a11b489a9125097652b4286412382463eac0f642afa462487a0f6c30300fe02147bb8123060206ac05682c7226e0f3c023818f000603b49ef928d08da449483f877f148905667d5812280ff0bd40f683c100fe048c02380ad000603b40398303058e09fc7d593df02b214d4645840f1e2a3dd47a683530bc2163c3fd932b0c923d8c25d94732eaa14342858485003a06243938d3d0826370213fc26904e63c520f6c3031489056620581ec80ff0c0c0ac807306020d3403f41ed881e3dc20acc29f21b2048e181912f06060272075c15902a6478a04ec40f1ed5011e02383030bed011e023840f008e02140018073015a0b1c871809d143e3a441e580ea813b438c20690e90ca203b40fc8189013a44c40918c8b0e4e433c1e58192824743a401590e32c4a322cbbb8511219e436c257804d0f5a4272023c0471e8103ae71390ce808f0b1c056800304fe021407581ed022a048c6af8f350796011a091ce271e7503ae13f8575000602b4042802b06060c04163812301d60aba091c0ed0d821bd49c690bf02450abe4b48f3484ff02b423a81ed0312000c04280ad058e09fc1e386510056102c1c480470e4e37f4a288df884ff000c056808500e60b1c157840b04fe0f3cb2480df1d290abe00d827f8ca2102cb5280470d8237f4a268df8808f15d4328802b07122884b52872f0e52218c023886483db07b42f0827e8117022c9cf427f8aea000c32880ad010a07e416384750816218450f87d70fb60f1c1e783cb0ffa23bc2c4942b0d824d8487090e713aa322c86641ed80061944056808500560b1c19e8475143e4a5c1e5838f080607b46dd8df328ae37ba0f6c5750ca200ac0fc84751436218450f92970e5e1ca43eb87d90fb60f3c2fa88310a9223bc72986a92856537c369859511ea2104424831c810b07b40428073081e38ea042c1ed015a000c039830304fe021416385750e6a11d44ef80311c6909fe0f680ad000601cc181830104fe31f439a8e51143509fe0f68073060602140f68003015a0b1c32885750e6a09fc47584750d0509fe0f68073015a223c20784031c7e391c71784af213a39020f6c00300e602b41818ec51d3207b473c92851436218439b87d71d7a223c7548e471c5e12bc84e8eb083db0c0c0398ec5015a11d40018e99058e196c7244193807211d41c4412f8eea10e2042c40f1c9500c6018818f025d000e03982f51c6e0bd41818eab0326000c0428583078e0abc39a864104fe07b484785a10ba6366414f8aa4855f021403982f52106389c752427f800601ac04283c705ea0c0c2c181930c823aac39a827f0b423eac847427f9b322c2a001c0ad05ea0c0c7558193010a0b1c19e800304fe0abc7139082855f372c6e68475005615d41d388630f4a16c483e804d075e50dc30885430b2e5a941c4872f0e52537a13fc0ad05ea0c0c75584750056064c2ba83a710c6000c3d282c70e6a0e242a1827f286e103c78c427f858e02b417a83031d56064c39a86850d820214075c5830b420f4c2ea400385ea02b400180eb031e3c7c0f6cfab010903ae17a8193081e3c5a001c479015a00ac0c980850b620bd41818eab058e0cf4001908305ea0c0c75580ad08ea064c2ba82c7251a039c01583a710da1f748c480850dea420491484a7095210cc18740038aea11d494680eb00060e9c43687dd2312217439a868507121a8ca0385470c9a226c44c884b11ea37dc302826906b60e1a0c9c0850b620bd41818eab00e602b4163833d21123a0c6ee8ddf0056428c71386f51be2424c2bd8475074e0134431886d0f4a1f740f683b308f2064c0088f2527d6426c13f840d214d09fe23292290cc60c3a0f6c4750a86165c2c996a507121e0c39594de83270bd416380ad06063aac042908900e63a0c01590a31c4e37c4419825f0326429c3d78475005615ec1d3886d0fba4624946909b01ce48f4203419388ea15ec1d3886d10ba1cdc05bc1930715021617a830300e602b41638085016e42a474190a31d5615bc23a88f310c6223c43687dd10d2235c0f6909b0f4a0f3c29a883b04fe039c914864929de5a9213fd28d0312398c37984a683db00ac077845723125afc25781890e4e524c85140b785ea02dc2078f2281bf322c4ea40b785ea01cc71b80ad05ea0c0c75580b70e6a) (ReplayFast.packedGroup 6 0x14141fc42ef860e010429c8da0852b0eb414a8d3e847335b46bc840b1ae214d402a82391aea0f6cb87423980aa35b46bc840b1ae202146b182ef1a52188443988930a6a15dc11c8d47081a35a422984a727da20546ab84598cae03cc22c44538a3a1b044ee42ef80aa35b46bc840b1ae214d42018d670472351c1ee91151eae12b420d86e51aba11ba11cc23905de11b46b48d6d081b14d402a865f1af2100c6b39757097651cc00e850b090a1d2493542ef80720bbc694840d1ac6114c6bc43e78c2a0f9a229c5770806359c22983c707be0e9c30a8d7488a7015428d85191ada14d47ab8d0d098212b420d839a88a35d8429b811c85df0bbc6b1840d9ada021402a42ef8a320f2c31087a51ada218c29a83e719de0f6c6ba42958a3e1474b6d405580aa0a5411ccd79081635c202ac295081a351c6b682951af200e422984750806359c28d85351916358c11c8d7507b611446b4909d2552224417783cb10e2352c69483b501c601546a744518a36146425d8d0c881b0a546bc840d1a9611446b4864d0806359a228c03b052a35e4229846b08a222541758d5e881b0a542068d69052a357c229846b08a2223c475889310d20a546bc85750e6a5afc16382e105aa356c6ab91dd01f635d447988791a51103614a864d081a359a326c2951abe146c28c84bb1c5e5dc4a4f96751aa6199c6ab877106a614dc66f440d852a100c6bc4295881e0a521dac51f0a3a0ed214ace1f052a382c2028e111916196a14ac2950c9e38a432683cb1a82038c2068e250a6a5d62326c03508a60a5420292a91c223864326865b881a3892326c51b0a321932327c03508a60a5428d8519079208e420292a908e2384470c8e250c9b14d425d8cf4852b103c70f83db052a38a2320d2d524750a56326864108a6101401a840f1c22382c11c847508e2363c71280fd097614d491e97630a16143424382948c9b0f44324c40f1c3d19061e38453006a4aa42078e18897b1dc48e5923f090a12f408e4239879208e430ad19d0759114e30a8e2c81df114c07787ac8c43147c28e804d07960eba30ac40f1af9184694182931a6501b60368598854f0a9c38293ae8c0b10cc03d45f7a35a32043018cd48beb149497f45e188ce3f322eec2032da90aae7a782ab1bae3a722dec5090d3116ee82b8c8282cb01ac0f088b5116e1f8c8a98165037a0f4a2cec37b01b9165e41983128b2b17ac1cd4593823a1c5c940458f87ca3f0a2c5c5ff2a5d15fe2138c348ad3191437585d6800f14f40034565a68216bc4bf454985963ea45af45478a1201f226fc29d220d058e089816303b64aea0fec95f03f912ce17f887c83ff07fc4a242d9985a30cc6178c3105b22a540f284df182612cc8f788b70a8e23844ff8dad0ec23e3c83844df8a9230b416c8a9503ca30cc69184df2622309a26fcc31185e30b445988d90aca2dec26f85508acb22cc46c88b123a622e43848a9503ca30bc28c856509be481c83883730c5a2fb465f86a30d4a30a4600973304460a4c2cc8bd689bf136426f8939185515963848c2f0d8606bc1498bd68a930b6454a8c31185e30cc6168d230a3228647f692f9277e22c445988d90a8e304c1c6870906f2508439f86c32549151e5df89a10526050c5eb4543854619bc084831085b330b457d81e3185e30cc691829b16f614cc45b88e1052e0b62259c4f1184d128eb54800307310c062398300892348a4232d6190ee1115ebb98b7b234e3a3221cc37b02360372203ca1704b90f4e0f0930e8783040c92f422f8b5608ba1d9d471019a36821c4c2d31d560bb472783cf1f450b4e16982d51dbd0d7632786511e3a101484a432183b656320c9c19306ba0c840c9828907810c861c9819306ba03ec17b8a4100ea3c242f386f107661bd4b68842302920c848c582f728e2294a1aec6f105ee080c69a871906b90c8619183212b0a591a1aec2f701f629046b08d35176a1c920c9c2f701f629041c983890646064c1ca83b307a60c3cb8f953306be0d7408e810d084616721e9c63d262615fa1c4c3950711064e1918d9b142e49ec14381930c865c7a03ac63d00e90f0617b81ff21560d2c1c984a3201e3fdc15043b384960a2469a43898d3e358431e830e870f01f40a8435b8d161a4c2b443598cde5e0a18ec65f0a89021e0018087043d0c46188800306190c0e00192cc81bb03747db430188e23b7a17ac3db088509feabc856484d3004c150426384c609a480b827121d909a613682732069098e77a94c91eed057e13f907504ce3dda069c1dd033a1fb43f787e322a6034c0af41ed96ea028c5e541bf89d618820d7c3911be9064e14790d2832318748b1415995fe04c656b811b15e9048e3648ede81bf020435a408b8bc6022a056c6a51725021629a83d1094a0f447ab8421083e322c29a84830916122403f8d2b03d2043203fcdb1298901ce039826f04c23e5a039cf8704d23de2023c003026100ae0c88fb71dba06547ed40098726261a001c00901be160c03f8047015a0214015800300e60b1c2bd847502b2048c14f819316ae01ac54c419380e6037c2c18009058e02b400180850056011c03f815902460a7c1e3819310721f6c43083810319064e023807f00e6037c2c18009058e02b40018085005605641e384750af603b47298379024a1f6c477942b0d8217542d08fab035d)))) (q (q (ReplayFast.packedGroup 6 0x16844bc4035806a00bc01d8e328d8f0cf4bea46b58d6a079c92c46b580462672354c1412b411a7e0eb87528d3b1d1c3a4811c8d170a64103417382e60702342d28b0dfd091e3c682470372242a340c3a91fe519c602880532289198e6c3926c8cbf2c3c3008b3282b3413c0ac465b8df233e43598e0e8c9f0d1c8a8464d8c7e047226ace491c6609bc71d44cb823a1c6c93544859252379448a84d5090a132a324ca3f09ee14045694431954e31fc63581e508624932319c71906ce0a2408e46258cd627022ecc8d5054111f60098a8f15ea078423e8bf90532401414e8bd1177202cc2ec8bef0c264c643e491d311060a0499b823b047a2fd4a718bea8bb311f42168bf888fb14245fe87850bfa11f49fa8bef084e2fb41d08bf088fb004c5478af511ca1f44445847d17720a4c5e880b307a62fb49828bf5266e109c5f7447d8a122ff40098a8f15ea07840538a0d01aa2fbc035842717d908165fb85d917ea18841028bfd09ea11f2310cbf70c2b18545fc45d997f217645fb861597a22d8c4278a8f0c1e26cc14d8bb88bb32fdc5fc84dd17a2183c23e8bfd0f1e075c3be8601296a2ee45f5934305362a3a23ecbf917a2183c23e45c185f2366c9384563899e158a2dad70d0dfd148e2c085b50ba5147611091c685870a1c12a41778a3a1a4c2918661058605dca9384c88aef0ff48854523afaa281c40a93470a3a1a4c2c0854d03ae142433083930646149493d8287220a459c40a8325064603ec43c81332c7e0a747e0451fa2aa5a7a28ec1d70cc21a6c17c97d48a37008c4c2401f84fa007c312436d851258b20ebc9590f1e46fc0eb93d10cd61a3c3439019268e1c64011868d0a12146c40a917128e2369c1b6803d13223c2490a83be8a37281c0ebc1d72fa90a9e9358f5283af1a3c34682a704361bb43c791bf00461a1c26781d70a362614134451b83d21b6c3c7811d0e8e07f638a87d283af1bb437586db00461a1c346868f0f1e1424312811d03ae1d1c38a81ab228e44f4a939471143a509c24a889f11f60a440fe94fd12323a745898c91191e323464a8d5519250a9e149868f054e476c50e827b24660972153c0230d0e1a3428481ab0e8e1b9c4c88985053610fa026c04d054d06be02681ae8a3301348894031809a00c2075c04d01d5025e0268096896301347f84493809a1fda237c04d2549117e02685d888b3013485d4453809a45ca217c04d2e9103a602680e8885701344b3440d809a32fa205c04d11850f9e02687d487bf01343fa41c1809a07021e4c04d0f690ed602687ea85df013446242ab809a230214ac9910dcd08e622f84b108b9082602e823681bf037c34c41b584120c047e8418f99f236920c0c32d138d03be2c08ba281bf142425640558dd23952026c239009a0a54237404d81be013428d851900aa0aaa06fc51b0a32013468640558a36146402a804d1756147c682823908561032026c239009a103c06f8d8f031e37fa026c0550a3e14645ce804d150a10ac0c0404d8472146402a840f0a3e2e744c0851d175211bc06f8035019e026c1778443036a0f1c1db84bb1b1e386470596ed01de0f9c0268e2907be3502177c0550a32147c5ce842903032e541d08ba080ab037c0d5818105de0ed428380df0472015428c8405081e38446c784190976382cb768cef079238a476a8e1e876b146c28c8cf507423432177c18101be08e402a851b0a3a14641778d19081e06d46c7841b1c8e370c28593470e8e1d246868cdf023a37fcb76848506a63762177c1b50a0e060421483c709b208e420c84bb081e037c02a866f0ece1d8c3ae85191b1e382cb7683e71a1e18cc689418181be08e428f851b0a3234140da840f08de12ec67f96ed1b1d037e11c80df03010aae1d08cf4836b08e40c0c405081e384206fc0df08dd052e0118d9c81bf015406f84192942114c11c840f1c1638646ef8459112221c431083b51a8253f46da40df80aa52842298239006a147c28e851922da0aac0a583bf1472103c70f83dd07b6382c70c8ddf1b8638a46a080f301bd052e084805529420aac0c0916d029619bc28f81b50eba14d4b82849303a20bbc789827b190a3274a3b8b148557015404286490471052e02a94a1029606048c28c8b27d9060611c851f0a3614746808a8919fa14141d0840b19d5052e02a94a10a36147420c93ed03020aac0a583a11a110aae28e85190742342a0a5c3c7294210649f684c128a60fc4261841b0a7214dc281842f183219940a593bd0555060602a94a108324fb411c851d0a32060467982958a6a19220c0c055294210649f6841d0836114c11c851b0a3a1464213842b14965d7c68c8acf081e03140528e0b1c32377c5d484590a0e068c4488e1f1daa060429188710529114e11c80550a36147428c881505fe549c229846f294245c4007976b0aee170420d8419084e10ac9f68d19159e103c0528ba90a0e387c1cd86988b834d8c1fd916d264515de02a94a10a3e14742bb8ceb1eae46122bbc0552942146c28e851908324fb46788cf30a0a01f2237c239081e196a229c45300aa549c17f8661102a2784006800f007a11bc35985770d3a1c643c78da71aee106c1fd457780aa160471483cf1a8111be1e382ff0cc24ddc2e0975b1a75114e2078238881b0294568440b8a3e147421a84271736029456643ad884e) (ReplayFast.packedGroup 6 0x2f2a44fc1df2e8518662cc9397050115f621b87190afa186400a489b822a2bc244ac299176d224e34c8eaa911347f44444891a16e2ee2447c1931f1122361e884210879222e21f8fef08852226722840f1d7921f69f292550a5d21e61698f4305b70b4c16d80dc907320e445848738f2a46fa3ddc01b1cce0b744b8465baa1e464a238ce87231e42ca19bc003000a0a642d8879f0dfe0e6440d81c5038e0cdc32d84ad0c7e1eec214821d001a003c8e3855508e11eee00180050f3e0a641cc81c5066e16c432d86ff103612b431f81c70a9a43cc00b842908e30fec754847114890cde743800328920bf400683370ee61472238c6c90b620014315804b0f2e1be48f68cf90cca1abc0c7956b0f7636e42a088cf10d60064479847110e6472c8a294b090e73794666487184e6510a3fbc7f727051fae1a191c28c671e54319412f8ed604ba21ac1cb08691f0e1708cda812735dc04942c3811a0b0a342c0470d091d8e2c19250863f073418f445b8a9e116a3adc29f0fd51266182807d171e1bb428484a72f0a0d3c0a78795237e509c6de43d783ce58143a984bd094e12641eb874d0b0e257a2eac3db0ba9154e0f485528eaf008c65541fb83f624b237dc49b1b8d025e2728096887710ec08e446f8c5e11ba31ac393213111ce27588e2823f160408f443582f227ba126c02304990e763e18d88863f070c6bd42e785ce3f642338fca85cf11ccbdb42978df60c420dfc1bf0ec502a63b38ab501522a1a0dfc76701522a9a067ca61014a2b5a025c04b140a30c2025c2e7179a012c63080cf17ca0a6463281bf18d20a5c55180a716120784506831e837f012c63080cf17ca0a6463282e7179a14245bb8c49015213f430081bf0a063dba0dfc04b18c2033c5f2829918ca0a5c551850905ce2f343008b7718b60c7c30680b5037e1d5c7dd40cf8096318406784351545033e0258c61019e10cc63240cf819e09f48cc82e7809631841738c69073a2fec14e881b0006319414d829315462f941f6c9cf11b6474cbf9439d96120b9c6348c4922460464369829d052631945f28785073a316c2fe89cf23e65ada1cec04b260a3182173c04b18c214245bb8c4905ce012c630850916ee0a6c55181dd26120a4c5f280b301ae1f2c8e68c4909fa254c4a5816d18b50c7e2138c3c85cf0454584419785ce4efc0dc839d1165012e1f68aa3063e2f340cb8c6500962ddc149884f17c90fb618f829b17990c7e0258b7710e2065c632804b16ee077c0098aa3014649cc45988b7239a454c06b8b0903725a14624423d867a1bfa0cbc29d053e2a8c0258b7703be2f3405184f70a5a22dc8a9829926322f92025c013009631a43ca875b179a065c6328601138a2a8c8df81e5014e08f462d952f23de47c495987610c16182445888b3116e2294440915308223bac1e792190ae200bc1f681b90162232c22784b68097065c632875b179a27143c3860310e60df41bb8bfb18420acc607804b00060cf458481e3027e239c18c87650ec2182c304860f116a22dc8568be5108623843378297063618d48358aa30ca205943ff404b8eb62f34439837718420df45fd82b3181e05ec27a86030f0e065c63281e907321dac8a193d30546012c14b8b0925822f92025c23b18ca2f3455182a1014e455c93992b32fd20a1c45a88b30eca04344218823027209d418f83cf009521ce27a819718ca1d6c5e6801325a62a8a3adc75b18d20a74632829b05262a8c5f281e513a11d6e12f89c5032e0a6c3ca829318ca2a8c8df8be50e62316c9a18c20847b13bc6244197853e2a8c0f2829d0f3e0a645e68be5014e02cc98c87c922a6474c45b831918d246fc62d84dd25321d6c140823b047a4d1c6104161916a22cc3f191cd02c206dc0cb487189e63122436c3d301aa02cc0f6829317c521a65838b090b722bea432cb07154201ac61748619d4e2fb242fc6791319162e1c081df09f217fc2c587612f4113563ca978326f21d321d5d3d1053e05dc497426d89aa0eac138826d1d31020e20c83bf26c65d8429c85370105213617182dd01b9212e1d48dab169120ee0a192729073183c206482d8bce17ac1014827956e2c8464d8caf13da32c2406c74d0a2918f631e80ee8ff7038c77447f780fa075cba747f58c3a186430d89952c810ec66ca926b07623efa231c46508c50406ada81008fd7187430d95b48fb31e1c3ec801302ca2a2a3ecc7d90fbb1f74545829f04d11f7614b8a8a8fb31e1c035940b128222c445b8b5f1092454c1e981b9037a35cc08482cd05be281ca098bbc82cb0594a0547d78aae153c8e38e028fab1e0cadf873e8fa7209ca8247b797da2e24ab080dc8f6b45b42f68c188f5f000c8d8467187ba00f4338918c8f5b290c3d68a4920651eb61378ef0886310c45fd47a38f6e23ca1efc3df105a0a023bfc293267d1dc66a684a68ecf02940538b5e8ec729fc5af475d95b201f4372473182865a7a397c76d0ee61de49e9877685c30b8416f8ede88a3109c228472b915a419c1fc90272f1e0432377cb7f00fa037236ec6ef0dba132a394c78508a5175645185d4820b0414af54181858e060455c471baf3a318c27d8c44811707dc045470583ea4e7a379cdcf02fa467a378cb0b0bfa2c1a374c0b301b24ac499a46e59f62103c76746d3858e1a64891807d1dbd1b4616391968077)) (q (ReplayFast.packedGroup 6 0x34c5ba80131542078408c917b01d35bdc02540d181a203a408bc34b103503a6009806f160e311c5fc8119002a19f439386991dbe552455081e100961e0cb158c5101d20344872819d1d3503a60688015188e01bc5fc867d160e1c9c0098aa103c20dfc5ba81eb2c7626bc40d87a100961a643c1962b18a25e14982926b1489034600a8c4700de2fe4583811900262a840f08c5f1fc613c43c388b5112e23e4b2f844501a20dfc5ba963b00965e1caa9962b0e8a1a8462881391b7a4612068cb07002a01bc5fc8c4709e2378c377963b009501be00a8b07188e03445e5806f01d2012c33b811718be4ec41598c1e822f5bcc03740e980de03a4b798c5e81d301bc0688bcb002a2c1c623801315423f8c45991cd2d5e0acc5ba8e7102c101be0688bcb002a2c1c6238013154203a4025806f067a206cb578c5f16ea3f8c1c091cf02c101be074804b01a22f2c00a8b07188e5abcbe78b7500de317a074cc0d01a200543938b07188e1e0c33b96210d4a0d0c5ba86cf022e23dc62c88d909ca1c1c0f7873a81a300545838c47032e2dd407480d1181a055c02586770d4a045c1a18c5903fa1c1c3ea4157832e5abc5ba40d18566034460f40e9832e2dd400a801315422c1c0f08c472d5e012c0748c1f071a07b40688c0d027e0d0c35295fb11fe0a4c31781c081a307b400a8709071a2c1c623819716ea5abc025867700262a840f08441068e5bcc3b6829318be2f8c7f184f120e202cc45a88b1116e146447c83c922a61d94afd8157081e03420f6c0150e122c1c623819716ea5abc02586770f06004c55081e1037205d462c81fd022e3034b798c5f215a05ce2078a5c822f00540098aa1160e0784623917b06865564084970918bd03a65838c47032e2dd4b57804b002a19dc3c1825f058e004c55081e1137e0d4414982b307062f8c6068857072202cc8bd813f06861a94aac80e9113e042408b95fb18be019cb8488ff0f5605cc62c4197802a004c5508b0703c2311c0f68379183e034c14982b318be2f8c6068fe3016622dc45e842f22a6062c0cb41ed802a311c27f8b0700262a840698c5f1fc622cc8e680a52b81067624d886482c313fc05195c0802b2c1c6238c67033a2dd408a8013154207840698c5f09e60a540e180150b4e012c3a7852f02c222d445987e3239a05146069599183e0e340b5968503da0a4c5f180b31236050462886bd2e365ccc8c7851926be181c82b92a08b4f06745ba8c4701a6317c279801315422c1c0f0834d1f6630bc432852d22aa21b200acc67052a07140e1819d16ea311c0698c5f09e62c1c08a8bf90dde0dec1b88bcb183e1c649c885d7002a428460640158696369c11485a70029175e633819d00fa2c1c6238b75022a012cbc381610dc90a56633819d16ea311c0698c5f09e61e54583811507320cf40b0804b0696575c6064161867a319c0ce8b75188e034c62f84f3160e04540098aa103c214bc0528160833b004c5508b0703c2311c28486c718be1e548df8c5909b614b445a88b1116e1f8c4529153033a2fe48d980f9037a06dc6068eeb2c76012ca6e875f2f4506760098aa1160e07842848c4718be07a43ca91bf18b2136c29688b524565c041a3800300961d3c37e419780262a8414992b517c5058e27c819681a7067402581631796004c5508c4701a60dd41bd83811036307c5fc8c67067a5bcc6068b07027e045481581fd0fbe1f8442091cd286a567c4a540d3988e034c5838c67033a012c36996212de63032069cc470312004c550816303da2f2c0fe829501a630bc24d8b0718a204540a096f525d5034e0fe801301a62a8214ac1fd002606240b1819d154207b40f88a3318b205b4750941f016a1fbc61d9153084e035461785d700ca34da0cec18900262a840b181ed179607c40ee970117f2311c1bd81fd023606743f79153052a30bc069c0d3160d0a560098aa1084e4db461d40d3822a034a0b1c18902c65f3c5fc8b07052a1f0c633429582c65f3c0c4970b160e2fe440d80131542008c377895306e2316460f84730e3246a414a8c3a82c7004c550829317c602cc1c8881b067a012c0b18bf92de63034583813f188e58843b48c6712a631620b1c2c700262a8440d833d03122c1cb8586d303fa02944a98c5908e605b461d8163084e2192369cbf90226062436946fd873e3032317c0b317c517ae15e875b201d0ae62ae82b904b90d8e2f5836281c748ec37f409d81c60274461427f93922f52071d0c1118654f495780e305420f1c94587af00ca2d0c02b912d04fa1bf440d827f179618bc0258af115162f243f5953b209a42f487c427fa09a43e4300827e918754f489748c18cb622b637e804a88eb393423a8e6e8263413c09840878006021c006935091471404120489f86864cca3e1c37f0ddd05161a1832081e74eac4fd80f302890b3e3e182ce89d713ac3648ec102ba3f7a275cedf02ba3b12231cd150bfa3292080c10108c5034e051806b01a5138e8d88a3b000907f626c84eb09c607a40fe880e89c7138c27584d91271138e44f8c4b09c6317244fc4fb09d2310a3d3c345009513ae275911b16da140462544eb9f421e9c27e8c450f4e13ac27e895318851e9e5b684e316e23e844a98b728e3b1c743d3489b96be2f240ef84d900262a2c7d78bc31136227c06b81b90166276c5db878d0532) (q (ReplayFast.packedGroup 6 0xf6c2e385cb0dfe3f3c6f4824f100d0d5e40d8356884b206c3228357ae7a110a18bc0230e3a262c88e430fa6aa218214dcd7708363dea01dc58323ba4d9c322879b07320714b7b973d10360104016802322d6118c01d83170a2a417201dc3db007612948f48ff883ff0a2450a41c78bda139a08fc07d09c9015630789a8805b00b4212802d0b02191402a95ff00465c7c08f913881df06ac2a4402d8c8a000440d80ef160a03bc016830f08ba07fc0e386e300020e640e1881b2dee0a6c011866f002a03845b9868f0d12318c23193910f0a30746fd816b06f246020e3c0ef005a1b8c0008399038a206c18781ff00aa16042d885d30a46367c381801501c2302c5f08c4f0d1e0e3c30786ab0e52318a077c30f08ba000414d881b0886171c37180010732071c0ec830f00461b5c2d8801506ae2d3407743578b6235dc1ab92dd25c910d6579972d14c10d5e30f91e083ff0c3c36b80012c0e10d42e396170cc20aa40ff86d700021b8c1ab89e888bb000402a85b486af1b5c371800100aa4b7c1ab86ff0732070c9c841ff8dae000421a830f0b8e585c33081ff05fa5cf4150443580021b5c3718581144a27a2187ca290002015414986fe805b000402a9192800300b400084330ad100b602a80011b521604375971f000257fc0118537023e34ba000c6eb0002000c023829d271d000632286eb0b0217447a783951c0215641a386eb0b0217442d0859f0b125c7caff830f24a20be421a839300aa2e9c82b87192b3a11745148f911d66437c8149127208e4104016826f0af20004a48827d229110960118424886b156418280030dd6160451486450086174421a84c8884b16047a79495084a1742317c7490d3101ce03980dc8b3b183c3c48638852f0d1c14b4463852a31142ce834d0d2200543cd8aff052a18bc54c846317b60a4c34f8065067e127c37f469f802a2a64b4f88b722a61e6c57f82950c5e16741a6869108c62f6c1498ca101a9118e15f80b32d3e5cb445b85b122a619742314691953218bc00a869f17b62db434880b307221e3457f89ab18825a7c923816b0286305a34fc293178618bc5b686918b3a0d3454c801525f2028c34891f1067e3ecc62546918b3a18bc14a84d92b8a447a2cec295188a18bc5b68a99002a16744278bda8b3b18bc149807d178605642ce8bf08c5f2a6457f80150c5e1a4400a8aff03c25abc3cd963b17862fc434f8c4b0bfe0df496993e909b224e4621469f97e230140eb94b5229a305c1b782a50c024222348c1e10f360a4c5ed89d11896075c8df8d2518861c0c804462f988a0a563178c4b15fe00543c2829505262f6c34884270bfa2a640f0931d2f7e30d2348c33f15320a4c5ed8aff03c202cc06c8bdb002a18f63e888e5139d118e19f80d8852b0a5400a862f08c618f45e14643936a23949fa463d95fe07840538a0d0afe01ec19f8e48852b18f4b578015157a2ab42ff837d052a2b2425090e2852b0f1c14a807b1d3118f6be78b6d15fe18f40898bf08c7b01f4317922f01b918be0f88aff002a1424b80807d0c5e0d2c31e8bc3236e254c1498bdb209e190c54c80a516d9190e06e8a9903c202cc06b87c923a647dc11d810324be190c09f8cd30961190e5c38cd706e232f231ec50903e25c0403e8aff002a2734300904f1db918be0f8922a8bd713dc52e45d78d4a0d0c5c945a789ea455a28cc78709ea282a282c4891fb90a8613d82a089cb36140ac8ede892701ecbb98b7b221e23a205cc785017111666368c9516262aa464d80b303c64a7418c406f869a01ba212c6430c790afe7f482bf1c390f2e1c1921d0d3d0e0e31596af00dd0cfe6138295953201ac57f408d811a0254212415f852a057c7a14267a0a6099c792429582be418a12ac2551cfa3a0212ac3cb079e42420f6c58505fa54220cec3930659065e0e681c7130d04e609c806f02b104e600a806f053a0374069cf0b24fe33a2068cbc917722f0c5e7916f177901de5e48af117722f3c3ec8bbe80df005431f8015053a01bcb1d955d067a04e40f48797053226bc068928901a613240be816920fe0a7c85a807704364e042a68d95032e4df46228a9915fe2f6c6028c43182e079409f871106de124a0cbc01517e24014666407781a601dc78940d395e22ee45e1811901a5034606896a902120cf412a8f1301a713640694139aaba0cf414c963b053a07a414f81a903563ed40b481092d523c4c5db8bc915162eec57883910166079409f845881a72f245dd95d715e101be00a829d03d20a6440d85090696034c6d4849d265e2e1449c81ab08fa1a44b54806f24ad034e40d834b0a120a6414e81e901a611f403781e90a0a04e489841578bd6260a09cc9af085a0fe2069c79725122874068d07b2c7a35848a0406fa0062f3c1b98bbc802b004c5508c47160e078400a806f17f204640688c0d027e0cfc8bd95130096317c069837f06e60df45ba8c1f179607ac1498be3074230bca7f84270a0a30ec62c83e52aee08ec83d928881a700545838c4701a2303409f806f17f20cfca898c5f023219f40698b750272141462c83a113ae30bc60f8427126244c209cc139002a2c1c62380d1181a04fc0378bf9067e544c62f80131542078408c917b009619f43938da929fe2e3ca9e88651d3504e600a8b07188e0344606813f00de2fe419f951318be) (ReplayFast.packedGroup 6 0x8c3a984d92c0a411438987151e221714083834f0c9e15ac0c6916100221ddc6908e6918f106368228f111e26293c63c4107a08a3c443898791136e0a7c27181071f923c4c2148c72829b0a7414c879106be0aec4c7875303ce12f429a96ab1b7a129c0e2814d029e0d8c251823103190aee1af829d05321e4414f96a900fa2874bea81e90b3e001c3a99605085206340d082ba86bf0a7414c97830f2218fc1d1807d2d5234d450e914106bd0e8e14e82992f061e44b988753136e411424984d91e2208641a38f1306de10b4681436f80962f243c582c486bf0a74272418d8b0e1d5a0b1c163085a309457d8013152a058c40d834b067a0a642168315092a07844d0804b17ae0bd40338069031a1f2444192fb266a03c61f480f0831b004c24780a7031903c61c891d311324ab42e1966b0746501c40983c901e21ec217ac1e101b21f343e487e323a6220c96d82f482c70d7c19e955d053a0dbc0098a9516d230b40b18bbe86df0a741af833d002630cc1b793210d6619146c9829916a65e7a1b7c93b177e2da419e8fc905665164609864506ea29bc3cf833d28b226dc14c86b519ee32e46168b9715963d621afc29d0b6a0d7c009955d01820dbc25691850f3e0a6431f864f13ca2ed4335436f80f61e7c22084ab0b7221842e3837d06de30cc1d58c128b8f1e7c22083150c56438c14c864521c215b42e38a3b099d171e870880b207916e62dc8e928183030464a45b99d6e09cc72145b586be0d2caae435f853a16d41a5879f002616e4bb98803053218fc3328f1106be27da2dcc5b50696004c03d893b1c7116d66168b69053a16d20ddc1bb2a6d16d62d280c10146077c2da8b41249a22dc8a9931905322c9a2dac04b2a6e22dc8a9931905322f5a060c01315522c4c64c9773018116960098a94891f125406b4281891e0a022d0c0a70a31167e28483cb0959166e76c8f2f02ba39122cbd3d102ee1d4a221c013088510f6009843c8b0304fc35382ab0caa0c6a2becff5073515d6875840f1e7d15a61e397690035156600986408aaf48cc9c1454987ba464a29bcf951db609ac7ef44b3853e181201ec03d0965148e3178dec8a0b02949b643df87220f7a1d9ca1d0765139e27a95fd0631137e74f83cf21f5125605980b5196d124e37f829f2aba48ea248c4a7232511d609d813d0f61119635282ee88bb5f84412413988ba0b4c7ce406f88ba0a6414e8393053e49b4037804b027211945dc847517fa0ddc9448bea88eb142433644658cf6119209ccc87125e047a037c62b0dc201bc09c857d190d119622e8edf05d204647c08af126fe057a22ec59b01b90e761ca83930739067e322819e887747d439d44259fae41c2210cdbd0929107e2778ae484cf09cc1334083878e020c74e43d98a1a415c28a43c38d92012a1b2c60112d90d8e1e8848b28a5084e109887486af122c6b543178e4a0c42185c5b900950bd697d85c325590af6bb0936307f259d4bb1810d002e007421d42a981fa1242137c48d0219001e00383d104de0a6e21083be84df001c1e884a509164a8c1df84191ea50976b7b84ac83d705dc17f8698800f09743d0853507a24cbc003881b03d60d3424e9471078507ae12e83d10f4214d499780072aae206c0f5810d02fa05e400984a307b20aa4137829a85530f44bae8499083e382431f898b1c1a00341348f132a8209f4249429b90360f443d08505023909be0f5810d0f42128c1b18f132ee62222003c3d10a6a14242ab85a5286247ec8ca817d0832001a12ec5352279093eaae829922e9080e4d891ed2395055e39a82d506a6194440e883503123c9a03ac081272a4902023d44f2ef20af201dc03d1426466a019c03b00660a4c023973d1f920a6440d82f480671e6c01d8399038a00cc016815704525c6435985a3238e003400c8203053a165c03a42038076011c1ab41578076011c957973d02ae20a487a4157808e00ecb9e84de808f0f6c01d973d0b9a1e6c01680332dee206c52d880d02ad00ee009802d0076173436f86f500661e6c0118047025e0a6c8854047808e00ec01986f5052600b42e6802304060aa42f2910a84071e6c232812e82af06d4231404780761734231802d00661bd41a5834d00761734023815703a617dcbc04157938e06b4097d26d08c500ee1a6834b0dea00cc016879b0046004c01d8047025e271c0d6839324da118c7fb8156825f00b401d804700264abc1a686f5006621840979781271a080c1d08c74840709bc23a412f80260d34430803b008e4abc1368c788077004c1a6834b0dea00cc016803b035a49b414e84628077097c00992af069a1bd4019802d0d820a7401d84632f024e3469088611cfe3ae42ba87350ca219fc478885d070a0d4c73a403b80260d34019802d04f2271c43092af0dea0a7423181b524da1b7c3cd83651d5100ce016803b049e1bd41a5834d145201f450e947103d2223cb6586450026118c185843d23d200cc097829304f60974b78923f1d5a34b47ff8860825f191437a82690196189c703820327ba04bc81191191a5a09bc22e430b849e0d3403e803b0696223c50e8a290dea00b41858317084a1396789889088bb34b47ff8bb8884b20b412d430b849e0d3403e834b111e287401d829304f620b412e91d10cd1093e01d802d0f365bdc1cc807d038628a418580fb084a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c149862085bb1b9c40d839b037e0b7408a8fd504b20fc47e184091dad0b762e18b0f16662cc4149884f164506fe12f84cf037e548c7b48d910cbd091e051824685931a3c0eb807d0f1e1d1c08e86b10d5e0e6c33286870d1a1eac0bfc2df05ba0b247cf8f83058205fc8ac47aba0261a3c0eb807d0eee05645f98fc7088e2fd23c8c68f03ae01f23bbc07b08c51da63c5887c89c7138c134475da61a16ea282c1dd0a091d6e2bd8c368b4f1e1c2d347598b064d7216dc66f05b5115e95784568e635cac398404d8d4e013237bc34327851bae00186f68abb157437540978f06025a326cd890dbe37921c4c3890aea0f3c08346178c8e19322cac5950c2d11961c784648aaf077c0ee85568a3f147c77544d3894a1bfa101c20309a510d621a8b048eaf376c7964745921606e452e472982b20372367d537116a23e4421878b068604fca1a80ad0a865062173d02526520b9a091c1230dc90ed61c880b30769121607e84bd090918be37683050c5e1a6403e87f7143a46fc1fe42e98a264c5428542e38d9e0b8c80382df20210b8e17482e3215d1b3e7c2884d0dc904d628487930ea6254c3a887151ea6391c1fe800f003a1b3c2c28f1304f62e4409a866116be31d4647811b1db11b3e3c987530d9e206c5158da88acb5a842b2471d88da410ca8e90f08b3f058c1a740138026167a2cbc0130b2d0ece00983b283d7004c0f5402380464afa187c013061d04be009812e886b004c21a40cf8026033a02dc01300b51c4e0098860832f004c0cb429580260a5222cc01308b1118e0098462857f004c15f42a180260a821e5c0130795040600981008dfb004c446435b80460d6a37ac01311151bbe0098e148153004c05446eb80461f5a371c013104d1b7e00995b48dbb008c36e41bf802606fa2ecc0130bb1121601184848997008c2654177802605da2b2c0230ac90cfe009833e8daf004c7d7419180260642369c0232041115e00984568d9f008c4bf40098026002235bc01321ad1ad600994668d3f004c49145ef804617ba348c01313491a260098fc889af008c26b412d802604b233fc0131fd1192600986488cdb008c85240c980460322335c023248519a60098efc8cc3004c49d465580462942327c0230d6d0ffe01183fe8c83004c70b46238046313230fc01314b1185e01189e68c27004cbb946058046267a2fbc023133517b6009963e8bcb008c3ac45d38046188a2e8c0132b5917360098a788b97004c90e41478046051a066c0130199171e0098a768b8b004c49345c38026299a2e0c013153516ee0098a8c8b73004c54745b580262a422c9c01314f915ae0098aac8ac7004c55b455780262aca2a9c01314c5149e0098ab48a2f004c56344e580262a4a24ac01314d5124e0098ac4891f004c54b4471802629b221fc01314f510de0098a828863004c54c43e980262aea1ecc013153d0eae0098a608747004c558439d802629921c1c013155d0db60098a7486c7004c538435f802629a217ac01315490aee0098ac2853f004c52f428f80262b5212cc013087d095e0098ad2849f004c55f418380262a720b3c01314e505368a18d5c820f412471d40f18026441a077c69d0b263d4a071c4cf1135031e19b8f731d123cfa03dc0c700f60a7414c80e309c6288c26880050d1e0bf423840e38532031c016829d00f65f5407186ff01de1a3c36c8d9300fa10dc12b8f1315b2321c06e40ef853a01ec07186ff0532031c40d8791004603c40b3945921660f440028a351e26041c707824f2a221d1c07741078d7a16ea078c29d00f6038c37f829910365f5406387912706129c0c682cb1e26089c12c825727c6005c38c851c81c754f403d829f053a206cbea80e3099e226c2b1407b853a031c6a88645053201ec1c980f1060a3b1c7898a35040e1eb4163862b200203fc28b83c7079e4abc13640f19aa23c4c07887910aae49ec12b832d030503c630b836d051e17040c1407b81e20a7cbb9807b020e05340638d5105320aec28480df02ee36fc21842bb96be01f456c8e51289a395a0a6c0f1020e031c14f81d70db61a1c34692af16be01f428d97730d3a3942078c107018e03c40eb84330dda1b6c343868d09a201f428d83d90ac503c65788107069e0c542148299067a0a7c0258bb717822aac309829f151607844c483c708660bd45e4806900ce1e2ca9b81fd2776384c07888b0820f031c34783470006041c219836e820f0a7c1a3833d2ee62efc5788299053e2a2c5db8bbb03c202cc9839356818f191414e97830f220a7c0a68107131e0c440f382bb018e0c4c37f803f1dd227cc5a18867100d031e083978305320a748228f110f22263c0a683110a4e1d4c14f839300060d1c14b85531e26031cada842d11350aee08381e72d565e0c3c8898f029a0c4429389b70ea619ac29a82bb07260a5c0e88dbc8577041c3a985350f2226dc0a683110cd6079cb55922b038a36f2083c29d05325e0c8228f11020e5f5435a84e31e2606368d3875c820f063415d8753020e0534a2984291d164e2215dd045020e1e444db8753029a5e0c0c685350532036ca29806f08522f6c6658cc119924f24662418d831a1d4c08385352c0a127c1c188ba831b1d4c083853503ce58143c889b705320a7c1a784a7029e51346de8429122a56d41ce4107829a0a7414c97830f22) (ReplayFast.packedGroup 6 0xa5c09384b300de55745af855700ca0f8c14c81b2811f023c11780cd00ca10cc0cd806f07c60a5c5af82990aae06ce3ee8bc10dd22eda066c21f22da09ec04780050fea06cc037879f00f60a6406691a6836745b410f806f011e066c13d843311363cc20cdc08f2ab9049e002806f043e45b41f1822304f62f040938894819b08c433285e9207e26541fd408f80de0a741c98299177218fc03d879f043e06cc3b99785054e066c04781cd23aa01f40c0408f80f606cc3b99785054e066c3cf821f22da01bc1b58f5b011e0ad42f680cd05ba461c2b942b5af0a1e7c086832b069e3f8416982b505bb0ecc26442b5a30e0ad2169c8ed056b06045dc42a787f64dd4047c017003a023c79b810c836701ec3cf806f07c64a046bb811d07f65d84007808f030a24e40d98b5f1ca2184c2198bb717822f2451e8bce852f4b5c10fc21f00060a7472f4231846625cc118421f853a087a127d1032335087e10f928b1066160c3428005001e1fd42d183ff0ba9087e10f822f90360efa10fc24f1cbe087caae91171e621b5c19b421f8866557403d8514818f168c4198583001e1b72037c21f04be1e7c31f8645018e0e4c78984a30f5e000c6a8821b22c21534007801107f610a420c8e730b3e39a43cf86e11a9a131cbb5806f067e2222063c21f1e260a6412f822f0852031c127c96b0a9a06141fd40c784be0a643cf84e31aba087c401864504be19a4063422fa55e03c477b421f84be1a2a102ce0f1de608c2100ce23052d07e633d82d31d55075eb77850a83a73d142018f4a837f003c7d3419b8dce1a5a0bfc2ff06923e4a0bec5c924260a420bcce8f0273152495740f19036110c14e8042818b531426440439036110c40d879f01e20efc30d829900f605e434492af1d2e4d7c09c86b30df219942528c83231e46bc062871f03da2d4c1008043045d04e640d813881e319140784179903605e40be918f2dee01f417f8033141105f609c829d088505e6078829d1036105c2694061868e463c15a9733029e1af40f4812b00b204340bc817d00c24a842f24139895a1a22098c1e9020a084c064890880bb017436941039cc2041a080c40521dd039e6ca8c192dfa043204bc7830d461aa404b83eb2d6e226431686ca81cb10bc1e494b308ea204a05ac0a5016a22aa05dc6a326f606f428f407589f249cc45988d9239a22c442488bd0f0e0e34bdd931b02d6066c384885301321cfc328892b076a0f2405880748117022c05d8033127902ee1a6808b8176007c69281d319f20e4c504860503ce1c543a9878f136e0ec400f80bb03a6079c6c184a11f32022c00f80bb03a601ec692860503ce360c25087150e3233e4b0287530f1e26dc072907f0d2103961c98a0928e20684476914b01ca097cb548f1281cb1284504840105260812045c01f0176349438a871903ce074c6c18a090ea61814937914d00f6118c09c807d034251c467c839311da452c50e976b0ab64f7c25082590196338415080410266039c0728a450cea0404235802f080a3bfc786808b1ebd040623590d105aa4252072d0771e92102468d40bb8176007c1e58f988177007c69280bb0066472205dc01f0a6a1d4a00fc02d003e0394080801f0d1e0394b9f972f288236a43c880bb0eee075c36d96a120ae0b5c0988bf517ee2d8c2708fd08203482440740e580f61bb440d844301761e4407286d90d1a0404376881b246e007c82b913b0b120e6c3bb81d70d820f1c24f926f1f220b8c17341018eea007c40740bb8d1a1a3c10f878f003e003c05d86d90ea21c5c15340e5aa7a02ee89c801f8d1e007c0eb807d0e51007e0df817f049e02ec34781d700fa1a3434385d30a06409c3bb81190a36007c347878f0d8200cc40d81f10dda0d2c08181011faa3f4c7e180e51f3e3f1c2b6843d0bbe3e340fc8657078e5d3205dc24f0d0e1a340bf851b003e174c30384d903ae0b7414f839d08e2171c1b880bb092a0b7c1b6867f0a5a5a1c45888830806105216fc4710d1e075c30f807d0a06206c3df81670dda163a16ec24f0d1e075c03e817f0eee0b7428182df0236029440d86ed1dad0b7e343868d003e174c3bc84d90eee1a3c0eb8adb15c62ba4aef933707ca2b844429577024e1894453823b04460f049118169039612d419c84470dda461457342dd8d0e1a340bf851b003e174c30384d903ae1b0416e8aeb15da2b6c57181e50f1a27246d7972d01660b7a16ec24f0d0e1a340bf851b003e174c1b882dd168a255c5948b3b0e622d1a16ec1dd0d0e1a340bf851b09b20b745ac852d116e454c28242dd8d0e1a340bf801f15e613640bf86070d822c1405a81dd07d1093e343868d02fe146c00f85d30c0e136434781d70d82093c56e85c316662c8c59681dd01660b7459883e98f1a54044e48daf05bf5a1c709856d1b890b762e18503165e14149589336849f1a3c0eb8b630d1e075c03e86870d1a05fc28d85d30eee045416e825907d2140c813824f07ca14d47e142dd85be1a3c346868702fe174c3bb81150a060b7216fc6870d1a05fc28d80150d1e1ddc26c8bf7022a1e34052874485bb2fd42398bee8207040c160946b0dbe462a164c5e7229106fe0bf86870d1a146c2e9825882ff1d1c373839b23260b2434781d700fa1e3c3a386e700f6206c346811d0bee1abc1cd86650eee1a1c0bf81bf05ba)) (q (ReplayFast.packedGroup 6 0xb4c28481e72c0a024c93581a504322874789844106dd0b669a096a10f2a07a404981a885a736dc2cb921e856b000c69941658f1a0592154c08b18c501563068054854f0c2c00a42a184be0112002c005055104be002812e852b001414a429d800a118a14cc005054100560028014852f0014656428f800a1bf204ec005013909be00286f484d300145e54259800a21a2122c00526a508ce00286e284630014378422f800a1762110c0050c29087e00282d8841f00143b1420d800a115a105c0050ca5081600286b683df001435a41d9800a1a420e9c0050e9d073e00281ee839b001486541c9800a18a20d9c0050b8d066e0028b3e832b001459b418d800a2bb20bec005051d058e0028ce2829300145aa4127800a2eca080c0050879038e0028b5c80bb001468f403d800a336201ac00519cd007600280db003a00f42818e472ec60a44150805d007a14d4001803480bb206c01ec005005a007406d801f04b2106401e805d2faa040425392011f160d6c03e822701370564372405d800a00f402e8259083a036c34e801f02c500f6071809b0292001401e805d04b2106406d869d003e049c916403d81c6026c02e803d245a052201ec0e3013600f40a4c29328ca09ea01ec00501c6097c04d805d04b210642098443078e00b400e801f06a2488c717919300961f3c1a283e102ee1c9c01e95291da63b1c1c2885510b621643d2886b100a08341d3871d1f05049e17c832502923752071c00500ba096420e8419003a036c34e80e3072604341958127000a0be42ec82af24bd049e00f834e81c7049c04d87491aba038a093c0050136017412c841d0832036c34e8749003e049c0b18d5d2402226c11382ca82c70e4c13784a6824f0174016801d01b61a743a4801f0d26001412c841d0886036c253866b091a040495184c8813716143a480db0e021d1c00f809b0a8a5f54080814b2165026e0028259003a110c01680db0e92007c6f6800305fa269c6ae922b066a01940ec9193000a012c3a790791efe14cc45b9153218619041d5405d800a070c0e587b501b61d2412c8d95003a10740e3804504f6007c6f68163020101160028268803b00143a48747044200741ad85db01b61c0434e94a9248a0b1c111801f0e4e4944093818902ee172c28483c704b2104c20c83f502c6017418483291a6248d411986bf008a006489d827b1e2609f423c97570fba26b4a94817d013606341088801100a205c3d28859048a0ebc1c59058831b06341d7887710422174122838b1fd50636207901a82fb3ce41c5885510b21e9440283af04163b9a02ed75f034601720b1c0031ab9049e00e87490e8e08841ad8101024e051e001881a824f1d243a38221003a0d6c080814701b61c0434e94a9248a09ec0934147800a14d429c8503003e007406d869d295249443a4874704420d6c21e872b066216a491a83e0824f00143a487470442036c380801d0d3a52a49228f1306b6040429a801f24a2104c20c8427255e020c33094a71c863bb422a8f4682030014806825881cf3e4c11b401d8e92007c06d8ded270636543a382210e021a7400e827b0ace5d9c1978dc8803b1d2400e91bf003e036c6f6874704424e0c6ca869d0f8a3c4c0c683290726082200ec0e7003e4e0c6ca83fd0a1a003c00e81330991039e00f938301b61a743a48747044214e407383312ad5036e002841b01b659d201ac7490a7259dc01a40f18f2a159206dc50304b1033639a8574818b001422140c1800a0962047c147066501ee2c292050d2a022c2c2807b05fa497a03dd2050d3501be35e872529c9012633c8262806b1c046f6808b2d7100160028049006a3d4c31f808f00de000c2918a4500f60a743e9406f811e0124885806f07a254f4754864526ba18ac80081cf20da04040e9408f811e001412f82190092442c7a9853500f6031428a408f84be01248858f5300de14d431f8647006a01ec14c8515094e3c4c37d81c90c2d01be024910b1ea614d4256803580de03041e380050dda023c36080491ea654f401a80cd0116531201ac64527be01249ae862b200200d42a088d110124d5410740cd8092023c03780c11ea600143708617093e036c066879707260a7425184c8819b131469540c180de001495786ed00920d34754829d000a0124389830f2262291410c9386811f012488580492e2900160248f530c8e0014219807b1aba1452002c049000a19149ae400580923d4c04780050182442c7ab8ce1079e058a060c08f00923aa2047d2af07ba01be88580498c8a023c0248429255e001407885690092023c21492af000a03046dc806f053a0334aae8b5f032a137a078c08f085a10a4037807b05320a743098458819b012404784290f3e0a64078820481831064047404980920d34047842d085201bc14e807b00ed012614e808f085a0cf403780c100f62f2402487dd02ca2bc2060c08f085210b4037833d0181023e8b6821f04f6049c21980cd011e01bc1f1807b069a0a643ee8bc917822edc0248a56824f01bc3ee8127077e1e74957819b002e19140be95f11b022a020bec06f0c2605f41df83e3260a2d7c0ee81b283370efc066808f00de0fe44a9834d068e4c1480f417da55e03348b6861d03360fec2aa85e902fa1774540419b8c3a4abc8b6800f003a27ac32285c91501049e0378bbe819b) (q (ReplayFast.packedGroup 6 0x453c0918d11003a06aa091d383143a0ff488584991e55046e08d84f30d820b1c33d818900fa3b7c34c81df234622cc8e688b523f2225c23b84450a520494091829308722bc2092c18903365cfc00e92f70a19048e1d5894315f21cc4579411f85262c9208bc3410159044634c973f003a3442085c07100021a6408f408386fe09042fe891122ed00a6014800117fa042c014807100021a640418bfa821711f40144005884e52b4897849b0602119c002912481e31a8cafd407580ea042c4b040ed87225a7cb9688b5116211bc47c915e805300a45f840b98172211203ad273116647340f280750222283a05cc6a5071e49cc45988d9116a23e442187e311621e341a1943527ce575c2eb95830ca203b403485b72976204c40887db11ae20dc0928683056211bcbdd402981722ee41498bd117ee13bc0788b63002a2fdcac588b711c222c48e988bd0c1e0e4405c81e90b7207940598daf13925cb48fb8599010200a40fb8af501ca050c0b48beb139e4d0c0d48bfd0a0e2fd207ac1d9221103c65fb818901e20a4c11040f181722ee204dc3150d8201f4113834f013503be05285ea8173005430081fd17ee02e400585b8817f0b4c96c400b8f1a079493997e92566029c8ab88b5116222cc45e932d0eca1d84306860b0c12297442488a5104622040dc81bd015e02c40178411079e15c406d80e9096e0fbc9d6887f0f6602fc3fc82ad0e1a002c32c40e981860fbc9d6886f0f66218c3fc844d074d036e0f981f704e9030e2278863074e112c224920e801715c41e780c3101202fc9fe827503ee0d4c00580db07de21ec43788d710c61d6c51080f481b712dc22788eb0eb5030e43f88f107de1d6c25b40bf9042202412493fd04e902e65fb878d0bfe16e40f280b924e64b4cbf492b3084a22cc99683770c1618242b78823014e169c2d080af005e0f3c05f827503aa19dc3de40bf83ee092440f915b10d622fc33983a681731c9c667409d8e6e5a32041c6c10e4e047a03cca09100d01c640d808329fe12841a68079025a01c203cc08329fe128421381f10f4201e415e84bb025e489c0c2807080f3020c250910a80e301c436d834d0106109c01980012e6e5d3c0f887a10a7e0f841d4807903920a4c14493811e2609a45e081cf179e02e43ee407988a2442a038c083084e07c43d0853f00660a541a6879900e201e435d86ad013a4e941f0866323ae193204ec6bb28e20f12041c34d052a1e840418da9093a1b8404e8a1d00fa3d4c982926a813b00046d48b8f020207c43d08f53083610746c493a48107027429a8117069a00cc0f89471143a01f498281a1017e01c404188ec817f4c14000974f0aed027629a8101069a00cc3d08001013a5d3c36d910b0836365408e84c105d1027614a81f10f424e9403880791b1210749be407b9c0e0a62000c07b0002027440d407b80f600043c985030a1245a429a81e724d6442a000c07b0a6a02fc000807b0a6a140c29c87932de65e0c188960525e6020ebb1910a8003030c03d80831036000404580db2c0a5d742288d1081b700040f3408f80665d72041c08f0a12036cab1807b0a6a442c03d8535255e020a06dc07b0a6a1b52061c50902b1023e284808f02b23442004c009255d023e03d801d01b6079c228407b81161e4c3a880e903f64cf404780c300f503a640d87930ea24cf4047807b0006030e7be827b012a3d4a04ec3050a8d023e149807b9b52011404587930a7a395403d973f0ea61d44b5093410d261c54b79881b2a7a000c444808f1e2628d4143872104b615941ab810c811f1e4c309842701dd01eea9e888900f604d41d0833e80f7022c3c9874b12a6109c1fb8f5280af09e403d405383b2442a028c6992ba244d201fc60f12ed008e0c5827b04760f7a004c0230012056c09c40238012056c0298023007e2d0c12740238012008c047805102b601941ee8585005a2d0c02b829300a609e4bfd809d2faa0c1c0d584c91036531204ec81b0cde027407880bf803a442a04eccd10d82264c00a9079017e13e413f84e4811f50940044053a3ce0022028c009007e0f74a1180510f8e012a028c00902b603a4004815b103614541ee913880770fc406040239446002600480510f5e0f74029928b0cb600ec011875710e2350a029c3dd00121ebc94588ac80a31ebc01f821d0a9a2d0c0c287fb23360114061869f00a607a482f402382463f4a004c009053a00fc0c2805707ba01445a1827905be023c1868a270caa08540cb800900ca008c40d8aff0922012c60286cf1efd008e00a85ef0c9e219c2aa81c70eda079c40d8bdb1aba0e6428a81c31eca008c5d08437009e2722047c7fb030a2d0c16f803f00a2002413c92cd0a9e023c160886703ce1cbc08f408f859e2fc2028c00904f20b7c01f83030006153c0c2919b072a0e4c0298051011e0f746908bf0811f4bfc2fa832d29c65e0c289891d1ea5002616f803f07ba06d4936808f0606153c3fd84bf0011023e13c82df07ba49b4333803f013a2d0c0c28935011d02769c6806502f20b8493689f906224af492491e5013a2fea16fc2fb007e0f745a180570ab200ecaa5919b228e44f4001910310365bdc6ae893903d21db424b84910ef641743a142dd8f2a00743a6409d8d92027216cc7952faa206c87f42d385a6007416c42d381165f54439879503d2) (ReplayFast.packedGroup 6 0x86c2a680e9064e368c1fe8393099a0432074c02904be01141468803031e1e9a071c041001e0c4410b832f0995024e3088237062215542d58807235e0ff2030c0c304be002404986ff03d25bdc40d80e32d525b942a5854d094e44fc030820881c7030c04981e910365f545d640db82be4f7c36485370aea3a2489084eb249d024e12f81e9008a0a341ca82b50652086404981a48187097c05fc7c51e2501e63cd95b100f102ee2f08fda81630a4402240af850e0112056cab9062600a2039c0730eaa1f042768924807300e400a40538f0a14041c088a311ca2444968403980a600e42fe8601163a0004590405380722c1400083ab00a61d9c57f80ad15de13f4ade40ad95fe0eac029876709f656f2029c053015a000458540ad80722c12029c03900a64c14582405395e2014c58180ad15f9014e01c8b050f422bc40f480530d820e6419e842704b24d6c46f88f9108e2bfa029c053009502b63c286010c85014e01c8071160900e61d58039014e2bc201cc0450a520304029860100720eac0f280af015a0edc7f983e305a6139c1d580bb016249ca05dc8b311021044058c4ef169d02be58083ab015a02bc44c8954815f0eac0298039078e00bc26c84f509de02bc1698b4e815f032c313852901e900be300936b03ca1e34939836522ae2974bf488b3037a02bc058802f0eca182c30488231102036c208857101d20f8c340848080a70eac0f2894900a62c8482a85fd063225bc45a88b3161a2274440841107c602b41e380bb08263fcc1d483b71632146421288e7037a02bc058857b0eca182c304848123e200bc07440bb875607940298b21063222dc47085fd0f1a4fd458a40ad8a520312029c0390756079429480c1018a02fc1698b1b09ba36bc5868ff301160ea41db80bb163d00e63c683ab0072014c2fe860116422d7c58d884f161a022c58f80e30a520eac3b380c107e60fc45af84f7162e02b406191d91299030e2368d8b003a3d72056c7450755014e29483ab0ece030449b80ad16be2c3427b89510322032c459888108220f8c02940ad875602b427b92f925960dec00540ad8a520314060841f075624dc56d893f078e104c0f2878d24e60d948ab97e914ba22d445987650c1618240de80af016200bc44e8881082215c41f180e91fe60ea41db848115cd00e629483ab0ece03141e381e50f1a13746b288b1116e22948a988e100722d7c49f860106ca455c50880d70ae200bc3b0860b0c1206e405780b1018612da01cc3ab1aca22cc8e688b1114a1d9c26e8daf0a5203141e3878d02da242c6ac80ad0bfa18045908949161a022c58f80e307c64b3c236803881c7180429483ab0ece031406081e51fe60ea41db80bb81762c6201cc5f30bf605b46b288b1114a22d447c84dd0f1a100c01c83a7137a4b3c431870b249e1ff48be82ed0b661b32056c3ab0ece137425785290a1a3dba055d3bf116623648e688b1109213e438483790a624c6c50792070a8600a202dc0ab160219ec05580ad01c61114360805b08c2158416382cd0d8e224a071c0ad0f16045c1d581e501c65a7c94c914f09b6052208bc0ad0d8214a4055805b0cf622d447c811b06c62d2c19e81168237079405680ab00b614a433d86c1022e0cf4b3c8b00822f129c08482c72faa1a646f540ab823614a433d86c1023e02ac14f818d2d3e22d445888f91106045c56f86bd029e4fb48c283a9095a36acb328ae281571b04294805b021202ac08f81230d4246d421041238d8e537208fc0ab015a047c2cb916727a1047e05580ad088a21cc09181e5023e05240cd84db2bda4dbc29741238f1612540b3817509b61c44bba84b6823f1b1c3c5867b2d3e22d445888b711f222944708b93025a1d7c3b284db096e18dc0dc8172815b016c16381588157046c33d82c7015602b407188b3116e2364470811f234a048c577818d127e157c5af82930e622b6a091c05b058e02ac08f91a50212281a08fc67b015a1b04163869900b6042475581f9059a270c58540ad823610fc14f81e902360a7c02d810922de4a2424a40ab8d821e2c294867b024602ac1a080ad11fe22e4071843f09e214aa071c1e52d3e4c4407140ab86be06544a78b3909e245bcb9a811e80b70b1c33d86c101561a642948135036610fc02d84a702b5016e0558135087e04bc163867b0d821a6476f807d0f16016c1af85cd2ce61a940569559092a23d40d8884106360a8c1a7814c80b706cc163807d03d22874294814f0a5645bc45a88b3116e125444b88d911c2149423b855f088a154c8c293ed052612b41db805a826b005433d812f03ca14bc45a88f9022e04d48b797350316253c08fcb3516221cc408f418b825e04d433d81e50a5e22d444b8477088a22c444182c70d8202ac34c852902b612b425386bd029e4fb4b3283a91b562bf20adc5fd225d04d633d812f03ca14bc45a889708ee111447c81171162220c16386c1015614a459c813516a238f43b44135a30a1af40a793ed095a5994425412f815613c458540ab89de02aa096c873160502ae294878b0cf60b1c360852b116a225c47c8477022e11140558edf00fa1b1c9f28af70246069a092c3b91f7102ae360867b02361e2c29588b5112e11dc22288f9022e02aa091d18514024fb2055c529058e0304091807d15be344400e841901563f42091c2c70d8e)))) (q (q (ReplayFast.packedGroup 6 0x76c1d5405d802a026c02e80610096014c154409b8d820174030808d8022129a029c5ff00a60f62030c00700c2007c0ed808d002a17fc0858095014628342bf838114621fcc0b040958f0610c4b1087410b6a0acc272408d802a007c0ed806100e2000412f804504fa0044003878905ea042c6258c5501460b1c08a86a302825bcc4c98c1122f251e493084690fbe4bac420889906ea03ca02ec011000e0f1c02e80712dea012c0388b6d0002097c022827d002a2b5c5b7810b16f22ec407896f30cee17fc47a88fd16ca11fc42088e128124fd44d4405d800e2dca008c007093600445b98015000e00442c983c7000e127c24d8011003e01741db8413001a5a7cb9588b722a60f6c05386011e963c0c7b9976f01a9017615f82a1002a2dacac788b722a622c444188b5107a09f423c800d2f9a012c2c98b6d281a36acbe182712b4e0bcc42280292e662d92008c01f093619fc24f800700220174025808d180a1b3c04d408d822a13cc29788b50fc6051400a82470b6901760069733070e00a2008c49b093e311408a805d0021021ebc1922b0e32021a02ec04b04be0114006837b00525ccc1c0837519a2302c09f83210fbe1f9c42088ff1c360a8c046816300ba18cc92d97830d720d6a046c6a522be318c1ac8c1c810f070cb7d40118936127c08a8011000e318404686e522d2097c85888031e520b2c051950709aa021a046c00704be0e541c980dd094645a424c925704c6135433b8c628023126c24f800d067a4f8c7bf40078186001c0018d5d0ed6206cb5781e90176023405780110352069408684a70cda121c04a94c28023030c00380031aba1db4b5780bb001a097c0e5817b0e420ce42a6831f2dca525400840af811a030c00380031aba1dbc006825f01610236061825f13320112003c25f1e2602bc78980bf01865abc0f480bb04be001ca4a808d140e42e2046c1e904be3c4c06196af017e001c05d949527ba003417f8121060a4a8c19a814d10362e0411780c0800f3c4c12f80450512031c12f80c307ba5abc0f4800d0256001c48b945503d20f7412f80c3000e003409589171e260114144849b0cda023406040c7940e005a061c0271e260a8414381e900520a240618395065a02ec5c7825f055e4d52061c0271e260a8414381e9001a097c165881b2dee089c9d984a6804f00a40f4825f2702086cb54854d0a9e281c83f90b925fe009c0af40bf84be003c02240bb84be004c1698001008a31ec06040ad801e003412f8e07243e31ea03fc5ff06fa365a00fc25f0071006600683ba801f007c03c86c12eba024c03f92af015a003c00c857504be000c6a8821900523a2484f40ad80f2007c95786c12eba36ca03fc0790d825d7412f881b00fe003c344401f803e02b47aa401f803e02b600080c4803f007c056802900f200543c48c3306fa19e405d8c2527ea237c4b288dc817716940068e070476029c0fe8276815b4a5403c401f84be02b419e868900f21b04bae800d001e206c00f40ad815a01e4360975d001a003c70383bf1036000c78940ada32602a600184ce81271b04153400f80f21b042568093255e0a24143825f10360e541c980031aa208648b0802904360cb41c4800f0a9a096c50387b681270a1c03c86c101520e4c04980bf0951024e03c86c10f5a024c000820b04b20a1c95780a9072609b413e82c7015a0ddc1c082a70dde304c910928904a202ea05fc00d04be4ecc1a740bb8cda12a2056c0ad2976457440093fd1e0e3b92056c00d01fe3f92054c0790d82003440d84ab27c601e436082cb0f5a0a9c6f34093a8ba01e2043c60304ad0046167801080ff003400f4079818a0186038804a803f381c1df400d801a007c78940598002128434c400d801a097c0f887a10946241440d8d51010e000c0af8029004f0b6c0138267211209ac828402785b63c5c1768ecc803f097c1428044801b009c00f85ad00b208d400681d91cd1009eb73801f801a097c0608ff30089006649283cf04ca15d483982612ad1005e056839507260604100802880230c44014400d802e097c3e2800d1aa23c4a006c01f0032097c022828d002e1f1440d8f132a0e4e04a2482fd001a00440138043103601843ca922b21664d0482b89fd038a1082030cf4f01cd010e00e8514804f206c6ae81ab09921db403f401f84be005c26880be8033030c12f80710f36005c00f8045051a1f1400484d12a0e4e046a894490afa5abc4018011111200e4494829d223e057405d859b04e6037200bc25f0186011414680170d0a031c10740178186097c0219161000608742a68061008a0a343e288031036009c1cc81c30126022c67c818f06d6005c00c807907fa0c4428a82028127057c04980db21fe097c0548b8d052e2e94a7185111edd036e12f86c91d121b5cb914093878615d2013c25f0186010c8b080030f8a200c0af821d0a9a152c030804505161db41cb80930456009c88691690621024e12f87950f360e5c3e282370412005c6ca83fd29c63cf488b86c91719010e12f80c300c20114145828d00121f14006800f002201040498395072e1e6c0218611046e0c442aa934b20d1010e12f8803008a010c01c83c701c60b1c18882b30a423f9c0c384c301b61f9462440e38f4e00a2049c0c300820044007800d04be0114145828d0f8a00e4049822d01c6) (q (ReplayFast.packedGroup 6 0x1417b8305000607bc0158011094e0d1c1ca836f1cc618d4149827b238a0104b028124808306840028129094e19c428586fb08b6161c1e880c10262135a01ec3f30cd900ae1ed81ee802730cc00a821f25660334b464005800a14d400983d1000a01f400984a509160a6c9514005802600f400983d100fa14f429d8001002601c434c8005005251c42548e0909161224241811d02020a3c20c8da106c24654020827b1ff65b9c037834e803700c42d2401380fa00141498049005607a450e801b00260a6401d8059093e58eca388079265e05ec47681d10f6a075a03cd32505921dc202cc02b069e012450e839500360a64a3884a7029e4fb435e805929ca157428e923f0e464c9202cc0fd28e2012401581e9143a0e5400d829909324d3c0c982b90b0e026c19d842301810126015801b0532126401493051c8e4d52015c81b007600ac03e8d5d0f020014b7b8015009601240718e3d07561f3c5798b05086a2be40f2958f0d8a20e2024d6f70d3200a48918a46807700ecbea807c80770004009801b093201f48dc808b069e129c1ca92a1029e0f5ca72401380fa4abc00d8029002600ec024819f205e1d4c02c8f3c80930124b7b975c80934abc01d8013003600a417280492dee4c8201dc4992dee037a009d2af003600a4009803b005a12643dd403b811e40ba009c013093200ea009c0130077206c12e4013807606840d1801300f214d44e9929f035901e6a3881d106460d3c476849d18a500ee009803b0a6a12940a78c528077006c002827b25460a1c01492af02064714187401b80824cec01d801b026603dc29a89d28037476c3a9803b25220024014801b1e7a2a0402ccc3306e64cbc609401b8012001494891db00761d4c13c804104be461c905824d00362e0c79e401b9b723a8c69d82551152055c00d40498ea61ccc4b88c32807700241e393670a9a152c020947100fa0bec09980f70056471c0f489170766136429a8c1900760cf4b7b845d044d00ee02093670a9651c48e382fb252200148ed93df267609e401481090092002489887591d5229141ae82d51df207d42c8803b15fe575c3d14049a2621d64522835d05aa3be40fa8591188a00ee33d846b0ffe38847b0402b8526001603e8079067a01240088029021200ec0008059001e126c25087d3072a4c1400082690056327c65385fd000900ae000803904d200ac652856b19461e145d7402b800200e4134802b03c20014b2a8296807700e403c833d0092004404981090076127c3768bc904d21e34a0c8a09191100ee03c8219012654a403e833d009200441ee8029021202b401d8ea922624d54800935d0cde07ac04283cd05a2423484984091e3100ee05684a700fa287403c821901265dac31782d30b0e0e54285803b0182106c0a540ad80fa01240088f5305a61f4c34c8c71211501e603e804900225f5445086990fa6469c523404980921b0403c409b890a27c48e54049895a024c0008699013608640568535255e0004014902f186602bc0248078815f4abc0008a812db23e6c6f040ad8136086400086990052040420c93548137024c05f820c812700cc72a403d87a20312018c051078e5d74056803d002a0c2c02580150f120f1c05f861300020a4c40d85752de60cf404982f50b6a16ec352860f00621cb43184093802a1e240358b0b15e62bdc1c8949b0c1e1a9446f845311f228ba01ec04b01260f1cbae92af01363a3c76080af1d8602b40288001017e0d1c083873504660a4c585803d03c20bd201ec093007a04dc3c48014807b00f415d80bd196502be02896f5012602b416383c7255e5d7405f8e8f00060c147608e6b020e396c2bc80370422201442c8eb5292e3aec39c80b6815b0f1c957805100025d7401480ad0096024c057810705d60bb416a8e6b1cb60bec74040af8d323b0a056c04b002a0f1c05f8613013600a40288001052602bc03585bb015a0bd2057c04b002a00045858af3015b19e49e0409badea014204bcbcf05262f9a039c0150fba2f245e78bc30cee5a32028c3c7018900ae134856300e60eaa007c00f07ba12841ed853507a200ac149800110362f0c88b8889039e2f3c27d913500a243f433b8003264e40c2015c00109421a640158305103500ae25080970a6a000400781ab01362d7c0e7802a8137109c67240978002051c34c40738706149c03983a2801f0044007408d871e1aac177407598f6442a039c677012d01760b5878509f214c403a404f93465a7a00cc575020e00647a04035872a0672008c01100ba14a4253808b00ba14a40038515009e00d414e825f0022001c11f8073069a01f401487e508c208e43684073806a004411f804f00661e6c12f800713623b8c022879b0732070c0198cf906d20dac14e82530c461f9403e82fb2f25013e019803501161e6c02e85290022001c00683dd0dda1b641cc81c3038a08a4046850f009e01ccbfd83690eea026c03e859507a216ba04dc25f007219a42cd40738a1e097c0f6881500e607fc022408d84be538cb7896ef03fe081a01ac03501160174294808c806b01742948011000e097c2539101053a01140568035262213c445988d9002a17fc2a897cd09264be45c54035806a2de404d8375184500d6093817d006a13cc05183752c9d026e3c684f324a64b2c00f88b30a2e0454aea406183ba) (ReplayFast.packedGroup 6 0x20d406b40278bfa0052010c005000200e400a80270042206c00196f3067a0054038804b0f1219dc17a8c1116f2078409f86a5260a0e7c3008c5d1056221c04b93370c1e01b48fb8c3f044608ec03d40279036001400196f30036136400a807100961e24000803900c2009433b811505ea30441cf81450dee1f343f6882b0fbe1f9c316891f1082119404b94350e0647dc151835504760d9c611402580420052002c01b00e207c40098001021616f46c289af004a009c76f8005075a4442013c029000200e400a81190041009608580710002361400d85bd09b252b200dcda90036042c00281aa8037004c6d4800f008a206c015842707a200040f887a1218a01c402596f30006006c012932f04261bcc48b4025802a164c1f68b78803700543c480010072018400d82f5182230fc1cf87cd0a09006e00a93490bfa0252009c0c500e200c400980010216309cb7989468027006c00980510b49004e00d80bf0002004c5df80772d5e00c2009c01b00724abc000808f0026041c2ba806b043e5abcb1d8c528027006c0008039002a004c14996af2dee58ec015833d004a009c0b28c62804f02cc00a863d07a5009600d800118a5004e0478001002a012c0188c2d1866087c04e80128037000400a80710096006c0188c3300760a4c40d9305005630ac12289cf07da13a438388dd0006236442f8028803701c400d4017884e30fa005c23b049647dc0154001801600a40008039002a005c01286d7018a009c0898b5f00225a42013c08b0002005c01286d7018a002c01480390096009c0088bc916be07f449940278016005c01286d700fa3b5a012c0390016022c071804b0002074c00b87950ba201f40ac90ff009219bc1a79479004a5e140a7826f004e0c742104027a706038c024827b05260e4c0888406804b002c0ac807d0002129c5b785c1014a3b5a00bc00b10e607a400b8025004e26bc2bb910b22721c5416e402781160004253402585265f54045834f03d221cc3ca9785004a0014925926b004a00140f4887300024f8483f80272c0a0762013c1772f223ff2012c8731ddd005e005808b009600040288873007200ec1698045002a005c5e487dd178e54dc4588883077a01d45e04017800e009c267400b800200e43ca808b03a6002cbea86c70882000c00b82c5000e133a00bd7d500061e5422088730116012c00081d30ba2005412f8063052654a401583910c1e005c1ec8c57181602cc352839f027e1f3441588df08160f9c03680d701b247dc2ce870f0e1602240b880a10e09005e01580152a6e1b3c60489970b6a4d0c0a18bfe8017022c025800103a600e42e880150016097c00b95370d9e22c445988b7117a47348a9829300564ce40fe80250b2616d415984e502d6103cb428430804b07f400a860f0722474c02780b3256a5cb42cc81f7010203bc01280a12966019c409883b01ca1ec40b78b66802f00e4005800116e600041ec80a503fa00e42e88015052600ac05980d70f921f2c8e991cd23ee08ec13d8003010e30740b5894b096205540a98178801700040058b73002e2f22005c0010dae0304045803100760b1c3938015006a164c5af81fd001500d602c8011099e0114004803480b3000404581d30fba01645e14053852600aa01dc0bf177d00e601d82930071007e060801f017e0044051825f00b6011401ac25f0196189c37f84d10432000c014803510f20dec78b401f802a007c00b805318c5007e03280a3002e062400a911f23e1005e041825f002e0024789818509a9005e04180bf0022097c0c4801f0dfe3c4c1c987952c0a079cbc1825f09aa0b0c0df8016803f007c05f801104be416c001821900dd020e05f801104be01e6268805a80df0544014405b817e0044267403b808a01bc01583ab01660054582803b0f2a022c0258aff00b6147c0278029047609ec0018d5d019d00ee00a806f160a00ec015860f11ce2c2a037c3ab00e20004015801504622c2c025860f19da4d243c288dd15ae23649828b032f8a2bfa02ec40f1b2d016627981150e89002e300800a8093464c00286e480870de402e4041874a02e201ec27920f6281a01dc1e503c60eaa015c02b17c200ec5b0800117ce0054038804b00624c145eb8bdf17b619dc4bd842717b100ee0158be100022f9c01d84ff17b500ee0158be100e2012c2dd800117ce005404180292de62bcc5e9962117b500ae5ed8af30b7600543c6802b16c213cc08a875d0e8900ae2dd81e5002a1e3402281e915e62f6ca9a802b116a22c45f388f91106022c915879500c61b1c8df804b006206ec4b18bdf17ae01945ee83bd17b20edc1f0803b0d9e0d1c5e9403ba37e00a44d7803b2f0a04649358d1080572bcc2dd81e5002a3f8c27888b50fc600ac02586770bfa1092015caf32d5e58ec01480f917a500862fe8c4a802f005c0c09783235e0c5c014401d83de0044002801d067a206c015808b0d8e0b64859922b0f2a14348b4830705fe010c02481c32de20084a88877f097a179c13d402b803a0cf440d84d90a2a5bdc6ae84a70f0201244c980151efe14ac45988d90bfa1df4b44804b0ec21b2439d401d80560014020881b09220304795841d007a007416c403d8a2a00f42854049903600148c7814f02fe03ec16c851502564a8c06480c08083206c04596f70a2900ae002834d0a6a))) (q (ReplayFast.packedGroup 6 0x5400091df00062dcc005878500725abc01980292e5e0df433e8119181603840068c1d1bf60bc441f873c801b011413e81e902f6281c0d4855b003100260028c45000f002c001800709e22db400a800b000e13c400983c700720024b57804b2a6e22d445b88f911c22f0c00680110bfe2844871904b0eca015439b90f717260f5411e40098016001c2788bc30052002c009801500223eb2003c00b000600e400285d100260f1c00a80090b261f740f48007001a17fc022827d001e00a4be6920d2096123c4d484e5019643dc50382b30a4a04841db805e801f005403f84308013000c01c8013000a1744005800f16be000400d8009002e5abc06840179776012c3678b98801300e400980050ba2002c007800316be006c5de963b009600241a3802906e6378a004c0030072004c00285d10016003c5af963b0096006c5de870903d2005493988b311b200046ae80450eda1dbc004814f27c6463c5e180d100e60adc51a828b0a4219dc082898d2cca4fb43168bc10752173a004c005094e002c01c8013000a1744007800316be006c5de8709071a005493988b1110622d447c889d11721e14000801f2c76005c0258bc525721a8c3dc83a9055606bc014860d00560d1c5e086ff11aa0024a7e96c7039e19bc212401f801600e400980050ba2003c0018b5f00362ef4384801524e622d4421889d11721e141e38bbb00420cf4aeb8109003e2f14977808d00aa5022010d6f70dfe544409c401f9776000c5af8039003e012c367834e803f5abc3cd80470d6200a437582d6803707a400a92731162220c0bd8a070352042400e855b0dfe0cf4a8a8bc5002e575c5dd4017802a46ac7f783a91b562f02007c01524e622dc47080112e6a17fc9ad8029084a16c433780a91181002e0018005002600046318b7903d207f40058bcf000e003c611817b140e06a42ad80910dfd003e5e78045001a0bd400a9273116e454c45a889d078e0d44007940d187e23541db802f18a9003e5e780a705e9002e01c8001000a318c0018b7903fa002c17a801524e622c48e988bd139617440078c23071a0a4c015860f016636bc4e491f70b3238ac040806901c9002e00a82f5001628dc029400f84be20ec029400b82d206dc0dc801505ea1e345e789bb000e019426486ff02120cf4a0c40038002000c00282f5003e0054631884f012d000e0c48039000a174400983c70002005400183d90c92002c05584e5052600ac1c8860f1c5654bc00780150bf217c49df88b10b8a1e141bf872d00520aac159858d0b6a1b3c35387fe801f005401c80050006002c21881150002062432485d107b21e1492988b3239a283c27282930056183c45891d30c762e7c0dc82810305002e1ec80150b161f72001c189000a004c1e380010072005400f80031792226c80589890086003c0c48bbd0016012c00b802901a6232402e829c802f1e6c1a680330cba2f0c5e2823f13c5002e00a9669008200a41598bba800700543c28189007200142e880130002005c149802b0c1e02cc702801b0016315c3838021183a009486a82b3181604fc215847b0962008c0258c4f00061e6c019865c804b00542e88707004202cc30783911372007c3c283c71d42026404f8027004a1fa446d8907033218e46619207230603ac2c685f10d86192c3ff40258166183c1c891d3114a0f248fb84b90276178c30c40218166183c1c8878506f2008406c87c90f96474c424840d07922364141813d0049002e05985d1002a002c60e8dfb06f20084013d2ab022a3112010c3790166183c1c8878500ce00844178851122206bc1418025a306090a010c7f10382054c507400b8166005430781890ba2538c11d800b07be20bc09f87f11816311415990d50c75006e05980050072174400a816d02d6315c60e94e3001620bc8e987d112b9005e1e380150156014c007d3bf116e23848a988b123a613e43c2860f007e272495a80b323ee330c141856d0b2252e440c91650f5252cc2df83430d4a03b2002c013000200e400a800500420094013800f16da312c9828c4312f615fa007c039000a5bcc01080250002004c0138017005a006c26c800e805b206c19e801500e2012c3c485930b6a4c1435281832bf65644b5b400f80e2012c40d80032de60b1c00a878903c252b418282f9005a109c1028031001e40b47ea912b006e22bc0878801106253844c6890d121e0e7c47093f5180500c601583ed0089005e40d80032de60054038804b0f12005a013c81b00065bcc00a807100961e240138677002f0bd46088b7903c24c141cf8c5d110e0ef400b4027ade60054038804b0f122db46258c05260a0e3c3528c430e0e117c306857e804b0084002801b0026000401c801500c2009c0188431004a312a018c81b00065bcc00a807100961e2433b8c11073e237c9fa8016804f0624b79881b067a0054038804b0f12009c01a87412d3a04540188bff0936144c9808fd4806b01c40258095002a009621380b51869008600296f3002a01c402580010072008401285fd004d00c600a87892d3a0454a3c8c06804f00543c48c112d3a312a012c0211036001400196f3058e0cf400a807100961e240008039004a009c17a8c1116f207841c7813f0d4a4c141cf947722be180462e87cd1056043c47a8901012e21041da860f016647dca1a858102ea) (q (ReplayFast.packedGroup 3 0x142e88015052627440154001800e00540058785000600e4002801300020f645b981e900125abc3cd82932dee00ccb1d802900560cf460583910c1e04fc026800d007a00c2006c0150056183c60580290d8226e43c283c7183a37ec3798373054a244c2ba8c4f093e011c84490370be217e411287fe8013001c001800516e6002c0008c45009600246fd82930cee0054015860f0f0a1c6c0e6843a8013012c33b83d9002a0a4c01581cd07da015c14980090e3644d400e8a0680130f6400a912f00ae00c2003c00b000a004c0008015000e2f248ef801100120034025867700f244ba006c009002600140038bc90022) (ReplayFast.packedGroup 0 0x4003800b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35445 : (runProg 6 (evenMask 217) (s35445,get4 s35445 0) p35445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35445 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7226,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4372,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R Z5237 u20 20) u84 84),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u38 Z2769 38),(R (R Z6528 u94 94) u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R Z7582 u94 94),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z4758,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2215,Z5337,Z2215,Z2215⟩,⟨Z2989,Z6815,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z7795,(R u65 Z447 65)⟩,⟨Z1328,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1328,Z1328⟩,⟨(R u38 Z2368 38),Z5823,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3123,(R (R Z6927 u44 44) u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z657 79),Z4173,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z5087,Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6104,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z7047,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7270 u118 118),(R u65 Z30 65)⟩,⟨Z915,Z4500,Z915,Z915⟩,⟨(R u104 Z2010 104),(R (R Z5256 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2847 127),(R (R Z6684 u44 44) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3722,(R Z7624 u44 44),(R u38 Z260 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4781 u20 20) u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2285,(R Z5399 u106 106),Z2285,Z2285⟩,⟨Z3018,(R Z6854 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z482,Z3886,(R Z7840 u118 118),Z482⟩,⟨Z1369,(R Z4951 u76 76),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5871,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R Z6967 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R (R Z4213 u20 20) u84 84),Z704,Z704⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5174 u106 106),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2623 113),(R Z6216 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7103,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R Z7365 u44 44),(R u65 Z69 65)⟩,⟨Z1032,(R Z4656 u106 106),Z1032,Z1032⟩,⟨(R u104 Z2081 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2902 104),(R Z6725 u70 70),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z7681 u44 44),(R u79 Z335 79)⟩,⟨Z1285,Z4836,Z1285,Z1285⟩,⟨Z2329,(R Z5525 u106 106),Z2329,Z2329⟩,⟨Z3071,(R Z6881 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R Z4052 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,(R Z5019 u76 76),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6023 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4242 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R (R Z5200 u20 20) u84 84),Z1814,Z1814⟩,⟨(R Z2672 u20 20),Z6328,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3353,(R Z7143 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7442 u94 94) u118 118),(R u65 Z130 65)⟩,⟨Z1081,(R (R (R Z4734 u20 20) u76 76) u84 84),Z1081,Z1081⟩,⟨(R Z2133 u106 106),(R (R Z5308 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3829,(R (R Z7724 u44 44) u94 94),(R u104 Z397 104)⟩,⟨Z1301,(R Z4909 u76 76),Z1301,Z1301⟩,⟨Z2352,Z5701,Z2352,Z2352⟩,⟨Z3107,(R Z6902 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R Z588 u44 44),(R Z4104 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1492,(R (R Z5058 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4286 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1868 u98 98),(R (R Z5218 u20 20) u84 84),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2707 49),(R Z6444 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,Z7171,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7236 u118 118),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),Z4408,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1934 38),(R (R Z5242 u20 20) u84 84),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2808 63),(R Z6584 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,(R (R Z7586 u94 94) u118 118),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z4767,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2223,Z5346,Z2223,Z2223⟩,⟨Z2995,Z6823,Z2995,Z2995⟩⟩,⟨⟨Z459,Z3874,(R Z7808 u44 44),Z459⟩,⟨(R Z1335 u94 94),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2390,(R Z5838 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3128 63),(R (R Z6935 u70 70) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4189 u20 20) u84 84),Z671,Z671⟩,⟨Z1525,Z5128,Z1525,Z1525⟩,⟨Z2594,(R Z6128 u94 94),Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z7052,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z7283 u44 44),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z4564 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2062 104),(R (R Z5271 u20 20) u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2855,(R Z6703 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u38 Z267 38),Z3737,(R Z7630 u118 118),(R u38 Z267 38)⟩,⟨Z1241,Z4789,Z1241,Z1241⟩,⟨(R (R Z2292 u76 76) u106 106),Z5412,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3036 63),(R Z6861 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,(R (R Z3982 u20 20) u84 84),(R Z7845 u44 44),Z491⟩,⟨Z1376,(R Z4958 u76 76),Z1376,Z1376⟩,⟨Z2454,(R Z5955 u70 70),Z2454,Z2454⟩,⟨Z3182,(R (R Z6971 u70 70) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4224 u20 20) u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6248,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R Z7107 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R Z7389 u44 44),(R u1 Z90 1)⟩,⟨Z1049,Z4674,Z1049,Z1049⟩,⟨Z2089,(R (R (R Z5296 u20 20) u84 84) u106 106),Z2089,Z2089⟩,⟨Z2912,(R (R Z6729 u70 70) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R (R Z7700 u44 44) u94 94),(R u79 Z344 79)⟩,⟨Z1289,(R Z4861 u106 106),Z1289,Z1289⟩,⟨Z2339,(R Z5567 u106 106),Z2339,Z2339⟩,⟨Z3086,(R Z6885 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4057 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,(R Z5035 u76 76),Z1424,Z1424⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6032 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3215,(R Z7006 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4248 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1821 34),(R (R Z5204 u20 20) u84 84),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2684,Z6404,Z2684,Z2684⟩,⟨Z3392,Z7159,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3637,Z7462,Z152⟩,⟨Z1085,(R Z4738 u76 76),Z1085,Z1085⟩,⟨Z2142,(R (R Z5312 u20 20) u84 84),Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R Z6759 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3837,(R (R Z7728 u94 94) u118 118),(R u1 Z408 1)⟩,⟨Z1305,(R Z4916 u76 76),Z1305,Z1305⟩,⟨(R u38 Z2356 38),Z5707,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3111,(R Z6909 u70 70),Z3111,Z3111⟩⟩,⟨⟨Z618,(R (R Z4121 u20 20) u84 84),Z618,Z618⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5063 u20 20) u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),(R Z6079 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4298,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1875 38),(R (R Z5222 u20 20) u84 84),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2743 113),Z6472,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,Z7190,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z7244 u94 94),(R u65 Z21 65)⟩,⟨Z889,(R Z4444 u106 106),Z889,Z889⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5246 u20 20) u84 84),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2823 63),(R Z6623 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3699,Z7602,(R u65 Z237 65)⟩,⟨(R Z1181 u95 95),(R (R Z4771 u20 20) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2236,Z5376,Z2236,Z2236⟩,⟨Z3006,(R Z6830 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z470,Z3878,(R Z7813 u118 118),Z470⟩,⟨(R Z1339 u94 94),(R Z4939 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2398 u102 102),(R Z5848 u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3140 63),(R Z6943 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R (R Z4196 u20 20) u84 84),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5150 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6164 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z7067,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7288 u118 118),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4588,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2066 104),(R (R Z5275 u20 20) u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2880 u40 40),(R Z6713 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3758,(R (R Z7641 u94 94) u118 118),(R u15 Z305 15)⟩,⟨Z1260,Z4794,Z1260,Z1260⟩,⟨Z2300,Z5417,Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R Z6872 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4000,(R Z7849 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨Z1387,(R Z4975 u76 76),Z1387,Z1387⟩,⟨(R Z2478 u40 40),Z5968,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3190,(R (R Z6980 u70 70) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4230 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u33 33),Z5189,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z3325,(R Z7116 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R Z7412 u94 94),(R u65 Z115 65)⟩,⟨Z1063,Z4696,Z1063,Z1063⟩,⟨(R Z2104 u33 33),(R (R Z5300 u20 20) u84 84),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2921 49),(R Z6737 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3800,(R Z7706 u94 94),(R Z374 u24 24)⟩,⟨Z1293,Z4894,Z1293,Z1293⟩,⟨Z2343,Z5577,Z2343,Z2343⟩,⟨(R Z3095 u44 44),(R (R Z6890 u70 70) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4072 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z5046 u76 76),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6040 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7011 u44 44) u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4256,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1849 104),(R (R Z5208 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2695 u84 84),Z6413,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3397,(R Z7163 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3644,(R Z7484 u118 118),(R Z167 u20 20)⟩,⟨Z1095,(R Z4745 u76 76),Z1095,Z1095⟩,⟨(R u34 Z2153 34),Z5327,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2966,(R Z6782 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z3849,(R Z7782 u44 44),(R u1 Z424 1)⟩,⟨Z1311,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1311,Z1311⟩,⟨Z2360,Z5774,Z2360,Z2360⟩,⟨Z3115,(R Z6914 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z631 15),Z4132,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1506,(R (R Z5068 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6087 u70 70),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3251 127),(R Z7033 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4320,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1911,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1911,Z1911⟩,⟨Z2755,(R Z6500 u94 94),Z2755,Z2755⟩,⟨Z3456,(R Z7197 u44 44),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z7262,(R u65 Z25 65)⟩,⟨(R Z911 u84 84),Z4460,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z5252 u20 20) u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2837 127),(R Z6667 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3716,Z7611,Z249⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2241,Z5380,Z2241,Z2241⟩,⟨(R Z3014 u106 106),(R (R Z6837 u94 94) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z475,Z3882,(R (R Z7835 u44 44) u118 118),Z475⟩,⟨Z1356,(R Z4946 u76 76),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R Z6962 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R (R Z4202 u20 20) u84 84),Z694,Z694⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5156,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2609 49),Z6188,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3296 127),Z7095,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3560,(R Z7330 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z969,Z4633,Z969,Z969⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5288 u20 20) u84 84),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6719 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7657,(R u15 Z318 15)⟩,⟨Z1274,Z4813,Z1274,Z1274⟩,⟨Z2319,Z5471,Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R Z6877 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨(R Z1392 u95 95),(R Z4990 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u104 Z2495 104),Z6000,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3197,(R (R Z6986 u70 70) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4237 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,(R (R Z5194 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2664,Z6292,Z2664,Z2664⟩,⟨Z3335,(R Z7127 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R Z7435 u94 94),(R u65 Z126 65)⟩,⟨Z1072,Z4716,Z1072,Z1072⟩,⟨(R Z2109 u33 33),(R (R Z5304 u20 20) u84 84),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2935,Z6744,Z2935,Z2935⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3823,(R (R Z7718 u44 44) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R Z4905 u76 76),Z1297,Z1297⟩,⟨Z2348,Z5651,Z2348,Z2348⟩,⟨Z3100,(R Z6897 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z576,(R Z4092 u76 76),Z576,Z576⟩,⟨Z1471,(R Z5051 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R Z6052 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),(R Z7015 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,Z4274,Z758,Z758⟩,⟨Z1853,(R (R Z5214 u20 20) u84 84),Z1853,Z1853⟩,⟨(R Z2699 u84 84),(R Z6431 u44 44),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3417,Z7167,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3661,(R Z7573 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1103 88),(R Z4749 u76 76),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2189,(R Z5333 u106 106),Z2189,Z2189⟩,⟨Z2978,(R Z6791 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R Z7790 u44 44),(R u65 Z437 65)⟩,⟨Z1318,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1318,Z1318⟩,⟨Z2364,Z5787,Z2364,Z2364⟩,⟨Z3119,(R Z6919 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5072 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z7038,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4348,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5232 u20 20) u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2764,(R (R Z6515 u44 44) u94 94),Z2764,Z2764⟩,⟨Z3463,Z7201,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7227 u94 94),(R u1 Z5 1)⟩,⟨Z864,Z4392,Z864,Z864⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z5239 u20 20) u84 84),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u38 Z2773 38),(R Z6532 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R (R Z7583 u44 44) u94 94),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z4761 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,Z5339,Z2217,Z2217⟩,⟨Z2990,(R Z6816 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R Z7803 u44 44),(R u65 Z449 65)⟩,⟨Z1329,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1329,Z1329⟩,⟨Z2377,Z5824,Z2377,Z2377⟩,⟨Z3124,(R (R Z6930 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u32 32),Z5105,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2571 113),Z6108,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3265 63),(R Z7048 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R Z7278 u44 44),(R u65 Z31 65)⟩,⟨Z917,Z4504,Z917,Z917⟩,⟨(R u104 Z2013 104),(R (R Z5257 u20 20) u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2849 127),(R Z6688 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3724,(R (R Z7625 u44 44) u118 118),Z261⟩,⟨Z1235,(R (R Z4782 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2289 u106 106),(R Z5401 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3024 63),Z6855,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z483,(R Z3976 u76 76),Z7841,Z483⟩,⟨Z1370,(R Z4952 u76 76),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5872,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6968 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R (R Z4214 u20 20) u84 84),Z710,Z710⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5175 u106 106),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u113 Z2624 113),(R Z6228 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3575,(R Z7383 u44 44),(R (R Z87 u70 70) u98 98)⟩,⟨Z1038,(R Z4660 u106 106),Z1038,Z1038⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2903 88),(R (R Z6726 u44 44) u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R Z7683 u118 118),(R u79 Z340 79)⟩,⟨Z1286,Z4837,Z1286,Z1286⟩,⟨Z2330,Z5550,Z2330,Z2330⟩,⟨Z3073,Z6882,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1404,(R (R Z5029 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R Z6024 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3202,(R (R Z6991 u70 70) u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4244 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R Z6343 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3357,(R Z7147 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7443 u94 94),Z139⟩,⟨Z1082,(R Z4735 u76 76),Z1082,Z1082⟩,⟨(R Z2134 u106 106),(R (R Z5309 u20 20) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6752,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3830,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1302,(R Z4913 u76 76),Z1302,Z1302⟩,⟨(R u38 Z2353 38),Z5702,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3108,(R Z6905 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R Z589 u44 44),(R Z4108 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1493,(R (R Z5059 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z6067 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),(R Z7026 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4288 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5219 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,(R Z7172 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3498,Z7237,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z886 u20 20),Z4412,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5243 u20 20) u84 84),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u63 Z2811 63),(R Z6595 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R Z7587 u94 94),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R (R Z4768 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2224,Z5351,Z2224,Z2224⟩,⟨Z2998,(R Z6824 u44 44),Z2998,Z2998⟩⟩,⟨⟨Z460,Z3875,(R (R Z7810 u44 44) u118 118),Z460⟩,⟨(R Z1336 u94 94),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5839 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3136 63),(R Z6937 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z679,(R (R Z4190 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1526 u32 32),Z5130,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2595 49),Z6136,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),Z7062,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R Z7284 u44 44),(R u1 Z37 1)⟩,⟨Z960,Z4568,Z960,Z960⟩,⟨(R u104 Z2063 104),(R (R Z5272 u20 20) u84 84),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2859,(R Z6704 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z268,Z3738,(R Z7632 u118 118),Z268⟩,⟨Z1242,Z4791,Z1242,Z1242⟩,⟨(R Z2293 u76 76),Z5414,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3037 63),Z6862,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R (R Z3984 u20 20) u84 84),(R (R Z7846 u44 44) u118 118),Z502⟩,⟨Z1377,(R Z4962 u76 76),Z1377,Z1377⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5956 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3184,(R Z6974 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R (R Z4225 u20 20) u84 84) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1770,Z5183,Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z6252 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7390 u44 44) u118 118),(R u1 Z91 1)⟩,⟨Z1051,Z4678,Z1051,Z1051⟩,⟨Z2090,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2090,Z2090⟩,⟨(R u49 Z2914 49),(R Z6730 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7701 u94 94),(R u79 Z346 79)⟩,⟨Z1290,Z4866,Z1290,Z1290⟩,⟨Z2340,(R Z5568 u106 106),Z2340,Z2340⟩,⟨(R Z3092 u44 44),(R Z6886 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4064 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1427 96),(R (R Z5037 u76 76) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2525 113),(R Z6035 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3224 u118 118),(R (R Z7007 u70 70) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4249 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1822 34),(R (R Z5205 u20 20) u84 84),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2687,(R Z6405 u94 94),Z2687,Z2687⟩,⟨Z3393,Z7160,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3639,(R Z7479 u44 44),Z159⟩,⟨Z1086,(R Z4739 u76 76),Z1086,Z1086⟩,⟨(R u34 Z2144 34),Z5313,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2958 113),Z6761,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3842,(R (R Z7730 u94 94) u118 118),(R u1 Z411 1)⟩,⟨Z1306,(R Z4917 u76 76),Z1306,Z1306⟩,⟨(R u38 Z2357 38),Z5762,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3112,(R Z6911 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4122 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5065 u20 20) u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2541,(R Z6080 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3248 127),(R (R Z7030 u44 44) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4300,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1879 38),(R (R Z5223 u20 20) u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2744 113),(R Z6476 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z7191 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7245 u94 94),(R u65 Z22 65)⟩,⟨Z907,Z4448,Z907,Z907⟩,⟨Z1977,(R (R Z5248 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6624 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7603 u118 118),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z4772 u20 20) u84 84),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2237,Z5377,Z2237,Z2237⟩,⟨Z3009,(R (R Z6834 u44 44) u94 94),Z3009,Z3009⟩⟩,⟨⟨Z471,Z3879,(R Z7815 u118 118),Z471⟩,⟨(R Z1340 u94 94),(R Z4942 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5849 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R (R Z4198 u20 20) u84 84),Z690,Z690⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5152,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2606 49),Z6168,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3293 127),(R Z7071 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R Z7290 u118 118),(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R Z4624 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2073 104),(R (R Z5276 u20 20) u84 84),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2881 u24 24),(R Z6714 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R Z7642 u94 94),(R u15 Z308 15)⟩,⟨Z1262,Z4795,Z1262,Z1262⟩,⟨Z2314,Z5442,Z2314,Z2314⟩,⟨(R u127 Z3051 127),(R Z6874 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4004,Z7850,(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1388 u95 95),(R Z4976 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5984,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3194,(R Z6981 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4232 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u33 33),Z5191,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2652,(R Z6276 u44 44),Z2652,Z2652⟩,⟨Z3326,Z7117,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R Z7421 u118 118),(R u65 Z116 65)⟩,⟨Z1064,Z4700,Z1064,Z1064⟩,⟨(R Z2105 u33 33),(R (R Z5301 u20 20) u84 84),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2927 49),Z6739,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3810,(R Z7709 u94 94),(R Z375 u40 40)⟩,⟨Z1294,Z4900,Z1294,Z1294⟩,⟨Z2344,Z5583,Z2344,Z2344⟩,⟨(R Z3096 u44 44),(R Z6893 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,(R Z4076 u76 76),Z567,Z567⟩,⟨Z1452,(R Z5047 u76 76),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6043 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7012 u70 70),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z753 79),Z4260,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1850 104),(R (R Z5209 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2696 u84 84),Z6415,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3399,(R Z7164 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3647,(R Z7486 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1096,(R Z4746 u76 76),Z1096,Z1096⟩,⟨(R u34 Z2154 34),Z5328,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2971,Z6784,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7783,(R u1 Z426 1)⟩,⟨Z1314,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1314,Z1314⟩,⟨Z2361,Z5775,Z2361,Z2361⟩,⟨Z3116,(R (R Z6915 u70 70) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z633 15),Z4136,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1507,(R (R Z5069 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2545 49),(R Z6088 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4324,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R (R Z5229 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u38 Z2756 38),(R Z6503 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3458,Z7198,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7263 u118 118),(R u65 Z27 65)⟩,⟨(R Z912 u84 84),Z4468,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z2006 104),(R (R Z5253 u20 20) u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2840 127),(R Z6668 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3718,(R Z7621 u118 118),(R u38 Z251 38)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z4778 u20 20) u84 84),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2273,Z5381,Z2273,Z2273⟩,⟨(R Z3015 u106 106),(R Z6838 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z478,Z3883,(R Z7836 u44 44),Z478⟩,⟨Z1364,(R Z4947 u76 76),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R Z6963 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R (R Z4204 u20 20) u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6192 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7096 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3561,(R Z7338 u44 44),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5289 u20 20) u84 84),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6720 u70 70) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R Z7665 u118 118),(R u15 Z320 15)⟩,⟨Z1280,Z4818,Z1280,Z1280⟩,⟨Z2326,Z5507,Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6878,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4036,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1393 u95 95),(R Z4994 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u104 Z2497 104),Z6008,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3198,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4238 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1808,(R (R Z5195 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2668,(R Z6307 u94 94),Z2668,Z2668⟩,⟨Z3341,Z7139,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R (R Z7439 u44 44) u94 94),(R u65 Z127 65)⟩,⟨Z1074,Z4724,Z1074,Z1074⟩,⟨Z2121,(R (R Z5305 u20 20) u84 84),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6745,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,(R (R Z7721 u94 94) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z4906 u76 76),Z1298,Z1298⟩,⟨Z2349,Z5671,Z2349,Z2349⟩,⟨Z3101,(R Z6898 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z577,(R (R Z4096 u76 76) u106 106),Z577,Z577⟩,⟨Z1473,(R Z5053 u76 76),Z1473,Z1473⟩,⟨(R u113 Z2533 113),(R Z6055 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),(R (R Z7022 u44 44) u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4276,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1861 104),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2700,(R Z6432 u44 44),Z2700,Z2700⟩,⟨Z3418,(R Z7168 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3666,Z7577,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),(R Z4750 u76 76),(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨(R Z2211 u44 44),Z5334,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2981,(R Z6807 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7791,(R u65 Z440 65)⟩,⟨Z1322,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1322,Z1322⟩,⟨(R u38 Z2365 38),Z5788,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3120,(R (R Z6921 u70 70) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z647 79),(R Z4164 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,Z5074,Z1517,Z1517⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6096 u70 70) u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3258 127),Z7040,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4352,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5233 u20 20) u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2765 38),(R (R Z6516 u44 44) u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3464,Z7215,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7233 u44 44),(R u1 Z8 1)⟩,⟨Z881,Z4400,Z881,Z881⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2775,Z6572,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R Z7584 u94 94),(R u1 Z206 1)⟩,⟨(R u88 Z1156 88),Z4764,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2218,Z5344,Z2218,Z2218⟩,⟨Z2991,Z6817,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),Z3868,Z7804,(R u65 Z450 65)⟩,⟨Z1330,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1330,Z1330⟩,⟨Z2378,Z5828,Z2378,Z2378⟩,⟨(R u63 Z3125 63),(R Z6933 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4180,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u32 32),Z5112,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2576 113),Z6120,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3266 63),Z7049,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7279,(R u65 Z32 65)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨Z2029,(R (R Z5269 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6695 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3733,(R Z7626 u44 44),(R u38 Z262 38)⟩,⟨Z1236,(R (R Z4783 u20 20) u84 84),Z1236,Z1236⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5402 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3025 63),Z6857,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,Z3980,(R Z7842 u118 118),Z484⟩,⟨Z1371,(R Z4953 u76 76),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5890,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R (R Z6969 u70 70) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4216 u20 20) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z5176 u106 106),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u113 Z2632 113),Z6232,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R Z7105 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7387,Z88⟩,⟨Z1046,(R Z4664 u106 106),Z1046,Z1046⟩,⟨Z2083,(R (R (R Z5294 u20 20) u84 84) u106 106),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6727 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,Z7684,(R u79 Z341 79)⟩,⟨Z1287,Z4841,Z1287,Z1287⟩,⟨Z2331,(R Z5559 u106 106),Z2331,Z2331⟩,⟨Z3080,(R Z6883 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,(R Z5032 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2517 49),Z6028,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3203,(R Z7001 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4245 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R (R Z5202 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2678,(R Z6344 u118 118),Z2678,Z2678⟩,⟨Z3359,(R Z7150 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7458,Z141⟩,⟨Z1083,(R Z4736 u76 76),Z1083,Z1083⟩,⟨Z2135,(R (R Z5310 u20 20) u84 84),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6753 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3831,(R (R Z7726 u44 44) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1303,(R (R Z4914 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2354,Z5704,Z2354,Z2354⟩,⟨Z3109,(R (R Z6906 u70 70) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R Z590 u44 44),(R Z4112 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5060 u20 20) u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6068 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),(R (R Z7027 u44 44) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4294,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R (R Z5220 u20 20) u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2738 113),(R Z6452 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3436,(R Z7177 u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7240 u94 94),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4420,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R Z5244 u20 20) u84 84),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u63 Z2814 63),(R Z6596 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,Z7597,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R (R Z4769 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2225,Z5353,Z2225,Z2225⟩,⟨Z3002,Z6826,Z3002,Z3002⟩⟩,⟨⟨Z462,Z3876,(R Z7811 u44 44),Z462⟩,⟨(R Z1337 u94 94),(R Z4937 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5843 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R Z6940 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z683,(R (R Z4192 u20 20) u84 84),Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6152 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3272 63),(R Z7063 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7285 u44 44) u118 118),(R u1 Z38 1)⟩,⟨Z961,Z4572,Z961,Z961⟩,⟨(R u104 Z2064 104),(R (R Z5273 u20 20) u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2860,(R Z6711 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z300,Z3739,(R (R Z7638 u44 44) u94 94),Z300⟩,⟨Z1254,(R Z4792 u106 106),Z1254,Z1254⟩,⟨(R (R Z2294 u76 76) u106 106),Z5415,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3045 127),(R Z6869 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z506 u76 76),Z3988,(R Z7847 u44 44),(R Z506 u76 76)⟩,⟨Z1381,(R Z4971 u76 76),Z1381,Z1381⟩,⟨(R (R Z2476 u40 40) u44 44),Z5960,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3186,(R (R Z6977 u44 44) u70 70),Z3186,Z3186⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1786 u33 33),Z5186,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2636 113),Z6260,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,(R Z7113 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R Z7391 u44 44),(R u1 Z92 1)⟩,⟨Z1057,Z4680,Z1057,Z1057⟩,⟨Z2093,(R (R Z5298 u20 20) u84 84),Z2093,Z2093⟩,⟨(R u49 Z2917 49),Z6731,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z349,Z3794,(R Z7702 u94 94),Z349⟩,⟨Z1291,Z4877,Z1291,Z1291⟩,⟨Z2341,(R Z5569 u106 106),Z2341,Z2341⟩,⟨Z3093,(R Z6888 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4068 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1433 96),(R (R Z5038 u76 76) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2526 113),(R Z6036 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7008 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4250 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R (R Z5206 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2690,(R Z6407 u94 94),Z2690,Z2690⟩,⟨Z3394,(R Z7161 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3641,(R Z7480 u44 44),(R Z164 u20 20)⟩,⟨Z1093,(R Z4743 u76 76),Z1093,Z1093⟩,⟨(R u34 Z2145 34),Z5317,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2961,(R Z6762 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R (R Z7732 u94 94) u118 118),(R u1 Z414 1)⟩,⟨Z1307,(R Z4918 u76 76),Z1307,Z1307⟩,⟨Z2358,(R Z5769 u106 106),Z2358,Z2358⟩,⟨Z3113,(R (R Z6912 u44 44) u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4124 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z6083 u44 44) u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),(R Z7031 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4304,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1880 38),(R (R Z5225 u20 20) u84 84),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2745 113),Z6492,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3454,Z7193,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7246 u94 94) u118 118),(R u65 Z23 65)⟩,⟨Z908,Z4452,Z908,Z908⟩,⟨(R Z2001 u40 40),(R (R Z5250 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2829,Z6628,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z239 65),Z3706,Z7606,(R u65 Z239 65)⟩,⟨(R u88 Z1211 88),(R (R Z4774 u20 20) u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2238,Z5378,Z2238,Z2238⟩,⟨(R Z3012 u106 106),(R Z6835 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z472,Z3880,(R Z7817 u118 118),Z472⟩,⟨Z1341,(R Z4944 u76 76),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5851 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6945 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R (R Z4200 u20 20) u84 84),Z691,Z691⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5153,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2607 49),Z6172,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7079,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3557,(R Z7292 u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z966 u84 84),Z4628,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2074 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6716 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7654,(R u15 Z309 15)⟩,⟨Z1264,Z4797,Z1264,Z1264⟩,⟨Z2317,Z5451,Z2317,Z2317⟩,⟨(R u127 Z3056 127),(R Z6875 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4024 u106 106),(R Z7851 u118 118),(R Z510 u106 106)⟩,⟨(R Z1389 u95 95),(R Z4979 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u104 Z2491 104),(R Z5988 u94 94),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3195,(R (R Z6983 u70 70) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4234 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1791 u33 33),Z5192,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2655,(R Z6287 u118 118),Z2655,Z2655⟩,⟨Z3327,(R (R Z7123 u44 44) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R Z7423 u94 94),(R u65 Z117 65)⟩,⟨Z1070,Z4708,Z1070,Z1070⟩,⟨(R Z2107 u33 33),(R (R Z5302 u20 20) u84 84),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2930 49),Z6742,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3813,(R (R Z7710 u94 94) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1295,Z4902,Z1295,Z1295⟩,⟨Z2345,Z5585,Z2345,Z2345⟩,⟨(R Z3097 u44 44),(R Z6895 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z568,(R Z4084 u76 76),Z568,Z568⟩,⟨Z1465,(R Z5048 u76 76),Z1465,Z1465⟩,⟨(R u113 Z2530 113),(R Z6044 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7013 u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z755 79),Z4266,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1851 104),(R (R Z5210 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2697 u84 84),Z6416,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3410,(R (R Z7165 u44 44) u118 118),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3649,(R Z7488 u118 118),(R Z189 u76 76)⟩,⟨(R Z1099 u24 24),(R Z4747 u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u34 Z2156 34),Z5330,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2975,(R Z6788 u44 44),Z2975,Z2975⟩⟩,⟨⟨Z429,Z3858,(R Z7788 u44 44),Z429⟩,⟨Z1316,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1316,Z1316⟩,⟨(R u38 Z2362 38),Z5779,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3117,(R Z6916 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z634 15),Z4140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z5070 u20 20) u84 84),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z6091 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z7035 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4340,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z5230 u20 20) u84 84),Z1913,Z1913⟩,⟨(R u38 Z2761 38),(R Z6504 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3460,Z7199,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7267 u44 44),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),Z4476,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2007 104),(R (R Z5254 u20 20) u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3719,Z7622,(R u38 Z256 38)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4779 u20 20) u84 84),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2274,Z5395,Z2274,Z2274⟩,⟨(R Z3016 u106 106),(R Z6851 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z480,Z3884,Z7837,Z480⟩,⟨Z1366,(R Z4948 u76 76),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6965 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z696,(R (R Z4206 u20 20) u84 84),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6200,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7101,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R (R Z7348 u44 44) u94 94),(R u65 Z63 65)⟩,⟨Z1025,Z4640,Z1025,Z1025⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5290 u20 20) u84 84),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6722 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R Z7679 u44 44),(R u79 Z328 79)⟩,⟨Z1282,(R Z4819 u106 106),Z1282,Z1282⟩,⟨Z2327,(R Z5514 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3063 127),(R Z6879 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4040,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,(R Z4998 u76 76),Z1394,Z1394⟩,⟨(R u104 Z2498 104),(R Z6012 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3199,(R (R Z6988 u70 70) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4240 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R (R Z5196 u20 20) u84 84),Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R Z6308 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3351,Z7141,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R Z7440 u94 94),(R u65 Z128 65)⟩,⟨Z1075,Z4728,Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R Z5306 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6746 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3827,(R Z7722 u94 94),(R u104 Z386 104)⟩,⟨Z1299,(R Z4907 u76 76),Z1299,Z1299⟩,⟨(R u38 Z2350 38),Z5684,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3105,(R (R Z6899 u70 70) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z579,(R Z4098 u76 76),Z579,Z579⟩,⟨Z1490,(R Z5055 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z6056 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),(R Z7023 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4282,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1862 104),(R (R Z5216 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2701 49),(R Z6441 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,Z7169,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3668,(R Z7579 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R (R Z4751 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z5335,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2984,Z6809,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z3862,(R Z7792 u118 118),(R u65 Z441 65)⟩,⟨Z1323,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1323,Z1323⟩,⟨(R u38 Z2366 38),(R Z5817 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3121,(R Z6923 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z648 79),Z4168,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,Z5078,Z1518,Z1518⟩,⟨(R u49 Z2550 49),(R Z6099 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),Z7041,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4356,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5234 u20 20) u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6519 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3465,(R Z7216 u94 94),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7234,(R u1 Z9 1)⟩,⟨Z882,Z4404,Z882,Z882⟩,⟨(R u38 Z1933 38),(R (R Z5241 u20 20) u84 84),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z207 1),Z3683,(R Z7585 u94 94),(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),Z4766,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2219,(R Z5345 u106 106),Z2219,Z2219⟩,⟨Z2992,Z6820,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R Z7806 u118 118),(R u65 Z452 65)⟩,⟨Z1334,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1334,Z1334⟩,⟨Z2384,Z5836,Z2384,Z2384⟩,⟨(R u63 Z3127 63),(R Z6934 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨(R Z1523 u32 32),(R Z5120 u106 106),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6124,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u63 Z3267 63),(R Z7051 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,Z7282,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z4560,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2061 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2852 127),(R Z6696 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3735,(R Z7628 u118 118),(R u38 Z263 38)⟩,⟨Z1239,Z4785,Z1239,Z1239⟩,⟨(R (R Z2291 u76 76) u106 106),Z5407,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3031 63),Z6860,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z485,(R (R Z3981 u20 20) u84 84),(R (R Z7844 u44 44) u118 118),Z485⟩,⟨Z1375,(R Z4956 u76 76),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5918,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z6970 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4222 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5177 u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2633 113),Z6244,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7388 u44 44),(R u1 Z89 1)⟩,⟨Z1048,(R Z4672 u106 106),Z1048,Z1048⟩,⟨Z2084,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2084,Z2084⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6728 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7687 u118 118),(R u79 Z343 79)⟩,⟨Z1288,Z4848,Z1288,Z1288⟩,⟨Z2338,Z5561,Z2338,Z2338⟩,⟨Z3082,(R Z6884 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1421 96),(R Z5033 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2518 49),(R Z6031 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R (R Z7004 u44 44) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4246 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R (R Z5203 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2681,Z6348,Z2681,Z2681⟩,⟨Z3375,(R Z7158 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7459 u118 118),Z146⟩,⟨Z1084,(R Z4737 u76 76),Z1084,Z1084⟩,⟨(R u34 Z2141 34),(R (R Z5311 u20 20) u84 84),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2955 113),Z6755,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3832,(R Z7727 u94 94),Z406⟩,⟨Z1304,(R Z4915 u76 76),Z1304,Z1304⟩,⟨Z2355,Z5706,Z2355,Z2355⟩,⟨Z3110,(R Z6908 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R Z591 u44 44),(R Z4120 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5061 u20 20) u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2539 113),(R Z6071 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3244 63),(R (R Z7028 u44 44) u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4296,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),(R (R Z5221 u20 20) u84 84),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2739 113),Z6460,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7243 u44 44) u94 94),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),Z4440,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R (R Z5245 u20 20) u84 84),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R Z7600 u44 44),(R u65 Z233 65)⟩,⟨Z1171,(R (R Z4770 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2235,(R Z5375 u106 106),Z2235,Z2235⟩,⟨Z3004,(R Z6827 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z463,Z3877,Z7812,Z463⟩,⟨Z1338,(R Z4938 u76 76),Z1338,Z1338⟩,⟨(R Z2397 u106 106),(R Z5847 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3138 63),(R (R Z6941 u44 44) u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z688,(R (R Z4194 u20 20) u84 84),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5137,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6163 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z7064,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3542,(R Z7286 u44 44),(R u34 (R u1 Z39 1) 34)⟩,⟨Z963,Z4580,Z963,Z963⟩,⟨(R u104 Z2065 104),(R (R Z5274 u20 20) u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2870,(R Z6712 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z302 15),Z3756,(R Z7639 u94 94),(R u15 Z302 15)⟩,⟨Z1259,Z4793,Z1259,Z1259⟩,⟨Z2295,Z5416,Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z6870,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3992,(R (R Z7848 u44 44) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,(R Z4974 u76 76),Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z5964,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3188,(R Z6978 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4229 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u33 33),Z5188,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3324,Z7114,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z7393 u118 118),(R u1 Z104 1)⟩,⟨Z1058,Z4684,Z1058,Z1058⟩,⟨Z2102,(R (R Z5299 u20 20) u84 84),Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6735,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3799,(R (R Z7703 u94 94) u118 118),Z353⟩,⟨Z1292,Z4890,Z1292,Z1292⟩,⟨Z2342,(R Z5571 u106 106),Z2342,Z2342⟩,⟨(R Z3094 u44 44),(R Z6889 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4069 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5041 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),(R Z6039 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3226 u94 94),(R Z7010 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4252 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1834 34),(R (R Z5207 u20 20) u84 84),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2694,(R Z6408 u94 94),Z2694,Z2694⟩,⟨Z3395,Z7162,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3642,(R (R Z7481 u44 44) u118 118),(R Z165 u20 20)⟩,⟨Z1094,(R (R Z4744 u76 76) u106 106),Z1094,Z1094⟩,⟨Z2146,Z5319,Z2146,Z2146⟩,⟨Z2965,Z6763,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z7774 u118 118),(R u1 Z415 1)⟩,⟨Z1308,(R Z4920 u76 76),Z1308,Z1308⟩,⟨(R u38 Z2359 38),(R Z5770 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3114,(R Z6913 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z630 15),Z4128,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,(R (R Z5067 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u49 Z2543 49),(R (R Z6084 u44 44) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4312,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1897 u33 33),(R (R Z5227 u20 20) u84 84),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2750 u118 118),(R Z6499 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3455,Z7196,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7247 u94 94),(R u65 Z24 65)⟩,⟨Z910,Z4456,Z910,Z910⟩,⟨(R Z2002 u40 40),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6656 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3710,(R Z7610 u118 118),(R Z244 u70 70)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z4776 u20 20) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2240,Z5379,Z2240,Z2240⟩,⟨Z3013,(R Z6836 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z474,Z3881,(R Z7833 u44 44),Z474⟩,⟨Z1343,(R (R Z4945 u76 76) u106 106),Z1343,Z1343⟩,⟨Z2401,(R Z5852 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R (R Z4201 u20 20) u84 84),Z693,Z693⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5155,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2608 49),Z6184,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3295 127),(R Z7080 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z7321 u94 94),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4632,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2075 104),(R (R Z5286 u20 20) u84 84),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6718 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R Z7655 u44 44),(R u15 Z315 15)⟩,⟨Z1265,Z4798,Z1265,Z1265⟩,⟨Z2318,Z5465,Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4028,(R Z7852 u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1390 u95 95),(R Z4988 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u104 Z2494 104),Z5996,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3196,(R (R Z6984 u70 70) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4236 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R (R Z5193 u20 20) u84 84),Z1796,Z1796⟩,⟨Z2658,(R Z6288 u118 118),Z2658,Z2658⟩,⟨Z3328,(R (R Z7126 u94 94) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,(R Z7432 u118 118),(R u65 Z118 65)⟩,⟨Z1071,Z4712,Z1071,Z1071⟩,⟨(R Z2108 u33 33),(R (R Z5303 u20 20) u84 84),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2932 49),(R Z6743 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3820,(R Z7711 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1296,Z1296⟩,⟨Z2347,(R Z5591 u106 106),Z2347,Z2347⟩,⟨Z3099,(R (R Z6896 u44 44) u70 70),Z3099,Z3099⟩⟩,⟨⟨Z573,(R Z4089 u76 76),Z573,Z573⟩,⟨Z1470,(R Z5050 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z6051 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4268,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1852,(R (R Z5212 u20 20) u84 84),Z1852,Z1852⟩,⟨(R Z2698 u84 84),Z6428,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3412,(R Z7166 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3651,(R Z7567 u94 94),(R Z190 u84 84)⟩,⟨(R Z1100 u24 24),(R Z4748 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2159 u44 44),Z5332,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2977,Z6790,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R (R Z7789 u44 44) u118 118),(R u65 Z434 65)⟩,⟨Z1317,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1317,Z1317⟩,⟨(R u38 Z2363 38),Z5781,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3118,(R Z6917 u70 70),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z645 79),Z4152,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R (R Z5071 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6092 u70 70),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3255 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4344 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5231 u20 20) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2763 38),(R Z6512 u94 94),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3462,(R Z7200 u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7268,(R u65 Z29 65)⟩,⟨(R Z914 u84 84),Z4484,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2009 104),(R (R Z5255 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2846 127),(R (R Z6683 u44 44) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3721,(R Z7623 u44 44),Z258⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z4780 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2276,(R Z5397 u106 106),Z2276,Z2276⟩,⟨(R Z3017 u106 106),Z6852,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z481,Z3885,Z7839,Z481⟩,⟨Z1367,(R Z4950 u76 76),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5870,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z6966 u44 44) u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,(R (R Z4208 u20 20) u84 84),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6212,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7102 u44 44),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R (R Z7351 u94 94) u118 118),(R u65 Z64 65)⟩,⟨Z1031,(R Z4652 u106 106),Z1031,Z1031⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5291 u20 20) u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6723 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R (R Z7680 u44 44) u118 118),(R u79 Z331 79)⟩,⟨Z1283,Z4821,Z1283,Z1283⟩,⟨Z2328,Z5522,Z2328,Z2328⟩,⟨Z3068,Z6880,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R Z4049 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R Z4999 u76 76),Z1397,Z1397⟩,⟨Z2503,Z6019,Z2503,Z2503⟩,⟨Z3200,(R (R Z6989 u70 70) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4241 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1813,(R (R Z5198 u20 20) u84 84),Z1813,Z1813⟩,⟨(R Z2671 u20 20),Z6316,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3352,Z7142,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7441 u94 94),(R u65 Z129 65)⟩,⟨Z1076,(R Z4733 u76 76),Z1076,Z1076⟩,⟨(R Z2131 u106 106),(R (R Z5307 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),Z6749,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3828,(R (R Z7723 u44 44) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1300,(R Z4908 u76 76),Z1300,Z1300⟩,⟨Z2351,Z5698,Z2351,Z2351⟩,⟨Z3106,(R Z6900 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R Z587 u44 44),(R Z4100 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R (R Z5057 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z6059 u70 70) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z7024 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4284,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1863 104),(R (R Z5217 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2706 49),(R Z6443 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R Z7170 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3670,(R Z7580 u94 94),Z194⟩,⟨Z1148,Z4754,Z1148,Z1148⟩,⟨(R Z2214 u44 44),Z5336,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2987,(R Z6813 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R Z7794 u118 118),(R u65 Z446 65)⟩,⟨Z1324,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1324,Z1324⟩,⟨Z2367,(R Z5819 u106 106),Z2367,Z2367⟩,⟨Z3122,(R Z6926 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5081 u106 106),Z1519,Z1519⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6100 u70 70),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7042 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4360,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5235 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2768,(R (R Z6527 u94 94) u118 118),Z2768,Z2768⟩,⟨Z3467,(R Z7222 u44 44),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35445 ok35445)
