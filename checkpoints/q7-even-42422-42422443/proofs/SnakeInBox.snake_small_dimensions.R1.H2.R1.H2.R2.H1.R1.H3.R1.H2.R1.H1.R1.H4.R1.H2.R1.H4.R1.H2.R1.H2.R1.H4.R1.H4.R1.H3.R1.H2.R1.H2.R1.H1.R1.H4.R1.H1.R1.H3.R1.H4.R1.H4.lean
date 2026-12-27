import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s19027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117005965339246636) (lf 57349) (lf 57349)) (node (lf 31339772796951) (lf 122609505992784) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892547) (lf 8117504244514963456060) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 10182981059645083369476) (lf 9298167936022699835476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564859) (lf 7305793433487435923464) (lf 1564859) (lf 1564859)) (lf 7584194665) (lf 963877533915988008)) (node (node (lf 1400995) (lf 860288694903832612) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 6936723459416915230756) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 1117005970372755534)) (node (node (lf 59926403964965) (lf 105015306715186) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843415) (lf 936839989206581286) (lf 1843415) (lf 1843415)) (lf 3277077) (lf 92362466754600))) (node (node (node (lf 4630683653) (lf 1135039055815114796) (lf 4630683653) (lf 4630683653)) (node (lf 3825655849) (lf 14966161512) (lf 3825655849) (lf 3825655849)) (node (lf 7852564517) (lf 9002902928456405270596) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 1237129) (lf 860278797419986952) (lf 1237129) (lf 1237129)) (node (lf 11953940565910645915652) (lf 74774039298056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443662547) (lf 131948911886371)) (node (node (lf 96218610196615) (lf 860285396503117862) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 7231925407792333471780) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672121417788) (lf 1135026965952036954)) (node (node (lf 1071961176664260750) (lf 122607895412792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 936842187961401386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411) (lf 1080956277062271016))) (node (node (node (lf 11342520455) (lf 1008919572671742004) (lf 11342520455) (lf 11342520455)) (node (lf 103916399648923) (lf 6936714436824497684488) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642281) (lf 909835983628353606) (lf 66528037642281) (lf 66528037642281)) (lf 3539325)) (node (node (lf 119859250946194) (lf 1098983321566609416) (lf 119859250946194) (lf 119859250946194)) (node (lf 5436399625) (lf 7231952420594004721684) (lf 5436399625) (lf 5436399625)) (lf 139104664576213) (lf 1080971124630487086)) (node (node (lf 7046766631) (lf 105014501408806) (lf 7046766631) (lf 7046766631)) (node (lf 51132995624981) (lf 9002857874867945439268) (lf 51132995624981) (lf 51132995624981)) (lf 2056431) (lf 116553870049308)) (node (node (lf 102816619585683) (lf 909834889686761540) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101305045) (lf 7674692312553558081592) (lf 15101305045) (lf 15101305045)) (lf 3408193) (lf 9150666016837537234984))) (node (node (node (lf 3422724115) (lf 8855446063959214129210) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 9002812823478508863496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 1098989367538286666) (lf 1957999) (lf 1957999)) (lf 116561319460892)) (node (node (lf 1564827) (lf 1004411578487455764) (lf 1564827) (lf 1564827)) (node (lf 1663173) (lf 7674737328758622568468) (lf 1663173) (lf 1663173)) (lf 16712130743) (lf 981891933365026870)) (node (node (lf 92919873962120) (lf 122606955888682) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832804037) (lf 9002947946860493013028) (lf 14832804037) (lf 14832804037)) (lf 8658034785) (lf 1135009369000722460)) (node (node (lf 29140480991253) (lf 1004418178912763974) (lf 29140480991253) (lf 29140480991253)) (node (lf 106390194929471084095471648) (lf 9002956965054864048184) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490127) (lf 131948911951916)))) (node (node (node (node (lf 548869) (lf 1080980466318344236) (lf 548869) (lf 548869)) (node (lf 11437512781245968695334) (lf 1099000918584492112) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1990851) (lf 945859282820808764) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 1237015) (lf 9298167937122211463254) (lf 1237015) (lf 1237015)) (node (lf 466977) (lf 9002893888271801679880) (lf 466977) (lf 466977)) (lf 140753663541456) (lf 1116999921246863400)) (node (node (lf 88255274414894044227608610) (lf 1004406082002976804) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7584096337) (lf 747687705345048612) (lf 7584096337) (lf 7584096337)) (lf 16980598971) (lf 1008922877850550356)) (node (node (lf 59927477723173) (lf 1004406083345154104) (lf 59927477723173) (lf 59927477723173)) (node (lf 2040033) (lf 7231970447087142141994) (lf 2040033) (lf 2040033)) (lf 3391773) (lf 954855485616783400))) (node (node (node (lf 4764803079) (lf 1080959575597154350) (lf 4764803079) (lf 4764803079)) (node (lf 8120639529) (lf 134155384815724) (lf 8120639529) (lf 8120639529)) (node (lf 15369543845) (lf 936856481880997956) (lf 15369543845) (lf 15369543845)) (lf 3252619)) (node (node (lf 1515669) (lf 1004403881100640264) (lf 1515669) (lf 1515669)) (node (lf 5839118407) (lf 6789140490831622602772) (lf 5839118407) (lf 5839118407)) (lf 16846315699) (lf 136350381572140)) (node (node (lf 127004935774343) (lf 860290894061338662) (lf 127004935774343) (lf 127004935774343)) (node (lf 133605092925651) (lf 6936804524210208047140) (lf 133605092925651) (lf 133605092925651)) (lf 1153060609606779068) (lf 1117024662070427760)) (node (node (lf 7583686701) (lf 1004410481660166204) (lf 7583686701) (lf 7583686701)) (node (lf 53332555816989) (lf 7674674294856513683506) (lf 53332555816989) (lf 53332555816989)) (lf 3162419) (lf 8855274917277769089064))) (node (node (node (lf 5033517067) (lf 1080981565829988404) (lf 5033517067) (lf 5033517067)) (node (lf 138001260044443) (lf 738665112659066888) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 9002947965552190685254) (lf 1925227) (lf 1925227)) (lf 3441023)) (node (node (lf 85837127663781805736280084) (lf 860278798225293332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7046995977) (lf 7674692292762348781588) (lf 7046995977) (lf 7046995977)) (lf 9298276040563618513108) (lf 1135014320159031342)) (node (node (lf 7046766629) (lf 860288695306485802) (lf 7046766629) (lf 7046766629)) (node (lf 64327672045637) (lf 882795693897973796) (lf 64327672045637) (lf 64327672045637)) (lf 2023647) (lf 136347495268380)) (node (node (lf 837769598262853778) (lf 1004418178778546244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 9002857885863061717048) (lf 794719) (lf 794719)) (lf 3547567) (lf 954858784151683116))) (node (node (node (lf 10403094675) (lf 8855401038958056620110) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 7748461248061741924360) (lf 4094009373) (lf 4094009373)) (node (lf 16175194343) (lf 1098992666073170000) (lf 16175194343) (lf 16175194343)) (lf 131954482479132)) (node (node (lf 1564815) (lf 1004418175557320724) (lf 1564815) (lf 1564815)) (node (lf 1810629) (lf 7748542319452104507412) (lf 1810629) (lf 1810629)) (lf 16577650871) (lf 1135014320695902262)) (node (node (lf 25841543503883) (lf 860290894866645042) (lf 25841543503883) (lf 25841543503883)) (node (lf 14295802005) (lf 1098968476817358884) (lf 14295802005) (lf 14295802005)) (lf 1056865) (lf 963886874261880860)) (node (node (lf 33538930286613) (lf 108864469827654) (lf 33538930286613) (lf 33538930286613)) (node (lf 1153045214564942032) (lf 7305793462074738245692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424597) (lf 963870381587218476)))) (node (node (node (node (lf 1204359) (lf 1117010363385823276) (lf 1204359) (lf 1204359)) (node (lf 100617327796375) (lf 115461539594322) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 9003002003250161090620) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 1499287) (lf 9150666047623862812768) (lf 1499287) (lf 1499287)) (node (lf 581699) (lf 891787500258377736) (lf 581699) (lf 581699)) (lf 140753663541456) (lf 100066497314860)) (node (node (lf 11275640994) (lf 1004411579561197604) (lf 11275640994) (lf 11275640994)) (node (lf 132506252353743) (lf 7305676355290286866468) (lf 132506252353743) (lf 132506252353743)) (lf 68727732019293) (lf 981902379597906006)) (node (node (lf 3154436111) (lf 909832140437930040) (lf 3154436111) (lf 3154436111)) (node (lf 104576584825608357357961242) (lf 846770195682263082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178789) (lf 1080956277062205480))) (node (node (node (lf 11208351879) (lf 9298140893534214635566) (lf 11208351879) (lf 11208351879)) (node (lf 16711622825) (lf 7305577260705321746440) (lf 16711622825) (lf 16711622825)) (node (lf 7047274535) (lf 9002956971651933814852) (lf 7047274535) (lf 7047274535)) (lf 3506553)) (node (node (lf 1946378259) (lf 1004411577682149384) (lf 1946378259) (lf 1946378259)) (node (lf 963883583311200390) (lf 7674584206371291693076) (lf 963883583311200390) (lf 963883583311200390)) (lf 68727597867093) (lf 107214061076526)) (node (node (lf 8486322021408760414342) (lf 1004411579695415334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056162730178) (lf 7231970443788607258660) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1056887) (lf 954855485616750620)) (node (node (lf 925741) (lf 990896933999181884) (lf 925741) (lf 925741)) (node (lf 68725987057749) (lf 9002857882564526833714) (lf 68725987057749) (lf 68725987057749)) (lf 3424567) (lf 8265096200508301541416))) (node (node (node (lf 1695887) (lf 1135039055815114804) (lf 1695887) (lf 1695887)) (node (lf 9224227823600260169882) (lf 747672311913824264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 9003002008747719229510) (lf 16040943787) (lf 16040943787)) (lf 10939105308)) (node (node (lf 270363) (lf 860285395295158292) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 9002857866071852417044) (lf 50033081278475) (lf 50033081278475)) (lf 1135041812513980628) (lf 116561319460916)) (node (node (lf 7046897705) (lf 1004410480452206634) (lf 7046897705) (lf 7046897705)) (node (lf 12544200348022960848916) (lf 8117459195324550135844) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1827007) (lf 1008901980485435420)) (node (node (lf 8929061901273685835922) (lf 107764958199876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 882806689014251576) (lf 1843423) (lf 1843423)) (lf 3293509) (lf 1116988373152940076))) (node (node (node (lf 14161207443) (lf 9150666037728258162766) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810909) (lf 7231970428395444469768) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943791) (lf 1098999263142936668) (lf 16040943791) (lf 16040943791)) (lf 92363473387560)) (node (node (lf 6509830173) (lf 105013293449236) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 8117513229723985657876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872528070710259515448) (lf 1008913531397734458)) (node (node (lf 102266259726498) (lf 891817741525762098) (lf 102266259726498) (lf 102266259726498)) (node (lf 134704470204565) (lf 6936804525309719674918) (lf 134704470204565) (lf 134704470204565)) (lf 17249018097) (lf 1135023662652096540)) (node (node (lf 64325255864341) (lf 111063493050442) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 882808888037507132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135) (lf 1116992771199516716)))) (node (node (node (node (lf 1409359877) (lf 1080987063388209196) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 122610311299164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 7674737355146901635140) (lf 7047258149) (lf 7047258149)) (lf 3244397)) (node (node (lf 12282159239) (lf 860268901815189512) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 936823496532164616) (lf 1630403) (lf 1630403)) (lf 7852679219) (lf 116561319460908)) (node (node (lf 56628540203047) (lf 122606553202724) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843409) (lf 765702103854563364) (lf 1843409) (lf 1843409)) (lf 68727329235005) (lf 1135024766928781398)) (node (node (lf 131403384971431) (lf 1004423675531460664) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 882798992701292586) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309861) (lf 819747494782468136))) (node (node (node (lf 13356032135) (lf 9298239972726016966702) (lf 13356032135) (lf 13356032135)) (node (lf 67623924949035) (lf 6125057697579801018376) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 107759388131396) (lf 16577781959) (lf 16577781959)) (lf 3391869)) (node (node (lf 6107389979) (lf 1004423672310235144) (lf 6107389979) (lf 6107389979)) (node (lf 5436399685) (lf 7305712375291212873748) (lf 5436399685) (lf 5436399685)) (lf 112434528969722038816768052) (lf 981880387217866798)) (node (node (lf 31338833174565) (lf 1004418176765280294) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 7748479277853414228004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105583) (lf 3490021404)) (node (node (lf 32439284441139) (lf 122608163848252) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101305051) (lf 9002902918560800620594) (lf 15101305051) (lf 15101305051)) (lf 3522875) (lf 8855419032465845207080))) (node (node (node (lf 1712271) (lf 8265105215404137693238) (lf 1712271) (lf 1712271)) (node (lf 4094124061) (lf 765686710423339016) (lf 4094124061) (lf 4094124061)) (node (lf 13429788193594314408036) (lf 936859780147445834) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107214597963804)) (node (node (lf 188431) (lf 860290892853379092) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 8117450179329202356244) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 131954482479156)) (node (node (lf 101716168335497) (lf 990896932791222314) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916693) (lf 8117477209723059650596) (lf 14295916693) (lf 14295916693)) (lf 8658067569) (lf 131948911951900)) (node (node (lf 64325255864371) (lf 909835989198389318) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843297) (lf 891813888269008952) (lf 1843297) (lf 1843297)) (lf 3260747) (lf 113254932578348))) (node (node (node (lf 7748434236364146507923) (lf 8855419056655101018196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16912982202) (lf 8117414143935113560072) (lf 16912982202) (lf 16912982202)) (lf 8855513644349823500462) (lf 107213658423336)) (node (node (lf 352291) (lf 860278799299035172) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 9003001981259928535060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114361) (lf 963883583041880142)) (node (node (lf 3020251173) (lf 1004418177570586674) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248573974) (lf 7674692302657953431590) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3219847) (lf 1080987063388209180)) (node (node (lf 64324987297813) (lf 945870283775557712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876163) (lf 891816087292264508) (lf 1876163) (lf 1876163)) (lf 3490139) (lf 1080966172666970156))))) (node (node (node (node (node (lf 90117) (lf 1135020364117164076) (lf 90117) (lf 90117)) (node (lf 65424767508531) (lf 114362027966544) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892515) (lf 936852083566051388) (lf 1892515) (lf 1892515)) (lf 3473761)) (node (node (lf 83418980840616371454885892) (lf 9298239993616737894484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 7674728314962298044424) (lf 1564855) (lf 1564855)) (lf 8657969261) (lf 1008913530189774888)) (node (node (lf 1466531) (lf 1004403882979688484) (lf 1466531) (lf 1466531)) (node (lf 6510223439) (lf 7674593222366639472676) (lf 6510223439) (lf 6510223439)) (lf 8389615675) (lf 1135020368882270286)) (node (node (lf 4094009381) (lf 122607492759602) (lf 4094009381) (lf 4094009381)) (node (lf 2040023) (lf 9002947947960004640806) (lf 2040023) (lf 2040023)) (lf 3293461) (lf 819747494782402600))) (node (node (node (lf 4630814725) (lf 1135043453861691436) (lf 4630814725) (lf 4630814725)) (node (lf 8120639543) (lf 134153237332072) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 909834883848290372) (lf 6778560549) (lf 6778560549)) (lf 3178869)) (node (node (lf 1515671) (lf 1004393985495842824) (lf 1515671) (lf 1515671)) (node (lf 15369674949) (lf 1098953083654569992) (lf 15369674949) (lf 15369674949)) (lf 16443662515) (lf 131952334995500)) (node (node (lf 127005338443943) (lf 1004400584578973734) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 7305712384087305895972) (lf 63228026216531) (lf 63228026216531)) (lf 139104664395965) (lf 1080987068958376032)) (node (node (lf 1071961176664227982) (lf 1098983324787834936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 936842188229836842) (lf 1810525) (lf 1810525)) (lf 3178801) (lf 7896026211044618059816))) (node (node (node (lf 1384585) (lf 1080977167783411764) (lf 1384585) (lf 1384585)) (node (lf 138001394393267) (lf 7231862342004387381256) (lf 138001394393267) (lf 138001394393267)) (node (lf 7584161833) (lf 7748569368537659473990) (lf 7584161833) (lf 7584161833)) (lf 3359103)) (node (node (lf 33537319477269) (lf 1099000913752653832) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047012361) (lf 7674674278363839266836) (lf 7047012361) (lf 7047012361)) (lf 139104933028069) (lf 1116988376039227438)) (node (node (lf 57727112241161) (lf 1098983323579875366) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 7305793448880598712356) (lf 64327135158341) (lf 64327135158341)) (lf 2056415) (lf 117653515894812)) (node (node (lf 133603213631667) (lf 1004413780731969604) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980386013) (lf 8117414170323392626744) (lf 16980386013) (lf 16980386013)) (lf 3440961) (lf 9298239969427482083368))) (node (node (node (lf 5570207763) (lf 8043735292514105196622) (lf 5570207763) (lf 5570207763)) (node (lf 4094074925) (lf 7231952413996934955016) (lf 4094074925) (lf 4094074925)) (node (lf 7584211023) (lf 1098989367538319434) (lf 7584211023) (lf 7584211023)) (lf 117660831105052)) (node (node (lf 1826971) (lf 1004413777510744084) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 7748524305053594992660) (lf 1810635) (lf 1810635)) (lf 16577880247) (lf 1008913531129298998)) (node (node (lf 828755251310133384) (lf 1098983323848310826) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443482325) (lf 990882084955062308) (lf 16443482325) (lf 16443482325)) (lf 1056889) (lf 954876376337989660)) (node (node (lf 64324987412517) (lf 1004423676470984774) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450596896) (lf 101162318364728) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162451) (lf 136347495333932)))) (node (node (node (node (lf 155659) (lf 1117009263874179116) (lf 155659) (lf 155659)) (node (lf 11437512781245968695318) (lf 1004423677276291154) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990819) (lf 9002956967253887303740) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 5838921751) (lf 9298239994716249522262) (lf 5838921751) (lf 5838921751)) (node (lf 1056825) (lf 7674737322161552801800) (lf 1056825) (lf 1056825)) (lf 17181843694) (lf 95668450738220)) (node (node (lf 88255274378863047984037892) (lf 882810541331480612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206735) (lf 6789167521225479897124) (lf 15101206735) (lf 15101206735)) (lf 16846315707) (lf 1080980471888609364)) (node (node (lf 1433647) (lf 882810542673657912) (lf 1433647) (lf 1433647)) (node (lf 136354475983060) (lf 7674692304856976687146) (lf 136354475983060) (lf 136354475983060)) (lf 3490077) (lf 963862685005742120))) (node (node (node (lf 4765048839) (lf 1135002771930906670) (lf 4765048839) (lf 4765048839)) (node (lf 12416639145) (lf 6051198663690790535176) (lf 12416639145) (lf 12416639145)) (node (lf 134155788124324) (lf 9002947964452679057476) (lf 134155788124324) (lf 134155788124324)) (lf 3375481)) (node (node (lf 1515657) (lf 882810539452432392) (lf 1515657) (lf 1515657)) (node (lf 47834057990151) (lf 6936714443421567451156) (lf 47834057990151) (lf 47834057990151)) (lf 16309182643) (lf 136352529055788)) (node (node (lf 100617059360903) (lf 882810541465698342) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361377491) (lf 828752498369429540) (lf 133605361377491) (lf 133605361377491)) (lf 1139548161054572732) (lf 1135039060579942512)) (node (node (lf 385065) (lf 1004411581171810364) (lf 385065) (lf 385065)) (node (lf 68725718605909) (lf 9002839868166017318962) (lf 68725718605909) (lf 68725718605909)) (lf 3309875) (lf 8265069178910537269288))) (node (node (node (lf 5301985295) (lf 1080983764853276724) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 738665112927502344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742795) (lf 945864780378947654) (lf 7315742795) (lf 7315742795)) (lf 3473791)) (node (node (lf 10478164998020239958042) (lf 1004393986301149204) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047094281) (lf 8117414150532183326740) (lf 7047094281) (lf 7047094281)) (lf 1135043461982863588) (lf 107214597963828)) (node (node (lf 57728185999397) (lf 1004403883382341674) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995510293) (lf 882795694166409252) (lf 51132995510293) (lf 51132995510293)) (lf 2023615) (lf 138546786959388)) (node (node (lf 1089973376620322978) (lf 1004423676336767044) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 7305793459875714990136) (lf 778331) (lf 778331)) (lf 3178821) (lf 963865983540641836))) (node (node (node (lf 12013707411) (lf 8855419053356566134862) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 828737105206640648) (lf 8389107757) (lf 8389107757)) (node (lf 16175194319) (lf 1098992666073202768) (lf 16175194319) (lf 16175194319)) (lf 136352529055772)) (node (node (lf 1826959) (lf 1004423673115541524) (lf 1826959) (lf 1826959)) (node (lf 120960239354052) (lf 7748569341049868779540) (lf 120960239354052) (lf 120960239354052)) (lf 2039929) (lf 927848738104918074)) (node (node (lf 90068884532267570048622626) (lf 1004406082942500914) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16443416725) (lf 1098968476817391652) (lf 16443416725) (lf 16443416725)) (lf 17249050873) (lf 981901273039798300)) (node (node (lf 64325524332597) (lf 122608834936902) (lf 64325524332597) (lf 64325524332597)) (node (lf 843877) (lf 7453367414664683094076) (lf 843877) (lf 843877)) (lf 3359063) (lf 981884780365135916)))) (node (node (node (node (lf 1597575) (lf 1135024762163740716) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 122609640243282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 103361341620284) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 1761431) (lf 9298240000213807661152) (lf 1761431) (lf 1761431)) (node (lf 614467) (lf 9002902895471056437256) (lf 614467) (lf 614467)) (lf 17181843664) (lf 107214597963820)) (node (node (lf 125355601207458) (lf 936853736860024868) (lf 125355601207458) (lf 125355601207458)) (node (lf 15101206735) (lf 7674611236765148987428) (lf 15101206735) (lf 15101206735)) (lf 70926889492573) (lf 1008923977362178134)) (node (node (lf 25841409253391) (lf 1004413779926663224) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 9002857878166480322602) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195173) (lf 1116985074618040360))) (node (node (node (lf 13355835527) (lf 8855446057362144362542) (lf 13355835527) (lf 13355835527)) (node (lf 136351858475176) (lf 666607518621007880) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 990899677141106756) (lf 6912794663) (lf 6912794663)) (lf 3539321)) (node (node (lf 1946378251) (lf 936853734980976648) (lf 1946378251) (lf 1946378251)) (node (lf 1035941177349128326) (lf 9002749779680795328532) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727597867061) (lf 819750800632234030)) (node (node (lf 8486322024707295297670) (lf 936853736994242598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 7305757420083579682852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14093889000144529899614) (lf 1008898681950502940)) (node (node (lf 925737) (lf 1004423675799896124) (lf 925737) (lf 925737)) (node (lf 53332555767837) (lf 8117450195821876772914) (lf 53332555767837) (lf 53332555767837)) (lf 3506487) (lf 8855392010868080934952))) (node (node (node (lf 11745222791) (lf 8265069186607118663734) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 6936741458422261956616) (lf 1548349) (lf 1548349)) (node (lf 15772246187) (lf 108858899759174) (lf 15772246187) (lf 15772246187)) (lf 13086588956)) (node (node (lf 270359) (lf 1004400583371014164) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 7305793440084505690132) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1135043461982748884) (lf 117660831105076)) (node (node (lf 7046766601) (lf 891817740988891178) (lf 7046766601) (lf 7046766601)) (node (lf 14832804051) (lf 891802893152731172) (lf 14832804051) (lf 14832804051)) (lf 9445859000902036996286) (lf 100059182432284)) (node (node (lf 33538930286643) (lf 122608700719172) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827035) (lf 9002893914660080746552) (lf 1827035) (lf 1827035)) (lf 3342661) (lf 1135002771930857516))) (node (node (node (lf 12013756563) (lf 9298239990318203011150) (lf 12013756563) (lf 12013756563)) (node (lf 68723570745373) (lf 7305757404690416893960) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911055) (lf 1098999263142969436) (lf 16040911055) (lf 16040911055)) (lf 107213658357800)) (node (node (lf 794657) (lf 122605479493652) (lf 794657) (lf 794657)) (node (lf 100949364644900102929432590) (lf 945837292588253204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872496543863466164280) (lf 1116999922454822970)) (node (node (lf 128654538793122) (lf 1004411580500721714) (lf 128654538793122) (lf 128654538793122)) (node (lf 9003002017000365523092) (lf 828753597881057318) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248952545) (lf 1008926169741606940)) (node (node (lf 33538661720085) (lf 122609103339594) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892581) (lf 882808888305942588) (lf 1892581) (lf 1892581)) (lf 3359067) (lf 1135007169977434156)))) (node (node (node (node (lf 2483101701) (lf 1117015860944044076) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 122610311331932) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 7748524331441874059332) (lf 7315693637) (lf 7315693637)) (lf 3309933)) (node (node (lf 14429642887) (lf 1004384089891045384) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 990866691792273416) (lf 1663171) (lf 1663171)) (lf 7986896947) (lf 119859854393388)) (node (node (lf 88859811084653856798556166) (lf 122606553235492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974481) (lf 9002776810074652622884) (lf 1974481) (lf 1974481)) (lf 68726792364093) (lf 1008926176385433690)) (node (node (lf 131403384938639) (lf 105015709335608) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 7674737340853250474026) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326245) (lf 954855485616848936))) (node (node (node (lf 7305658333200028598407) (lf 837769590141796404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11585104750433446281242) (lf 6272631650169745866760) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577781927) (lf 1098986069003403332) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 12550627475) (lf 105012488110088) (lf 12550627475) (lf 12550627475)) (node (lf 7047012421) (lf 7674647256766074994708) (lf 7047012421) (lf 7047012421)) (lf 112434676543674628493180980) (lf 1008901984982138926)) (node (node (lf 57727112241189) (lf 990896932522786854) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 8117414159328276348964) (lf 1744981) (lf 1744981)) (lf 2105567) (lf 100059182366748)) (node (node (lf 92484965266054652776169490) (lf 1099000917242314812) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 139103322218715) (lf 990889781536456754) (lf 139103322218715) (lf 139103322218715)) (lf 3277117) (lf 9150566937645734903848))) (node (node (node (lf 1712265) (lf 8855446061760190873654) (lf 1712265) (lf 1712265)) (node (lf 8389107771) (lf 765686710691774472) (lf 8389107771) (lf 8389107771)) (node (lf 110016824881924623630630956) (lf 9002947967751213940810) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 102265520603164)) (node (node (lf 10551960966120767406094) (lf 1004406080929234964) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173398212802) (lf 882786897804951572) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121147479) (lf 138551552344116)) (node (node (lf 101716168319113) (lf 105014769811498) (lf 101716168319113) (lf 101716168319113)) (node (lf 134705007206611) (lf 909817291930681380) (lf 134705007206611) (lf 134705007206611)) (lf 8658067553) (lf 138546787024924)) (node (node (lf 33538661834789) (lf 1004413780866187334) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450695248) (lf 936849884542795832) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359055) (lf 116553870114860))) (node (node (node (lf 1220629) (lf 9150566961834990714964) (lf 1220629) (lf 1220629)) (node (lf 16912982202) (lf 846751503716155400) (lf 16912982202) (lf 16912982202)) (lf 1974385) (lf 819747502097350696)) (node (node (lf 417827) (lf 1004393987374891044) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 81371109064724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17249018041) (lf 981897981551394894)) (node (node (lf 4094009387) (lf 990896933328093234) (lf 4094009387) (lf 4094009387)) (node (lf 14430134471) (lf 8117414160427787976742) (lf 14430134471) (lf 14430134471)) (lf 3252619) (lf 1135030259721961500)) (node (node (lf 93091568025198314593222676) (lf 990906280049344592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1876131) (lf 891816087560699964) (lf 1876131) (lf 1876131)) (lf 3318163) (lf 1116994970222805036))))) (node (node (node (node (node (lf 155653) (lf 963886874261880876) (lf 155653) (lf 155653)) (node (lf 30239992635415) (lf 122609506025552) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 936852083834486844) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 14295408787) (lf 8855419057754612645974) (lf 14295408787) (lf 14295408787)) (node (lf 1564847) (lf 882780300735184904) (lf 1564847) (lf 1564847)) (lf 7584194641) (lf 1080956280485314600)) (node (node (lf 1351717) (lf 860290893927120932) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 8117315080136474017828) (lf 7583965263) (lf 7583965263)) (lf 8255135803) (lf 963886881576763476)) (node (node (lf 7315234853) (lf 1098983324385181746) (lf 7315234853) (lf 7315234853)) (node (lf 1843413) (lf 6936777505910978658346) (lf 1843413) (lf 1843413)) (lf 3326229) (lf 837761893560320040))) (node (node (node (lf 1105927) (lf 819750793317351470) (lf 1105927) (lf 1105927)) (node (lf 3825639465) (lf 134155384815720) (lf 3825639465) (lf 3825639465)) (node (lf 16443547845) (lf 7748569367438147846212) (lf 16443547845) (lf 16443547845)) (lf 3277173)) (node (node (lf 12416360585) (lf 860285394489851912) (lf 12416360585) (lf 12416360585)) (node (lf 125358554259650) (lf 1098953083654602760) (lf 125358554259650) (lf 125358554259650)) (lf 16577880275) (lf 131948912074796)) (node (node (lf 100616656707719) (lf 860288695038050342) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 801730900873592868) (lf 50033618214931) (lf 50033618214931)) (lf 1153060609606975708) (lf 1117015865977405536)) (node (node (lf 8781505959233624260750) (lf 1099000916973879352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 93465736970282) (lf 53332555817045) (lf 53332555817045)) (lf 3244337) (lf 8855256902879259574312))) (node (node (node (lf 2885804043) (lf 981901273039798324) (lf 2885804043) (lf 2885804043)) (node (lf 103916399583387) (lf 7305649318299359805448) (lf 103916399583387) (lf 103916399583387)) (node (lf 8121032745) (lf 936857581124190278) (lf 8121032745) (lf 8121032745)) (lf 3383707)) (node (node (lf 51131384569877) (lf 860277698713649172) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047094341) (lf 7748461254658811691028) (lf 7047094341) (lf 7047094341)) (lf 139104933028053) (lf 1116999921649516590)) (node (node (lf 3825541157) (lf 1099000915765919782) (lf 3825541157) (lf 3825541157)) (node (lf 46734814781461) (lf 7674728330355460833316) (lf 46734814781461) (lf 46734814781461)) (lf 2056383) (lf 123151745122332)) (node (node (lf 133602945163411) (lf 1004417079266902084) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353237) (lf 846777891995222072) (lf 16980353237) (lf 16980353237)) (lf 3506497) (lf 95661001654316))) (node (node (node (lf 5570453523) (lf 8265096221399022469198) (lf 5570453523) (lf 5570453523)) (node (lf 4094074909) (lf 7305739390291907379208) (lf 4094074909) (lf 4094074909)) (node (lf 7584210991) (lf 9002956978249003581520) (lf 7584210991) (lf 7584210991)) (lf 119859854393372)) (node (node (lf 1237135) (lf 1004417076045676564) (lf 1237135) (lf 1237135)) (node (lf 1712325) (lf 891794097059708948) (lf 1712325) (lf 1712325)) (lf 16577781975) (lf 1080971125167358006)) (node (node (lf 101166412513416) (lf 860288695843356722) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832803989) (lf 990882085223497764) (lf 14832803989) (lf 14832803989)) (lf 8657969249) (lf 1008919572671741980)) (node (node (lf 64324987412501) (lf 108864469794886) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305041) (lf 1098979471933636664) (lf 15101305041) (lf 15101305041)) (lf 3227987) (lf 138546787024940)))) (node (node (node (node (lf 548875) (lf 1008923970718318636) (lf 548875) (lf 548875)) (node (lf 11437512781245968597014) (lf 115461539561554) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1597603) (lf 990895279094595644) (lf 1597603) (lf 1597603)) (lf 3228003)) (node (node (lf 1237139) (lf 9298167939321234718810) (lf 1237139) (lf 1237139)) (node (lf 1441222253529727008) (lf 7748524298456525225992) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16175186128) (lf 10939170860)) (node (node (lf 88255274414891845003001860) (lf 1004410480049553444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174948559) (lf 6936741473815424745508) (lf 16174948559) (lf 16174948559)) (lf 16846119099) (lf 1117009268907638868)) (node (node (lf 3154468903) (lf 1004410481391730744) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 8117414162626811232298) (lf 51133398278219) (lf 51133398278219)) (lf 3522845) (lf 981877083783659560))) (node (node (node (lf 11208302727) (lf 8855256906177794457646) (lf 11208302727) (lf 11208302727)) (node (lf 136901614297257) (lf 6567707497755597504520) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892455) (lf 8117513256112264724548) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 101165137297544) (lf 1004410478170505224) (lf 101165137297544) (lf 101165137297544)) (node (lf 127007486173319) (lf 7231862348601457147924) (lf 127007486173319) (lf 127007486173319)) (lf 9224480056519836713138) (lf 138549404860460)) (node (node (lf 6715398561535624495238) (lf 1004410480183771174) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 828752498637864996) (lf 120410953375891) (lf 120410953375891)) (lf 1153060609204125884) (lf 1135043458626453624)) (node (node (lf 925743) (lf 909832140706365500) (lf 925743) (lf 925743)) (node (lf 51133398294557) (lf 7674692309255023198258) (lf 51133398294557) (lf 51133398294557)) (lf 3424565) (lf 8855364989270316662824))) (node (node (node (lf 1171591) (lf 1080987063388209204) (lf 1171591) (lf 1171591)) (node (lf 9224227824150620029082) (lf 9002749773083725561864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742763) (lf 9002956972751445442630) (lf 7315742763) (lf 7315742763)) (lf 3506559)) (node (node (lf 10478164998020038606868) (lf 860280997248581652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663051) (lf 846758100785922068) (lf 1663051) (lf 1663051)) (lf 1135043461982863572) (lf 107214866432052)) (node (node (lf 57727112224777) (lf 860290894329774122) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045589) (lf 9002893903664964468772) (lf 64327672045589) (lf 64327672045589)) (lf 1958111) (lf 95661001654300)) (node (node (lf 1089971177395601554) (lf 107764958167108) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 7674728341350577111096) (lf 778327) (lf 778327)) (lf 3227973) (lf 1008901980485435436))) (node (node (node (lf 14161191059) (lf 8855446074954330406990) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 828737105475076104) (lf 8389107741) (lf 8389107741)) (node (lf 16175194287) (lf 9003002015344788996178) (lf 16175194287) (lf 16175194287)) (lf 138551552344092)) (node (node (lf 999903581216882830) (lf 105013293416468) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 44535523139655) (lf 936830093333495828) (lf 44535523139655) (lf 44535523139655)) (lf 66528306077753) (lf 954870335869190202)) (node (node (lf 90068884478223274941366282) (lf 882810542271004722) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 6936741474914936373286) (lf 121510330671253) (lf 121510330671253)) (lf 17249050865) (lf 1008922871206674460)) (node (node (lf 31339638464533) (lf 1099000917913403462) (lf 31339638464533) (lf 31339638464533)) (node (lf 876647) (lf 7674728343549600366652) (lf 876647) (lf 876647)) (lf 3408215) (lf 1008906378532012076)))) (node (node (node (node (lf 1597587) (lf 1080983764853276716) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 1098993770618060882) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 1098981670956892220) (lf 7852597349) (lf 7852597349)) (lf 3178861)) (node (node (lf 12282159251) (lf 9298276037806919712880) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 909801898499457032) (lf 680003) (lf 680003)) (lf 1990771) (lf 102265520603180)) (node (node (lf 15302172834) (lf 1004417077119418404) (lf 15302172834) (lf 15302172834)) (node (lf 16174948559) (lf 8117333094534983532580) (lf 16174948559) (lf 16174948559)) (lf 68727329366109) (lf 1080981571400237142)) (node (node (lf 61026049810471) (lf 1004417078461595704) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410684874907) (lf 7305793452179133595690) (lf 120410684874907) (lf 120410684874907)) (lf 3227941) (lf 1134999473395957800))) (node (node (node (lf 11208417415) (lf 9150593962542034059310) (lf 11208417415) (lf 11208417415)) (node (lf 1531963) (lf 666607518889443336) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 990899677409542212) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 3959660571) (lf 1004417075240370184) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575395639430) (lf 6936777493816350752788) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66528305913909) (lf 878301994572759086)) (node (node (lf 1384489) (lf 1004417077253636134) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 7453331372673524531236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105595) (lf 1080956277062172700)) (node (node (lf 1369155862459154472) (lf 122608163815484) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 68725987057693) (lf 882803390747803698) (lf 68725987057693) (lf 68725987057693)) (lf 3522871) (lf 8855401018067335692328))) (node (node (node (lf 13892968591) (lf 8043735279319965663286) (lf 13892968591) (lf 13892968591)) (node (lf 4094124085) (lf 7231889363602151653384) (lf 4094124085) (lf 4094124085)) (node (lf 1126030764498567338) (lf 1098987168515031110) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 95668450738204)) (node (node (lf 221207) (lf 860288693830090772) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 7674728321559367811092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023543) (lf 119859854393396)) (node (node (lf 101716168335525) (lf 1004411579963850794) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295916741) (lf 891802893421166628) (lf 14295916741) (lf 14295916741)) (lf 2105473) (lf 102258474123292)) (node (node (lf 31339638579237) (lf 1098986074036666436) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827031) (lf 7674737348549831868472) (lf 1827031) (lf 1827031)) (lf 3162443) (lf 100059182432300))) (node (node (node (lf 14161240211) (lf 8855401042256591503444) (lf 14161240211) (lf 14161240211)) (node (lf 95509714816837451367415836) (lf 7453331357280361742344) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911023) (lf 134148204101736) (lf 16040911023) (lf 16040911023)) (lf 783718705078321192)) (node (node (lf 303139) (lf 1098983322371915796) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 9002956945263654748180) (lf 131405666967751) (lf 131405666967751)) (lf 13872528070710259417144) (lf 1135014320964337722)) (node (node (lf 128655344099490) (lf 909832140035276850) (lf 128655344099490) (lf 128655344099490)) (node (lf 12617996332616565440534) (lf 828753598149492774) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1157563659344281824) (lf 1080983764853276700)) (node (node (lf 64325524299813) (lf 122609103372362) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925349) (lf 9002893916859104002108) (lf 1925349) (lf 1925349)) (lf 3391835) (lf 954865381221548076)))) (node (node (node (node (lf 4630585349) (lf 1135030259721961516) (lf 4630585349) (lf 4630585349)) (node (lf 3825655861) (lf 1099000919389798492) (lf 3825655861) (lf 3825655861)) (node (lf 7315693605) (lf 891820485338775620) (lf 7315693605) (lf 7315693605)) (lf 3342701)) (node (node (lf 14429905047) (lf 860277697908342792) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 990866692060708872) (lf 1728707) (lf 1728707)) (lf 8255332403) (lf 123156241842220)) (node (node (lf 88859811120682653817520134) (lf 1098983323445657636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079633) (lf 6789203550022498926628) (lf 16175079633) (lf 16175079633)) (lf 114852675792889672658419804) (lf 1080983770423492698)) (node (node (lf 855780147877691534) (lf 122607895380024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 891806191687614506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162407) (lf 963862685005807656))) (node (node (node (lf 1122313) (lf 954865381221548084) (lf 1122313) (lf 1122313)) (node (lf 11585104750433446215706) (lf 6567779555349635563528) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15503777959) (lf 1098986069003436100) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 14698111123) (lf 122604674154504) (lf 14698111123) (lf 14698111123)) (node (lf 4765294601) (lf 9002812830075578630164) (lf 4765294601) (lf 4765294601)) (lf 112434676557187076642734132) (lf 1008913530592428078)) (node (node (lf 3825541159) (lf 105014501376038) (lf 3825541159) (lf 3825541159)) (node (lf 51132995625029) (lf 846766896878944292) (lf 51132995625029) (lf 51132995625029)) (lf 2105535) (lf 102258474057756)) (node (node (lf 92487031301390908245950482) (lf 891820491177246788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053766869) (lf 97863783481394) (lf 139103053766869) (lf 139103053766869)) (lf 3350935) (lf 8855446054063609479208))) (node (node (node (lf 13959807112) (lf 9298167919530025418806) (lf 13959807112) (lf 13959807112)) (node (lf 33539064504349) (lf 8117369107938839773192) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429734148749317144620) (lf 9003002010946742485066) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107214866432028)) (node (node (lf 1269911) (lf 882810540257738772) (lf 1269911) (lf 1269911)) (node (lf 14027415749) (lf 882786898073387028) (lf 14027415749) (lf 14027415749)) (lf 8121147447) (lf 927848737836482614)) (node (node (lf 828755251310133384) (lf 122606955855914) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134704470319301) (lf 936838889426518052) (lf 134704470319301) (lf 134704470319301)) (lf 1056893) (lf 954863182198259740)) (node (node (lf 33538661834773) (lf 936857586962661446) (lf 33538661834773) (lf 33538661834773)) (node (lf 12986944728738600452128) (lf 936849884811231288) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440975) (lf 117653515960364))) (node (node (node (lf 46732801187861) (lf 9298140914424935563348) (lf 46732801187861) (lf 46732801187861)) (node (lf 16912982202) (lf 846751503984590856) (lf 16912982202) (lf 16912982202)) (lf 7584211049) (lf 878301994170105896)) (node (node (lf 1351843) (lf 860280998322323492) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125265038) (lf 1098959680724336660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153058410315284664) (lf 1008919579315667022)) (node (node (lf 7315234859) (lf 105015306682418) (lf 7315234859) (lf 7315234859)) (node (lf 9076798001593970114710) (lf 846767996659007526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391) (lf 1135039055815114780)) (node (node (lf 1499191) (lf 1004423677142073424) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 909830485801779260) (lf 1925351) (lf 1925351)) (lf 3375457) (lf 1008919572671741996))))) (node (node (node (node (node (lf 286725) (lf 1008922871206674476) (lf 286725) (lf 286725)) (node (lf 11437233557518980268054) (lf 1098992671106433104) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1925315) (lf 9002947960054632546364) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 14228299922) (lf 8855446079352376918102) (lf 14228299922) (lf 14228299922)) (node (lf 499769) (lf 882780301003620360) (lf 499769) (lf 499769)) (lf 7584161873) (lf 1080971124227833896)) (node (node (lf 88253503491431971867082756) (lf 846766896274964516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62128917192783) (lf 747687705076613156) (lf 62128917192783) (lf 62128917192783)) (lf 16980599003) (lf 981901280086278228)) (node (node (lf 7315365933) (lf 1099000916571226162) (lf 7315365933) (lf 7315365933)) (node (lf 2040021) (lf 6936804527508742930474) (lf 2040021) (lf 2040021)) (lf 3375389) (lf 927833887449907240))) (node (node (node (lf 2617319431) (lf 837765192095268910) (lf 2617319431) (lf 2617319431)) (node (lf 8120639541) (lf 134153237332076) (lf 8120639541) (lf 8120639541)) (node (lf 16443547813) (lf 936856481612562500) (lf 16443547813) (lf 16443547813)) (lf 3309941)) (node (node (lf 1220745) (lf 1004400582565707784) (lf 1220745) (lf 1220745)) (node (lf 1630279) (lf 6567779561946705330196) (lf 1630279) (lf 1630279)) (lf 16846315731) (lf 131954482479148)) (node (node (lf 127005875314855) (lf 1004403883113906214) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020455122562727954) (lf 9002812838871671652388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1153060609606975676) (lf 1135030264486920288)) (node (node (lf 385069) (lf 882810542942093372) (lf 385069) (lf 385069)) (node (lf 68725987057755) (lf 6936804531906789441586) (lf 68725987057755) (lf 68725987057755)) (lf 3326257) (lf 9150404808059149271080))) (node (node (node (lf 2885902347) (lf 1008922871206674484) (lf 2885902347) (lf 2885902347)) (node (lf 102816351084699) (lf 8117306057544056471560) (lf 102816351084699) (lf 102816351084699)) (node (lf 108807751488355205487820840) (lf 936857581392625734) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408255)) (node (node (lf 10478164982626875818004) (lf 1004392886789505044) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436383241) (lf 9002839851673342902292) (lf 5436383241) (lf 5436383241)) (lf 139104664461525) (lf 1135002774548742190)) (node (node (lf 2751766537) (lf 860285396771553322) (lf 2751766537) (lf 2751766537)) (node (lf 64327135158293) (lf 8117450188125295378468) (lf 64327135158293) (lf 64327135158293)) (lf 2023663) (lf 131948911886364)) (node (node (lf 133603213598867) (lf 945863686705791044) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520916) (lf 846777892263657528) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522881) (lf 819750793317302316))) (node (node (node (lf 10134659219) (lf 8855392031758801862734) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 7674674271766769500168) (lf 8389107765) (lf 8389107765)) (node (lf 7449731119) (lf 114356457898064) (lf 7449731119) (lf 7449731119)) (lf 123158389325852)) (node (node (lf 1826967) (lf 945860935041040404) (lf 1826967) (lf 1826967)) (node (lf 1810641) (lf 9002902902068126203924) (lf 1810641) (lf 1810641)) (lf 16577781943) (lf 1116999922186387510)) (node (node (lf 101166412497032) (lf 1004403883919212594) (lf 101166412497032) (lf 101166412497032)) (node (lf 16443416773) (lf 90167202086948) (lf 16443416773) (lf 16443416773)) (lf 1056881) (lf 1080977167783411740)) (node (node (lf 33538930286629) (lf 122608834904134) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248821457) (lf 1098979471933669432) (lf 17248821457) (lf 17248821457)) (lf 3277139) (lf 927841584031383596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981565829988396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 122609640210514) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 990895279363031100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342691)) (node (node (lf 1237127) (lf 9298239996915272777818) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 891787499989942280) (lf 565315) (lf 565315)) (lf 140753663541456) (lf 13086654508)) (node (node (lf 88255274414894044026257412) (lf 891817740586237988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712335) (lf 7231889378995314442276) (lf 1712335) (lf 1712335)) (lf 2072701) (lf 1135023667417153620)) (node (node (lf 7449468971) (lf 1004411580903374904) (lf 7449468971) (lf 7449468971)) (node (lf 51133398278171) (lf 846770195413827626) (lf 51133398278171) (lf 51133398278171)) (lf 3490079) (lf 1008898681950535720))) (node (node (node (lf 13355786375) (lf 8855364992568851546158) (lf 13355786375) (lf 13355786375)) (node (lf 16711622839) (lf 7231790284410349322248) (lf 16711622839) (lf 16711622839)) (node (lf 7047274567) (lf 945863680867319876) (lf 7047274567) (lf 7047274567)) (lf 3449251)) (node (node (lf 1269787) (lf 891817738707189768) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442498) (lf 7305649324896429572116) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2007157) (lf 95668450787374)) (node (node (lf 8486285992611741450374) (lf 891817740720455718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 9002839860469435924516) (lf 133605092909203) (lf 133605092909203)) (lf 1056891) (lf 92361929850908)) (node (node (lf 368681) (lf 1004418178241675324) (lf 368681) (lf 368681)) (node (lf 68725718605853) (lf 846774593728774194) (lf 68725718605853) (lf 68725718605853)) (lf 3359031) (lf 8043735271623384268840))) (node (node (node (lf 1433743) (lf 1117024657037197364) (lf 1433743) (lf 1433743)) (node (lf 9224227824150619963546) (lf 6936723444023752441864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181262891) (lf 990900776652734534) (lf 7181262891) (lf 7181262891)) (lf 3539327)) (node (node (lf 10478164998020239958036) (lf 1004396185324437524) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 58829979639883) (lf 846758101054357524) (lf 58829979639883) (lf 58829979639883)) (lf 1117027414004498644) (lf 113262784528436)) (node (node (lf 3825541129) (lf 882810541734133802) (lf 3825541129) (lf 3825541129)) (node (lf 64327135043605) (lf 7674737337554715590692) (lf 64327135043605) (lf 64327135043605)) (lf 1958079) (lf 954858784151683100)) (node (node (lf 1089973376418857106) (lf 122608700686404) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 7748515317645549535288) (lf 778319) (lf 778319)) (lf 3260741) (lf 1080959575597105196))) (node (node (node (lf 12013723795) (lf 9150593980134220103758) (lf 12013723795) (lf 12013723795)) (node (lf 33538661785629) (lf 9002839845076273135624) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040943823) (lf 1098993765584797778) (lf 16040943823) (lf 16040943823)) (lf 92369915838504)) (node (node (lf 270365) (lf 122605479460884) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 9002947938064399990804) (lf 61028197556295) (lf 61028197556295)) (lf 13872528070710259515496) (lf 963877535123947578)) (node (node (lf 90068884532266470469812234) (lf 1004410480989077554) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206549) (lf 6936777503711955402790) (lf 134705007206549) (lf 134705007206549)) (lf 17249050849) (lf 1117009263874179100)) (node (node (lf 64325255864357) (lf 936859785985917002) (lf 64325255864357) (lf 64325255864357)) (node (lf 942183) (lf 8117450201319434911804) (lf 942183) (lf 942183)) (lf 3424599) (lf 1080963973643681836)))) (node (node (node (node (lf 106663500726406) (lf 1135026961187029036) (lf 106663500726406) (lf 106663500726406)) (node (lf 9076653869361651826838) (lf 1099000918718709842) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 1098981670956924988) (lf 7047258181) (lf 7047258181)) (lf 3195245)) (node (node (lf 14429642899) (lf 107764958093380) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 936823496263729160) (lf 1614019) (lf 1614019)) (lf 7852679251) (lf 107214866432044)) (node (node (lf 1368103) (lf 105014367158308) (lf 1368103) (lf 1368103)) (node (lf 16175079633) (lf 765702103586127908) (lf 16175079633) (lf 16175079633)) (lf 68727329366077) (lf 1117010368419266646)) (node (node (lf 96218744414351) (lf 1004418177973239864) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 882798992432857130) (lf 138003407855771) (lf 138003407855771)) (lf 3260709) (lf 8855220874082240544808))) (node (node (node (lf 13355901063) (lf 9150666020136072118318) (lf 13355901063) (lf 13355901063)) (node (lf 33539064487979) (lf 9002677715489687502856) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 9003002007648207601732) (lf 16040911015) (lf 16040911015)) (lf 3375485)) (node (node (lf 6107144219) (lf 1004418174752014344) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 7231925398996240449556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727329169461) (lf 954870335063883822)) (node (node (lf 2751782949) (lf 945860936248999974) (lf 2751782949) (lf 2751782949)) (node (lf 8929206032956583854226) (lf 7674692301558441803812) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2105591) (lf 95660598984732)) (node (node (lf 1466419) (lf 105015977803836) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 9002893911361545863218) (lf 68725718556701) (lf 68725718556701)) (lf 3506491) (lf 8265123222106065813544))) (node (node (node (lf 1171593) (lf 8265096208204882935862) (lf 1171593) (lf 1171593)) (node (lf 4094124077) (lf 7305676339897124077576) (lf 4094124077) (lf 4094124077)) (node (lf 68727060930605) (lf 1098987168515063878) (lf 68727060930605) (lf 68727060930605)) (lf 13086654492)) (node (node (lf 221199) (lf 1004403881905946644) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 7748515297854340235284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147507) (lf 123158389325876)) (node (node (lf 92919941079177) (lf 909832139498405930) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443416787) (lf 9002902910864219226148) (lf 16443416787) (lf 16443416787)) (lf 8658067577) (lf 116553870114844)) (node (node (lf 31339638579221) (lf 1099000917779185732) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827023) (lf 7748524324844804292664) (lf 1827023) (lf 1827023)) (lf 3244363) (lf 102258474123308))) (node (node (node (lf 14161436819) (lf 8265123246295321624660) (lf 14161436819) (lf 14161436819)) (node (lf 1548474) (lf 7674692286165279014920) (lf 1548474) (lf 1548474)) (lf 16040714415) (lf 878297596123529256)) (node (node (lf 319523) (lf 1099000914557960212) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 990873288862040084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872528070710125199416) (lf 954876383787122766)) (node (node (lf 1053944579064422562) (lf 936853737799548978) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104422856248672278) (lf 7231970444888118886438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371) (lf 1135026961187029020)) (node (node (lf 64325524299797) (lf 1098989372571549770) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990885) (lf 7674737350748855124028) (lf 1990885) (lf 1990885)) (lf 3440987) (lf 1008908577555300396)))) (node (node (node (node (lf 2483200005) (lf 1117024657037197356) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136309) (lf 12818677864) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 891820485607211076) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 1237141) (lf 1004392885984198664) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 9003001974662858768392) (lf 1613893) (lf 1613893)) (lf 7718199347) (lf 123158389325868)) (node (node (lf 100617059377319) (lf 1099000915631702052) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 6936777502612443775012) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700) (lf 1117012567442522202)) (node (node (lf 1071961176664260774) (lf 105015709368376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 891806191956049962) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227943) (lf 1008898681950601256))) (node (node (node (lf 1122439) (lf 1135009369000722484) (lf 1122439) (lf 1122439)) (node (lf 103916399648939) (lf 6789140484234552836104) (lf 103916399648939) (lf 103916399648939)) (node (lf 8121098345) (lf 909835983359918150) (lf 8121098345) (lf 8121098345)) (lf 3506557)) (node (node (lf 14698373275) (lf 122604674187272) (lf 14698373275) (lf 14698373275)) (node (lf 7047094343) (lf 6936804515414115024916) (lf 7047094343) (lf 7047094343)) (lf 139104933028083) (lf 1080959579020197934)) (node (node (lf 2751782921) (lf 122606687420454) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045651) (lf 846766897147379748) (lf 64327672045651) (lf 64327672045651)) (lf 2056439) (lf 113254932512796)) (node (node (lf 92487031319405306755432466) (lf 1004411581708681284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 7231970454783723536440) (lf 16980353243) (lf 16980353243)) (lf 3375425) (lf 9150593959243499175976))) (node (node (node (lf 1204243) (lf 9298239977124063477814) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 801715507710803976) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788191944845590572) (lf 111057923014730) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 113262784528412)) (node (node (lf 1269903) (lf 1004410478975811604) (lf 1269903) (lf 1269903)) (node (lf 1712331) (lf 9002893894868871446548) (lf 1712331) (lf 1712331)) (lf 7986667575) (lf 954870335600754742)) (node (node (lf 101166412513444) (lf 105014769844266) (lf 101166412513444) (lf 101166412513444)) (node (lf 134704470319253) (lf 936838889694953508) (lf 134704470319253) (lf 134704470319253)) (lf 8658034801) (lf 1080966172666970140)) (node (node (lf 64325524299827) (lf 1004417079401119814) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450695200) (lf 945857083797553208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457359) (lf 123151745187884))) (node (node (node (lf 10182981046450943836164) (lf 9150593983432754987092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2064573) (lf 9002857859474782650376) (lf 2064573) (lf 2064573)) (lf 62129722695761) (lf 927848736896958504)) (node (node (lf 1368227) (lf 1004400584444756004) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 6789149506826970382372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 1080977173353726030)) (node (node (lf 33538124898341) (lf 122607492726834) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761493) (lf 9002857875967457067046) (lf 1761493) (lf 1761493)) (lf 3326211) (lf 783718697226567720)) (node (node (lf 31339772796967) (lf 114362027933776) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 7748569363040101335100) (lf 1990887) (lf 1990887)) (lf 3408225) (lf 1080977167783411756))))))
set_option maxRecDepth 524288 in
private def p19027 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe82686c2a91a17137c04583789a13024410a450b862e12320e3c50b0176071c1284641817e0e7a2c6c58d0c81341e028805c9a0b00b40974d0387860fa230cc61908bd3406027852c99ff131c2924cfd995a032a676c0b7019532c60278cb099d7118c15482f299a30e8c663c31907d132fe05b850106420e42198c3f707720cc2658c46d0a59329623b852c993f05045244c898bce173a327c5010721193630085ef06ed192e30585fc8c93036c307464588d60bf20e2c2830389068607f81a08c77136c67646398506331a31ac0ff19a1031e07880c687bf15841ef462f879633aa314c0f5191118861478cbe8c0f113c658439387960e4a2fcc0f51949172620c8c9e837703ec0dd410781ea041a0b5c0f902d505be07c816e82db03e40b643e187920f8208ec0f70239046e07b811a85ab0a4c16a410d81ea0432084c0f50211043e07a810e837f03ec0df42a1851e0a82178c3cf05e1171e2e485c68b7317242dc45b58b9216d206dc60701b5162e303858a8bc3181c2f045bd8c0e17e2007c5bd001d169e2de85a68b3716f42cd45df8c42177a2f4c62f0bd116b631785ac8bdf18bc2f746258c7618e22fac63b0be9182e322860a8be719142f945eb8c8a17aa2edc6450bb516be32285ae8c3f187c31245bb8c3e16ea2ebc6290bad169631485a48b1f18d42c745778c6a15da2f1c6350bc514ce32585328c8f193c29946438c8e14ca307c64d0a65183632485328c17190c29943f18c1a0fc22c7c60b07e115fe30783f081b7163c06d400f8afe003a2bbc577001d0e461e5839086ef0f341bb4375879a0dd21bcc3cd06f10bce1e782f285af0a4c16b42d385260b4a193c295064d33ee1e483de87b70f241ed43dd87920f72677c0f319dd33a61408ce8999f03fc6674cd3853a334a660c44f198132be2558cae991b0a3c6464c9d805e3272645c103191533d62148b66833f0a140cf41a5850a0692088c0fd02210bfe1eb82fe82e304040b84173820205ca1ccc3d307310b6e14d82da8f4f040c3d342f987ae0be217bc3d705ed0bf61eb82fc842f0a0c10b421985060862198c29d06610946140825084970a04125413181fe04c2099c0ff026505d608081748393040c0e441cd8206073219cc29d06710cce14e8332825b03fc09642b585320ad21bec3d506f9084e1418212842b0a0c10a41d1820607420e5c1030395073e08181ce82ef04040bb42b785320ada159c29905650abe14c82ae85630a641584337853a0cda1d0c3d307410e761e9839c87370f4c1cd439f87a60e7a1f4c3d107d133c614c8cf499b308bc6784ccd853a3332662c101198910362068cd899f3109c0894ca78206329a648c283192117ee02e8031025d06860968131086e06822c1c5fb0b0602022d9c5b30be3181c2f845b18c5e16c267bc46d091533d601c843d056d014e029801699e71004009812e99e30a0c2708091042933be1e4856907bd124e142804f092530b61a38c2c985f0d3c1a38c2e99db15841e68ceb064217cc2fa86450c7617f42f683df01a60dda2c6c5c90b1933ae05c850506420e42674c50904950f8e1e483e299cf0f541e8838a99cb0a0c048821299c71804316c62f0c5933861e480f107660f7a66fc429022531b657c8c37068a31b266ec5370a7e149266dc8f7142e0d144eb4c0b95a2302c1a28bf499b310040098130849b0a041264cd781ba02b266ac0e70159334e036833699a3332c667c02d026133361e983d50661332e21d84370aa506f607d81bc866b0a74036833499930a7419a4cc78122085a127c281049d3316229817483470a140d1411581fa109c08a4cc388ea11c420745598ab2147a660c0f9009205ba65fc41b054117462fd85d09913018c00f81f9068e322465ecc87010132ee2fd85829973148c1b184cc8b0b16f42c24c7b887a31ea65bc07d019132d62ae828c99670a641eb83d5056d32c6024816c8b5318d42d44caf80ee0ce20e2c017011e071410a40c787920f840638cad8bfe162631d85889957013c02e411381fa044a097c0ff025d31ee07f8c7a872702dc1c942fb87ae015417d4ca98b8a18163038604994f12ac03b81cc994b10640864ca388da123a650c5090aa5186664a85948af715ec30c845c993f05240bc810a993b0fe41f982b2993709140764c998b3a185264bc5cd192b18a430c4c938292042a2bec57d0c4a12ea648c4e9013a08522eac5d50c6a172a647c48108b9323620f8021069e0a82645c4a90a1a073a644c42103f2043a643c5970b03187c2c0449388da068a246c48d0a72124a034c44b08bd019e034806701d9321607e815502210bee23b82fa8a5b0a140d0452b8a5614d42964bab82062eaa641c3d705f5184e04680ec800f18d42ea4001800e0004218811a8b4318d42d045e78afa179a2bcc5790c2532062148c7c98ff10a461c419d850a06722cec6350b390a9614b82a498fb03f408a409b812e026c00b408f8132025400b408d811e023400b4c7b807204c23d3c06b0399134e0208016899b134c1fb84cc844b089c10e82250f4d2eae03584a303992e9e07f8013080204ca085c0f502152c7658e8ba717562d040ea8bb0963b2c740f581d303ce2c9a5d5c1d903de2c7a5d3cba7163b2eac0ef81f516392eae59781db17552e9e5948ba703c62f2263cc031006a03b263bc0f30519) (ReplayFast.packedGroup 6 0x112c6b540099176243c100801b004624bc2a280e105ca0b84174839f001222ce45988ae8013256c45d8201125e0a0c142802d02660ffc004844b13b20afc4f7495b840222ec49789e912830afc50140098b2a32542c882011176243c00d8941003e002420c80f50b1e126424f8c8f11e2289c508835f19a522ee4ad8a1f13e2243c20e899b040222ec6af81350212165464a845f0a1e0a0c142802d026610b407a892f13ca0a442c8858f07fe0fcc699897d0932127c5118a0d06ae13424cdc2011176354c4cd890f03aa359a4adc90f02f2256a45dc8bb139a080449789e511760b9416089fe92b723244ad49cd9af227324f8c44d0896256c49e89f0916708044978d7d05860afc17288b292270b9402e490f9af6080449780e9121e359402e82e51afa2732487cd7b040224bc48b890f12160b9415f89129afb22ac4dec2c3137935ee100892f1af6359448b82bb121d35ee100892f1af235a445d4d79840224bc16482bd13c935de464817912bd35b66998d6d11aa07844b24d6d83da35b249bc01f126e22626bac1ef03f223526b9c44b13b135c60bc88c9129d35b60ea8d3311a135ae4a7893d138135a615d82c9115d359e699897c9acb055c6af4d6389fa3586276884e99931284036835f1991354e0ac8d5e9a670a041418285039607241ff80110265250e140828313aa1e7c4b64941925e0a0c142842d085e04cc01688ae927b0a04142845302ed24ee226858e926f006c00c88c492670f3c02580da924b01840f08924925f0a0c142892b887a00e40994929803e07b44924921805e0ad247cc5d105410746140828300ee12ac0e848c985020a140b8483f88520a92100c54f0a7a0804464894104b624a441f8187127a122c24087e09143104c647483f85020a0c0fb81dd128624843cfc4a3039508064a0820112860a0c1408d3f1242151429e825b1252149c0ef85170eb616ae12c883e84b70a0413b42018402045447c42018b56248410081e1119207546b242018f3e24f41008d731255080e3aa825b0eb508061008105040605823f1c43f0fc5080e450833b040624f21f6c5930af2165464a8419030a12041f642038f3e080409a80a51192080c00f89258102321c2fc43ed88ba0fb422348a1927a1e7c10081350156228400d85f90b3232ec4928d1d1285249649e8201046202ac45080a91192080c040834d068e24ec49b892f07160f94492492f86f60b0c4974925927a0b2c4994825803e160a3cfc201020a057a19ac37b06691e7621285eb86ce0a922d9c4251a6516ae100813505020a0c0e581c9194e34fc251805f126e23244a1834703f2007c2108583997a04322a5c61f0b2d08062c188f91ac60a0c1008799050a152a2c1ccf90f3a248466f892b0402250c2d988c9040600841a785eb093206f42c185aa8f3b0a0414181cb0c9b0fdc08945eb9ac2079449045b392860a041418d3f1ad624840ec89251ad208ca2a5c1ab1049080e140828300be01840e489208403080410d8d7111f235b46b380ab070624f4450814d05861e7426f808b1aa616cc1bc42019ada14f42a584fd124a35c447c8145124a0a0c140864d1a7e248410182011ace35b40538383071224f4450879d0f3e03cc2b482c3059617ac1bc464d9ace24946b888f91ada23241c18387071224f40a5879d0f361e7c26f808b0c9a3474495464d86960d143268cee9ae333e466f892b1ae224f46b9c0ab059222826b8cd6d1adf14f42a584fc9adb359c141884f0466088c4924d6b92860a0c49e8d69109e08cc27689249ad314f42a580a909f9359e6b089211ac623e467c894303ca07644648d65815224926b1cd6112420a0c0ea81e3124a250c27c82329ac30a0414181cb1a7e0fdc25188c90226250c0fc88f89abf0a0c1428645805a04b218ac3150c8932d6281860a8b7f096c04584df037208741058cb50b5e16fa197c3ff05660cbc1be4d5d89ba06e410f8208820f007c0834d5b8ae60c741f44d5989b613ba6abcce309ed35562a3848a873b02fc286839c9a07013400b456f8ade340a6a9c4df011608326a8c27304c21fe26a7c3b5019535362cd857e947f28fc0a98147165528fe5358149147d21c618488708ecf0c2418187669a9703c405b83a919fb33f467d423d81e208f26a4c09d06f9351e26d84f080e301d403880ec8ab314041d5855890df0c144374d45912221c618188708a6b022c29a4d318946133a2dbc0bf1a62093a11ec0b50a0a0ea411e85b70195350e04280169a83179c19340bd9a8202f40e44d1b88ee346a6a0cca71a82072a290c5010a413506254839c991714fc645821480a7070402946038bbe180a69fc06b03910e6e14e829b0735346e02a81a28a6b137c10542d985b214d22eecd1b0bb934f605e80ec8a6b14d429c839f01be320a2c6c58d019516de2c585b69a7702dc1c84d3981be0e7a69bc43d00720ad2652c055194934d606f805c9a670dc41524d3182e605c422986409a5f17d42ff45eb8bd617f41f14d2d805a005a695c0bb01d934a601f80169a4f14dc29f85289a4b171430283e29a4702d412c80ca9a43151c0d24d1f876a156c1f04d1d884a0a9268dc5ef06f134662b783c3198d213e3f1884f091b0c6c24647e383621f8a68bc19d034611c40ba4d158b36174a689c0e50159328e18b8ca29a23012c1794d0f8a1a)) (q (ReplayFast.packedGroup 6 0x20ae63e89188ee30f441e9877110fa0ea4440482787a60f5c22982da901b148c1e347cb8572279a3cfc62d09e91d4e1ea83d309351d361ea83d307ae0abc324c3fd05b5172611f82768b77289408a89188af715ec2c9c54d0a76122a2bfc34f068a289427d8a0e8af70f441ea857b101a06c4443457b8a8614ec1ea83d30afe203c442857b14020b9c5108a19030a0e941d3891910ea222c67f8c7c8af70c042bd457f861206c450083d50a9a03ac1eb81b3035a1e2c3e5804303460b9445e8cf1139e0af44f3457b94020c241ea83d7060621a22a2c06d067112761ea83d3093913ee2508ccc893b01b4199449b853a32ba22ec02f05610b761d3876a84eb15b465042018456085a0e8c23502e906f6015811a837706ec0f181e5145506ee51681f9147906562838398832713ec2a94177814603b20b7c20f026104e610781cc823313a46a4410f99120a82023c139008e15ec0bb833b1192043c2118023067605ba087c10f11e207844c0410f8846008c15085d30b36043c46681810231043e0f089470302043a09cc0470af605dc4b688dd03c2007c0c98139083a27420c9c96d11ba01840f0801f067632f20bfc421093204340de85a90b21011e12d804682df002416e8544818713e465c406580ca030a08cc42300460024085813b11d9043e211802300120a842e9859b021604ec4be40c3893e0c9a023c57b02ee011c4b489a711b2008c21181e1027216642e889b70c42030c464894c818723644db8023084625a40f081390b22168400480f70302030c4d6818d0c0d030e1a582e31361011e2bd8177021e23740bb896d03b600241408285008e17244a7404780c2007c0ed893d08ba27044e8844907ea1014149841d027216442cd85a90186143c02340c3801203dc14284d113aa126428b857f037a04644154047803e076c44b841d031204e42c885970b2a16842d485bb192a011c4a7820108b9011e0308009046e11340b5816f037e09d40dd845b032a064c023849b093a159c06182050c9104e62a28008821f0a04087813911a2076c41e82370ea504e614081f3107a095c3ed410f821e04e44b280ab114a0b244be413991a20d3c4c2834b12f607cc2118023001204e408685950b2632542bc81d102fe1d342878981089a117a3a6c009099a13ac4be89810862111c23f82e712ed07464648946821f00240ed874d0ea60d141a7834b021e07fc0e8410f8846008c41d88270312043c2ca8c950f3d209e513899f1422257c25084f9104e11723cfc44b0f3d20ee41d893d08ba27dc4c883f5080a13e4267483b92b20b8c4ab482787ea133a3cfc45f0a1e1e7c4b1894909f213323cfc45f0a1e11741fa840509a2323c5114753919223323a6c1db00120a0414285c88bf3171c319457b921615ec48080ab113a0b2448b45c9846e063441345b38b0a02022bdc25b050e2412100c44908bd07461408283107609643a9417783a2080414082831a7e072c251825b05021014142817711fa24744628009120a07dc0c68281050a209c12c874c84030a0414181cb07ee31f20e8c1b703a2108c210894283a308042bd85b3001207442e4813703f2008c3cf45c98b92288a0e8c2810506072c0e888e70b9223d41a1840508ba23340118009026e05e42fc479f821a16642e88c8c8bf30b7408545c985020a0c3cf45b38af623740e889c7036e23244a781790c52250a2bdc281050634fa2a2c13702191176140828502ed080614082831a7e08021aec4ed0971080610081d105020a0c1ae88e708ba0d0c2a2445d88ba0b2444c445d85020a0c22e85458f3e23d222ec1d111ce125c22e80ab1ae911760118009027617e42cb861f097213b405588d486bb0804011800902760d742fc85990ba232340118009027617e40e88281050611743cf8a1488bb16642e8839f868a0a821aec201004607441408283050a07e40e58405094605dc4b18a15068a172416ec8f90b3108060db82810506080469f894303f22372100c1d1138e0a540048431027603dc1408283050a34fc0e588dd092a101400f81770bf2253c2c8858f089a2742004c2011a66002445d8201125e25c416e82bb12d90b761cf80090b660d7448788bb0832151416e810b130225d42ca8481089615ea1cfc35d0012243c01182e512d90d760048201125e0d74699897086bb22ec15f8201001234cc4bb4009921e22ec20c80f500120e7c2a282e505c20ba422e8291085e16cc08585910b2a325445582bf13de27ec22580690b1e145424f8a0713f210941ae82a4915722ec22e839f05ca250222ec39f05c20b942a28009121e22ec20c8201125e27a44ee89d908fe112c22e861d0b36042c09a814d1abe22ba2d9c8bb0292243a1cfc009121e22ec20c82010b6622cc46088ab1abe04d40858595192a0e7a460c8bb040224bc4de48b38b66002448788bb083222cc649890f11761064100892f0b2a325416282bb13ba0b7c6b98c8e916722ec100892f057627a22d9c90f1176080449788c90b6605e415d89528b6735c448740098012151648781851aed00262a282011176243c20c85b31abe04d400481088b67243c00d80231176080449788b28a8b243c00d8023020a07540f18545126e22ac2d988c08a8b243c1008d53131635b42d989a28013243c0118595192a00241cfc90f117610644e88c8f089a) (ReplayFast.packedGroup 6 0xfac1f7835c830314ec2a48d1d030121fe217843106760d141a383271a3a0b5a43dc87b003e15fa43dc431085e21d449881a902ae008466f832690cf10c4217842d01ce152410a886709de21fc498887b003e00642bf88b1112b055c667487f885a219243dc86710f521f6150832690f713bc0738549042a10bc218842d0a76335443a893112e6333c09a81570afe249419d8ce709fa13ec68e89e1068a0c9a433c431085e10b4053886910ca0b241658867064d21a61ea83d7116233c4451486785ca277a432c3d507ae0aba431c3d507ae263c6788926907b0f441e9878d0f1e0ea4397483182b2333a415c13b029a228a2bfc3d507ae15fa40bc06b010d17ae2f581d503ce25aa2f5c98903b6259a1afc35f09390fc6479800307e2238c16f82e110550fc62f588f7102e20c400181a9118e106407a84ef05260fc464a854511be0ba417288eb11ca145423f84588bd7000c2a285eb084a237a41dc3d307ae0b6a418c44b089a238c41388ce8bd715142f588de83531dbc00181a905d20b9c415c5bb11bd205e1ea83d3092e1264474849b11a51dbe00181a901520b9c2dd876e901b0d94673476f8a9a14ec173848905d2000c1e8854907ae274c4c689c508fe045427e89d709da3512306c0eb00b9179e225858e8bcb03e4209893a8353150c29d81a9022a14920d4c1a9022a09fc2f28a29143a146c4dd45e58bca145428c827f1371179650d851704fe26ca0d4c5e50a9a14ec24580030a9204540d484fd0bce120451489a109da06c441145e78bce0f441e985e28bcf286c50e8999090213b444a41a9990a31f408883f70852056c16981a913960b2445c41a981d615340d183d107a606a42ea8481090e179c16f8a048bab17543be45e793ea0e3450941a9902e223c0d488308bcb23ac479811511ee14542a1853b0a4a17942f383a911e6000c2a6853b091612043be45e791e6000c2a6853b07a6122c240888e8bcb23cc001854d0a760f4424584811125178e2eb877c86b70d6c27d45d9826a337a2e6c5cd0e8d15162a282bb11c1175e44785d58752224a2e6c3d107a620641d488148b9310c4013814302350dbe1e883d306de20322ddc2c905760b144ef8875116915fe218842f0af723ec67889108a8b0f541eb82c9056200bc44d44ef87aa0f5c218842f119633c4470445f90f621fc1d4876e864f0f541eb8431085e0c964968cf1137d0b5e1ea83d7128a33c44f642d387aa0f4c2a24189917203de43a89e280ff14ec2a4882a80db02ac4c64065871a0192005c20f1755001e277862d0c19001667184f4800701b44f98a2108960b4c4e780f714320c94507838d067a000c0038a25092e0c9c005800505ae17543104007864a283c07b8a1900da27cc1c682d3139e0cf4510800300ca25fc03f88ef1756062400389188007112c2f285e70bae173c16b80030c41062667c82d3139e039c1ea854907ae0804678815713ce0af445e400780fe23bc16989cf01ee28641928a0f067a01b44f9838d1442106c22580230c42172c2e680070bc6325416b8065009225fc4ae84a300d6073c11f89b50a36062422f407f85a6273c07b8a19064a283c19e806d13e60e34510844b0042018c31085cb0ba6001c2f1858505ae019403f804912fe03144ae85c913690c9607b8a1914420b4c4e783d507a60a74657897f05a223bc010834b00c218842e98585010207940f085ba85a30d6424e40f785a215fc03689f301ee01244ae800b000617642e9858505a20cec0408363144a07940fb81f912fe26d448c823f18fa0b561fa817481ef17642e982d3139e20ec47780210af601b44f98a210896172c00382d7107a283c19282d5052603dc15489e681ef0f541eb8cf1056224fc01280f7001d20f616989cf004217642e9858505a20cec1ea83d3053a32bc1ad897f10d2289241dc36505a11f2e0178cb28bb30b4419d8a2105a6273c31080210aff0d9447742d185a6273c2a6853b07aa0f4c1738a01091215fc2ec82d11076283c1998ccd00220ffc65987ca9077288416989cf0af60c8c41d88bd107a172c3108021014e23ba41eca2105a6273c20d806d13e6112c14983d507ae001c16a82ed13ce33c4017893f196603dc216858e90770b4c16389ce85a315fc03689f307a20f5c168883d10c915fe16989cf0afe20ec47742d385d20b4a41ec30910cd17661eb83d310c60f4443b854d0a762804244883c85a70b4c4428a0f0f3a2894510806d13e6150c29d83d31432149419f838d0a2a21f2169c79d144a2214507849700da27cc19d836106d20b4c50c88ef0bb20e340318d4085a72214507879d144a01b44f98a210a8614ec1e883d306c22864292838d0a2a0b4c446830305ca2802169c44b071a0b4a442c355199a22061fb82a490f313e4673487587aa0f5c22e457d8afa173a434c06103ca020241ec30710f120ae054818189fa339a036c3d507a60f5c0c08a0f105623bc0368339080a0b6a2d9c5b30ba520ae1ea83d3053606045078caf12fe01841eb8a2105c60b8416d8a19139e0fd41a5841b00420a842e98585010207844154181904e25741e983d714420b8c17082db089a28644e783f5080a106c19e883d11de018c01082a10ba617342c28c95010231f448c81ed030207e44ce845f144a13e428784ca907b0b7c17089cf140220ee05382c71179))) (q (q (ReplayFast.packedGroup 6 0x226c0a988ac859f05343ce8149121905fe0f6810c824f163c224883a8213002c08482e500160afc49a4109857624b2036c55101d607e40f981ed03c201b44a289bb134a261c0168159041e05bc1ff842c80db07b43ce806c80ff002c03f810902fe049c0f981ed059e263405581be859f0cec27d834b068a282c4d780c3132d049e03f800b024e0a4e15d81bf858622b2093c00b05760cec084801f083201fc1e883d5015626340a5810d024e0fb44e9417f8212007c03f833b00160f541e9814d125a275c0fc834713920a746578333199a25bc02f83ff058622b40df883103fa05240bf41bf93ae14ec2a484fd1ac226320a6c2bb0015049e275838a821301fc0848127029a24341a7891e829b0cec03d814d05260d3c66d81bf12890a4e19d892d139206fe0aa864d1999053619d807b01ce0f542a483d3037e24b40a689c8837f0cec03d80e707aa15241e9834f19b625140a6c29d195e333466a821507fe2252093c10900fe0cec00584fb05762722084c07f068a0d1c486892d13ae109c44d83ef02aa044a03fc42f06760fdc666842505d201fc50e8347141501fe1a68341142d002e005807f19020422005c2cf00160b24434410987aa0f5c2bd407f837e042416b82d10c4e002c434801b029a106403f83f1024e07e41a38582837f042416b800b10d2006c0a6841906760b24167836907e2049c0fc85828213002c434814d02120fc40df810506d602a4431816705261e6a084c2d10c4e042419d83451a3a0b3a084c00b10d2006c0a68109124a0faa084c00b10d20534093892910c6128c27c801b08320f541eb858303e60424678858107e60b242678367059d0426005810910d10b460058869003605341ea83d3053a32bc1f582d105ae13ec1af833b124a0fc2168c3d507a60a7465783eb05a20c8c19d834f199a22041674323801621a40a6801b12490b4616883f0859f0f541eb83248527075440b83ea837f002c43483d507ae06fc6788293059226fa149c3f10676127431383d707aa06fc6788d1d05ae0cfc1a189e305d226fa0dfc3f1067601fc0058869037e0b2449641bf867634720c0c35709f5049e0318061037e189c25583ea82130f441ea82c907160d9c49640fb990e219a005c8750016016c4ef400b90ea049c4d584870a760c042a68491126203ec0c083fd064e226c48884190292060c41d89db00160fc40f9840280170a4c07a83d507a60f5c1af86270016210c424884b02120b3c1918d4c8017076c0f383eb0016218a093c875090e14ec180854d092224c407d818107fa0f4c44d89110292113c1f8835f06de20ec31389e313b60e343dc884b024e05645d5886303aa0faa227c87501f624c444d89110a760c042a68491005a06041ff855101d6100c0f081ed07d6218c1078159085b072c11f81a08807121c1e883d710860b4e181884c837f0f541e9805f00c60ce431340fb8302100416b81bf10ea03ea0dfc3d507a6125c24c8627195e0faa07dc1bf122203d4498802d05ae10540c0840308020ffc1fe8327097213bc1f882d3085a20ec31389db052a163c2278955002e017c03580fb07d513be0df891105ae14ec2a481f90156358c43144b9882a164425c801f03f204340a580ab10c512e63118591126210540c083ff07e60fc40a4842d021a008c4df80a510c613b425c842f86760a92216c1e303de0fac431820f0f4d06fe498818107e6055c08941818a7615243e58931037e0fac43e8863030224440d4889b05ae13f40e8c1f11ac106060df83eb10fa218c3e58931030221ec0f783f10b9e0b5a0c0c1bf07d621f443187cb0a7615240e889bf030213ba0e8c1bf07d621f4431814b0832008c08685990ba2008c20c81bf07d61d4c31382a1068a029c2a241bf8f9624c401680e70a9206dc0558215008604c207dc82713b60a4c2d480fb0b1e06fc22481d086bb1ef418187ac864f10b4218842f064e21a43e5835d07e215fc1f5887f014a218a2bfc42d086210bc19388690f960d741f8887d10c6221444c836b05ad0d76218842f064e21a41ae842d126221ec2bf81570226226c1fb82d703e207dc0f288630b020faa43dc1e103da0fac43d88629137055c67c487f86ba07540eb887e90cb00440e645818a9a03ac49889ab041e07340e58011047e14b409943eb87aa0f5c2c0432787d60b2419343eb807a10bc218842d10ca0fac431888505ae0d9c1f7889986ba10bc0d483f10afe075440b8972910b0d740f781f110fd0fae44b842d10ca0d742178431110a0b5c1b384f9084a133c251897303c20faa442c35d085e10c40fc83eb913a15fa1aec42f08620d740558869112e10bc21888a305ae226419383eb003222942bf889b0b3232ec45588850c4d22ae031834701012296218842f06ba2264193842d10ca227644e893091472264193835d06ce21e244ec15519bd226e0a6810c913310bc218835d059202ac434489781520fc22a5c54b021921fe0d4857e90fb21d4498887b82b200b40b744c5898a09fa433c01f010116064b98cf112450d761ae83ef0b01189e1ea83d7127233c44f045818b02219c1f885cf80d60dac0434581886210bc431853b0a9213be6b182d687df01ec66a435d90ce1d4c217887513c2029c277887f10f6018c218886307d602042c08cbb0b9e189c1ae82d710fa06061b3818086bb) (ReplayFast.packedGroup 6 0x150429c8429084e056c293811b0c2e100a0b7c00102de0444139826e889702ac5264273830e121c11b426f87ea09bc0cd82e905c221fa137c48707e61e440a08153160229044408d05161a062c22688a10c2a168407c8b3505c2066e1628b3082df121c0888b3f02de05ec58c88811612050439a826f0f4105be59f85410a721e440a081531612218c0b784c30a4d009e1fb83f50a822204311824f041e01cc0e6400187ea066c13980270c4e061c0be8001161a0b94598817308ee06642bc8160800304d4214842702aa056c173848107ea104416f8513000229c45fa8bef17d62e2428a844b08b205cc30a818b0b3a1722000c48107ea10441648a7f14ea29e43268a530692112c22c81730c2a186c0c5859d0ba2000431046278336009c13983f50d4a2cfc172817b16962c640b981990c4d1a962a085390852109c0ad852702361a860d8861784d6098c428444188ee10d2013c02704e5100e2a08539084e149c3e54159861e11e2013c027026a0fd42a0853905ce0b9416f8529088212043038821046a145c28d8617168e2d6422588a10c2a16842ce8cc105922c54523815902e62c140c58477080632740158b508c2f109c0ad8c3705922a7a220c5410a720b9c29482e5004e11045a586170c4f058415d888516a9185e0ac88688b3f0b0c5aa444187ee109c0ad82e505ce185c1648441154a1f940fb81df146a167c52f4617986a30f428c87e503ee077c56e8bb50b3f08ac3d34579993a0aec599451396ee0b24527411b8c4e2fca013c135043610442a0853908c20b9c17282df0a52225424086a50d422084013890716762cc459a85150a22144c22588a10c2a185c2bc82c91482056458084310f36163a013c13507ea109c0aa815b0c9a212c2188027113221f40b9818b0236167c64a82c91142112c5f5489988620634226811b1932228244acbf3167e056c313c2c914f909ce1398626910b0bd464e488187ea1762139c3f50a8214e417382df0a52044443f818702f62c640b98199161205040d887c304e61cd243fc5410a7214a459d8b3f090205f4586817502e6066458081410f861cd41d786410f7121f65c6851517251fee21f879288832a9428c8a9c846f1f84132874682df0fd41f98a4b005a34140b781990c462c9458c82370ff211043fd487b969621a61648a4a90c70fd41f98a4b005a05bc31181b30c0d189e2a0853905ce14a43138863022221a424087911042050428d8b0490d32c240a088658f2a09b4397486382222cfc580848102821e42425cb7b0a2a2dfa313c5410a720b9c29483f707ea0fcc313884b0c46083c432816e9097181c22188498f2a1e14130872e8c4f189c240879102a60444418c05b1481193653f851514f1189e0888b3e8337066c313864d030e1dba326c64d0ede120431387cb9042099c3f0479b888e135c305862b09e11dbe5af842902b630a41648a988c4f2cdc214815b17da0b2453b46238a82092c2ecc19902e5066e326819b0c4e188c0c385d88c4f19343b786270f211dbe0a08b8116062de424084271042145c5c1464d8a8214e429385290af6130c21383a307860efc5af8b370902061c3a388151012207c3f08819016e158403e80c683370fd41f9819b025e11e4682803100720be431ac2e106bd066e2a0854d0a7206640cd86350496083c2c0805c8c6b06642e785d90c0e189e240862382222d7a303c7471aa220822ecc111166d173e2e7818702f62e8a2e7cc0502fa2e2a0e2c409038906061d28180873f00841cf432f80220cba2dbc01f124916a60788d4e8b0714342db45819abe18d2191c0f1064505361d4814c82ff007c0bf4275850209d2034c41b00d115fe6b48d7c8af70f1467f4449860a33aa1efc3ad197d0d661e483de8133026422442018122080219ac359066915460788d1e81f303e430345458ad231da16bc30b05ad13be03d876e862b014418a4109821224fa25cc2bf058a2d0a250c1a7035619ba24eca3f028a054452444959a2e05c2248c067010d082e26e820a88d30f8430182f2812f004404b832e886b10d4159444f806603b2224c125042d0fb601e84fd084e053e0a78a3e87d70d241a78af686bf11241af83ed05860faa1afc44906be2a0c15f8a848893113c1f6844907d5113e1af8a8088930fb41658c1887d70fac61343ed858e0fb2217c2bb058a2d3a216c42d05760ae4634442d98aa0b1462444038862046a1f7c3ef03c6078457343ef957207e45dc43ed85920af462243eb85960b0460e435f86be2a5c15d8a8a86bf0b1415c8a8e864b0f5c02880ec86470ea467d42d989220584234813285af0ee416c83e885a314e42a08524859f34a4148c3d31a7906fe04680ac829b02dc0a641818c5e34bc1ee414d81e2032a062c0ef1a45020e2b08d4680ff07e40f288fe80db018c030897880930f541e984a1067100a60a6879d13a60534168879d121a106407a818113920b3c084800b05220c9c16b89c5037e01fc031801f030a042c2c8808312a20b7c4e180490aee00a4456806d0b05020e00f81811392061408585991976164407a88271386112c2c78495093e25bc00f81811392018c19189a903e6020c06282e713950c8e11f81cb02e2083c08f898d03da1e020dfc3f1014e06fa16bc2bf00150b463ce814d0212002c44d81be859f053408482cf0bb2)) (q (ReplayFast.packedGroup 6 0x3043c346078256085a2d7c319195508361fa83f30c0d034e31586330b5e171c10680d3051915ee1228d1681830aa43c5406980d2192c21385410a72151c3f080c109fa207c113857b17c9030603480c0890701740af862680d3120c03484850c96109c000876f02221904113877e8c83151c29c84fd0c821dfe28d8bda8edf109c2a3853909fa100c0d687d1009e010c28d805c8e9706cc3c14483800201a4325811102b6120c24284270e9606b40af821b07ea0fcc23c8051045601743e3831309ba1f3407980048e9704440ad8427046206b40af87d08e6f0aa41bc46a5835a06cc3bf46a183661e02325c069084e10a400082530a72151c240864b09fa207c35087e1044e1a940218a6f14c612d44048385103203cc162844a8d4b12041648bd3096a20241c2881901e60b2c22546a1884e151c29c84fd103e193622287908c970004034811102b6120410d842704a60fd41f9815f08f2014402e8301062620641ddc0f3089501a621380010a72151c03483bb09fa2f8c325881f044e1f82325c3bb17c6109c2a3853909fa31d4088864103b207c45de8afb00d6150429c827f010e0d942924641909e06b411187c5046e1f522bdc4b5096620242bd88208a2f326c68b43bb8222056c550842718fe0fd41f9815f08f20c3c1638c6682bf150429c8517195501a603483bb084e151c29c84fd103e1f842a08539044e057c5f3462780a211e230dc2c30592307a1ddc06901830fcc213811102b60fd406083bb0602181e65585d59a0e11e21ddc81f0ac6086c00082530a8214e413f852507461d1c077828d0b8a18142c583e10196206405b83bb102915e66778ca90a89112e2b48d250a89057e25984b51042057c4044069800201a422580430221112e2a384270a7213f4243811102ca10fc225451b8a8214e428bc27f05ce1492225c5410a72213c0d687d1023e09fc3f88525043a0b9c5ee440383661e4a139c5050c9509be187805c82bf0f1429240698002044424384270a8214e4034827e818308c408840698a4a0b9c3b7401d877e0302000c00102be00740348187167a05f40c383f5171e05cc0cc8607022101a6000815f003a01a41378b3c800b00141f1426f850e2caa11bc11f040101a629c85410a8e109c29384fd00d2208440f8237050e145c5f24237884e09ca034c4270a8e14e427e806904de14e4213854709fa01a4242857880d32f140348823044e1f92034c427090a112a00ec01d084e2cf40c38069084e08dc59e4069803a109c2428b5d05ce00740348427167a061c2a085390a5209ba034c427167a146c5b18427090a0b9c5ae401d8a8214e4293801d00d2061c2ea84031041175600e85d48c2f137427a461589ba1e7a2eac42b0ba312141728b5c8807145c5b44069967a00762a085390a4e10a4088815b003a061c0be8c1517e229ec5c781b1080601a41fa81750a8214e41738cc7181a0b7c2ea8641111d100e0c38515181a0b9c034c2c7180500762a085390a4e007420180690a2e09ba034c01d04de1214634801d0a360b9c638401d982a044400e88210fc212cc118881e803b10a45f8811102b629ec00e8c15090a300c22582e7181a0b7c1a48bfd0c42325c03445798a36145c63882e718d1112e60a8c030a2a0b9c606415f8002057c2138b6682bf00040af8c12833b013c0ce415f8a8214e429386a102be09be3f2819b84ca1d2a0afc267013309b439c400187ea000404c844b030e05f40cd8425084e2cc458681730332057c13782c910622cda0cdc0990002112c0be818709020fd42a085390a8e149c27e819b16822ca458684ed02a205cc3e0819902bd066e2a3853909fa05f40c38481085215e40d3819b0ba2181e02181648ba3055c0cc85d0833720dc41c819b1051174652982c9171115e62a3853909fa05f40c384810af205443e0822309da1e945c980911102085a2bcc17d030e12045e48bbf170e22045b881410f8614541628bc305ce2f02225c4810896109c2bc8237165115e621381510f22146602181668897120429c85410a8e149c27e8821103e112c143851708062cba225c48104e71f840cdc4b3044e2f2204cc0010132109c13940998336000429c85410a4e1a842a3853909fa0fe41fb8c17178e13b40a88335109e07640f88baf159e01ac0e68099002d0cd60d887c0833700040cd8273967e0a1c596419b8a8e14e421384fd0a82149c0cd827308061f8c133843f104509ce60b8bc709da207c42781ad043a1f443f8811f0c71066e2a38539084e13f42a08527033609cc19a844b08b31fec3c8444b828205445ba4335884e151c29c84fd0336150429383f91102093c05d886502a2054c6968a6c84e7181c0d988488337305c5e384ed02a21e4a0b7c7e104aa1fe208dc1ad0e6d00061fb83f50a8214e4000848702de046c139819b030e05f4586817308ee0b14598842505460ba4170852716822cec59a8515110621cc1a6833f05da2aac59c83351665066e24385410a72066c21282a30a4e202441082cb08b2112a0cdc487046e066a139c42902b614640c382728a33056c2148487080609ce16282cb14e1046e24383f507e6150429c811b167e09cc0bd8b1902e611dc0cc8161058a2d2c21282e905c2149c5b58b6516b6146443982ed16aa144e01782b288b312dc3f04273890e046c11b8b3e8237) (q (ReplayFast.packedGroup 6 0x14c0ae8159024201641fd83f90a9e153400b806707f60fe40df415987ea08341f98158837706b43e6416d817e02ec19b40f98002014c1fa83f301f205ae0c58479021b0c3c68340f9820a058409a83f507e604340ac82df07e60bd42088199019612040b5801b021616442d080f9173a0af41728b9681f303e461f82bd05ca308a0b5ca59152a03e42d085910216008c1728a8481970b7c20880cb15222a8415d82e5150d032e00d810b0b2216840b580f9019505ae62f82c3188104361fa83f30baa04140b0841108ee048421a8207090206ea006c44d001a116a022c023021900362d083cf01f205b40b5800d008a140c17885df0a66135c26c858e840f2a6463382c3188d06f61658ba4837711dc0c58135020a058454b81990242006c5d08435021616442d080f90c6a316206bcaa118720af462940d1886606f2066c0d906f1023e1f686a50f21014e02981af011e014c0008185030614e40668319198e15bc39a83a307721f0c07787b90aba033e05b858d0a4103360d8805281972e7c1618ba4811f014c0d7800100a60fb406581b102f206140c187350f7a013c1fc854f0a9a15ec1fc854f0a82153429c80cd0b0200b4047801701da0a4405d87b9047a1ea2066c05d05ca0fcc44082f514b62e6415e8b9e81970fb423b8179030a060c5c8888116fa04dc0d887bd0e6a032c2a085390a52303c1da87c281970b9c1ae8c04816304140dd8a3703c22982029c0010162051402980cd0e8e032c68c8820819703bc29c855d04da0a342e2858b198e0e8c1dc80cb016e2052066c1b30161014e00080b1029205140d9881901e615a402980cf04a615143a385c501a21814677405383561f3c23b87ff026e0514410805304a615142e28605019903462a0853907460ecc29284c71011033e2a085390a4e14a425784c30746207c6ab8358819b1d1c181855080a706ac3e7856901e620841fc85410e8e09b41da828d0b8617142d8858b018a16a43fc80d5015e093412781b71102081c02987ee816300043c880b11a3200043c880b10f2a1cbc432827f0f221a9423b8787060a14e40778cd10632331c28d83c105d22fb41dc85870b161e243c685f30c7e156428080b706860e42058c6a508ee1e1c2b3878f01e602c439784d307c217fc30485890b8e033c12980cd0a8a07b435040cf8a8214e429386a1098e09943c480b380fa0332058c6a508ee1e1c3c7830701e6159c33880f507f210442a084610f2a1cbc43283b50aa211042fe85ff003e176c2c4810b029a16a42c8878d01ae02bc05880b308d20bc42bb82cd004a0aac1d0878b065a005a066c0cd01a2033a269c5410a720e8c1d985d087c30c1c1f084d30766131c3c4451b998e0ee41d18ced0f19134e18383e10aa20e8c168879488830ed42a88cad019d057e09780390881000600080430a35054605d84d280d3088c3d24001800201a40af851b02220fe42a7854d07da016c02b86130bb215ea09ec151027a2c1a2ecc3f5110217643e58641084a0b143cb46418f9614e42a384fd08560cd432084ed0f81184e1fc854f0a9a2cb40be8b0b110215ea28dc15f0002184c0b384270a3608323f1c0350261184e03483ed009e00041fc854f0a9a044402e87e30af715ec30947fb90f62d9a19ac1af06691e865ab8aaf03ca2c8a3cbc7971695057e055815e8f37056c088479782fa2c3a1f6c1b10f2d057e0af806907da05841fa83f30f360bd43d081730b3d1e861f981610ff61e6e1fa83f30f3617521f6c3ed02be01a43d080008f971f2c5b347a18f421e5e0d781a70f2d04be01c812e8f43153c2a6804f0f4215ec0bb4823993e28e23d0c3f311021e8410647fb85ea06642cf47e387e622043d0c2f50b3f1e842cf817d162e0b0c58847cb82fa2c5a3e0c17d16351e86525817d14751e7e0dd8a4c8bb317645af817d162517e614685f909e91e6e23b81610242066421a859f02fa2c5c58982cb147515ee06f857a89072a4c55182bb1511014e047854f0a9a151c07680530431057e241800107ea0fcc0af81588907000421383f507e6120a3bfc1a71065145e0d3882887db06c40344313862608320afc42702bd09be56d83eb15f901a600080690a2e09bc1f680430f221dfc40f8229103e1e442228b2a8eff14e42a3877e87db059c3c883ed103e08a451f43ed8a72151c1f6849c8a33155c25984f084df02ac00080690a2e14641fa83f302c208c440f822b0f0611e4099803104dd1e0e11587ef02c2045c10d8541024206643c180ef0e8d1e0e26e85630fc2094c1fc828d0b8616c41048d5d036e1fe412880bb002d146628b80010a321e440d587cf009e0fe42a7854d0466024407682770af602ec09580168a33145c3c881ab0f9e013c034800100ba09fc26182e50855145e00080690a2e1462313c227043a1fc228cc5190c4e06cc29c85470f02089c201877f89fa130c13f476f847e05d22bdc57b0339192e3b784850c951dbe5b3848716bd174667f87888a2f000403480ab07e61dfc242848116ba292428b816105ea2d4c15e876f16910bd617a80390565145e3bf848114921a942e8804f08ee0fcc2a7854d16920af45a982af056600e4049851703391dfe5b3848716be21a45a5876f884a146a2cfcb670b3e292a325c48116b9190667a84ed16d518ae0d687d08c4f2cb42408b2a8183) (ReplayFast.packedGroup 6 0x10c0ac87ef00ce0dfc40740678d4e1a8c230804b0ffe11cc2378051081e019c02e404b80960c0c1664159845610ba059c11b000a09c40fd881f07c20c74021805d01ca0e044088d5b074611ac400880b0a8e213c22587f109be05642f685891a321d240cd80b2889708ac68488170159091e0778265051907ee138850b03f5054e0a9824683f7046c00280531012010c3f0822703f61d1a219c043085d07ee25a856301de01f4132828d0b8616b431681fb09e2041426e816704561fba194c0ff01fa0572138c48d0236207c40c88090e8e0ecc3f0823d844e08f2116c22d0e7209643eb424f84ca194a116c26504aa1cf20ddc0e500b9046e0dd83890a7206ec12781bb000a18ac21f8d19045a18ac06584b502360ca413f84cd04e230520ddc433070e06ea201c0f307c506ee00281bb061218ac23d805300860004217800508f6014c115840309ba086c08d81bb089303c42b281b50c0218b419544338866001423d80530462010c000842e886700140dd843301951106049838a88670014116862b096a159423d80530086000408d8ce10c0218b4217847b00a6086c11584f109ba100a217cc7d02cd097605a825d196d100e0d687c6878311440b943758bea190a195c43f09e90ca60d687d2845b06b43e440cb835a1f12033c30101b1001600280cb045a11b435386a300cd08b623680cb000a013c00086a30d4e330c2a3881f0652203c11b80430fde017418080d9045a206206cc0f301b10ca6000846d01961a8c3538cc3000a11dc2a38043012e0e44090801681b315a411183e301b2180218fc557096213c2127c3c1198d032e00280cb045b0c640218caa82b3022c39b40d98c5a0cac2578d468197001400080cb0d3a1a7c06c8067809e11d423b854f0a9a010c1188383055e02340568067002e048401d40d99036013c2b3869f0d3a153c2a68547046e010c1c887ed022e048420184dd04461d140698259011a005c69587f68197062c1278005000210bc23b80d901e606d430085ef0706056468687d901961cfa0acc329043a1f72065c21d0195036602180f3036a17f42ed86010bde11dc02783830aca150411687e70e761fa40ac805d08920aa416f80d906ea352c173831f07321faa116c11f045a31f40ae442f88b615940c5824f000a11c423a84770002153c2a0854d0a8e03cc0da86010bde18b4217840310021aac06680431a1a0e444088121012e005a217c45b009e10bc20482370fe2010c21f808d01da0e440908017012e01c403987e9095a12bc6ac442f881e08dc3494403887e11021c8cc7d02c10ca63a180cb0fb90bce081829d0956103a066c6a90d56103a04ec69d0d3e103a002c46d000202740028819019a0e2440f40cd88ee11b404e87ff0002001440c8381101e0aa423a82af0f2211a41148bd9015616ba002c45b08da1a9c66184770ffe14e42308547060615a40798005101e0aa41f186010bfa17bc2ed8d0d05e61fbc06c873709b6033440f400581e615a423b846d0ffe0c0c22d86a719861e440498383103e11a411483e3000a180426e862d0fde0e44194880908661f8204ec1b308ea11dc236809d07020abc1c480c10f0e0c14201846908f102760d9818b049e10bc23b85390a8e1e3c3c380f3013a0e0c3c581b50c0217bc686874b019b08bc66c84a309f902763c780f30ace11dc3c3818b049e10bc236800108b611842018469036a18042fe85ef0c5a176c2f984410e9602441c8809d065203043c582f309b6033204ec78f01e61e2404e838a8883088c30b442f800206cc21740b987720e6204ec471013a0e4408c80b90956094c648821b08950e4623884750a8e057c0ce8219038605d2195c4df011615042a385ef0b62110205cc547013a046418f84ab065608643c68623074a1e1428280b9072112765a982bd169111e618c8c44886711a425a84328653046414e8329198511a621f864c88b7040407f819c88830ddc29a831f036e12b2219c4f70a6213ca217c66f0ce6330a0a7c14f093900062468000885b08ac0b3419b84ce066a208c04b059b022c16643ef896e213a16cc05d009a0b62166c2a909be0b321f0c79303561f421d0c149026e29421accbdb17aa0aec5e64153885a30ec15f8c20828f34142fd413f82a604fc0a38b06865b027410c431381160dda17accad19f502c6058879e85e30ae45a442cd8bba0bca155c20d16b90a461da826d0af1093e18487cd08ee0c143fe4247885a30aa106c42f1689081e13183ba837b09a43ac41b58aca0f8a0b7c3ef0f4105663ea82650e75032e13283ba811f03641794053811e0fb435281ab0f9d003616482c3168500061fd805300860fec0008053001a056408280cb02c105ae18183ba819706140bc8199019503e601182a081970fcc52d8ba5058606f45cf82f51745009e12380ec801b0fec02980430019006e03980ec801b0fec02982070462081c07c83fb00020414029800d1032058400d821b004e0eea00dc3010606341c3ff400d81f2207c00d820707f6014c09a8001020a03d41fa841107e61184189820d08f21ffc180818b036a168c2d385630c3a058401382f50332032c006878314a5009e129802702dd006e07c83fb07ea0fcc02981350002104400d810b0b2a16940b581b481f3083418083fb01f108f61328578840f08341fd8001020a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6414d83108b1f0a6414e86dd02321be2041c56105320a74278808309871374261455985320a7426d84dd0ab1163638881190dc1162e02882fe8aa71c6c29086f08847118c23286fd00aa1af2127c6ef0a421c42071c0e30aa5043e36581190da501960118423021e0192022c4230089088611086b4823b07340fe811c83bf093c34741c783be071a2bdc1ad0db1152e211810a89871ba408c8718861b0c34235c2990536130a188c30f04e10bde14c829b08d60c4417b450f8a96143a2bbc29b053a02dc05a869b0a421a5a2b9c6e302321c4a2b2c56107b5157e2af87250aca1ca22afc55f0ac21c8a2acc6590232198a29fc29b053a0e6c1cc80df0a8214b20cac29b053a0652299c533075e0ed438d45338cce0e9c33245078a0e0edc1da87088a0f19841d8866689d315cc6514477862e134a1dfc29b053a141c1df405588ee0a6414d805505fd130e23582f6882314fc049424986360baa101c6df02321c120efc26d0405071e10181c70b55064e0c981f50a1d064e0c98ab303be2a9a0c9c1dd03ee2c9a013c0ed004e09240c98410894b129419b44a7844e15e221cc2270775107621c84e9124104f61d98532826f04dc09e8558812b129c04a441b8d0a06b433a421180a601a42a840278422009a209c41d08362d2c2098b48897f12fc261840e8ad7192415b4559826e2bfc0a08b2a826f052409b4551809e068a2a7c0910fc50cb6274832c812b02545a6454b83c607d40fc8ab48a1f143c0f081f31761143e56881db1579047e08f81a289ef138427b40cf875e033a101c1c704051136287844d021511e601085b288c3118423c4095820a129c5db81e115bd006e14180950036104627082148313119c20840f7800603dc15f82cb031103de4fe82e5139603dc22888b881ef000c15d80f688a30b2400144218842152c228412f825e015401c4535875a34ea299c0f119f914c617b82f90a8e03941be452985ee0be42a08d388a4302fc68743bf877e0e6217ec05105f9123e2b6848e889b113430c443d829605fa01cc0390879147663c8132894f129c0fc81e3156d12765ca8b9705862952006c51d001a127221ec43d056514765248a4305762912253caad03ca2c821f7c3ef0e1e1cb425a86da87df0fbc38684b30da10fbe25883ee894b129c25285528a371424128450b8a020eac28e44f7845e18e227ac56b0a4904de09b814516e513ce690821889b33184638838d18dd0cce1998aec89af0ffc26744d385360a5c175432b89b60caa242c485187512ee1078078896f0f1429543598052000a199cad505762b8215cc35906662f4415c8bd8886f0e9431d441b8846106a097c43d025d057e21b815e886b1c5438e83210e1500be0178434890b31bc1a28afc88f70b2415e8c5487431d0412c87f4827f04fc1d0882288f32b0456383431589106e20d841716cd107620c841d084630e2230c461069e0d145f0446197a60d1c5e74451892e12ea225c0ef09b608a412a4441888206cc0d586c088831a1c0d68676806706ec69a805d064a00ca049c38b01260df2217cbcd14ce0b245ed42f582060bd21f1c44101590cce1ac82c5057e2f2a11dc0710665087e578834315b1082626e8208841721c443788908373137410f81b90c8e16d42dc820b01aa08ea1f0c487090a31d21c8cc6b07ca31ca1bcc1f315dd0d76113824685eb0bd400b433589ba088c12a432f81de099412a431d80ee046217ac54f0a9a01bc00d42d9899e1492138c05105f109562b185f88393013401d41c784aa09941338760838b136c42c40c7838a1de2057c0af018d07160d6875082d7099412a875e82b3153c2a0854d0a72071a06cc43f1536313c15e8c32812f01cc12081c8806700cc159406982b20014000854f0a9a151c0d781b102d600fc089827108ee11b4027845b0f5a10d419a80671986016c04b87b5055203641c280ab01421ecc16787b91a520714190807100d22f5a06cc46d035e06c423b87ad0552151c3de835d01b22d3c3d2817901562e6c0cc8638812f151c04b8d28811f136c154808f06f105ae002815904e211b419a804f00ba0004236845b000a019c66181af036211dc2a383190f5a116c3de873504d202340b5821b00d2181c0e2427182b2123402942378b3e05e40c28ba5173e0b0c52d41bd809e014a0acc1bd008616bc0008043037a056418c854f0a82153429c8c7d00ba058402681c7999604ca0dec2f50002001413881b10086116c2a3823708ee0e440cc8121037a1c8c42d87791986023400b82d901de21340e3832f112621842df8886837b010c027805d060210cc10d8207037a0eea17ac0050362010c13880010efe056400281b1034e09c441b882d0446010c4148263040e05ac1808d07105d0b66027804300ba330c29c854107220b9c0cc81210a52005c0e38276859b0c0c1034271800209c42194273830a2e42138c539000211b41158043063631f416c41fb879209cc191411b876a0bd42d4410d82fa2c32033c1b1035e1a1a002c48d00ce046c00287cf00a604341c48818821b0e0c407804308c203cc2b480b3021a1ffa059c303055207ec1f140678236001400084610166019c3e8881f08d620041bf881107c209c43f883850096206a138c04302b1019e0598385091a019a0fdc6031a21019e059811b000a00043e7881900a6) (ReplayFast.packedGroup 6 0x93a03ec11b08120fe406684c903f6023c05b84b101e2035408f82ef0aae0f3c28f86370c16023c0fd840907f2033426480b7002a0a5c14e810f010e1564636807d07ca2bba08fc29918a20f94624411b811e02dc2588557010602e414d829d0de215cc290871b0a02147c31e862d063e089c36b4083823602dc0fd808f01060ec42b285ff0c4a047c2b0839905fe147a08dc0b703f6023c04183b10a661592041c11f011e07ec05c80b705360a7437a85210e420e942b286010c5a020c11386da81ab0c4408d808f03f602e405b829b053a1c0c37586fd0a420ec42b286fb0c0217f42f7862d0be606542c784db06420ddc06a864e832b1374111831e8237046c0a9c08f03f610241fc80cd09920a5c14c835f02a6029c0ca83328237023c20483f9019a132405c80b705360a7418b830b0dfe1c0c375843f0962148437d83e509b1023e066808f06221bda047c1fb019a1c3c101808f08c6119c38584e90d6d023e066829d053602e437685210e0e14041e580b70aae046c30785f10bc2023c1c0870484070334387829d053602e437685210e0e02dc0fd8709074e159430485c704ce1b420fdc0cd07de10241fc80cd0992146208fc0cd07dd03c614d8c5b07ca3172064c4dd044613c205cc0f1016e033405c8661096210241fc80c9099208d400a8297053a021c32b825f03f503c605c80c90cd902e610180c9016e02e439380f10ac20334387824919f617fc2c4825d0db502e605b80c9040602e42b1811e81730a6c14e84ff0a0a02e4390411f816e032410180cd0e1e0924235829905360a74130870300aa0c3418582d70d921cac29883cd0e42119408f871884c302dc0648203019a1c3c124846b04f61cac23b83b90e42098427486c884c30f3c233860f0b7a098213dc3cf016e032410180cd0e1e092423584630c1e16f426983b90e42098631783810e3109261d183b309a61c9a101c0cd04060e8c26985068407098405b85570a060324066820302360fbc368851f0c7a18b411384f08407033420483f90192132405b8261096208d414b829d06ba07ee13d8c0a81930efc0644195868e0bda064cd190191047e1ba862e823702dc0668299053a047a064c0c90ada033414c829d1aaa024a064c0b7019a0a6414e80c90e161c8c38e8437074a1c5408c86e5044615e412b86a6819303240d8869a8193141406483cb0abe02dc0668709084612d436b40c98abe02dc06683110192118c37b8437074a163c1118cef0c0211f430a40c98abe02dc0668299053a032408d811f89b61374101411b83f61982064c55f02360c1c28283cb074a0f6c06485fc82370c4405b80cd0dee10dc2c784dd03f6197a069c299053a136c26e858c8193182c26a80cd05320a7404940b781a6047c392829b053a02dc29083bf0de61cb42ad866b01e2098405a811a816f02dc14b829b049102de066871f08120fe419584cf0cd602dc08f872501e2033438683a5061a1c041ae884f00fa03242c385890be617fc67083dd0a5e14d41c982ed032903262b680cd05320a7406482530822149a1aec0cd06a30054043432b823e03341e342f7852e0a74612834f18c9047e069847707860ee438f8381023e1c5a0cac29705322b9c1a18ad2823f034c33580cd0e1a1cb41db840907f2132418b82f70e020a5c14c829d06420f7c2fb85e9023e06541548c4d069e306a0cac29905360a745748aeb05da2b8a08fc0d3062e0bdc38080cd0e1a0a6414e807b06a2029c1548c43058e2a32069c72903621aaa066c40707f210240698401019a034c1c28725094e15a420186010bde0dfc38b81af034e01a434486c5077a013c08f87011a1a1b9a069c32b070a11141bf80d3032a1c44331835d0da51116195837f0e250d761d4823c8657034c195830109850cbe18183090dfd0cae19583850dae089c26d82970532199c197843f088a1c8c2c886828657034c1ae86570ac2100c300862d01a6089c19586690ada01a4245435d8ac2100c30485c7032a14fc1ae86d48a7f158420185fd0bb618042f783a9047a14fc35880550d9e023c23186d90636130a29fc0f30ac20a6405986cf062a15ea1dec2990536162a191c561064506561de819489870a5c14d83c505d511ae14c829d09b6130a069c0d30e5a1b6c11383850e4e11ac1dd82650cd911ae23583090e5514ce30485c704cf099c11385448a330c0414b829902a5129e14c829b06020c0c138870087370a6c14e860b196a14042a9439985360a7428185010d9a148436a410f85320a7426d84dd021d034e06982ff84ce09ac34740d388120fe4265838506fe31f400a829705320a6c14e806901a6129c1d183730b3e029c04f853304fe14841cc839b039e322c06f8d35163a1b2c17f83010da61b3c0c486b0894f14fc0d386bd0d62129c36240d380d20e1428c853f035e034a29fc40907f2101c200809d0d1e129c0664519880e0a6c14e83a30a6614840ba853e81a7034c42786d70cf215e4027811f04461b2a069c0d30af2089c10e86890dce013c08f40d38aba1c943418573044e013c2a8811f0a32045c06986e28b3f0a5c14e80a906e511ae180830308d61c0a2cac043015902ce23380b288830a6402a831508811646021831b06bd108e2b98423000f10fc003457385320a7426d84dd0ae50f361e683cb0e21134e18c84d28623)) (q (ReplayFast.packedGroup 6 0x9c0fd80ab06b2045c001814302c207fa0fdc02706b2045c2a480e7042e08340fd8163043a078a106c16307a20f4c3ae88550752215a0fdc1fb131a000c10682c91151083600181fb131a21d4102c2bb131d080e0b183d107a6117a0ffc16307a20f4c0ff4143822e20ac0a1889e83ff1cc43d883a90f5d058e0138d1d04060cf41a0802701ce152446f80a9131a029c456800306b206a40a18117121a085c0b18bab12de07fc0ea87988407009c27d81fb13920d2c47480a708a222da0fdc79d004f009c1d185430a761492013c02703f61dc2013c3d107a6009c10183a507561dea101c3d307a2009c3bb83b10ee507ee1e883d303f60b743b641fb87a20f4c1da83af10ed078e1e883d3108e21141d4875683bf078c481407f80fe23dc46381e311a501fe03f898703c2247a0e7c4ad01c506fe20a8419123d06e63a9896e8357137c18941a7883e0d2428a857d0c41065665385208327040c07f822b19c9033608180ff0199064607f8160806f00dc227418f88a605ca0c6cb4103ca2c7a0b5c2fb007105761ce82e30a41054e2a3853909f9001e00384be82a3001c0df414d800e0bd209ec00702a1047e00382ce8237001c6944119800e340a087c0071a8504360038cc2811b001c046409b800e026a00bc007002d038e003840e81c303840714065867a0192078c2530325036e011854a81ab15a420140cf883210f205ac4b9041902ce0288c828113022468c80f081130224059817b02f20432059c0150112063c081810101e233a407e80ff0d2a1a741e484a1016615a406a82390086057411582310d221a340dc86a88113033c087869d021e046c1e48103020203c4674801501fa03fc32880b301e615a405a8b6d170a064404480db0b8a0a3410d81188113040c07f8089040a1a4411582128237043c081810101e233a434a40f181e2043e0d3801481e31ab4078826d0ca103c6067811b0462102c1fd868d0996043c078411b819e03fc07e811980860572086c01501fa03fc080810c81e3005407f810101e1043e06a801501fa03fc08081e3021b2c340c68b0081e32dfc0c68b9281ab005408180ff02022e140c68b6e81a7034c00a818b0835034e0d58014819f128400ac45b00290336672867a817f146c13b40b38166194412c86948167095c134865a813b040c07f810101ba037c279401581a602fc04e80cf002a09f204ec0d30166346435d8569019a16242e0809d0519033668c86bb0caa02fc05980cc81a703bc32a40cf8d8e1ae434580cf08ae123435f40cf8aba02cc0678654819b053435c801504ed02fe059868b020202fc0bc8272817f03f408080b9821a2cfa059c68b04c61aba04ec6af01fe089c10e86c309ee1aca00ac0bf0029023e69b841d0c71019e09d85b6804f0eb41db83b31119005608181010a1a0942009c01314e20b0c5f84013857a0aec53d4007800e06c40094007800e02e40138297053202ac15c4007800e0e2420483f9080e100400a809c80970b0c5e540158602009c0ef83ba8027012c00380130ae20054118804302ca33dc5d3404b8026001c14d829d0db20e0c1c483870462010c3918067086a14840b5808e802700540258013080204c41fc80b3022604da059c0ab002a012c0098401026202ca05cc29705320d7a025c013002a100409886870cfa124c33b8299062a19fc233800707060e24340804b0d0502de233804a81670fe4089813e8107299415d8a6a80ab0af41648bd8802b020c00384f7016633cc1c3838909c208bc66c8117019a11b402a80270812005414b829d039e02dc23080b8819b001c1c383508173009c38486f70d320b3436840b788120fe41ac827509a102ce0038387002a021c003822f01221652041c007045e0a6414e81190106009c003829705320a741c3843517ae2f3c15d8bde8107001c66c8409002a0a6c14e8082811f009c14c829b077615e4180832f074614a2041c521039d019e013829705320a745eb8bcf057a29a2013c28b0512001c0478441004e0e0c1c480670d0219fc34180b30ced019e047802719e6001c27b81ab0441009e0038389011e0a2c10d8007050e10241fc840708020e1c041804f050a001c203840100ce15c42498cb108da045c206854f02ea1384013835909f9023e10d83f90865020e04e86990ca615dc09e407d85922e72003c0b700fa0334009829708020a6414e800706be0e2c08c804302620842003c08f00fa033414c829d012614dc17380070a12020a05bc07d019a0a6414e831b016e151c04940b7891e001a047c07d017202dc06686ed0de219741d9823d0d99020e066840907f20b6203ecd19000f02e405b829905360a7404780d50106001c37a87270a421c8403e87190642054c18b872b087e0aa4625407d800e020c1c08726800f023c05c807d076e03c4003807d011e0edc3324007816e10241fc80cd099207ec04784b101a60eac003839081a7001c04780b70962155c04180d5079e10241fc80cd099202e414c829b053a1bc42b985210e36142c62b863707360bbc63140078106023c05c829b053a01f41d5855300fa0e8c04783ab0a220edc05b84b10aae03541e780b908ee03c4069871d08c6001a078c29b053a148432e407d85fe10241fc80cd099207ec04780b70962046c08f838101e2140403e40f181aa02e4154829b053a) (q (ReplayFast.packedGroup 6 0x268407c8029132500ae00782e901ed0096008800b134a008c4b3800f01ee00ac481842b03f2235c0358024805726841fa8003064e0f4c1ea849b132e125c14a81a90852263464685cb0bca1dbc4a540298bce172a008c00b0046259c00780f701ce0f542a483d70946000c1ac8117042e2eac0e68011022a022c291802907e6109415b8205131900a6251800f01ee0d8c26840238016008c0ee81db112e009e0d489028047002c01181e5004e26244dd800f01ee0d8c43c40278046009c00581e5134a078408a8902804f008c03d81b7001e03dc01380c300fd009e3cd8023001e03dc061800303ca230c63e842902b5008e01183f1001e03dc1b7800b09de02a40ef89a48047002c4c480a911b5002e0118003035207c401383590016320415d89d6804f008c0138549043614ec27e80e7022e085c27785950449009e08a80238046009c014806b001e03dc1b28086805300a4033898680470d64011821b0116003c07b80270a460f441e98363078d009e013891f03e2231a013c1ed03de23da011c21b0a92039c08b82170a76008c27e800f101a03da012c36d010d008e10d800f01ee2eac1b785eb11fe074c484400f804e008c1b38025008a009c19d80810006008c1ac813b009216dc4b3807b020a10641e983d50936265c0318825011615240738117042e128c0e5823f12960a5400f803d115203d44c680f910ea172c2e9898f0b3a166c01580d1021605a40074049808a00942a480e700460d6408b82170006020420c80f5064e009c19d83d507e20dc46648bab131a265c4b3828f01f2019424f85cb024e264a022c023004e069c012854901ce008c1ac8117042e000c040813b0832009c19d817f03da20942cc805f1976012403684a30239008e00180810832009c19d83a3019e008c0a5806100f607b42db8373008a06e2030c023010200f41f8806103de029c461406180060204011814b019e1524012853b09fa1064013833b008a35844eb4023807a00944548023014e0fc2011c00301021064013833b004a033c4c680f90ba6161401183a300f601841b9875312cd033e0408105019e00944d280030a9a14ec1728995091203aa067c14107e2009c06d88750006020420c833b029607b406785b7104a165c031861f028613b425e8515021105061b4802681b71524012853b09fa020401e80031152230c0f78d608103009407380db09de02b4040811501b5020606d81a90102000c012853b0a9213f40a0898d03a2275a0a0c1ab10ea1524012853b09fa05040a141ab804a21d44c7800305ca0afc4ca414393da000c17282bf141105060d481d10005036e040890d0f3a036a040c03d0006020401081a902810206001803d0102050644f887505762442040c1a909de000c20b802706760a842e98585053e00941d1811506e61d4c66a887500c20aec4b94061804a009c19d80610102075c0f289a4807b00f41f88003004a009c1b48141059226320a0c027007a0fc40a083690352050c00181ab037e07bc164890c837f00f41f8802706d2050c0ad80028357000c42784ed02b5050e1b5802682830094013853b0a920dac27e403d81ce00f4012807b01590476433805f039a01b2045c08b023a235c0f388da823b07b40f989888117240c46381e91211019e0f788fe805307640ea891e804b02ac01281170006002c01482c3004a045c00582e5057e22d2014c025022e000c149800a804b02ac0128143113e022c013836708a22432012c0030116009c1b381ab0832022c014813b0286009c19d83d107aa15241e983d706ae13e40558067004a27240a088ad00c6128c16182cb104a26fc0f982b10e9a00444e181cd071a08043db84390f75009620c802902760c9c013833b07aa0f5c15d80f90592172c45888a70b3a0ac42518025002204720d5c08b004e069e1b583f082832434033896e82130f541e989830936284a022c0f91a2a011206dc91f00060e8c2a685430a760f441e982e5122a1494244891b0a2a11fc2f1408b8b26042400181410286036c1d185430a761494045891b090214543e180ab02c1022e08480db0356000c045814100b6058441e818503f622fa045c3a305d6209c04584870b9a069c48d817912c106ae00183a30a8614ec2c982e50a4a03ac48a8a05030a120428a882081d70b94075848700ba21d42e681a7057e27aa0d3c53b0a860e8c29283d107a6061428a85d70746150c29d85251236120428a877c81b7000c0df891f01b6275c2c982e5141228a41f081850b99036e0a48027067603e42e9859b01b60614514415b8592275a0a1c14302b6045427780eb0a9a068c0d581a70a92039c01383a306e61d4c10c80030a8614ec0f183010a4a122c0fd82c9090207fc28a89d683ff0f541eb888b10e620e40c4885e83f70b244e941e389de009c1d1837307460f541e983d705d620ec2028339002215ac1af41a789de009c1d183730ea606a446188ad114e00840f28499034e22fa0d5c0eb1225050e67c80270a92039c27781430432058e1c382328287009c1d183d507a6126c66f8372819311e4646408b8b762712013c02706b2045c2a480e703f613e40a184271a620864106816303c6080c10d84af0a9a03ac1e883d507a60f5c0d18563019218c431985f10b8e091c3b687690ec61dac3a780f3011606ac1c789328287) (ReplayFast.packedGroup 6 0x1c00b407780ee0382068c26304d61d6a05ac25704d21d52022c225008902c621780b105960b1c5e840b194c60b145354045808a08a442740958256005a046c107042901b60b78095057a02c2020c5e3076a0e9c3ba4007811a0102000c007000212341f6406180c205c2017c0b505560bc45a9400780861234003401587e6009a005c0310259001e0368c81000e00bc0368115023a002c06e8d35061e0b9c66e8277048a090409380390431001e0368c81023a00041f6801502ca086c003800b1a6a0c0468c81b1040e1dfa005c02f00da000412d8c7d07ea05cc09383f301a20c3c00540d180da000463e83f502e6049c1f98032802b000401781171256002400a812680db00041f68161085a045c0048001005e24ac11b801582e605c41fe8245004d004602c800e800f06c428b400181da03e4068818b002a00bc680819d0a7215040008011021a01b4055800681f303440768d01033a057c07c8cdf024d01b613c81c300d9000e00182b0800f11d400341238696012207bc049069e31b2076c0ed01a2048c07b412780fa05f406b412382ae067c0008c7c81ef0344017827f01ee05940918d01000f062c00a806908e2001c0a940f781da03440aa80f7033d0346068802e823b09fc017410b85ca06ea084c10915b628cc15e8ae48213042416482bb1461042651782c315a5041e27384e301c503ee0c58015050a0914046800e81db010c07640f9994a00e411b40ed81da059c07bc23100d103b60178d0101a3062c00a8277048a03b205cc24504ed0186122800e805f00bc088802f18fa0fd407b8173190203e4068806101720b1402d85ce81f305ec0c38ba517320b1416485cf00b6296a07bc02f18fa00041fa80890aa234040908175002e02ec076c285011a019a075c0e900b900ce02e80e9006502e605c806101da0b2407540d781ae186c54382bb152101f624e80f700fa295a07bc2bb057a2962076c0ed182503d607a8a7b01ee29da07ac0f517f20b0460140f581ea03de15f82cb14e5027e04f800e8027004c0838be881eb0b0c5fb40eb82fa2e3a068cb8f02fa304a05cca7d02fa294a030cb8902fa2fca020c0bb001d00be017806100b60b94020818701ee2cc2020c02f05ca016c03087fa805f03ac07c8d1b01ea0474030804f034600bc02080fb1679010603080f901d6013c0d18001092611d405c8d1701ea01043258d1b0a820344017811d030e042c5aa82ed16b503e6075811d00c204240c38b3d058a0afc07c410996ce0b1415f8b4b02122d5208ec061166e061c5af40f580c203d207ccb3102122cca07ac0f9030e03d459e40f994962d7c1658b6681a3114c16d80d1072a114c66280d105e6093205cc06101f202e2085c1af0f5903462298cc502ba0b6a020c5410112010409e814d049901860c2818301d6062c60981490832047468d8b7d0862013c0d1806909d603442ce8611088e042c243806117e503462e480d114fa00bc5fd411d830606146098179172203ac0cb819902162fcc172810b17e6301415f8bfb00720b84641410b858a0b24602805b14f90426170816a820f2fe41648a72820b2f240fc8abe819f033c60340eb81d60414083818702120b943fd410981d6041c0c38b67020a292c1658b5e820f03ac59e81051482041c17282c91661041e0758b3d01ea0416075810502f6061c58c817307fa0f040c78b6700b602cc5af8513057e2d52082c0eb167e05f4586817307fa0f040c78b3d00b602cc59b851301f70afc59940f982f6061c58c40f7967a0b2452040f5966e0b2c52040eb830a060c075805b182629f417280ed85922fca075c185030603ac0c783c102e6301460980b307fa0b2c15f8a7d0a262fea075c18502f2060c5c840e783e22d02010c02102650386050800e80d701ac00b40cb81961f8201bc627006e1f5206dc0fb020d035628a8420819f07e456440c9860a1d92061c0c3060a0b4a061c8430612210205bc39701c1022e40988030fa6207405b87f2810f1e040d987e0810302040f681d51575020656181e1175101fe011801680ef02ec00b407186120352036c27f0495019e027800e80cb143c0c68aaa806b00d4184830505fa1eaa01ac7bd06060bf43d64031806a00c4007406380ee12ac09c406185ca3012024c04900c22bd41a48ad680c30cf419f8ade8093087c57c4045844a1e6401bc223109d000e0018036807b000c252402b800605da00dc003003500a6001823a804f000c28e402580061242011c00300e100860018cca8023000c2c0400f800603b2005c003006e0aca001c02b07ae0f54012845d0046002c00780f70a7615241f8800300420aec0138ce7015613f41ad89e1068a018c2d98010804f008c00183d707aa009422e82bb00560fc4005800f01ee0cec1b1835313da009c4f04023804600a4012800f01ee14ec1e883d50a920d841c580ab09f900ae053802480531e74011c025000621d44df8023057e2712012c00f01ee00a401282e711690096014800f01ee0ba40018023004900a6180860c804f018c064402585922712005c02300161832011c00f05ce03da005c0ab0015004620b839e8017002c00889a5004626240fa81f7004d008e0058025004631f44814023801600444d28003082a0c9c1e983d50046259c24d8997092e0a5400780f701ea00ac4c6834305c6)))) (q (q (ReplayFast.packedGroup 6 0x4003400d8826123400080070212003403e80d704fe007c226402780060a9417283f31956041a00ec3f31922009a00cc52b19d20072005c3f309ad001e07c80ca8007000c1418091003200fc021805700b6002c07e8017000e003c02a80ab042a0474038400b803202ac001837f011e029c1c2805b00ae010c01f8091050607f4005833b091a00bc15c8001028a033400b805f001e08542a380350666020406d4019803212340698019005a000c015810e805b0064001809106fe0a0c005806f1a6e0016088848d06be0004002805300b2004429680b901f2021a015c48d00de04ac02940198006024411585950326043c09281648007006402b803f000602240168007005500b600c8043005a01ba015c1570929008609180788033000c0448021010a046402e8021005631f41fb87a706d60d94001852b022202a41c2837f0112002c18081651a6e043c1878121003100ae00180890042021408c805d00420dac0548387070a0dfc00180370056011425b80dc806f02a40b34021800602240108151070a0dfc005821b18fa0fcc01b803380660d7a01bcc7d07e6045418784b7055e0102010c003011205440b18003011205440058387070a0dfc001821b091a058469b835f01f20c04000884f0fba1f843ef87390faa137c22440038042029c00140198106035c02580010116006428a81d9177629741648bb28007000c1bf825300160e1401b8111070e00ac02280b0806f000c1bf81651a6e002c1c38001006d00ae2468301029e011407b40218042010c02b803f091a0142010c00319ae00840a84003805603a4072805706fe037c001805900160d7a015c02b008609fc1e2823304fe09dc262815c805702a41bf816304ee0a04051802b012e02e405d805d00d203f463e8155002e0fcc0e4830f055d01a6051827704fe14241c2823104a6002c0c883010436005c16f808d039204a403680e300d21152036c06d00020532046cd3702c101e6068809880e3084c10a843b028d019622c8469019d014613b80d300ed00de01b804a8083037400940198fb21f743ea81890f89002e00c804319be12341b3800b0032010c1b480d300b60dfc1708139007e015c0a08355070e005c02880411abe003a028c2a30032016c1bf82e1027200fc02b814106aa0da40508387070a0d84246804300160d9c003801700f201441fe804102ae341410a809519ba02dc0e380c3015e0192028c043091a02340ab8041826e030200cc00b02160062010c101020602fc044401986d202b2005c00b010a0294172805d02320224080804d00d634d405f400b990202ac17280eb1a6a32ac02e83550146006409a813f01fe002c25d811880330b9405580eb06fe028c69a800300ba0d541c3838506c20d9c19d8021011214ac08c80790032058c0e081c701e9006605180ab1a6a01740108089023201e424680511956086c115852b01ba0064061804102850086055815f0156028c115825300ba014402680eb1a6a32ac10d848d02c203fc08b802702320ffc03c82e1025a06dc07680210aaa031c10580c90186091c2e185c50b621814104807110b60c144294095813a09fc13b82d101f602ec04a81a48083037410580c9017a158c12385c301ea052402085ef054e12cc082401981362b2453b8c07166e2ffc6008c0500320352032c08905c20cec246806501de030c0a080b304e20ab42a3854108de0a8c0e740ef9592300c59b85b7175901c61918071060621aa063c3bb018e05a407781ad106a10fc0a940c180021164060815a817b160c05e416990da20cc42d8189110d03de1dd80f682bf1234655805281ef1efc39987bd087e03da073c0e71829057628484f482b731546258ae50c522d4a0abc043199e00b41fe817482a70cd40e2825481a309a4068414d87761f7a0a5c3bb100d04762a3852c81cf2b3459e8629181101ae081806a800f0a0400340dd81ba034413480dc816f02dc0a5811d01ce2aaa08ec1eb03d22aca05bc0b7023a2cbc0fb8aa8829707b40f381ef15a1052660a82cb14fd050e5658b3b03f230420a0cc8305f211cc15a413d87ce15d2020c3090081000e1928002821b0a04086412d832a072a082c85d1a16222204fc161045624aa010c1610456008204dc09b013e2d840fb8ab081e312146178af306862b6a041c48308f630841618c3a80ab0b54089404b80960154041404b97a2012c53140e38982131c07140cf8886207a05bc1051651027e0fa83788137033c59b406581e20192037c48d00a600142a8400f80de003a024c09b00920d3404f403d816e00f2093c26f025a049a09dc0051a02014a09cc45d124211cc059412d84de0fac1a58c70806b0c0401a40c98ece03243bc412798760d34619402d9abe00b4322804f034101061ec8040816b02d4116412384c6066a05ac263016903b625480ec80cf0a1403340058002001208ec1f303ea2b1a046c08d01fe084a057cb370292300a04fc341024630c2039c11f00b9003e039800e80f701ec057809e821b02ec00840f781de0cd412a84db0f45026e63680f7185a012201dc09b06f600ea01ec0230079041e018813281bb066c06e4031822e00240168d350061026604c87e481bb03743ef40f9801a04240f9801281db090c0e540e180460cda06ec7e505221ce205fc0bf04fd01de1408076800f) (ReplayFast.packedGroup 4 0x1c0018059000a002400680fd19f235bc005400d8012001402c8301000e0e24001848d029e00043c4872f0f221e3c0798567036a0ecc2ff8589018a1e14140807b0cde0542004c005065201640018165022e0024005400585ca001c05480a3046208bc088804700de31ec0024007800e0444003815f001a001c0a782e500021cbc00187890f2601bc246879106320b9c187878f00720ecc06c400d800e057c00381110152000c00380a304660b9418c830f07160034107806e801b011c19680390009002e0128150800f001c0b28167000620fc00583811a6e0d7c18c800b800e059408b800902ce000c1c583e3001632ac69a803100d6007463e400b800e059408b800900060f8c02c8024800f001c63e83f31902002c18c80328017001c63e83f3190200cc0038155022a320407e80590602000c1c580a904360b9c000800b0092049c1bd803b0afe01fa005c14b0e8209943ed40078456058400383811a6e009c1af8319000f028c0b0822b000e32ac0908067004e000c07f82e7061e005c01c810d00ea09dc0498d270042004a003c22b02c2009c001838b022e002405180a9026a027c003813302b20ff41ff84e5001605cc1be806306be000c1c5837d091a0164008803d004605b409e82770031001e013811700121234026800d00c2)) (q (ReplayFast.packedGroup 3 0x11c2b7848d008600040328381007e000c03b8073002600a426680f0801b003c0038005091a010c0008065014e028401f800305d20a942b783e907ee0fec29e800d00ee09f43ce80b501cd004e40583a10f121d042258804801f00140218007014202ac001838b001e01ba008c0fd026e19ba007c04301fe003c0278119025e191418e8070801f010c6af80ff007e003c0988c7b07fe10ec006837c801f010c6af80ff1922003c08d400d8006047c070400b891a04ea004c7890f1e1e2c3c2878d01e60602003c05b000b001c002805d01d632ac69a804d0012344c0358cd902be059c63e801502c90026118815e800b) (q (ReplayFast.packedGroup 2 0xc246801100ee002c02380730236006c0ab81370f221e3c18480088017001401f804301560004008807700060a941fa8175001500360028043091a06f4002804301561234000801100ca003c1c080a7007e000c03b800d002633e466f811301e20cc4093401181fe0042006c00f000e001405080a7001a) (ReplayFast.packedGroup 1 0x5008604440028043091a06f4003800d00020e241c18005014e02840558043007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19027 : (runProg 6 (evenMask 217) (s19027,get4 s19027 0) p19027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u72 (R u70 Z277 70) 72) 102)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5395 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1344,(R Z6644 u116 116),Z1344,Z1344⟩,⟨(R u113 Z2532 113),Z7714,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3760⟩,⟨⟨(R Z483 u12 12),Z5849,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6839,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u24 Z2872 24),Z4232⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2030,Z7177,Z2030,Z2030⟩,(R u63 Z3127 63),Z4644⟩,⟨⟨Z1083,(R Z6442 u118 118),Z1083,Z1083⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7381 u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3417,(R (R Z5194 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5416 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1399 32),(R (R Z6704 u116 116) u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2550 49),Z7740,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3830⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5966,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1737 u38 38),(R (R Z6881 u116 116) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2946 113),(R Z4301 u86 86)⟩,⟨⟨Z949,Z6242,Z949,Z949⟩,⟨Z2084,Z7217,Z2084,Z2084⟩,Z3201,Z4708⟩,⟨⟨(R Z1179 u88 88),(R Z6488 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z7471 u116 116),Z2347,Z2347⟩,Z3517,(R Z5232 u90 90)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5562 u90 90),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1479,Z6753,Z1479,Z1479⟩,⟨Z2665,(R Z7774 u118 118),Z2665,Z2665⟩,Z3879⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z6026,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u36 Z1825 36),Z7108,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2997,Z4360⟩,⟨⟨(R u24 Z977 24),(R Z6286 u118 118),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2143,Z7247,Z2143,Z2143⟩,(R u127 Z3254 127),(R (R Z5081 u78 78) u86 86)⟩,⟨⟨Z1273,Z6538,Z1273,Z1273⟩,⟨(R u102 Z2385 102),Z7636,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3615,Z5310⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5702,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z6817,Z1510,Z1510⟩,⟨Z2806,(R Z7816 u116 116),Z2806,Z2806⟩,(R Z4164 u78 78)⟩,⟨⟨(R u79 Z749 79),Z6136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z7138,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,(R u127 Z3051 127),Z4452⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z6344 u118 118),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u108 Z2173 108),Z7277,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3270 63),(R Z5137 u78 78)⟩,⟨⟨Z1296,Z6580,Z1296,Z1296⟩,⟨Z2478,Z7677,Z2478,Z2478⟩,Z3686,(R (R Z5337 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5400 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1363 u31 31),Z6652,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u113 Z2537 113),(R Z7720 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3764⟩,⟨⟨Z512,Z5859,Z512,Z512⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6847,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,(R (R Z2906 u116 116) u118 118),Z4248⟩,⟨⟨Z886,Z6192,Z886,Z886⟩,⟨(R u36 Z2047 36),(R Z7186 u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3154 127),Z4660⟩,⟨⟨Z1094,Z6452,Z1094,Z1094⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7434,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3452,(R Z5201 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5428 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1412 32),(R Z6712 u118 118),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2577 113),(R Z7752 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3854⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5984,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u36 Z1770 36),Z7041,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2956 113),(R Z4306 u86 86)⟩,⟨⟨Z953,Z6250,Z953,Z953⟩,⟨Z2112,Z7227,Z2112,Z2112⟩,(R Z3227 u118 118),Z4724⟩,⟨⟨(R u24 Z1186 24),Z6496,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2352,Z7571,Z2352,Z2352⟩,Z3553,Z5255⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5574 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1493,(R Z6761 u116 116),Z1493,Z1493⟩,⟨Z2700,Z7781,Z2700,Z2700⟩,Z3883⟩,⟨⟨Z694,Z6106,Z694,Z694⟩,⟨(R u36 Z1834 36),Z7121,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3012,Z4368⟩,⟨⟨(R u24 Z983 24),Z6302,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2153,(R Z7254 u116 116),Z2153,Z2153⟩,(R u127 Z3258 127),(R (R Z5086 u78 78) u86 86)⟩,⟨⟨(R Z1282 u90 90),Z6548,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7642,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3620,(R Z5320 u86 86)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5825,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1514 32),Z6823,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 Z2837 127),(R Z7831 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4180 u78 78)⟩,⟨⟨(R u79 Z754 79),Z6148,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z7146,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,(R u127 Z3063 127),Z4468⟩,⟨⟨Z1026,Z6406,Z1026,Z1026⟩,⟨(R u108 Z2177 108),(R Z7291 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 (R u32 Z3274 32) 63),(R Z5172 u78 78)⟩,⟨⟨Z1300,(R Z6594 u118 118),Z1300,Z1300⟩,⟨(R Z2504 u80 80),Z7688,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3710,(R Z5346 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5406 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1381,(R Z6666 u118 118),Z1381,Z1381⟩,⟨Z2541,Z7729,Z2541,Z2541⟩,Z3793⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5869,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6854 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2910 u88 88) u116 116),(R Z4262 u86 86)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z6200,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z2064,Z7193,Z2064,Z2064⟩,Z3185,Z4676⟩,⟨⟨(R u24 Z1135 24),Z6462,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2318,(R Z7442 u118 118),Z2318,Z2318⟩,Z3488,(R Z5205 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1440 76),Z6739,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2598 49),Z7758,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3863⟩,⟨⟨(R u15 Z619 15),Z5996,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1813 u100 100),Z7046,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2977,(R Z4316 u90 90)⟩,⟨⟨Z967,Z6260,Z967,Z967⟩,⟨Z2130,Z7238,Z2130,Z2130⟩,(R u63 Z3233 63),(R Z5066 u78 78)⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),Z6518,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2360,Z7587,Z2360,Z2360⟩,Z3575,Z5294⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5585 u90 90),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1499,(R Z6776 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2739 113),Z7793,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4126 u78 78) u86 86)⟩,⟨⟨(R u15 Z726 15),Z6118,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z7127,Z1886,Z1886⟩,(R Z3016 u90 90),(R Z4396 u90 90)⟩,⟨⟨(R u24 Z988 24),Z6312,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2158 u44 44),Z7261,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3262 127),(R Z5098 u78 78)⟩,⟨⟨Z1287,(R Z6562 u118 118),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7649 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3639,(R Z5325 u86 86)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5835,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1519,Z6829,Z1519,Z1519⟩,⟨(R u127 Z2847 127),(R Z7850 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4191 u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z6162 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,Z7159,Z2001,Z2001⟩,(R Z3094 u44 44),Z4500⟩,⟨⟨(R (R Z1070 u69 69) u86 86),Z6414,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z2182,Z7332,Z2182,Z2182⟩,(R u127 Z3295 127),(R Z5177 u78 78)⟩,⟨⟨Z1304,(R Z6618 u116 116),Z1304,Z1304⟩,⟨(R u49 Z2524 49),(R Z7694 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722,(R Z5350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5412 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1393,(R Z6692 u116 116),Z1393,Z1393⟩,⟨(R u49 Z2545 49),Z7734,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3813⟩,⟨⟨(R u79 Z555 79),Z5958,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6867 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2921 49),(R Z4288 u86 86)⟩,⟨⟨Z935,(R Z6224 u116 116),Z935,Z935⟩,⟨(R u102 (R u72 Z2071 72) 102),(R Z7200 u118 118),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,Z3196,Z4692⟩,⟨⟨Z1168,Z6480,Z1168,Z1168⟩,⟨Z2342,(R Z7451 u118 118),Z2342,Z2342⟩,Z3495,(R Z5222 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5507,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1465,Z6748,Z1465,Z1465⟩,⟨(R u113 Z2634 113),(R (R Z7766 u116 116) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3874⟩,⟨⟨(R u15 Z634 15),Z6016,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1819 36),Z7098,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2989,Z4350⟩,⟨⟨Z972,Z6272,Z972,Z972⟩,⟨Z2135,Z7242,Z2135,Z2135⟩,(R u127 Z3250 127),(R (R (R Z5074 u78 78) u86 86) u90 90)⟩,⟨⟨Z1236,(R Z6528 u118 118),Z1236,Z1236⟩,⟨(R u102 Z2376 102),Z7604,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3596,Z5304⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z5639,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u32 Z1503 32),(R Z6790 u116 116),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2774 u38 38),(R Z7800 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u15 Z735 15),Z6126,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z7133,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3023 63),(R Z4412 u90 90)⟩,⟨⟨Z1004,Z6334,Z1004,Z1004⟩,⟨(R u108 Z2166 108),Z7268,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3266 63),(R (R Z5112 u78 78) u90 90)⟩,⟨⟨Z1292,Z6570,Z1292,Z1292⟩,⟨Z2454,(R Z7657 u116 116),Z2454,Z2454⟩,Z3666,(R (R Z5332 u86 86) u90 90)⟩⟩,⟨⟨⟨Z455,Z5844,Z455,Z455⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6835,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,Z2855,(R Z4200 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6170,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,Z7169,Z2025,Z2025⟩,(R u108 Z3113 108),Z4628⟩,⟨⟨(R u24 Z1077 24),Z6428,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2214 u44 44),Z7346,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3320,(R Z5187 u78 78)⟩,⟨⟨Z1308,Z6630,Z1308,Z1308⟩,⟨(R u113 Z2528 113),(R Z7702 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3739,(R Z5360 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5396 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1345,(R Z6646 u118 118),Z1345,Z1345⟩,⟨(R u113 Z2533 113),(R Z7715 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3761⟩,⟨⟨Z484,Z5851,Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6841,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u24 Z2874 24),Z4240⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6188,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2035 36),Z7181,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3128 63),Z4648⟩,⟨⟨(R u24 Z1087 24),(R Z6444 u118 118),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7382,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3418,(R Z5195 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5417 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1401 32),(R Z6706 u116 116),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2551 49),(R Z7745 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3842⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5968,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u102 Z1755 102),(R Z6882 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2947 113),(R Z4302 u86 86)⟩,⟨⟨Z950,Z6244,Z950,Z950⟩,⟨Z2095,Z7218,Z2095,Z2095⟩,Z3222,Z4712⟩,⟨⟨(R Z1180 u88 88),Z6490,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z7472 u118 118),Z2348,Z2348⟩,Z3545,Z5241⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5563 u90 90),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1480,Z6754,Z1480,Z1480⟩,⟨(R u36 Z2666 36),Z7776,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3880⟩,⟨⟨Z683,Z6028,Z683,Z683⟩,⟨(R u36 Z1828 36),Z7111,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3002,Z4362⟩,⟨⟨Z980,Z6290,Z980,Z980⟩,⟨Z2144,Z7248,Z2144,Z2144⟩,(R u127 Z3255 127),(R (R Z5082 u78 78) u86 86)⟩,⟨⟨Z1274,Z6540,Z1274,Z1274⟩,⟨(R u102 Z2388 102),Z7639,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3616,Z5311⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5818,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1511 32),Z6819,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u63 Z2814 63),(R Z7817 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4168 u78 78)⟩,⟨⟨(R u79 Z750 79),Z6140,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z7139,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,(R u127 Z3057 127),Z4456⟩,⟨⟨(R Z1020 u116 116),Z6346,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u108 Z2174 108),(R Z7287 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 (R u32 Z3271 32) 63),(R Z5165 u78 78)⟩,⟨⟨Z1297,Z6588,Z1297,Z1297⟩,⟨(R Z2479 u44 44),(R (R Z7685 u116 116) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3697,(R (R Z5338 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5401 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1364 u31 31),Z6660,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2538 113),Z7722,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3765⟩,⟨⟨(R u15 Z531 15),Z5861,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z6849,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z4254 u86 86)⟩,⟨⟨Z887,Z6194,Z887,Z887⟩,⟨(R u102 Z2058 102),Z7190,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z3163 127),Z4664⟩,⟨⟨Z1129,Z6454,Z1129,Z1129⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7437,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3456,(R Z5202 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5430 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u76 Z1428 76),Z6731,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7753,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3858⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5990,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1783,Z7042,Z1783,Z1783⟩,(R u113 Z2958 113),(R Z4308 u86 86)⟩,⟨⟨Z960,Z6254,Z960,Z960⟩,⟨Z2121,(R Z7235 u116 116),Z2121,Z2121⟩,(R Z3228 u118 118),Z4728⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),Z6500,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2354,Z7577,Z2354,Z2354⟩,Z3560,Z5288⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5578 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,(R Z6762 u118 118),Z1495,Z1495⟩,⟨(R u49 Z2706 49),(R Z7784 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3884⟩,⟨⟨(R Z695 u6 6),Z6108,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u36 Z1837 36),Z7124,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z3013 u90 90),(R Z4372 u90 90)⟩,⟨⟨Z985,Z6304,Z985,Z985⟩,⟨Z2154,(R Z7255 u118 118),Z2154,Z2154⟩,(R u127 Z3259 127),(R (R Z5087 u78 78) u86 86)⟩,⟨⟨(R Z1283 u90 90),Z6556,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7643,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3632,(R Z5321 u86 86)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1515 32),(R Z6826 u116 116),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 Z2840 127),(R Z7832 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4184 u78 78)⟩,⟨⟨(R u79 Z755 79),Z6156,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7152,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3071,Z4484⟩,⟨⟨Z1045,Z6408,Z1045,Z1045⟩,⟨(R u108 Z2178 108),(R Z7292 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3291 127),(R Z5173 u78 78)⟩,⟨⟨Z1301,(R Z6596 u118 118),Z1301,Z1301⟩,⟨(R u49 Z2509 49),Z7689,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3716,(R Z5347 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5407 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,(R Z6668 u118 118),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R (R Z7730 u116 116) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3794⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5870,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z4264 u86 86)⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6206,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u72 Z2065 72),Z7195,(R u72 Z2065 72),(R u72 Z2065 72)⟩,Z3191,Z4680⟩,⟨⟨Z1141,Z6464,Z1141,Z1141⟩,⟨Z2319,Z7443,Z2319,Z2319⟩,Z3489,(R Z5206 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6745 u116 116),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R Z7763 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3864⟩,⟨⟨(R u15 Z620 15),Z6002,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1814 u100 100),Z7052,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2978,Z4318⟩,⟨⟨Z969,Z6266,Z969,Z969⟩,⟨Z2131,Z7239,Z2131,Z2131⟩,(R u63 (R Z3247 u31 31) 63),(R Z5069 u78 78)⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),Z6520,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2361,Z7593,Z2361,Z2361⟩,Z3578,Z5295⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5628,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,Z6782,Z1500,Z1500⟩,⟨(R u113 Z2745 113),(R (R Z7794 u116 116) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4128 u78 78) u86 86)⟩,⟨⟨(R u15 Z727 15),Z6120,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),Z7128,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3017 u90 90),(R Z4400 u90 90)⟩,⟨⟨(R u24 Z989 24),Z6314,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u108 Z2163 108),(R Z7262 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3263 127),(R (R Z5102 u78 78) u90 90)⟩,⟨⟨Z1289,(R Z6564 u118 118),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7651,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3641,(R Z5326 u86 86)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1520,Z6830,Z1520,Z1520⟩,⟨(R u127 Z2849 127),(R Z7851 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4192 u86 86)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6164 u118 118),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2002,(R Z7160 u116 116),Z2002,Z2002⟩,(R Z3095 u44 44),Z4508⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z6416,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2187,(R Z7340 u116 116),Z2187,Z2187⟩,(R u127 Z3298 127),(R Z5183 u78 78)⟩,⟨⟨Z1305,(R Z6620 u116 116),Z1305,Z1305⟩,⟨(R u113 Z2525 113),(R Z7695 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3733,(R Z5351 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5413 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,(R Z6696 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2547 49),Z7735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3816⟩,⟨⟨(R u79 Z556 79),Z5960,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6878 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2927 49),(R Z4296 u86 86)⟩,⟨⟨Z940,(R Z6228 u118 118),Z940,Z940⟩,⟨(R u102 (R u72 Z2072 72) 102),Z7201,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,Z3197,Z4696⟩,⟨⟨Z1174,(R Z6482 u116 116),Z1174,Z1174⟩,⟨Z2343,Z7454,Z2343,Z2343⟩,Z3496,(R Z5228 u90 90)⟩⟩,⟨⟨⟨Z139,(R Z5509 u90 90),Z139,Z139⟩,⟨(R Z1470 u31 31),Z6749,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2635 113),(R Z7767 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3875⟩,⟨⟨(R u79 Z656 79),(R Z6018 u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1821 36),Z7100,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2990,Z4354⟩,⟨⟨Z974,Z6278,Z974,Z974⟩,⟨Z2136,Z7244,Z2136,Z2136⟩,(R u127 Z3251 127),(R (R Z5075 u78 78) u86 86)⟩,⟨⟨Z1256,Z6532,Z1256,Z1256⟩,⟨Z2377,(R Z7627 u116 116),Z2377,Z2377⟩,Z3602,Z5305⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z5647,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u32 Z1504 32),(R Z6791 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2775,Z7802,Z2775,Z2775⟩,(R Z4142 u78 78)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6128,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1923 u69 69),(R Z7134 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u63 Z3024 63),(R Z4420 u90 90)⟩,⟨⟨Z1010,(R Z6338 u116 116),Z1010,Z1010⟩,⟨Z2168,(R Z7270 u118 118),Z2168,Z2168⟩,(R u63 Z3267 63),(R (R Z5114 u78 78) u90 90)⟩,⟨⟨Z1293,Z6572,Z1293,Z1293⟩,⟨(R Z2475 u44 44),(R Z7670 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3680,(R (R Z5333 u86 86) u90 90)⟩⟩,⟨⟨⟨Z459,Z5845,Z459,Z459⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z6836 u116 116),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,Z2859,Z4202⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6172,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R (R Z7170 u116 116) u118 118),Z2027,Z2027⟩,(R u108 Z3116 108),Z4632⟩,⟨⟨(R u24 Z1078 24),Z6434,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2217 108),Z7349,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3322,(R Z5189 u78 78)⟩,⟨⟨Z1314,Z6638,Z1314,Z1314⟩,⟨(R u113 Z2529 113),(R Z7703 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3756,(R Z5361 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5397 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,(R Z6648 u118 118),Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R Z7716 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3762⟩,⟨⟨(R u76 Z489 76),Z5854,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6845 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u24 Z2875 24),Z4242⟩,⟨⟨Z864,Z6190,Z864,Z864⟩,⟨(R u36 Z2036 36),Z7184,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z3140 63),Z4652⟩,⟨⟨(R u24 Z1089 24),Z6446,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7412,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3420,(R Z5196 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5418 u90 90),Z88,Z88⟩,⟨(R u32 Z1405 32),(R Z6708 u116 116),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u113 Z2575 113),Z7748,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3847⟩,⟨⟨(R u76 Z605 76),Z5978,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6883 u118 118),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u113 Z2952 113),(R Z4303 u86 86)⟩,⟨⟨Z951,Z6246,Z951,Z951⟩,⟨Z2096,(R Z7225 u118 118),Z2096,Z2096⟩,(R Z3224 u118 118),Z4716⟩,⟨⟨Z1181,Z6492,Z1181,Z1181⟩,⟨Z2349,(R (R Z7486 u116 116) u118 118),Z2349,Z2349⟩,Z3547,Z5244⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5567 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1481,Z6755,Z1481,Z1481⟩,⟨(R u36 Z2667 36),(R Z7779 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3881⟩,⟨⟨Z690,Z6102,Z690,Z690⟩,⟨(R u36 Z1830 36),Z7112,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z3003,Z4364⟩,⟨⟨(R u24 Z981 24),Z6292,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2145,Z7250,Z2145,Z2145⟩,(R u127 Z3256 127),(R (R Z5084 u78 78) u86 86)⟩,⟨⟨Z1277,Z6544,Z1277,Z1277⟩,⟨(R u102 Z2391 102),(R Z7640 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3618,(R (R Z5313 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5819,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1512 32),Z6820,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u63 Z2815 63),Z7822,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4172 u78 78)⟩,⟨⟨(R u79 Z751 79),Z6144,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z7142 u116 116),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,(R u127 Z3061 127),Z4460⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z6402,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 Z2175 108),(R Z7288 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3272 63),(R Z5168 u78 78)⟩,⟨⟨Z1298,(R Z6590 u116 116),Z1298,Z1298⟩,⟨(R u108 Z2491 108),(R Z7686 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3701,(R (R Z5339 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5404 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1366 u31 31),(R Z6662 u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2539 113),(R Z7727 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3769⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5865,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6850,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z4258 u86 86) u90 90)⟩,⟨⟨Z888,Z6196,Z888,Z888⟩,⟨(R u102 Z2059 102),Z7191,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3166 127),Z4668⟩,⟨⟨(R u24 Z1130 24),Z6456,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2300,Z7440,Z2300,Z2300⟩,Z3458,(R Z5203 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5440,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1429,Z6735,Z1429,Z1429⟩,⟨Z2594,Z7755,Z2594,Z2594⟩,Z3860⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5992,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1810,Z7043,Z1810,Z1810⟩,Z2961,(R Z4310 u86 86)⟩,⟨⟨Z964,Z6256,Z964,Z964⟩,⟨Z2122,(R Z7236 u118 118),Z2122,Z2122⟩,(R Z3229 u118 118),Z4732⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),Z6502,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2355,Z7581,Z2355,Z2355⟩,Z3566,Z5289⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5581 u90 90),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1496,Z6763,Z1496,Z1496⟩,⟨(R u49 Z2707 49),Z7786,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3885⟩,⟨⟨(R Z696 u6 6),Z6110,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1871,(R Z7125 u116 116),Z1871,Z1871⟩,(R Z3014 u90 90),(R Z4376 u90 90)⟩,⟨⟨Z986,Z6306,Z986,Z986⟩,⟨Z2155,Z7256,Z2155,Z2155⟩,(R u127 Z3260 127),(R (R Z5088 u78 78) u90 90)⟩,⟨⟨(R Z1285 u90 90),(R Z6558 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7645,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3635,(R Z5323 u86 86)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5832,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1516 32),(R Z6827 u118 118),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 Z2841 127),Z7839,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4188 u78 78)⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z6158 u116 116),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1978,(R Z7155 u116 116),Z1978,Z1978⟩,Z3086,Z4488⟩,⟨⟨Z1046,Z6410,Z1046,Z1046⟩,⟨Z2180,Z7296,Z2180,Z2180⟩,(R u127 Z3292 127),(R Z5174 u78 78)⟩,⟨⟨Z1302,Z6600,Z1302,Z1302⟩,⟨(R u49 Z2514 49),Z7690,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3718,(R Z5348 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5409 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1390,Z6670,Z1390,Z1390⟩,⟨(R u49 Z2543 49),(R Z7731 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3810⟩,⟨⟨(R u79 Z550 79),Z5872,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6860 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2912,(R Z4266 u86 86)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z6208,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u72 Z2066 72),Z7198,(R u72 Z2066 72),(R u72 Z2066 72)⟩,Z3194,Z4684⟩,⟨⟨Z1142,Z6468,Z1142,Z1142⟩,⟨Z2339,Z7444,Z2339,Z2339⟩,Z3491,(R Z5207 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5504,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1447,(R Z6746 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R Z7764 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3866⟩,⟨⟨(R u15 Z621 15),Z6004,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1815 u100 100),Z7096,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2981,Z4320⟩,⟨⟨Z970,Z6268,Z970,Z970⟩,⟨Z2133,Z7240,Z2133,Z2133⟩,(R u127 Z3248 127),(R Z5070 u78 78)⟩,⟨⟨(R u24 (R Z1205 u8 8) 24),(R Z6524 u116 116),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2364,(R Z7595 u118 118),Z2364,Z2364⟩,Z3579,Z5300⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5633,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1501 32),Z6783,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2750 u118 118),(R Z7795 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R Z4130 u78 78)⟩,⟨⟨(R u15 Z731 15),Z6122,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z7130,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3018,(R Z4404 u90 90)⟩,⟨⟨Z998,Z6316,Z998,Z998⟩,⟨(R u108 Z2164 108),(R Z7263 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3264,(R (R Z5103 u78 78) u90 90)⟩,⟨⟨Z1290,Z6566,Z1290,Z1290⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7653,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3661,(R (R Z5327 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5840,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1525,Z6831,Z1525,Z1525⟩,⟨(R u127 Z2850 127),(R (R Z7852 u116 116) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4194⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6166,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,Z7162,Z2009,Z2009⟩,(R Z3096 u44 44),Z4512⟩,⟨⟨(R (R Z1074 u69 69) u86 86),Z6418,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R Z2211 u44 44),(R Z7341 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3316 u96 96),(R Z5184 u78 78)⟩,⟨⟨Z1306,(R Z6624 u118 118),Z1306,Z1306⟩,⟨(R u113 Z2526 113),Z7696,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3735,(R Z5356 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5414 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1395 32),Z6700,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2548 49),(R Z7738 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3817⟩,⟨⟨(R u79 Z557 79),Z5962,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6879 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2930 49),(R Z4298 u86 86)⟩,⟨⟨Z941,Z6230,Z941,Z941⟩,⟨(R u72 Z2076 72),Z7215,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3198,Z4700⟩,⟨⟨(R Z1176 u88 88),(R Z6484 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z7458 u116 116),Z2344,Z2344⟩,Z3498,(R Z5229 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5525 u90 90),Z141,Z141⟩,⟨(R Z1471 u31 31),Z6751,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2636 113),(R Z7768 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3876⟩,⟨⟨(R u79 Z657 79),(R Z6020 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1822 36),Z7106,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2991,Z4356⟩,⟨⟨(R u24 Z975 24),(R Z6282 u116 116),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2141,(R Z7245 u116 116),Z2141,Z2141⟩,(R u127 Z3252 127),(R (R Z5076 u78 78) u86 86)⟩,⟨⟨Z1259,Z6534,Z1259,Z1259⟩,⟨Z2380,(R (R Z7630 u116 116) u118 118),Z2380,Z2380⟩,Z3613,Z5307⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5649,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1506,Z6814,Z1506,Z1506⟩,⟨(R Z2776 u38 38),Z7814,(R Z2776 u38 38),(R Z2776 u38 38)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u79 Z747 79),Z6130,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1951 102),(R Z7135 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u63 Z3025 63),Z4440⟩,⟨⟨(R Z1017 u88 88),(R Z6340 u116 116),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2170,(R Z7275 u116 116),Z2170,Z2170⟩,(R u63 (R u32 Z3268 32) 63),(R Z5120 u78 78)⟩,⟨⟨Z1294,Z6574,Z1294,Z1294⟩,⟨(R Z2476 u44 44),(R Z7671 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3683,(R (R Z5334 u86 86) u90 90)⟩⟩,⟨⟨⟨Z478,Z5846,Z478,Z478⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z6837 u118 118),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,(R u24 Z2866 24),Z4204⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6174,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2028,(R Z7171 u116 116),Z2028,Z2028⟩,(R Z3119 u116 116),Z4636⟩,⟨⟨(R u24 Z1080 24),(R Z6438 u116 116),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2241,(R Z7351 u118 118),Z2241,Z2241⟩,Z3324,(R Z5191 u78 78)⟩,⟨⟨Z1341,Z6640,Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z7709 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3758,(R Z5393 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5399 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1362 u31 31),Z6650,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2535 113),Z7717,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3763⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z5857,(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6846 u118 118),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,(R u24 Z2878 24),Z4244⟩,⟨⟨Z885,Z6191,Z885,Z885⟩,⟨Z2038,(R Z7185 u116 116),Z2038,Z2038⟩,(R u127 Z3153 127),Z4656⟩,⟨⟨(R u24 Z1091 24),Z6448,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7423,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3451,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5419 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1407 32),(R Z6710 u118 118),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2576 113),(R Z7751 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3848⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5980,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1765,Z7040,Z1765,Z1765⟩,(R u113 Z2955 113),(R Z4304 u86 86)⟩,⟨⟨Z952,Z6248,Z952,Z952⟩,⟨Z2108,Z7226,Z2108,Z2108⟩,(R Z3225 u118 118),Z4720⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),Z6494,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2351,Z7567,Z2351,Z2351⟩,Z3551,Z5245⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5568 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1490,Z6760,Z1490,Z1490⟩,⟨Z2669,(R Z7780 u118 118),Z2669,Z2669⟩,Z3882⟩,⟨⟨(R Z693 u6 6),Z6104,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u36 Z1831 36),Z7117,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3008,Z4366⟩,⟨⟨(R u24 Z982 24),Z6298,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2146,Z7253,Z2146,Z2146⟩,(R u127 Z3257 127),(R (R Z5085 u78 78) u86 86)⟩,⟨⟨Z1280,Z6546,Z1280,Z1280⟩,⟨(R Z2397 u78 78),(R Z7641 u118 118),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3619,(R Z5314 u86 86)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1513 32),Z6822,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 Z2826 63),(R (R Z7830 u116 116) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4176 u78 78)⟩,⟨⟨(R u79 Z753 79),Z6146,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z7144,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,(R u127 Z3062 127),Z4464⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z6404,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u108 Z2176 108),(R (R Z7290 u116 116) u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 (R u32 Z3273 32) 63),(R Z5169 u78 78)⟩,⟨⟨Z1299,(R Z6592 u116 116),Z1299,Z1299⟩,⟨(R u108 Z2497 108),(R Z7687 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3703,(R Z5344 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5405 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1369,(R Z6664 u116 116),Z1369,Z1369⟩,⟨(R u113 Z2540 113),(R Z7728 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3774⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5867,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6853 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2909 u88 88) u118 118),(R (R Z4260 u86 86) u90 90)⟩,⟨⟨Z889,Z6198,Z889,Z889⟩,⟨(R u102 (R u72 Z2060 72) 102),Z7192,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,Z3177,Z4672⟩,⟨⟨(R u24 Z1133 24),Z6460,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2302,(R Z7441 u116 116),Z2302,Z2302⟩,Z3465,(R Z5204 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5485,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z1430 76),Z6738,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2597 49),(R Z7756 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3861⟩,⟨⟨Z618,Z5994,Z618,Z618⟩,⟨(R Z1812 u100 100),Z7044,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2965,(R Z4314 u90 90)⟩,⟨⟨Z966,Z6258,Z966,Z966⟩,⟨Z2125,Z7237,Z2125,Z2125⟩,(R u63 Z3232 63),(R (R Z5057 u78 78) u86 86)⟩,⟨⟨(R u32 (R u24 Z1193 24) 32),Z6512,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2358,(R Z7586 u118 118),Z2358,Z2358⟩,Z3572,Z5293⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5584 u90 90),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1497,Z6768,Z1497,Z1497⟩,⟨(R u49 Z2719 49),(R Z7791 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3886⟩,⟨⟨(R Z697 u6 6),Z6112,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1885,(R Z7126 u118 118),Z1885,Z1885⟩,(R Z3015 u90 90),(R Z4392 u90 90)⟩,⟨⟨(R u24 Z987 24),Z6310,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2156,Z7258,Z2156,Z2156⟩,(R u127 Z3261 127),(R Z5095 u78 78)⟩,⟨⟨(R Z1286 u90 90),(R Z6560 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7646,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3637,(R Z5324 u86 86)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5833,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1517,Z6828,Z1517,Z1517⟩,⟨(R u127 Z2846 127),(R Z7841 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4190 u86 86)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6160 u116 116),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1989,Z7157,Z1989,Z1989⟩,(R Z3092 u44 44),Z4492⟩,⟨⟨Z1048,Z6412,Z1048,Z1048⟩,⟨Z2181,Z7321,Z2181,Z2181⟩,(R u127 Z3293 127),(R Z5176 u78 78)⟩,⟨⟨Z1303,Z6602,Z1303,Z1303⟩,⟨(R u49 Z2515 49),Z7693,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3719,(R Z5349 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5411 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1392,Z6672,Z1392,Z1392⟩,⟨(R u49 Z2544 49),(R Z7732 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3811⟩,⟨⟨(R u79 Z551 79),Z5915,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6866 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2920 49),(R Z4268 u86 86)⟩,⟨⟨Z917,(R Z6222 u116 116),Z917,Z917⟩,⟨(R u102 Z2070 102),(R Z7199 u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3195,Z4688⟩,⟨⟨Z1167,Z6472,Z1167,Z1167⟩,⟨Z2340,(R Z7450 u116 116),Z2340,Z2340⟩,Z3493,Z5219⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1452,Z6747,Z1452,Z1452⟩,⟨(R u113 Z2633 113),Z7765,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3873⟩,⟨⟨(R u15 Z622 15),Z6008,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z7097,Z1817,Z1817⟩,Z2984,Z4344⟩,⟨⟨(R u24 Z971 24),Z6270,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2134,Z7241,Z2134,Z2134⟩,(R u127 Z3249 127),(R (R Z5073 u78 78) u86 86)⟩,⟨⟨Z1235,(R Z6526 u118 118),Z1235,Z1235⟩,⟨Z2367,Z7596,Z2367,Z2367⟩,Z3595,Z5303⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z5634,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u32 Z1502 32),Z6784,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2768,(R Z7796 u118 118),Z2768,Z2768⟩,(R (R Z4136 u78 78) u90 90)⟩,⟨⟨(R u15 Z732 15),Z6124,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z7131,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3019 63),(R Z4408 u90 90)⟩,⟨⟨Z999,Z6318,Z999,Z999⟩,⟨(R u108 Z2165 108),Z7264,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3265 63),(R (R Z5108 u78 78) u90 90)⟩,⟨⟨Z1291,Z6568,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7654,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3665,(R (R Z5328 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z5843,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),Z6832,(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,(R u127 Z2852 127),Z4196⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6168,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,(R Z7167 u116 116),Z2024,Z2024⟩,(R Z3097 u44 44),Z4624⟩,⟨⟨(R Z1075 u69 69),Z6422,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2212 u44 44),Z7343,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317,(R Z5186 u78 78)⟩,⟨⟨Z1307,Z6626,Z1307,Z1307⟩,⟨(R u113 Z2527 113),Z7698,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3737,(R Z5359 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5415 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1398,(R (R Z6702 u116 116) u118 118),Z1398,Z1398⟩,⟨(R u49 Z2549 49),(R Z7739 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3823⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5964,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1712,Z6880,Z1712,Z1712⟩,(R u49 Z2932 49),(R Z4300 u86 86)⟩,⟨⟨Z948,Z6232,Z948,Z948⟩,⟨Z2083,Z7216,Z2083,Z2083⟩,Z3200,Z4704⟩,⟨⟨(R Z1177 u88 88),(R Z6486 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z7459 u118 118),Z2345,Z2345⟩,Z3501,(R Z5231 u90 90)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5531 u90 90),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1478,Z6752,Z1478,Z1478⟩,⟨(R u36 Z2664 36),(R Z7773 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3878⟩,⟨⟨(R u79 Z660 79),(R Z6024 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1824 36),Z7107,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2992,Z4358⟩,⟨⟨(R u24 Z976 24),(R Z6284 u116 116),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2142,(R Z7246 u118 118),Z2142,Z2142⟩,(R u127 Z3253 127),(R (R Z5080 u78 78) u86 86)⟩,⟨⟨Z1260,Z6536,Z1260,Z1260⟩,⟨(R u102 Z2382 102),Z7633,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3614,Z5308⟩⟩,⟨⟨⟨Z406,Z5651,Z406,Z406⟩,⟨Z1507,(R Z6816 u118 118),Z1507,Z1507⟩,⟨(R Z2778 u38 38),(R (R Z7815 u116 116) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u79 Z748 79),Z6132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z7136,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,(R u63 Z3037 63),Z4444⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z6342 u118 118),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2172,(R Z7276 u118 118),Z2172,Z2172⟩,(R u63 Z3269 63),(R Z5135 u78 78)⟩,⟨⟨Z1295,Z6576,Z1295,Z1295⟩,⟨(R Z2477 u44 44),(R Z7675 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3684,(R (R Z5336 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z481 u12 12),Z5848,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z6838,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,Z2871,Z4224⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6184,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z7176,Z2029,Z2029⟩,Z3124,Z4640⟩,⟨⟨Z1081,(R Z6440 u116 116),Z1081,Z1081⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7352,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3327,(R Z5193 u86 86)⟩,⟨⟨Z1343,(R Z6642 u116 116),Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z7712,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3759,(R Z5394 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19027 ok19027)
