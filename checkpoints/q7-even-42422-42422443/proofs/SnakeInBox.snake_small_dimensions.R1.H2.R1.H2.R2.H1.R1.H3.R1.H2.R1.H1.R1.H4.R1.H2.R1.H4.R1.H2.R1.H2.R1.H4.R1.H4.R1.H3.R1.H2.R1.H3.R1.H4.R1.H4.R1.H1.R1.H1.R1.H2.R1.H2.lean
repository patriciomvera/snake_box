import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24576 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008923977362178134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 16913465456) (lf 1368103) (lf 1368103)) (node (lf 119311441748119) (lf 8560117989505461846028) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309861) (lf 1062968271932588092) (lf 3309861) (lf 3309861))) (node (node (lf 5033517067) (lf 963882476215304208) (lf 5033517067) (lf 5033517067)) (node (lf 4094107685) (lf 860285396368900132) (lf 4094107685) (lf 4094107685)) (node (lf 1876163) (lf 7748461254658811691028) (lf 1876163) (lf 1876163)) (lf 3539297)) (node (node (lf 83572884127876) (lf 1116994972638724124) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100906021021) (lf 1062958370959122502) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135037413930598604) (lf 8707691955289546227748) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 89620398587928)) (node (node (lf 33537050976269) (lf 102259413745722) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058123378647646346) (lf 828737104401334280) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007735) (lf 846774592655032370) (lf 1007735) (lf 1007735)) (lf 981884785264377910))) (node (node (node (lf 1089541) (lf 138553499082848) (lf 1089541) (lf 1089541)) (node (lf 1908921) (lf 74773166784520) (lf 1908921) (lf 1908921)) (node (lf 136354006220952) (lf 909804096717406220) (lf 136354006220952) (lf 136354006220952)) (node (lf 3359031) (lf 118760409890884) (lf 3359031) (lf 3359031))) (node (node (lf 112710479093899) (lf 83567179055128) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 882796792805621798) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369543845) (lf 882786896999645204) (lf 15369543845) (lf 15369543845)) (lf 3441009)) (node (node (lf 14429642887) (lf 8265060165114212745244) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 129749620613212) (lf 565315) (lf 565315)) (node (lf 16846315699) (lf 972886382169604132) (lf 16846315699) (lf 16846315699)) (lf 136350381834264)) (node (node (lf 846764701413228692) (lf 16643588160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 112713566560397) (lf 972886380290555912) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445859000902036996286) (lf 1062968271261499442) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 136352529596474))) (node (node (node (lf 11074183301) (lf 83570400100368) (lf 11074183301) (lf 11074183301)) (node (lf 15906201741) (lf 118760074739724) (lf 15906201741) (lf 15906201741)) (node (lf 6510321755) (lf 6936714443421567451156) (lf 6510321755) (lf 6510321755)) (node (lf 3178821) (lf 8707809069770579001418) (lf 3178821) (lf 3178821))) (node (node (lf 113259295359110) (lf 136349642915864) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 882810542673657912) (lf 12416639129) (lf 12416639129)) (node (lf 9076870068535266164902) (lf 1062968269248233492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107214597963811)) (node (node (lf 88520954912905) (lf 138550947823662) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026932878448541828) (lf 7231790284410349322248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905775325369) (lf 6936777503711955402790) (lf 136905775325369) (lf 136905775325369)) (lf 1008913529384468508)) (node (node (lf 1269911) (lf 138553498271808) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 7231790286609372577804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3318163) (lf 7748524324844804292664) (lf 3318163) (lf 3318163)) (lf 10939662400))) (node (node (node (lf 13356032135) (lf 16911810576) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 891817739512496148) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 7453250299084138692628) (lf 1827035) (lf 1827035)) (lf 3457359)) (node (node (lf 12013756563) (lf 136349643309080) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1062954528037240892) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906726091) (lf 7231925407792333471780) (lf 15906726091) (lf 15906726091)) (lf 13086818320)) (node (node (lf 1269787) (lf 16913465390) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 6936741458422261956616) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980598971) (lf 828755796099006506) (lf 16980598971) (lf 16980598971)) (lf 117658683621422)) (node (node (lf 10805813401) (lf 16912351304) (lf 10805813401) (lf 10805813401)) (node (lf 6241804357) (lf 8560027917512914272268) (lf 6241804357) (lf 6241804357)) (node (lf 3375385) (lf 972885284268572732) (lf 3375385) (lf 3375385)) (lf 16912023619)))) (node (node (node (node (lf 1335429) (lf 1008926174237950042) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 666607518017028104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061571270) (lf 7453331359479384997900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863))) (node (node (lf 11476787339) (lf 16912351248) (lf 11476787339) (lf 11476787339)) (node (lf 466981) (lf 882795693293994020) (lf 466981) (lf 466981)) (node (lf 1892547) (lf 8707691946493453205524) (lf 1892547) (lf 1892547)) (lf 3309923)) (node (node (lf 1677910023) (lf 963856087936139292) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 111057050501194) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 7748479277853414228004) (lf 7449731119) (lf 7449731119)) (lf 107212584845336)) (node (node (lf 85835946946058649289785356) (lf 102262098100282) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59928551710789) (lf 7305757404690416893960) (lf 59928551710789) (lf 59928551710789)) (node (lf 115457138689183988937637950) (lf 882803389674061874) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 136351656992822))) (node (node (node (lf 4630585349) (lf 16913465507) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 860268902083624972) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 945832893736435724) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440955) (lf 1062957271447470148) (lf 3440955) (lf 3440955))) (node (node (lf 13758603405) (lf 819738699897421848) (lf 13758603405) (lf 13758603405)) (node (lf 135802102669491) (lf 860285396771553322) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047274535) (lf 891794096254402580) (lf 7047274535) (lf 7047274535)) (lf 3539313)) (node (node (lf 31337759285257) (lf 8265105201110486532124) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 6051162634893771505672) (lf 1614019) (lf 1614019)) (node (lf 7986667575) (lf 909817290856939556) (lf 7986667575) (lf 7986667575)) (lf 138551552573464)) (node (node (lf 270363) (lf 112157702848576) (lf 270363) (lf 270363)) (node (lf 130305886822541) (lf 945830694713180168) (lf 130305886822541) (lf 130305886822541)) (node (lf 8657838145) (lf 7748479288848530505784) (lf 8657838145) (lf 8657838145)) (lf 4832387136))) (node (node (node (lf 1105927) (lf 85766202163216) (lf 1105927) (lf 1105927)) (node (lf 1548429) (lf 1062954524816015372) (lf 1548429) (lf 1548429)) (node (lf 6241869853) (lf 7748371182666264117268) (lf 6241869853) (lf 6241869853)) (node (lf 3342661) (lf 1062960569982353482) (lf 3342661) (lf 3342661))) (node (node (lf 1224996691971784716) (lf 83570400493592) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136351858475160) (lf 945860937456959544) (lf 136351858475160) (lf 136351858475160)) (node (lf 197919140266056) (lf 6936723459416915230756) (lf 197919140266056) (lf 197919140266056)) (lf 16644595747)) (node (node (lf 119307280490633) (lf 117653516058670) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217821732469624815622) (lf 666607517815701512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153058410315186392) (lf 7305757421183091310630) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 136349911375900)) (node (node (lf 1237135) (lf 112157702848584) (lf 1237135) (lf 1237135)) (node (lf 15034073292) (lf 666609716838957068) (lf 15034073292) (lf 15034073292)) (node (lf 3211529) (lf 972888582535069752) (lf 3211529) (lf 3211529)) (lf 16643547200))) (node (node (node (lf 40133315338245) (lf 102259413696528) (lf 40133315338245) (lf 40133315338245)) (node (lf 1089973376620322978) (lf 945860935041040404) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1585337444088922204) (lf 6936777493816350752788) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3424599)) (node (node (lf 1220629) (lf 85766202310684) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 945863680263340100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15772246187) (lf 972875387053162532) (lf 15772246187) (lf 15772246187)) (lf 117660831105040)) (node (node (lf 6107389979) (lf 1008906378532094006) (lf 6107389979) (lf 6107389979)) (node (lf 50033081278475) (lf 6789203534629336137736) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250171) (lf 8560172049193664806954) (lf 16846250171) (lf 16846250171)) (lf 10939662382)) (node (node (lf 1335331) (lf 1117012568046256204) (lf 1335331) (lf 1335331)) (node (lf 5570600981) (lf 6789203536828359393292) (lf 5570600981) (lf 5570600981)) (node (lf 3375389) (lf 7453376421863937851452) (lf 3375389) (lf 3375389)) (lf 112161125695564)))) (node (node (node (node (lf 1335431) (lf 136354073174106) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 860288693024784392) (lf 1368229) (lf 1368229)) (node (lf 9076798001593970114710) (lf 7305793435686459179020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244331) (lf 8707755023276515573828) (lf 3244331) (lf 3244331))) (node (node (lf 13624500363) (lf 702645109585575960) (lf 13624500363) (lf 13624500363)) (node (lf 499733) (lf 945860936114782244) (lf 499733) (lf 499733)) (node (lf 1990851) (lf 972880883537641492) (lf 1990851) (lf 1990851)) (lf 3309929)) (node (node (lf 5838921751) (lf 138548934606876) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 1062960569982378058) (lf 1564855) (lf 1564855)) (node (lf 62129856946281) (lf 8707709969688055742500) (lf 62129856946281) (lf 62129856946281)) (lf 927848735823216664)) (node (node (lf 85837127663781805736230924) (lf 138550947938362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551710733) (lf 8560136001704948105224) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105535) (lf 891810588928819250) (lf 2105535) (lf 2105535)) (lf 107214866546746))) (node (node (node (lf 2483200005) (lf 819738698689216528) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 860285394758287372) (lf 12550758539) (lf 12550758539)) (node (lf 120410684874907) (lf 1062968268711362572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 972892981521170502) (lf 3350935) (lf 3350935))) (node (node (lf 1140973575) (lf 1116992773347000344) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 1062954526829281322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 909808494763917332) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 10330428900450345598984) (lf 1135030261869445148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613893) (lf 7305541231908302716936) (lf 1613893) (lf 1613893)) (node (lf 16712130743) (lf 8707809048879858073636) (lf 16712130743) (lf 16712130743)) (lf 89620667170844)) (node (node (lf 221199) (lf 1008923970718318656) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 1044909887320719368) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141304157634784) (lf 8707709980683172020280) (lf 141304157634784) (lf 141304157634784)) (lf 113260637044800))) (node (node (node (lf 9597689991) (lf 136349911056400) (lf 9597689991) (lf 9597689991)) (node (lf 15906349197) (lf 860278798225293332) (lf 15906349197) (lf 15906349197)) (node (lf 53332555702301) (lf 8707601874500905631764) (lf 53332555702301) (lf 53332555702301)) (node (lf 3342663) (lf 1062964968028864594) (lf 3342663) (lf 3342663))) (node (node (lf 5570207763) (lf 8265060162915189489688) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 1044940129259290680) (lf 67623924949035) (lf 67623924949035)) (node (lf 136355080093924) (lf 6789167521225479897124) (lf 136355080093924) (lf 136355080093924)) (lf 107212852920336)) (node (node (lf 119309428072601) (lf 112155286896686) (lf 119309428072601) (lf 119309428072601)) (node (lf 127007486173319) (lf 6789140484234552836104) (lf 127007486173319) (lf 127007486173319)) (node (lf 9445854497302006923448) (lf 1062968270456193062) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 100066497314862)) (node (node (lf 4362346525) (lf 117655261069384) (lf 4362346525) (lf 4362346525)) (node (lf 5839151123) (lf 6567779557548658819084) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 118759604584504) (lf 3244301) (lf 3244301)) (lf 16913031232))) (node (node (node (lf 9740205138888510980100) (lf 112155286831120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094107699) (lf 105013293318164) (lf 4094107699) (lf 4094107699)) (node (lf 1585337444088922144) (lf 972875385979420692) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277149)) (node (node (lf 1946361877) (lf 138548934459420) (lf 1946361877) (lf 1946361877)) (node (lf 9224227823600260169882) (lf 1044942872669577284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 200118431989836) (lf 6936804524210208047140) (lf 200118431989836) (lf 200118431989836)) (lf 123158389325840)) (node (node (lf 14698127515) (lf 918834384642572342) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233316286277107722) (lf 972875385174114312) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1153060609606910140) (lf 7231952437086679138354) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 16912769070)) (node (node (lf 417827) (lf 138552156225612) (lf 417827) (lf 417827)) (node (lf 761877) (lf 801717705660317708) (lf 761877) (lf 761877)) (node (lf 3522845) (lf 909830484996472892) (lf 3522845) (lf 3522845)) (lf 138552156905548)))) (node (node (node (node (lf 1597579) (lf 123158389456992) (lf 1597579) (lf 1597579)) (node (lf 1515685) (lf 891817738707189768) (lf 1515685) (lf 1515685)) (node (lf 136904298930329) (lf 8560172032700990390284) (lf 136904298930329) (lf 136904298930329)) (node (lf 3457327) (lf 8707773037675025088580) (lf 3457327) (lf 3457327))) (node (node (lf 42333143965709) (lf 8264843990133075312664) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 1044940127917113380) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241477) (lf 7305793440084505690132) (lf 15638241477) (lf 15638241477)) (lf 3244397)) (node (node (lf 14429659287) (lf 85769423749148) (lf 14429659287) (lf 14429659287)) (node (lf 96718788228421268288241696) (lf 14496292956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1657395039200706664) (lf 972885282657959972) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 1008913529116033048)) (node (node (lf 103914654638229) (lf 138555109621818) (lf 103914654638229) (lf 103914654638229)) (node (lf 59929625468941) (lf 882780299929878536) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023663) (lf 972892980178993202) (lf 2023663) (lf 2023663)) (lf 1008908582051905594))) (node (node (node (lf 10000343173) (lf 927825091356721168) (lf 10000343173) (lf 10000343173)) (node (lf 1548459) (lf 882782499154460684) (lf 1548459) (lf 1548459)) (node (lf 999919527894007962) (lf 6125057704176870785044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473729) (lf 1044953874094161990) (lf 3473729) (lf 3473729))) (node (node (lf 3154239495) (lf 83567716073496) (lf 3154239495) (lf 3154239495)) (node (lf 4362543159) (lf 118760075051058) (lf 4362543159) (lf 4362543159)) (node (lf 16040911015) (lf 8560235087493820203028) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 119307280507029) (lf 136351656099886) (lf 119307280507029) (lf 119307280507029)) (node (lf 125358017388738) (lf 6051198663690790535176) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781943) (lf 1044925280483508260) (lf 16577781943) (lf 16577781943)) (lf 918823944650850332)) (node (node (lf 1319067) (lf 136354072313920) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 6124985642184786214924) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 972885284000137272) (lf 3219847) (lf 3219847)) (lf 119857706909760))) (node (node (node (lf 11208351879) (lf 4832215056) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 860290892853379092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778331) (lf 6567806583544469602324) (lf 778331) (lf 778331)) (node (lf 3260747) (lf 1062977062656868444) (lf 3260747) (lf 3260747))) (node (node (lf 12013707411) (lf 8265123213309972791320) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 118760075132988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8255266859) (lf 972870989006585892) (lf 8255266859) (lf 8255266859)) (lf 102265520603152)) (node (node (lf 7969822190145161576596) (lf 136354475016238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035945575395639430) (lf 972867688592605192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255135803) (lf 6936804527508742930474) (lf 8255135803) (lf 8255135803)) (lf 13086752814)) (node (node (lf 6509830169) (lf 123152819290184) (lf 6509830169) (lf 6509830169)) (node (lf 981902380672499858) (lf 7453223273088327909388) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3440913) (lf 1062950674377703480) (lf 3440913) (lf 3440913)) (lf 13087146056))) (node (node (node (lf 83572078723204) (lf 16911958032) (lf 83572078723204) (lf 83572078723204)) (node (lf 499763) (lf 1062954525352886292) (lf 499763) (lf 499763)) (node (lf 1594332549051072546) (lf 6936804515414115024916) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 3440993)) (node (node (lf 86321931657349) (lf 1135007172124917788) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124061) (lf 108864469696582) (lf 4094124061) (lf 4094124061)) (node (lf 139104127590605) (lf 7748461263454904713252) (lf 139104127590605) (lf 139104127590605)) (lf 16644595728)) (node (node (lf 14698111115) (lf 1117004869988352054) (lf 14698111115) (lf 14698111115)) (node (lf 120410282221707) (lf 7231952413996934955016) (lf 120410282221707) (lf 120410282221707)) (node (lf 140754468831420) (lf 8707691962986127622194) (lf 140754468831420) (lf 140754468831420)) (lf 107214598045750)) (node (node (lf 1466531) (lf 1135030266030194778) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 7305739392490930634764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522847) (lf 945859282015502396) (lf 3522847) (lf 3522847)) (lf 136353267867726))))) (node (node (node (node (node (lf 1106053) (lf 136353804476502) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 860264503768612872) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804250415303) (lf 8707691942095406694412) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326245) (lf 1044938474623041596) (lf 3326245) (lf 3326245))) (node (node (lf 9597722763) (lf 138552827101200) (lf 9597722763) (lf 9597722763)) (node (lf 4094107669) (lf 860288694903832612) (lf 4094107669) (lf 4094107669)) (node (lf 1876131) (lf 972878684514353172) (lf 1876131) (lf 1876131)) (lf 3162467)) (node (node (lf 85771907383428) (lf 1135009371148206108) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 945866978798223434) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 7231970443788607258660) (lf 1957999) (lf 1957999)) (lf 107212584632344)) (node (node (lf 51129237020685) (lf 918836583665762362) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 8560117987306438590472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007727) (lf 8707709977384637136946) (lf 1007727) (lf 1007727)) (lf 1008913531129298998))) (node (node (node (lf 872488965) (lf 16644333680) (lf 872488965) (lf 872488965)) (node (lf 1908873) (lf 1044940126038065160) (lf 1908873) (lf 1908873)) (node (lf 1117015867454570648) (lf 8560199054298754662412) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3424567) (lf 1044953873959944260) (lf 3424567) (lf 3424567))) (node (node (lf 13758472331) (lf 918817891967942680) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 909818390569893926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1062977070777794724) (lf 8560172037099036901396) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457393)) (node (node (lf 14429905047) (lf 918820093407363100) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1062977068226936936) (lf 581699) (lf 581699)) (node (lf 16309182643) (lf 891802892347424804) (lf 16309182643) (lf 16309182643)) (lf 136349642940440)) (node (node (lf 846764701413228684) (lf 16912023616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15906480325) (lf 891787499184635912) (lf 15906480325) (lf 15906480325)) (node (lf 2105473) (lf 1044932977064902706) (lf 2105473) (lf 2105473)) (lf 138550948683834))) (node (node (node (lf 13221666949) (lf 136349642588176) (lf 13221666949) (lf 13221666949)) (node (lf 1548453) (lf 118756651819020) (lf 1548453) (lf 1548453)) (node (lf 53332555817037) (lf 7231862348601457147924) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195205) (lf 118760812544074) (lf 3195205) (lf 3195205))) (node (node (lf 9346855575561) (lf 138548666171416) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 882806688410271800) (lf 16711622839) (lf 16711622839)) (node (lf 1908841) (lf 1044916484390486036) (lf 1908841) (lf 1908841)) (lf 13086818339)) (node (node (lf 101715631349909) (lf 4832362542) (lf 101715631349909) (lf 101715631349909)) (node (lf 47834058006599) (lf 7305577260705321746440) (lf 47834058006599) (lf 47834058006599)) (node (lf 141303956185305) (lf 8707664934791293583398) (lf 141303956185305) (lf 141303956185305)) (lf 89620667564060)) (node (node (lf 1269903) (lf 16643915840) (lf 1269903) (lf 1269903)) (node (lf 15101190349) (lf 7453151215494289850380) (lf 15101190349) (lf 15101190349)) (node (lf 3326211) (lf 972886383511781432) (lf 3326211) (lf 3326211)) (lf 13087146048))) (node (node (node (lf 7305658333200028598407) (lf 100059853537296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 891794096455729172) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 972870987932844052) (lf 1827031) (lf 1827031)) (lf 3490127)) (node (node (lf 14161240211) (lf 138548666564632) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 891820491177246788) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943819) (lf 7305712384087305895972) (lf 16040943819) (lf 16040943819)) (lf 112161125400592)) (node (node (lf 3959660571) (lf 100060390490166) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 7231889363602151653384) (lf 1663051) (lf 1663051)) (node (lf 16846315739) (lf 7453331375972059414570) (lf 16846315739) (lf 16846315739)) (lf 119857706909742)) (node (node (lf 15100813469) (lf 16913465416) (lf 15100813469) (lf 15100813469)) (node (lf 761939) (lf 8707601870102859120652) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 882808887232200764) (lf 3424537) (lf 3424537)) (lf 16913031240)))) (node (node (node (node (lf 1597573) (lf 1008926176385433690) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 860277697908342792) (lf 12282290311) (lf 12282290311)) (node (lf 8191327264458147414166) (lf 846753701934104588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326247) (lf 7748524331441874059332) (lf 3326247) (lf 3326247))) (node (node (lf 13624270987) (lf 16913465360) (lf 13624270987) (lf 13624270987)) (node (lf 466965) (lf 891817740586237988) (lf 466965) (lf 466965)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515)) (lf 3342691)) (node (node (lf 3691192343) (lf 1008892084880932892) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 1044946177043005514) (lf 516151) (lf 516151)) (node (lf 16040943823) (lf 972880884611383332) (lf 16040943823) (lf 16040943823)) (lf 918823944382414872)) (node (node (lf 85837127663781805736280084) (lf 136351924617274) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 42336231399437) (lf 7453331357280361742344) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 8560172053591711318066) (lf 2105595) (lf 2105595)) (lf 136352529563702))) (node (node (node (lf 1409392645) (lf 16913465539) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 666609717040283660) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626206978123) (lf 8707809035685718540300) (lf 67626206978123) (lf 67626206978123)) (node (lf 3473723) (lf 8707908145663846449220) (lf 3473723) (lf 3473723))) (node (node (lf 918820095354028164) (lf 7527091320773662916632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 860288695306485802) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986798631) (lf 8560181044298291658772) (lf 7986798631) (lf 7986798631)) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 1135026963334512668) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 16712130803) (lf 8707773020082839044132) (lf 16712130803) (lf 16712130803)) (lf 89620667023388)) (node (node (lf 270359) (lf 136353132675136) (lf 270359) (lf 270359)) (node (lf 1062962225558880396) (lf 118756383358984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249050873) (lf 972880885953560632) (lf 17249050873) (lf 17249050873)) (lf 13086818368))) (node (node (node (lf 2617319431) (lf 85766739034128) (lf 2617319431) (lf 2617319431)) (node (lf 1941693) (lf 1062926485121916940) (lf 1941693) (lf 1941693)) (node (lf 51133398229021) (lf 972867689397911572) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162439) (lf 8707908148962381332554) (lf 3162439) (lf 3162439))) (node (node (lf 1224996691971784712) (lf 136349642981400) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1531963) (lf 118759604346936) (lf 1531963) (lf 1531963)) (node (lf 197919610052680) (lf 7305658340891777351716) (lf 197919610052680) (lf 197919610052680)) (lf 89620398407696)) (node (node (lf 119309428007061) (lf 123151745286190) (lf 119309428007061) (lf 119309428007061)) (node (lf 98531217821735768159698950) (lf 8559955857719852957704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153058410315186360) (lf 8560136018197622521894) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136352529350684)) (node (node (lf 8191210140627507527822) (lf 136353132675144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1835214) (lf 8559955859918876213260) (lf 1835214) (lf 1835214)) (node (lf 3293449) (lf 909828285973217336) (lf 3293449) (lf 3293449)) (lf 16911958051))) (node (node (node (lf 40133852209157) (lf 1008908577555300368) (lf 40133852209157) (lf 40133852209157)) (node (lf 1089971177395601554) (lf 945837291984273428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1585320401457348640) (lf 7231925398996240449556) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359067)) (node (node (lf 1677893651) (lf 85766739181596) (lf 1677893651) (lf 1677893651)) (node (lf 9224227824150620029098) (lf 118760409915460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224444023324234301610) (lf 801730899799851044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 119857706909712)) (node (node (lf 10537361555) (lf 100063074844726) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233317385855918146) (lf 6936777487219280986120) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846119099) (lf 8560181056392919564330) (lf 16846119099) (lf 16846119099)) (lf 13087146030)) (node (node (lf 303139) (lf 1135026966555738188) (lf 303139) (lf 303139)) (node (lf 679957) (lf 6936777489418304241676) (lf 679957) (lf 679957)) (node (lf 3391773) (lf 972886383780216892) (lf 3391773) (lf 3391773)) (lf 136353133387852)))) (node (node (node (node (lf 1597575) (lf 138553096167514) (lf 1597575) (lf 1597575)) (node (lf 1515687) (lf 860290892048072712) (lf 1515687) (lf 1515687)) (node (lf 136904298930391) (lf 7453367388276404027404) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 972888583340376132) (lf 3309867) (lf 3309867))) (node (node (lf 7453250302387237781643) (lf 7526974227183351070744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 303125) (lf 118760074936356) (lf 303125) (lf 303125)) (node (lf 1990819) (lf 846758099980615700) (lf 1990819) (lf 1990819)) (lf 3342697)) (node (node (lf 10268893331) (lf 918820090991411228) (lf 10268893331) (lf 10268893331)) (node (lf 70922862567481) (lf 115455097012306) (lf 70922862567481) (lf 70922862567481)) (node (lf 1657386792662171752) (lf 7305793448880598712356) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 963859940656201752)) (node (node (lf 86322065875085) (lf 1135019268766269498) (lf 86322065875085) (lf 86322065875085)) (node (lf 59929625468997) (lf 8707709954294892953608) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056439) (lf 8560181060790966075442) (lf 2056439) (lf 2056439)) (lf 918836589504331834))) (node (node (node (lf 4630683653) (lf 83567178874896) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 860288693293219852) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855771) (lf 1044912086343974924) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375425) (lf 945864779573641286) (lf 3375425) (lf 3375425))) (node (node (lf 3154255887) (lf 1135007171856482328) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 860288695843356722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257863) (lf 8707773011286746021908) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 10330428900450345582600) (lf 136349911744540) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 5167980613) (lf 630578720796672008) (lf 5167980613) (lf 5167980613)) (node (lf 16577880279) (lf 118758262407204) (lf 16577880279) (lf 16577880279)) (lf 107212853215260)) (node (node (lf 188431) (lf 136353803845696) (lf 188431) (lf 188431)) (node (lf 13893198023) (lf 1062924286098636808) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7305793459875714990136) (lf 3162371) (lf 3162371)) (lf 113262784528448))) (node (node (node (lf 10134560903) (lf 138548934311952) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877562298508) (lf 860280997248581652) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6241755165) (lf 6567788569145960087572) (lf 6241755165) (lf 6241755165)) (node (lf 3162443) (lf 127557845188700) (lf 3162443) (lf 3162443))) (node (node (lf 5570453523) (lf 918817894384107544) (lf 5570453523) (lf 5570453523)) (node (lf 67623924883483) (lf 1062954527768805432) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925227) (lf 6936741473815424745508) (lf 1925227) (lf 1925227)) (lf 13086605328)) (node (node (lf 119309428007049) (lf 123151745351726) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035945575865442498) (lf 6936714436824497684488) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153058409375531192) (lf 6789203553321033809962) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 107214597963822)) (node (node (lf 6509830173) (lf 138552827101256) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 6789140486433576091660) (lf 133605361377491) (lf 133605361377491)) (node (lf 3293453) (lf 1044953873154637880) (lf 3293453) (lf 3293453)) (lf 117660831105096))) (node (node (node (lf 9740205143286557491204) (lf 123151745286160) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825623077) (lf 81370236551188) (lf 3825623077) (lf 3825623077)) (node (lf 17248821465) (lf 801722103706828820) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 204821) (lf 819740898383806492) (lf 204821) (lf 204821)) (node (lf 1548349) (lf 1062957271447494724) (lf 1548349) (lf 1548349)) (node (lf 139104127639757) (lf 7231952429390097743908) (lf 139104127639757) (lf 139104127639757)) (lf 10939662352)) (node (node (lf 12550627475) (lf 963870381587365942) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385788735498) (lf 801715506637062152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140754468946108) (lf 7305739413381651562546) (lf 140754468946108) (lf 140754468946108)) (lf 837769597188259894)) (node (node (lf 1351843) (lf 138555109769292) (lf 1351843) (lf 1351843)) (node (lf 565269) (lf 8707664920497642422284) (lf 565269) (lf 565269)) (node (lf 3359007) (lf 8560199080687033729084) (lf 3359007) (lf 3359007)) (lf 981897981551394894)))) (node (node (node (node (lf 1335443) (lf 136354475565152) (lf 1335443) (lf 1335443)) (node (lf 1351817) (lf 909832137216704520) (lf 1351817) (lf 1351817)) (node (lf 136354476007638) (lf 8707745985290935238668) (lf 136354476007638) (lf 136354476007638)) (node (lf 3506479) (lf 972892981386952772) (lf 3506479) (lf 3506479))) (node (node (lf 9887797105876965343236) (lf 702645112269930520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 1062954526426628132) (lf 31339772698647) (lf 31339772698647)) (node (lf 15638241445) (lf 7453367392674450538516) (lf 15638241445) (lf 15638241445)) (lf 3342701)) (node (node (lf 12282159251) (lf 136349911416860) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 129756869156972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880275) (lf 882795693092667428) (lf 16577880275) (lf 16577880275)) (lf 89620399128600)) (node (node (lf 103914386137229) (lf 112155286896704) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758980293) (lf 8707745983091911983112) (lf 13758980293) (lf 13758980293)) (node (lf 2023615) (lf 8560235103986494619698) (lf 2023615) (lf 2023615)) (lf 1008913531397734458))) (node (node (node (lf 13221568645) (lf 963853888912556048) (lf 13221568645) (lf 13221568645)) (node (lf 1400973) (lf 909832137485139980) (lf 1400973) (lf 1400973)) (node (lf 1126021967331868826) (lf 6272631656766815633428) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506497) (lf 8707908146763358076998) (lf 3506497) (lf 3506497))) (node (node (lf 5301985295) (lf 918817891968090136) (lf 5301985295) (lf 5301985295)) (node (lf 3825655833) (lf 1044940128856637490) (lf 3825655833) (lf 3825655833)) (node (lf 16577781959) (lf 8707809040083765051412) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 101715094462601) (lf 102258876825646) (lf 101715094462601) (lf 101715094462601)) (node (lf 112163408068740) (lf 6567707497755597504520) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577650871) (lf 1062939679261425700) (lf 16577650871) (lf 16577650871)) (lf 927831143905607708)) (node (node (lf 1319063) (lf 138553095569472) (lf 1319063) (lf 1319063)) (node (lf 13893165199) (lf 6567707499954620760076) (lf 13893165199) (lf 13893165199)) (node (lf 3227907) (lf 882806688208945208) (lf 3227907) (lf 3227907)) (lf 119859854393408))) (node (node (node (lf 13355835527) (lf 123151745138704) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 846758100181942292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778327) (lf 6789167512429386874900) (lf 778327) (lf 778327)) (lf 3293515)) (node (node (lf 14161191059) (lf 1135026963066077208) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 105015977672764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7181262891) (lf 765702102780821540) (lf 7181262891) (lf 7181262891)) (lf 10939269136)) (node (node (lf 7969822186296669536392) (lf 138553498271790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259987013) (lf 738665111853760520) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980599027) (lf 7231952432688632627242) (lf 16980599027) (lf 16980599027)) (lf 13086818350)) (node (node (lf 4362346513) (lf 136354475016264) (lf 4362346513) (lf 4362346513)) (node (lf 1089988771729391762) (lf 7748371178268217606156) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3457297) (lf 7305793462074738245692) (lf 3457297) (lf 3457297)) (lf 16644595784))) (node (node (node (lf 1138699) (lf 112155286896656) (lf 1138699) (lf 1138699)) (node (lf 3422855189) (lf 1062930883168428052) (lf 3422855189) (lf 3422855189)) (node (lf 1892581) (lf 7231952420594004721684) (lf 1892581) (lf 1892581)) (lf 3473761)) (node (node (lf 702645114753925252) (lf 837755297430192156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362575901) (lf 108858027245638) (lf 4362575901) (lf 4362575901)) (node (lf 16980484325) (lf 972878685588095012) (lf 16980484325) (lf 16980484325)) (lf 16912769040)) (node (node (lf 14698373275) (lf 1117015865104793654) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 7305739390291907379208) (lf 129207314800843) (lf 129207314800843)) (node (lf 1056891) (lf 7231970451485188653106) (lf 1056891) (lf 1056891)) (lf 100066497462326)) (node (node (lf 1351717) (lf 138553095749722) (lf 1351717) (lf 1351717)) (node (lf 103367511432038389123694614) (lf 7453313345080875483148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178789) (lf 8560235109484052758588) (lf 3178789) (lf 3178789)) (lf 138552290861134))))) (node (node (node (node (node (lf 1138821) (lf 136353804738646) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 630578720997998600) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441649815) (lf 7231970430594467725324) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162407) (lf 1062952873400959036) (lf 3162407) (lf 3162407))) (node (node (lf 10403029131) (lf 138553095569424) (lf 10403029131) (lf 10403029131)) (node (lf 499769) (lf 860290893927120932) (lf 499769) (lf 499769)) (node (lf 1925351) (lf 828743701471100948) (lf 1925351) (lf 1925351)) (lf 3195235)) (node (node (lf 85772108734596) (lf 85766739329052) (lf 85772108734596) (lf 85772108734596)) (node (lf 138551150198940) (lf 118760813355082) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584211023) (lf 7305757420083579682852) (lf 7584211023) (lf 7584211023)) (lf 89620398735384)) (node (node (lf 51131384569877) (lf 981886979388473402) (lf 51131384569877) (lf 51131384569877)) (node (lf 1679437) (lf 8707691939896383438856) (lf 1679437) (lf 1679437)) (node (lf 974959) (lf 7305793456577180106802) (lf 974959) (lf 974959)) (lf 100066497790006))) (node (node (node (lf 1409359877) (lf 16644595824) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279761125512) (lf 1062954524547579912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 136354476007576) (lf 8707773006888699510796) (lf 136354476007576) (lf 136354476007576)) (node (lf 3359035) (lf 1062968272469459012) (lf 3359035) (lf 3359035))) (node (node (lf 10537246853) (lf 136349642768408) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 945860936248999974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 1117004868243521564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 1062977062656868447) (lf 614467) (lf 614467)) (node (lf 1126035163082014898) (lf 8560181053094384680996) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 136352529317912)) (node (node (lf 846763051944411276) (lf 963882476215304256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758931085) (lf 8707754990291166740488) (lf 13758931085) (lf 13758931085)) (node (lf 8657969249) (lf 7231970454783723536440) (lf 8657969249) (lf 8657969249)) (lf 4832362531))) (node (node (node (lf 13221798021) (lf 138548665843728) (lf 13221798021) (lf 13221798021)) (node (lf 1351821) (lf 105012756447244) (lf 1351821) (lf 1351821)) (node (lf 53332555816989) (lf 7305649324896429572116) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227973) (lf 1062968272872112202) (lf 3227973) (lf 3227973))) (node (node (lf 18143082815497) (lf 918817891968155672) (lf 18143082815497) (lf 18143082815497)) (node (lf 136901614297241) (lf 891817741928415288) (lf 136901614297241) (lf 136901614297241)) (node (lf 62129454243913) (lf 1062930883168403476) (lf 62129454243913) (lf 62129454243913)) (lf 112161125400643)) (node (node (lf 119307817394325) (lf 112155286831150) (lf 119307817394325) (lf 119307817394325)) (node (lf 98530627489893313900199942) (lf 7748299118475156291592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303956054201) (lf 6936804525309719674918) (lf 141303956054201) (lf 141303956054201)) (lf 136349911113756)) (node (node (lf 1564827) (lf 16912351296) (lf 1564827) (lf 1564827)) (node (lf 15034073292) (lf 7748299120674179547148) (lf 15034073292) (lf 15034073292)) (node (lf 3350935) (lf 891813887463702584) (lf 3350935) (lf 3350935)) (lf 16643522595))) (node (node (node (lf 1122313) (lf 136351656099856) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 909832138022010900) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 765693306687799316) (lf 1827023) (lf 1827023)) (lf 3539279)) (node (node (lf 14161436819) (lf 138555109343256) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 891820484734795844) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250187) (lf 7453286336677250744356) (lf 16846250187) (lf 16846250187)) (lf 113260637044752)) (node (node (lf 6107144219) (lf 918834384642506806) (lf 6107144219) (lf 6107144219)) (node (lf 50033081294923) (lf 7305676339897124077576) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846315707) (lf 8560136020396645777450) (lf 16846315707) (lf 16846315707)) (lf 123156241842222)) (node (node (lf 15100813465) (lf 8265105227498765598796) (lf 15100813465) (lf 15100813465)) (node (lf 6241804309) (lf 6567788564747913576460) (lf 6241804309) (lf 6241804309)) (node (lf 3473689) (lf 8560172059089269456956) (lf 3473689) (lf 3473689)) (lf 981896882039767116)))) (node (node (node (node (lf 1138823) (lf 119857707090010) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 860280996443275272) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061571222) (lf 8560136003903971360780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162411) (lf 972886384317087812) (lf 3162411) (lf 3162411))) (node (node (lf 11476885643) (lf 6715317487938654404632) (lf 11476885643) (lf 11476885643)) (node (lf 4093943829) (lf 909832139095752740) (lf 4093943829) (lf 4093943829)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (lf 3178857)) (node (node (lf 5838675991) (lf 85769423683612) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 1044946171204460618) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 846766896073637924) (lf 16040911055) (lf 16040911055)) (lf 918841536568459288)) (node (node (lf 85837127663781805736280076) (lf 138550947872826) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625469003) (lf 972880882732335112) (lf 59929625469003) (lf 59929625469003)) (node (lf 2105591) (lf 7748524321546269409330) (lf 2105591) (lf 2105591)) (lf 138550680248374))) (node (node (node (lf 2483134469) (lf 702645106632753168) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 860277698176778252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398212635) (lf 118756651794444) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506491) (lf 7748542346939895201862) (lf 3506491) (lf 3506491))) (node (node (lf 1171471) (lf 8264961083723387158552) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 118760074985514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 8707754996888236507156) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 10330428900450345598996) (lf 1008892085954936860) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 6936606350433440595976) (lf 1663171) (lf 1663171)) (node (lf 16712130791) (lf 972892979239469092) (lf 16712130791) (lf 16712130791)) (lf 819744752848519196)) (node (node (lf 270351) (lf 138552155930688) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 1044953869933412360) (lf 1695823) (lf 1695823)) (node (lf 17249050849) (lf 846777891189915704) (lf 17249050849) (lf 17249050849)) (lf 112161125400640))) (node (node (node (lf 4764803079) (lf 918820090991050768) (lf 4764803079) (lf 4764803079)) (node (lf 1941645) (lf 860277698713649172) (lf 1941645) (lf 1941645)) (node (lf 6510321741) (lf 738671708923527188) (lf 6510321741) (lf 6510321741)) (node (lf 3211591) (lf 118761349414994) (lf 3211591) (lf 3211591))) (node (node (lf 1224996691971768328) (lf 138548666236952) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 105015709237304) (lf 33539064487979) (lf 33539064487979)) (node (lf 16712016103) (lf 972868789983297572) (lf 16712016103) (lf 16712016103)) (lf 107212584452112)) (node (node (lf 101715631349897) (lf 16643522606) (lf 101715631349897) (lf 101715631349897)) (node (lf 127008023109831) (lf 8707529810309797806088) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153058410315055288) (lf 8707709970787567370278) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 138549405122588)) (node (node (lf 2214830105) (lf 138552155930696) (lf 2214830105) (lf 2214830105)) (node (lf 1835212) (lf 8707529812508821061644) (lf 1835212) (lf 1835212)) (node (lf 3326217) (lf 972892980581646392) (lf 3326217) (lf 3326217)) (lf 16912769088))) (node (node (node (lf 40133852274697) (lf 138550947823632) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376418857106) (lf 118760074805268) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450695200) (lf 7305712375291212873748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391835)) (node (node (lf 1946329107) (lf 918820090991198236) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150620029082) (lf 107758515617860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1941613) (lf 8560090981101837107236) (lf 1941613) (lf 1941613)) (lf 119859854393360)) (node (node (lf 10537361547) (lf 136351656181814) (lf 10537361547) (lf 10537361547)) (node (lf 99739700883462732043010058) (lf 7231925392399170682888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9298289549712696230074) (lf 7748542331546732412970) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 16644333614)) (node (node (lf 319523) (lf 1117015866581188684) (lf 319523) (lf 319523)) (node (lf 761925) (lf 7231925394598193938444) (lf 761925) (lf 761925)) (node (lf 3473693) (lf 8560181066288524214332) (lf 3473693) (lf 3473693)) (lf 136353133649996)))) (node (node (node (node (lf 1204363) (lf 138553096429658) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 882810539452432392) (lf 1368201) (lf 1368201)) (node (lf 123709622509721) (lf 972885281047347212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3359023) (lf 909834883042984004) (lf 3359023) (lf 3359023))) (node (node (lf 1155085) (lf 7895909108658213191704) (lf 1155085) (lf 1155085)) (node (lf 11363464596172407341076) (lf 105014367060004) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 8929278100447367282850) (lf 8560136008302017871892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178861)) (node (node (lf 10268893319) (lf 981870486714122268) (lf 10268893319) (lf 10268893319)) (node (lf 11806208975238779568160) (lf 1062964968028889170) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723052) (lf 7453367401470543560740) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 963877532842246168)) (node (node (lf 103914386186389) (lf 1135030263882711098) (lf 103914386186389) (lf 103914386186389)) (node (lf 51132458639373) (lf 7748515291257270468616) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056431) (lf 7748542335944778924082) (lf 2056431) (lf 2056431)) (lf 927843788759089210))) (node (node (node (lf 4630814725) (lf 83567715745808) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 860290892316508172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003407790235) (lf 1062926485121892364) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408193) (lf 8707809067571555745862) (lf 3408193) (lf 3408193))) (node (node (lf 5301739535) (lf 1116994972370288664) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 882810542271004722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 972892978165727252) (lf 15638257831) (lf 15638257831)) (lf 3359103)) (node (node (lf 84122774184073) (lf 138548935000092) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953832472922519257092) (lf 8559919828922833928200) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577880247) (lf 1044953871812460580) (lf 16577880247) (lf 16577880247)) (lf 89620667236380)) (node (node (lf 778263) (lf 138552827101248) (lf 778263) (lf 778263)) (node (lf 16040714443) (lf 8707908112678497615880) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 7453367412465659838520) (lf 3187075) (lf 3187075)) (lf 117658683621440))) (node (node (node (lf 11208302727) (lf 102258474074128) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 860285395295158292) (lf 25841409253391) (lf 25841409253391)) (node (lf 12839366271999406604316) (lf 6936723450620822208532) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3195211) (lf 129756868477020) (lf 3195211) (lf 3195211))) (node (node (lf 10134659219) (lf 1117004867975086104) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 882810542942093372) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315742795) (lf 7231889378995314442276) (lf 7315742795) (lf 7315742795)) (lf 100066497314832)) (node (node (lf 6789122479188201341064) (lf 16912023598) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 963883583311200390) (lf 7231862342004387381256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056315) (lf 6936777505910978658346) (lf 2056315) (lf 2056315)) (lf 102265520603182)) (node (node (lf 2214797329) (lf 119854284357704) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 6936714439023520940044) (lf 133605092909203) (lf 133605092909203)) (node (lf 3326221) (lf 1062968271664152632) (lf 3326221) (lf 3326221)) (lf 119859854393416))) (node (node (node (lf 10268778631) (lf 7516717072) (lf 10268778631) (lf 10268778631)) (node (lf 466995) (lf 1044940126843371540) (lf 466995) (lf 466995)) (node (lf 15101272225) (lf 8560090972305744085012) (lf 15101272225) (lf 15101272225)) (lf 3375457)) (node (node (lf 237589) (lf 7527091322972686172188) (lf 237589) (lf 237589)) (node (lf 4362575931) (lf 909835989198389318) (lf 4362575931) (lf 4362575931)) (node (lf 16980484331) (lf 7305739405685070168100) (lf 16980484331) (lf 16980484331)) (lf 13087146000)) (node (node (lf 14698111123) (lf 136351656247350) (lf 14698111123) (lf 14698111123)) (node (lf 120410416455883) (lf 8560090965708674318344) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153060609606910140) (lf 972878686527619122) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 878304194132918326)) (node (node (lf 1368227) (lf 8265105228598277226574) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 6936804511016068513804) (lf 1761367) (lf 1761367)) (node (lf 3473695) (lf 8707773033276978577468) (lf 3473695) (lf 3473695)) (lf 113260637323342)))) (node (node (node (node (lf 1597587) (lf 136354475827296) (lf 1597587) (lf 1597587)) (node (lf 1908901) (lf 909801897895477256) (lf 1908901) (lf 1908901)) (node (lf 123159866687640) (lf 8560181039900245147660) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522863) (lf 945863680062013508) (lf 3522863) (lf 3522863))) (node (node (lf 9887797112474035109892) (lf 1116978479695626264) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239992635415) (lf 860285396503117862) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906676933) (lf 7748515297854340235284) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 14429642899) (lf 138548934672412) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 129756868477023) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 8560172045895129923620) (lf 16577880243) (lf 16577880243)) (lf 107212585173016)) (node (node (lf 6936696433977169445004) (lf 123151745351744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906480331) (lf 7453376393276635529224) (lf 15906480331) (lf 15906480331)) (node (lf 1958111) (lf 118759201931314) (lf 1958111) (lf 1958111)) (lf 102265521045562))) (node (node (node (lf 10000375941) (lf 981868287690473488) (lf 10000375941) (lf 10000375941)) (node (lf 1941675) (lf 909804096918732812) (lf 1941675) (lf 1941675)) (node (lf 1126021967331803290) (lf 6567779561946705330196) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522881) (lf 972892981789605962) (lf 3522881) (lf 3522881))) (node (node (lf 13892706443) (lf 1008889885857677336) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 1062954527366152242) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577781927) (lf 118757188665364) (lf 16577781927) (lf 16577781927)) (lf 10939293712)) (node (node (lf 119307280507017) (lf 1008908577555300398) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026932878448541828) (lf 6789068426640514777096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150697582724241866934) (lf 6936741474914936373286) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981874339434151964)) (node (node (lf 1319055) (lf 123152819290176) (lf 1319055) (lf 1319055)) (node (lf 16040714383) (lf 6789068428839538032652) (lf 16040714383) (lf 16040714383)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619)) (lf 123156241842240))) (node (node (node (lf 11208417415) (lf 7516569616) (lf 11208417415) (lf 11208417415)) (node (lf 3959873587) (lf 882810540257738772) (lf 3959873587) (lf 3959873587)) (node (lf 778319) (lf 6936741465019331723284) (lf 778319) (lf 778319)) (lf 3342667)) (node (node (lf 12013723795) (lf 1117015863091527704) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 103360469106748) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040960235) (lf 6789203550022498926628) (lf 16040960235) (lf 16040960235)) (lf 13086752784)) (node (node (lf 7969822190145161576584) (lf 16643915822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 40136939708425) (lf 8560027915313891016712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980599019) (lf 7453313361573549899818) (lf 16980599019) (lf 16980599019)) (lf 112161125400622)) (node (node (lf 6509830161) (lf 138553498271816) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970752647314) (lf 972867688861040652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3490065) (lf 7453367414664683094076) (lf 3490065) (lf 3490065)) (lf 16912023587))) (node (node (node (lf 2885787659) (lf 16643588112) (lf 2885787659) (lf 2885787659)) (node (lf 417829) (lf 860278799299035172) (lf 417829) (lf 417829)) (node (lf 1925349) (lf 7305739396888977145876) (lf 1925349) (lf 1925349)) (lf 3490145)) (node (node (lf 702645114753925252) (lf 7527109337371195686940) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 1044943978019749958) (lf 12685107357) (lf 12685107357)) (node (lf 15906676941) (lf 828752497564123172) (lf 15906676941) (lf 15906676941)) (lf 16913031184)) (node (node (lf 8043618171440365453450) (lf 136351656575030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416439435) (lf 7748461248061741924360) (lf 120410416439435) (lf 120410416439435)) (node (lf 1056879) (lf 7305757427780161077298) (lf 1056879) (lf 1056879)) (lf 107214598111286)) (node (node (lf 160531180961796) (lf 136354475147360) (lf 160531180961796) (lf 160531180961796)) (node (lf 119311441748167) (lf 972878683977482252) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195173) (lf 118759873019964) (lf 3195173) (lf 3195173)) (lf 981902379597906006))))) (node (node (node (node (node (lf 1204357) (lf 138552827732054) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 860268901815189512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211661586583) (lf 7305757406889440149516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 8707908141265799938108) (lf 3211559) (lf 3211559))) (node (node (lf 13624254603) (lf 138553498271760) (lf 13624254603) (lf 13624254603)) (node (lf 3825508373) (lf 882810541331480612) (lf 3825508373) (lf 3825508373)) (node (lf 1990887) (lf 8560117993903508357140) (lf 1990887) (lf 1990887)) (lf 3228003)) (node (node (lf 1237015) (lf 918820090991345692) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 118760812568650) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 7453331372673524531236) (lf 7584210991) (lf 7584210991)) (lf 107212584779800)) (node (node (lf 51131384569869) (lf 1008908577555349562) (lf 51131384569869) (lf 51131384569869)) (node (lf 51132458688581) (lf 7231970428395444469768) (lf 51132458688581) (lf 51132458688581)) (node (lf 974943) (lf 972885283597484082) (lf 974943) (lf 974943)) (lf 107214598438966))) (node (node (node (lf 2483101701) (lf 16912769136) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1062924286098661384) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 972892977628856332) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 1044942872669552708) (lf 3391803) (lf 3391803))) (node (node (lf 112710479093893) (lf 138548666023960) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957911) (lf 105014501277734) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274567) (lf 7748524305053594992660) (lf 7047274567) (lf 7047274567)) (lf 3506545)) (node (node (lf 1253401) (lf 1135019266753003548) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 5460866824533992112136) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 7748542328248197529636) (lf 2023543) (lf 2023543)) (lf 138549405089816)) (node (node (lf 846764701413179532) (lf 981896874993221696) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15906480269) (lf 972892977360420872) (lf 15906480269) (lf 15906480269)) (node (lf 8657969217) (lf 7305757431078695960632) (lf 8657969217) (lf 8657969217)) (lf 10939334720))) (node (node (node (lf 7231862348606289805445) (lf 85764994203664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1941669) (lf 76972190040076) (lf 1941669) (lf 1941669)) (node (lf 6241869901) (lf 7453223277486374420500) (lf 6241869901) (lf 6241869901)) (node (lf 3293509) (lf 1044946171204436042) (lf 3293509) (lf 3293509))) (node (node (lf 1224988445433233416) (lf 963853888912949272) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711622809) (lf 909832140437930040) (lf 16711622809) (lf 16711622809)) (node (lf 1621357445551800392) (lf 8707908119275567382548) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 123158389325859)) (node (node (lf 101715094446217) (lf 113254932676654) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217785703672605851654) (lf 972858892499451912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835801273) (lf 972878685722312742) (lf 136904835801273) (lf 136904835801273)) (lf 136350381867036)) (node (node (lf 1826971) (lf 16913465408) (lf 1826971) (lf 1826971)) (node (lf 1687756) (lf 972858892767887372) (lf 1687756) (lf 1687756)) (node (lf 3178761) (lf 8560181064089500958776) (lf 3178761) (lf 3178761)) (lf 16644333632))) (node (node (node (lf 40133315338247) (lf 102258876825616) (lf 40133315338247) (lf 40133315338247)) (node (lf 837769598262853778) (lf 909808494965243924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843297) (lf 6789203541226405904404) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 837755296490569756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 945863686705791044) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250155) (lf 7748434241857140441124) (lf 16846250155) (lf 16846250155)) (lf 117658683621392)) (node (node (lf 3959644179) (lf 963870381587300406) (lf 3959644179) (lf 3959644179)) (node (lf 58829979639883) (lf 8560054936911655288840) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250203) (lf 7305793452179133595690) (lf 16846250203) (lf 16846250203)) (lf 123158389325870)) (node (node (lf 123156108116120) (lf 1135024767532449868) (lf 123156108116120) (lf 123156108116120)) (node (lf 680005) (lf 6936723446222775697420) (lf 680005) (lf 680005)) (node (lf 3490073) (lf 8707746011679214305340) (lf 3490073) (lf 3490073)) (lf 1008918477656555596)))) (node (node (node (node (lf 1204359) (lf 136354072911962) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 860285394489851912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061472918) (lf 8707709956493916209164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195179) (lf 891820484533469252) (lf 3195179) (lf 3195179))) (node (node (lf 13624369291) (lf 702645109048705048) (lf 13624369291) (lf 13624369291)) (node (lf 499749) (lf 909817291058266148) (lf 499749) (lf 499749)) (node (lf 1925315) (lf 7453331363877431509012) (lf 1925315) (lf 1925315)) (lf 3211625)) (node (node (lf 3691175955) (lf 136349911351324) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 1062960575552520266) (lf 1564859) (lf 1564859)) (node (lf 131407344877774) (lf 8560136017098110894116) (lf 131407344877774) (lf 131407344877774)) (lf 927831143637172248)) (node (node (lf 85837127663780156267462668) (lf 136351924682810) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 51132458688525) (lf 846751502910849032) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105583) (lf 972886383109128242) (lf 2105583) (lf 2105583)) (lf 102265520652346))) (node (node (node (lf 4630618117) (lf 83565970915344) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 738667311078342668) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 1044953870201847820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522875) (lf 8560199086184591867974) (lf 3522875) (lf 3522875))) (node (node (lf 1140973579) (lf 819738702581776408) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 1044940128319766570) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 7748542319452104507412) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 10330428896601853558792) (lf 1117015863359963164) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1728707) (lf 7231754255613330292744) (lf 1728707) (lf 1728707)) (node (lf 16712130775) (lf 945846087875969060) (lf 16712130775) (lf 16712130775)) (lf 837759151358033948)) (node (node (lf 221207) (lf 136353266909248) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 1062968268442927112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17249018081) (lf 8560136028093227171896) (lf 17249018081) (lf 17249018081)) (lf 112163272884288))) (node (node (node (lf 4765048839) (lf 1008892084880637968) (lf 4765048839) (lf 4765048839)) (node (lf 12684927117) (lf 738671709124853780) (lf 12684927117) (lf 12684927117)) (node (lf 6510321693) (lf 8560027921910960783380) (lf 6510321693) (lf 6510321693)) (node (lf 3293511) (lf 1044950569250947154) (lf 3293511) (lf 3293511))) (node (node (lf 3422724115) (lf 8043699234030272217112) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 101161445851192) (lf 32439015923739) (lf 32439015923739)) (node (lf 16712016101) (lf 6567806592340562624548) (lf 16712016101) (lf 16712016101)) (lf 89620666875920)) (node (node (lf 119307817394313) (lf 16911958062) (lf 119307817394313) (lf 119307817394313)) (node (lf 118211393151111) (lf 6567779555349635563528) (lf 118211393151111) (lf 118211393151111)) (node (lf 1121531562716496056) (lf 972885282792177702) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 138551552606236)) (node (node (lf 2214830097) (lf 138552290164808) (lf 2214830097) (lf 2214830097)) (node (lf 6107619411) (lf 6125057699778824273932) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 945857082992246840) (lf 3178765) (lf 3178765)) (lf 16911982656))) (node (node (node (lf 9739988966106397196292) (lf 4832362512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 118757188689940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 7453286327881157722132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178845)) (node (node (lf 1946361877) (lf 136349911203868) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150619963546) (lf 1044942878508122180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1639371844329750604) (lf 8707664933691781955620) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 123156241842192)) (node (node (lf 12550643867) (lf 138550679437366) (lf 12550643867) (lf 12550643867)) (node (lf 99740291179273090748661770) (lf 7305712368694143107080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140754468946156) (lf 6936804531906789441586) (lf 140754468946156) (lf 140754468946156)) (lf 16644595758)) (node (node (lf 352291) (lf 136353132970060) (lf 352291) (lf 352291)) (node (lf 6241689621) (lf 972875385442549772) (lf 6241689621) (lf 6241689621)) (node (lf 3490077) (lf 8707755018878469062716) (lf 3490077) (lf 3490077)) (lf 138552156643404)))) (node (node (node (node (lf 1335435) (lf 123156241973344) (lf 1335435) (lf 1335435)) (node (lf 1908903) (lf 882780300131205128) (lf 1908903) (lf 1908903)) (node (lf 136903762043033) (lf 882782498953134092) (lf 136903762043033) (lf 136903762043033)) (node (lf 3408175) (lf 8560199085085080240196) (lf 3408175) (lf 3408175))) (node (node (lf 15944059559947) (lf 8043483061248158040088) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 90166329573412) (lf 1499191) (lf 1499191)) (node (lf 15906709733) (lf 8707709960891962720276) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 12282175639) (lf 1008892084880998428) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705601592) (lf 14497079388) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200723048) (lf 7748515306650433257508) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 981891931351760920)) (node (node (lf 88521223348365) (lf 138550948266042) (lf 88521223348365) (lf 88521223348365)) (node (lf 59928551661581) (lf 972885280778911752) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056383) (lf 972888582132416562) (lf 2056383) (lf 2056383)) (lf 981886984287633466))) (node (node (node (lf 9463472261) (lf 918817891967762448) (lf 9463472261) (lf 9463472261)) (node (lf 1400997) (lf 882810539720867852) (lf 1400997) (lf 1400997)) (node (lf 1126021967331868874) (lf 8707908114877520871436) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440961) (lf 118760544108614) (lf 3440961) (lf 3440961))) (node (node (lf 3154239499) (lf 1135009370879770648) (lf 3154239499) (lf 3154239499)) (node (lf 1515577) (lf 909832140035276850) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 945837291782946836) (lf 16040911047) (lf 16040911047)) (lf 3383707)) (node (node (lf 101715094462613) (lf 138555109376028) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840311429) (lf 8707493781512778776584) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781975) (lf 1062968270321975332) (lf 16577781975) (lf 16577781975)) (lf 107212853280796)) (node (node (lf 86441664369572614215221262) (lf 1008926169741606976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197967) (lf 6051198665889813790732) (lf 13893197967) (lf 13893197967)) (node (lf 3195139) (lf 7748515317645549535288) (lf 3195139) (lf 3195139)) (lf 117660831105088))) (node (node (node (lf 13355786375) (lf 4295344144) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 860288693830090772) (lf 61026049810471) (lf 61026049810471)) (node (lf 794719) (lf 7231871355800711905300) (lf 794719) (lf 794719)) (node (lf 3244363) (lf 1062977069904658536) (lf 3244363) (lf 3244363))) (node (node (lf 10403094675) (lf 1135019266484568088) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 882808887433527356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 7453250307880231714852) (lf 7315742763) (lf 7315742763)) (lf 107214597963792)) (node (node (lf 7969714099905612644488) (lf 136353132675118) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266875) (lf 7231925411090868355114) (lf 8255266875) (lf 8255266875)) (lf 10939269166)) (node (node (lf 4362346521) (lf 138553095569480) (lf 4362346521) (lf 4362346521)) (node (lf 1089990970954113218) (lf 7231862344203410636812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3375377) (lf 1044936275599786040) (lf 3375377) (lf 3375377)) (lf 123158389325896))) (node (node (node (lf 10268778629) (lf 16643522576) (lf 10268778629) (lf 10268778629)) (node (lf 4094058533) (lf 1044916484390510612) (lf 4094058533) (lf 4094058533)) (node (lf 1153045214564909216) (lf 8707664924895688933396) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408225)) (node (node (lf 86321931657363) (lf 8264961085922410414108) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 909835982755938374) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726093) (lf 7453313358275015016484) (lf 15906726093) (lf 15906726093)) (lf 16644333584)) (node (node (lf 12550627467) (lf 138550679502902) (lf 12550627467) (lf 12550627467)) (node (lf 113813212455051) (lf 6936804508817045258248) (lf 113813212455051) (lf 113813212455051)) (node (lf 139105000063164) (lf 828760194145517618) (lf 139105000063164) (lf 139105000063164)) (lf 100066497396790)) (node (node (lf 1400995) (lf 138555109785678) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248672278) (lf 7231952416195958210572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490079) (lf 972892980850081852) (lf 3490079) (lf 3490079)) (lf 113262784806990)))) (node (node (node (node (lf 7158066364012550996100) (lf 138553498820704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515657) (lf 105012488011784) (lf 1515657) (lf 1515657)) (node (lf 1117015867454570648) (lf 972888579582279692) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3375413) (lf 8560235113882099269700) (lf 3375413) (lf 3375413))) (node (node (lf 10537246859) (lf 1134992878205108248) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 860290894061338662) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906676901) (lf 972885281584218132) (lf 15906676901) (lf 15906676901)) (lf 3375473)) (node (node (lf 12282159239) (lf 7896125283639350624284) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 127550328922204) (lf 1597507) (lf 1597507)) (node (lf 16846315731) (lf 8707745998485074772004) (lf 16846315731) (lf 16846315731)) (lf 136349642678296)) (node (node (lf 720662262378037388) (lf 7516782656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758980237) (lf 7748524298456525225992) (lf 13758980237) (lf 13758980237)) (node (lf 1958079) (lf 1044953872751984690) (lf 1958079) (lf 1958079)) (lf 136351925428282))) (node (node (node (lf 13221601413) (lf 1008889885857349648) (lf 13221601413) (lf 13221601413)) (node (lf 15906349227) (lf 945832893937762316) (lf 15906349227) (lf 15906349227)) (node (lf 9224371956382669815962) (lf 6789140490831622602772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 945866978596896842) (lf 3547567) (lf 3547567))) (node (node (lf 13892706439) (lf 83570400428056) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 860290895269298232) (lf 4362543129) (lf 4362543129)) (node (lf 15503777959) (lf 1044953870738718740) (lf 15503777959) (lf 15503777959)) (lf 89620667195420)) (node (node (lf 119309428007063) (lf 136351924568110) (lf 119309428007063) (lf 119309428007063)) (node (lf 125357547602052) (lf 6936642379230459625480) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905775456473) (lf 6789203551122010554406) (lf 136905775456473) (lf 136905775456473)) (lf 1008895937198424092)) (node (node (lf 1564833) (lf 136354475016256) (lf 1564833) (lf 1564833)) (node (lf 131405532684431) (lf 6936642381429482881036) (lf 131405532684431) (lf 131405532684431)) (node (lf 3293443) (lf 8707746009480191049784) (lf 3293443) (lf 3293443)) (lf 123158389325888))) (node (node (node (lf 13355901063) (lf 16643375120) (lf 13355901063) (lf 13355901063)) (node (lf 32439284424723) (lf 882786897200971796) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843423) (lf 7231889370199221420052) (lf 1843423) (lf 1843423)) (lf 3359055)) (node (node (lf 14161207443) (lf 1135030261601009688) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 1044940129527726140) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846266603) (lf 6936777502612443775012) (lf 16846266603) (lf 16846266603)) (lf 10939334672)) (node (node (lf 7969822190145161560200) (lf 16912351278) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259986953) (lf 6789167505832317108232) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980599003) (lf 972878685990748202) (lf 16980599003) (lf 16980599003)) (lf 113262784528430)) (node (node (lf 6510092321) (lf 16643915848) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 738667310877016076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3522833) (lf 7748515319844572790844) (lf 3522833) (lf 3522833)) (lf 16912769096))) (node (node (node (lf 5033271307) (lf 16912023568) (lf 5033271307) (lf 5033271307)) (node (lf 417813) (lf 860280998322323492) (lf 417813) (lf 417813)) (node (lf 1990885) (lf 7453313349478921994260) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 85772108734610) (lf 8264979100320919928860) (lf 85772108734610) (lf 85772108734610)) (node (lf 16980091067) (lf 1062958376529264710) (lf 16980091067) (lf 16980091067)) (node (lf 16980484301) (lf 8560118002699601379364) (lf 16980484301) (lf 16980484301)) (lf 878287699444989976)) (node (node (lf 1286173) (lf 138555109589046) (lf 1286173) (lf 1286173)) (node (lf 8634004080183119200394) (lf 972878683709046792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1056863) (lf 972880885550907442) (lf 1056863) (lf 1056863)) (lf 918834390481076278)) (node (node (lf 1351813) (lf 138553498402912) (lf 1351813) (lf 1351813)) (node (lf 135804250415315) (lf 828739303424589836) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227941) (lf 1044953873423073340) (lf 3227941) (lf 3227941)) (lf 1008923975214694486))))))
set_option maxRecDepth 524288 in
private def p24576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a442e5c6730b9530d628b86159d6218522e2c0b304b512ae255829f08f208242e2868a85df0c3c1774c25861e15841774c2182de068a117c1ef00fa08ba60dcc1b1c460d7c7064c1b86c20d7471c4c139826306c60b83891869306e6098c21070e306a610c38d18273094610839318253c0602080fa9dff0464206465b864a136c32d8efa9c530e3c1c58e289dfb06e40e081569df707bc040822e8c8f19cc3234ef9837207040ae4ef797520f9c5cc4b3787260e5459b4ef587e20fac5d44ef3890a121c2b64ef181ea062a308c497096a3b822edc1dd0b4a141c18680b3059619d433d86b70d4a18542ed86a31dde096c06485150a2e12a403e84d7045e184435586878d0e11e2777c507061a02cc12c446f88ae169423745798152027c2bc8059003d057e77085ab0b41056e0ad81bb02bd3bb607283de85470c2c15145b98b72190a347c3070d1d3bae014833484cb007c08d826505613ba63198ee78d6e1852772c6770bd71acc2f54ee382320572770c55d0ab6125276ec4e30a1d3b66043837e9da706c40644ed18abe15d2761c5070a2d3a6e04383808d630c0c2bb46998c7619f633f867c8d1f077c18e464b8ab205a416b433d80860cf20d3c52301ca09aa0d2c1a50372069a19dc479067613c22e4c4ad009e0d222e0ce6b00e216f62fe85b98d6217222dac037015507ae0f58dd30932320a24fc38b1d3507ae0f58b7f093e33ec32585b51b9216e424e8dd51cd617fc2de86991d6a37422dcc1eb16fe127c67d864b1cd607ac5bf8db906c2192c2da8dc9064a18042e08647066a0e1c6e84553875a0f1a2a7c5530b1a153a24fc1eb16fe192c2da8dc9064a12846dc8361093e37541c483350c8616e43478ed10991192e01480271db236e22dacedd090211f42da8321064636e46e1839b07660dfa2dacedd03d62dfc240847d1d8636e42508cfb07360dfc73585fb0b6a192c76983b306be370a76fc2410bfd3b7664181eb16fe021c5fe80230122357c250849d19f6375426b8e6b0bfe16f434c8dd11db70e642784e9b849a2ff20f5c1eb1baa127464141eb83d633ec2508c839d8636e20fec48108f60d5a0f5c4ed03fa130c0fd84a31d3607aa19dc6950d5e1a0a0f5cdc91d9207f40438bfd005a02446af84d7098613b40fd84a303d60034002848108f612a473585fb0b6a1a0c23c83231b860d5c1bb833a83fb07f410d8c8319f53b2610a8d469907120c240829304fa320c6ba803901b2007a127c1e102b107f60fe8ec91b563b6c2508db9005e093c5fe4edb83fa33ec0168bfd1d9209246d54ec983fa0a3c67d84a11b7200bc1228bfc9b9b0cd4278864504831aac34c41fd84823b2402a8d4703da07f2120c0571b8601240078dcd1b72090476cc4a119f50906007804900ae370c6e68db9093a37542fd85b50d0601546a381ed094e0c8c1208d5f09ae11e26e6c5fb0b6a192c2538323090211fc1ad834907ea0f9c1ed8dcc8483015c6e184a70bf616d402486010b82191c32583231db2375424e824109fa36e45fe835b068e0cd41d6838b1d66372276cc0571b86129c02a8d470bf616d40f681fb0d060c8c00184c3090213b4251847909aa37241cd833a9daf191c2e086011cd53b5601e80aa9da70eb41d98dc3094e01341a34ed189523b3e1088d469d9b14ec09182b09d8b021476246538ca61abc3204ecb84462dfa74dc49d1baa1354192847f00f6006400a8e9b17fa0e446e88eb50d2a16d43298371084e10a41ee8dcc9d3700640028e9a9d93086c67d4ec7805e07bc0fe4ec5801a00140418ec100f13b0e1f68dd09d83050409a81ca9d7f14842b5826c9d7b14ec091840c9d77194c35785ce820b00fc19e40ff820a001c07f4eb989a23ade29f85430b413ace1968eb29d6b13541c684f09d6713a4048837e9cc7035c06a81ca8c170e8c75445798326065c04f81cb01aa182a2bbc5770b1615e2305c1f50156007c0c981971cc517162e2860a9d2b1824327c6730c9d183674a860c9d631adc34f4eaf8d5e194a756c32906813aae2da864a99af135c26a8cd69d530ca419d4ea78d5e1832752c01502053a7626b8e9c9d4704640e54ea1894e0d1a74fc5b90d1d19362dc864c9d3b1a542784e9b874a0cea32dc36f0cb6184a24dc029004e008c010849b1d1a2f5a74cc4f11d2f194c74ac6af0d29181e35886069d271264748c329074a0cf2747c0d90205196e2e0865a8c1f181c358860e9d1b0ca419f449b89362f5c24c8be08c0b1abc3024e8b8d561842744c0db0205126e24d84a118313a1e33d8e858d4a176a741c11d0242007a08dc11f0236007a740c1150226007a73fc55f02e210ea73ec0b301950c6e183831a92db036413548b1916225b415d88c091630ae415f88b09cf706ec0e081a29b9739ec6dd838b1b9539ee1c783951b6939e60f0811702b939de0b68171070139d61cb8ddc9ce706f40e181a29ce30a3c67e4e6f9cde303c1ca8e049cdf0e5c1c98c0a97430d6c1b08ba09cd707ac0fe4e6983ea121c131820e9ccf39a47358e669cdb2fac13e8bd49cd30a147344e6b84ea0a2466f4e679cce39a613c828f19b9399e678827d1add399602c8e6380ba072a730c03d0205397e72f8e610046009c5db4e619cbe2ce40168b269cbf009401580311651397672e8c31072a395272ec397072630b272dc1df0631) (q (ReplayFast.packedGroup 6 0x3ede2b4823305dd3e361878f8c9f6b00e4359801e9f6732441f98de09f6300ec7544faf8bc618dc18e4f498abe3d227d6c11702b13eae0b881a29b9b37341d7466d8cda19da7d4c5ef0c753e9e05a80c89f4b05ac0b6801e9f47042c09845f39d0a17ca7d0cf6b01953e7e27f85769f3b05bc6124f9b88e23cbc0994f998b1a164c2ba4f978baa1a6a7cac23504a53e4e29985a09f230d947c7c509075d3e362b282ed0a3b14742d04f8b8a1209627c4c4c91d3e17f27c3c56905dd3e1605985070d5937366e680c89f0702cc0644f818ac216b42ba4f7f839e113c7874ea388c63a8a7bec0f901ee007a7bdc4151dc53de603680ca9eef157c7bac1711e913dce074812a9cfb39f428a4f7183ba01b42388f2f026119ae283866a9edf18ec33e84709edb00fc754466b8b4e19aa7b5c5e30bb13da674384709ecf03247778f659dce175a7b1c1c902a93d860f284769ebf046c1594f5d81760ec221fc56b087d3d6e08b82b09e77141479d4f59816a0ec41af85169eaf02cc7aac31b1e820322335cf451d4214522f4c66b0bd106360c685ed8bda03227a9c1bd0392055a7a8c11705653b4e769818c9e9f127419c4f4d82e210f27a5c4bf06b13d261ba843c9dbf3b7c2784ee583a63b927a3c377012515f677382588a3305ec2b5843c8a2714642be85129e8b07447a1c5a706353d062ee863a9e7f16a418d4ee588de3b940c64f3d8cfa186a79dc0b5075d3ce674280ca9e6f1a2428b4f35831a3b942364eeb8a0a0d0c1d84ea18c7a1aa273ece2908e1179e2f3863a9cb711b4714c67d0d4d373632f85d68d77142412d45ed9d0a17b235cc1c902b91ade23786b59d0e032a359c05100a6072a357c5bb0be91a160db86848d5b032428a85df8bbe1aa2355c0b501951a96072852304d91a8e001800f020515e601e857884cb0c44132469d86423732255c1ed09551a461af86908b83009c2e0442f88b210ba345c3911c51196e040865a8b8b0c342e2461183ea184233fc3211dd519ce1918ea0863b0c1c18e4259861a0962116c1ef04590dce19283728cc7076c73e434986460d22152c30b054908260f68208840f07b4103425b861a096a1b7c32506dd18fe1838e5a86330c1c18c4317860e0c5a18ac30706290cd61908334868b0c8c1a2434786460d1a1a5c32306950ebe22e83ae8b8718fc2e1463d8c7e18f2317c63f0c5d187631f861c8bbf18fc2ef41b78cfe06da2f7c67f0bdd18c633f86628bbb19fc2ee45e78cfe179a000c6310001180e31886028bab18c42ea45cd8c6217322ddc6730b75174e33985d28d131a9435146618d4a198230cc6a50c3119a635686688cdb1acc33646278d66189a341c6b70d0516fe35b85be8cd71adc33546678d6e199a32fc6b70cbd189635b86248c431adc31046718d3a19c232bc6ab0cad174635585d08bf31abc2fc43098d5e0c222c4c6bb0b111a1635c85888d071ad42c444798d0a11e22fcc68308f117de34584788beb1a2423c41b78bee06da2f9c5f5036d170e2fc81b68b7f17cc0db40018b8600022ddc5bf000116de2dd80008b6716dc00043098b66000216dc30905b50b5618482d485af0c2416b42d986120b621fbc45b07ed0fee22d83fa87f3116c1fc43b188ba0ec21b6c32506d90dc6192837086d70c941b5446d88ae11b2234c45708d111ae22b846a9e4f077c7934f1b861e3c6a19fc329067d0d0619483409dff118c77f4f09865e3c22237c1dd08dd1a3e2d4868e9df7136c77d4eed8a463bb274dc32d1d353afe0fc8ebe8c970c243254ed9865a3b622e4c3230b910cf6194833c820b0ca40824e91807e3a42799c4991d193cc60218ea8878311941e0443788c210da19cc32906710e0e196838292db07e44b642af86220aba159c31105650ad618882b487af0cbc1eb42f1861e0bc2175c30f05d50ba618782e8841f07d4107426783f2099a135c1f904d50f7e19783de87b30cbc1ec435986560d62208c4630821103e231840e881b118c20642ad86220ab2158c311056109be0fc826e84d307e4134426d83f209b211ac1f704690d5e195835686a70cac1a9435586560d521bfc32d06fd0e06196838087bb0cbc1ee440988c61022205c463081511de22f8476887f118421f443b88c210ea21cc461087110f6230843c9cef0cb473b4f29858a3ca275ec4631d79069e0fc81a69d9b0c447664e93807e3a4a797c6790bc71ab42f14f2d832a072a311c6ad0c453cae0b7819c897b12f425a854a9e530c44298811705613c9e22b85a908d93c9617b8f20993f3c941f583e7193d3c9665a83f31c353c8e2af857287b70cbc1ed4f21889e3c7278fc1d105ee058c0c54f1787e60fac70f4681889e17c678b81d30d02062c31f85f09e3b077c787442f82d215641e7842e9e3715841754eb19d62345c62183e51a3511c622b8470867f00ec19f4f198622045c1564f1788ae074c227846c9e2b3c5478b8185030e2c9a78bcb4903022cca78acb3f165a060c5c74f138b1a164c2b743db8a460f6a788c16d013e06721edc0e507b53c3e22b85a908da1a6418d42ed861e0bb2786c1b9038205521a0c04506813c2e78281e103820682784c0db07b93c1e69683e11a3112e625e84b90b413c160f081549e070cbc06d83da9d633ac462483e118993ac61f783e91a5d38e619783da8d23129c02684c900e6) (ReplayFast.packedGroup 6 0x41e41f183b319514216212852f0839420684083e319894206840908387c63132840ce6b0bf63abc83fc55320e941f61f18bc8a0f712a40258206a0eb01fc26a9074a0f3129c1af804d068d41de2548fdc94b3296473545b38c0e16ca83ac39106dd41ce1cb83349fe314ec7f8506f88fa11ec1d9835720db00341bf4e9980fe13541c88e9906dd41961808fe4a0af00b40138b2e94b3181c2fe4a3794b2415c1248a36a0af2964124905694930e245245047806a39aa52cd04715aa0fcc52c505787e628a282ac389209b13542785047a07a2b9c8238ae704ee2ad2823c27707e6295281ecae7207a2a1413c8a80a04f00dc813503d849228b281bd05d150d407610c8a32a037121c23f84d095ff00dc81b4af9892e134257ac30f06223f32577c64304020892564c3e715912b9e18783111f9a294252ec05720c5294650c902314a20f9c5344a5187e6286250dc007001e01e250cd023142b2b9c18783111f9a0fac52e4a0389ae3b6a321ca19142a280c321904d14a240f41cd8e6b143617fc57a8af904823ad250dca51042a286450186431cd62bbc2ff8241209a28541cd8a1f1d6a286a577c64314062bbc7358afd8bfa3a7c253835f0991286650c8a030c862bbc528903d15fe129c10a8a2506be2b8e7c48e6a943328541d1904c942b280c3218aef14a240f450a80651cd618042fe86471d3e2bf45718a192035285650186431cd6280c577904d070a294481e86010c8e285482b8a50942b415419a4a0394a208543218027005a00d48268a15074a280a577ca51042a411c80e8b230c86288c0138e6b208e4134300864715fa0e8c5774afd8c86009c826838515fa0cd2828c0271cd540768238a8b0c86288c013904d070a2c2e76f8e6a9517135c26a8aaf20a22c2a321ca51042a2a2c321906f1416008c5164a8ba0de4194321904d20da2a2a53fca7f0052008c51b4a7f942a00bc501464394fe190c826906f15170e945434a7f94a2084453f44c7894e131a53fd01d145a2a6c8238a9914a240f4545907314fe135c0f784a7042a282c829c35f20a60c8c2fc5073a09a0e148288a8d00fe2a5411c8a85030e41c604e8f971d69015602a9062a0df0844528501d94a20844321904d07462a1a50cca1506be2b8a309c6130ba64082321d04714a2190c1088a988c8741341c28a51207a085450c83350c863a7c108901d15152bf68238a51207a0d841ae8afca0db00d40148a0a9523123411a40d1819e03445409023152141365288211209941ae32785f4a0b3190c74f84c894330d6c1b08a18a09b413482c8a50a0d31214280506786c21322832c21514a1418e01c814900f1185680886150b8941761f98a4ca0b701340395059a0b2416c82e906187da2a5282fc003001e040282ed05904fa0a241098ab2a0b72a1c13e8ab4a0b30c3c188826904ce121c007820ea0ab0d6c1b09054a0af085450a5055842a286276bced706693736242820e8b9700a41af86010c8e19fc1cb83890b9519ce3018e6a8b97129c1af804d0bf618042fe8eab0b963a7c339807300e2131c0ea80b50a223732829c68d09914146187904f89d2024411a504d94a20ce4188904b88f6083c0018ea89f773eec264504989ae17e2823c21714a1411626d836ea087001c7565041890a0dfa2dec5bd1cd540fe22e80bb036d40f6188903b897e01841075039874a3cc281bc079206b003405550339f52062a818c07f0c02174c04e502f80ae0d62816c08109b60dc2815c07f013940a600380150155409e02b8078a04b126419c5023861e0c4454fc0e50a4609ba54ec03b1d5929f60218f3287530ea47564a5194a20c441878fcd153a29f413c8a9ea04301f404e4aa589ae08ba53ecaa5048629f2552caa504fa2a72553c5d10bfd294655383f114a10d261af84a7009a0d2280fc5910b36152a80ec35b2037129c264501987fa3c0a80bc4b306b1405606d8100954b0c3c18881a71f9a2a941f58a50a027126419f50118a0e1452807c5a71eab076c7aa43d5890e0d5c1ea84108a3b148428e500d83ca046423b858d081d3e3e05d8f8ea01704640ab4fd383ba02d47e98470a013076409685e30cf211c2803c17b0ad610ea802c5af0a99400e2d78ff89e833d0418e500185fe30927ffc5ad09fe3ff617f85749ff714e415a4ff983c611da7fbc5a91fe93e9e0ee8fa69feb077423842a58a52044415245f78c0617da7f9c5050a293fc609184109c93304c3458e15072e39227f7c0e301be072a722ce4518620e2c7124e5d9cba38827f6c30f02de072a7f5c16f05dd3e8e0368fa29e8f05b405e8f469f8f04447e34fe99f9a399a7cec04302013cfe1808f9c90cb077c79f46178572219216dceef0c2e0b6a7f3c14b029208927f2c1e318413f8e0ed8eef0b4e3b9c319831c9fc305942248ef09da7073c2ee85ef1da53f7e74380c88be717cc0644fa1839e03bc0368fa102653f667ec817504cd3f7602582089fb701b40984fd9834e09a4290843a9faf164c75f82b09fab00e403c4fd3875e1986330867a9fa302a417e8c209f9f02a40ce464b84ba192a7e6c0d904cd3f2e197832d08713f260b781a09f8f14a4151437986f205e421e4fc580f23f0e00780fa9f83170c332462780ca032a30bc6270c2d3efe0a580fe9f7b012c25486ae9f773a7c23c4f7185763dc27dcc5970ae9))) (q (ReplayFast.packedGroup 6 0x2400b80aaa06b000c81a516b89ae1a728b4cdc31ba60d6c6dc498b85f2262a8b3c2f91301425e2ca858f212d45960858784a2c7036c07e516187163292677cc5104fe33ba4dcc4451371436e07a90daa2bf09f463b4bab9c422eac1ae8e36a2bb09f46c3515b9bfe37841b08b8ca2b312dc1a9514f88f6453a8abc011001a000c105811b00c5455663c827f1add454e4888445137525ce086810b12e50996844826492070bd417d8902a2a3169c4ef44af892e12ba8a7c47d0a1d3ea60e882fb22823ea40c4493785f624da480c2fb05ea24028a2c2fb11e116762cf85950b3a163c8a2514d810a020c0e5514b80060014060514981c20b7c133514784ba3f1a8a2c4b9041d450e07a8898a27b041c15a511182ca06da096c44f0259432e17d8fe0835f12dc88840f1889e03c40ea806d08d644f433b81af219545060e882fb063144fe243848d0a1d062e0c58189071e3e3a778c16305f23bc2890c1f503f20aba096c1cd08da19e433b85e30bd6448409644af895e134286ac50d21a944f622780f108d63cbe797812aa273048c89c8ff0981f37d46078de6a17b0afc85e513b9baa36e41cb8bfca17b075c85e51398a460ad289bc2b9183542f607782fb217944d601e80fc88131034204812106ad44ce197832b081138be0fc832f0a461252692c27f19d13476692835d1a392e765ce8e2f06c23822898c17107b944be0b8819ea25b074c424440f8732305208ec40f023a1022865c5eb2195423e847809ca257005400780c0a253048c15a4ced98ea31b41af8b3a87ef04441fb4c7599da31d22e6c04d069217340384ced84fe0a4c676411d823a0f72873c01502da439a893c43d086e05d471c51258bce437a88ec5a508e131d663a8c4e98db31b488e51238666114c0788ca098370bec31f4ba198362e82689c36106be344a88bce63024927ee0eb80ef05f627ec09750cd8906120486650eb82f605cc1ee4ed7873e43aa71dc123056530be2098550976b2ed4715835d1c7506ae01a8ed68353038488b41919cae30bc1cb8e22831f0e6c21e4133831e06a40c8412f826606ac0975121835e062a5f9c27d17e5447e13f8c3aa23b311413f8ce2a23700ec03c4d2b9a3e2f8c1c58d2aa23305ec1785107a20e34ac68f83871a752eb61c98bd697432eb45d08b96a22f0b7c1364f7182163dc2872d0e5194544560ec8470a21b33cc8868b508c9f0e2433f45c98c12193c2e4511387220eba888c3b900c20d5a881c0052205443e5ac8d1906ba3482886c35d19e9442e0128b5487f30d0c1fc463f83be18fa884ce6301f538461af83611c2118fe2d48f6f0c7d441e8838d1b071a3452883c389072634a22dcc5b90cfd30266048389180944168828d1507222f5a882c39707122f62607c38b181d440e0068078a183430403850eb876a3b622bcc1f50af101be013806e9f3707647cd426589220992874c1db21d119b6220866ca17701f485d46158a0e18527d1c1d51f453d5e0ed8f56a1c70384871471583a61c527efc1dd1fbd40fe186903e9f2302ec7c84f8383b63e0a787c1dd1e1d422608f90eaa0af045c844500d806a415a7ffc41520193eae2b08ffe9ef7078c7d54e7f83ca3dea31fc5a90c7d11862308e7ea20300d419a50ff82de0bc287ece63020543ee01c8149020143e625784b10b4143de0b8843aa1eb122424084d0a1e7017c1aa50f1838206ec0cf43d5801e04741ea50ef896e0d5a876c05b039543ae10582b2a1d30c5477485c4a1cf04040cf50e587da0fcc6614c6d84fa0a4c6364c7584fa0a4c63a406f8b7a01ba871c1c7038a438628e826ca1bf075c09650dd83ea0cac25f8ee08e2b111423647138e261c5424a4df183a2076c0eb882c9bbb37741c983891be137766f1838d1bb9436e079889ca1b303d4079888ea1af0f3c2248cb69eb3141405a863b0c72177431886891eb2032a86ac50b09293f7e0598fdf08dd434e05a8505076143462c785950add433e2d58548a123141484850cd9d020552336c42f0cda11aa865c1d30315410e1ec847f20850d062508340a19341e4863c64f0c01011625080451d1943160938100a18716f403950c18c0a171a85fc0d9007a04022e6c5cd0ca141260f79048a17b04b44fdc5e7063124d64fd8934a177061c04e50b982fe040a85bc01501f527ee4fd844513fd42d606c80faa1670d8433f50b1828e0402857c36120b13c9e0ef85a9063a1a6479350a7a14e0cd27e0c3a30add3da67e083ae88cb3da4065445f88be11941e550ad81b209b2855c02d1cd542a602784ad068d0ea601f849d0751429e32485d50139429600390a388fe3a32850c0431d19427e24683de89d302442748382a13b036408048db913e236c22288de9f1702ec7c5509b8606068a84cc1d31c5211b284bc3030ae942562d3850503b6424e79b831ca12316942378e299c52145a847c5d10b6d0c5e2d383169e6f3cdc31c508d81b23c02845c0db07b13bb61978eec9ff316b47fc42ef8ad605ec1774f4b80c23d2a844c2c105652cee59d827d04fe2ce259dcb3b05262d3a843c55f086d420e2748380a1030ce483ec03f00760114021849d066e1264654c00500420fac654409b80fe0e4404d4ca999520f8c6614ca999520f8c5a44cb182a204fc0e54ca9a0fa420423e908319520f8c6584ca986fe39ac2fd8eab075a) (q (ReplayFast.packedGroup 6 0x3e4e8408ea89d5b0464297841708193a563308ff49b4714ec8944d9d86c2416485946138c262a926cdc5ad08ed07be02684a7064e008c0f7807d09ae11e42fa864d0b760f441a44d95897e084c766820e9b230ecc8794d8d870a0f326c4d0791d2a41ea673c3b316b90dfe1cb837f07323622639c51b07b90dfe1cc837f18e60e147984ca9a0de0ecc7568003000a41041ab4b1b87660d5a1bfc38506fe001c754437f9b1a2c6c1cc8d9116360e14074839109da02548128ca9067211f41c2834120de3aa4002907d06fe366c1d68ce6995301941a08d95067232a47544d91870a0d0471c8d9d07fa36448128da29b2338e41fa8ceb1b22420c1a44d8d870a11fc19c4ce799ce36347c2d08320f130d61d6907896370e141cc8fb116e52c5e13e828f052631a2183c3f31bc5025e05a81d1060e11748c6863b2222025a1d7c5312391025e31c86890c7618c42ee85a703b63fcc28280b5075e032426a809709e23a5c1b84ad9839e02647c24ab98a0e30d47774aad85ee3d12549c2bd1d411836278860d1df529b68c28ecc948329b456c8b1b14da2b64549824914812a4e55c8a93155a2c5c1cc8b0589e2477434d4ab994da3e4a556c30f09ae1354556904f160929b655c829114d947462cb85910ae52ae618783111f9a09e455c4b1b84962c6a832c4970a013e4e1218ad89e5b12341ee446388c63e4a1d3c47f0a0106b67318101020604e479640cd80724742063c0c7035a0332180c5610b5a419418083a70ae916062c082d68afb06b42be869e9da305c4768824d0345468e29885509c53141c2d28e291fe932068d18c80a3fb45d47f8470d8f5e1eb400f470b8e1a1c2c00f48d5857e23528fdc4e1070147e645d82bb12c947be26684cf0929445e88b81ca95ab07dc0f982529583122c24184d0956b47bc7064a87890a11f426845b38a620ac2103c5b3040d28665528ea70bf642aa50aca15143209f45434a15861e0c4450a8ab49433286455a82191582090c1388ad4942b2a7c50a51f783ae076c41f51f5a2ee15c28f9c4d709e147c60f7807d061147be1f38e3095fb2bf482846999fea1a648c645e982e2078c0d0442f88923f842f4842e82f312cc1a9417582f205d28f6c11923d707840ab437b8ace12541bd843ca3d3401c18251e782f615ac176417582ea007a58cca6f163147960e48410a3c712cc208443f82f610fa2b3c5630ace125285bc005216d14ce2588533092947861f68b1894df0fc453751d58b5a15ca329c02f23aa194c19a51df8a5e15228eec6032155476e10d8a169dbf135c76f51d588ba11648ea51d9869612b410b8aa0a3af003c71c436b88ba116426a836aa3ab01fc1b651d181b6007a857c00f0416099a1b8c4d506e1420e328860320a1399625490ae9ad30c4429885a09acf02448414b5d80c22d7268ec52f0a95344e732820e98d74744149827d18d52d8e6b38d6906be2d8a5abcb571a2634728e9c153029633b25aec4bf06ad2d5e5ae8b5506b62d5a8e8cc4304fe33828e7c51d04d1146e28f851b0b41345e1f18d169a5f0f9c69751cd872a42ca35dc0bb0d753dbe2d48f6e8c6b17ac31a83148a5714b429584948bbf169c33185df1d853ebe0ed82bd1f5e3e8a8bbc4f522ed3d060ed8f40a39714c41629004a3930b147a84f419e82032a7edc1d51fb5179e2f3918c9feb16947fa437d86fa0f028e3c2230a9d447e2d5856e97a32edc13f8bd0999f447c66751c5880e017c1ac49fb857e27ea204c47b08fe102408e83dd001e0d5a8e1c4bb0b41470677e819ea37f16bc20c8476a1cb15742b74f179e2e43928dec1db166946ee2d389c693ef11ec746488b93ee3fe40f184770b5e0f0c7e8888aa3730b0473c49f7a36227da8dbc1db06352a9e8558a01954e40824fbc1e307863f4420c888a9333268c17a89909117266444589c713c627dc50082f51eb3076c2d38f59063546d67a080c8a367045c0aa51b186063e7a8d7c21305693dbe0ef8f6ea35b3e2c7c786310c3542662d29098a35716944e2517d83aa45f289cc53b22713d762848f5c87ab14cc1ea4f4d8abe3d3271dc53b1c753b5e2718ed69ed311747b45195a32a4472877c3b921dd30b67108c2d0716390a797c1d91e5d127624e833ea35304c472dc5e7062914562d28e5b0a293a86750918c9abb135426b8d5ca08b12dc1dc850e966b3a847a14b3196620d6c59a4ea19d423922040c0812089430602590c0a34f34bc1f58c4ca34b012c0268cca990331ec1f38c80a3470fcc1f58db6a34346845a083e7168946861f983eb1729467e025806ea33b109420d81190821466e625812919f54666740815ca2eb148c8ba519780622d028cac5a51c513cde2d38f371e89464e0aa815b0232106a8c8cfef07b1463e65b83e7194146362d3831c9edf3dbc3474c1d86ba307273ec5a51cf9462e0ef91898b5211c434c8864a30f163c2cc854a9e6b3a847a14e498b4e145270cc1c10392024c7404c1383ba3cd2345cc131c921a2c1cc83951c313cd604c84511e6946163528ff0a307013c1044c0b8132112c6055181837611da488c2f9122145fe20a8158a2fb075c0e68848a2f731e46b7827b19e145e60ef8470a2ef13ec24a517581ca0f728b9c877057e210a49cc2b91271185e30b8876a2e300dc03c485385f6214a8b7c34f00c545b626a833a802f) (ReplayFast.packedGroup 6 0x110a3a7c20104b51d2e29882b28df3163437c46d3805216e22f0c4490bc11b461c286d10da61d3a399cdcb17fd1c966f183e71bf11be62c9857286170c2c3dd875e8da73f2c40a46d188a61fc2364cddd1bea379c1c38e048bc301b45a445bf83ae4632234c01d001603f436843f7879e0fda1b2c5070da50c2e28285090ed50c062df8301103a115c195832f104a481c39984690cea0c2c1b288110ab21e842348301103a2094364876f0df20c7c2ed45bf861a1dba234c301103a0d944088441240e11a21b2d08710550c2e3418527233a0942180c82b0fb6421c4088c2d0ff21de4843881121ea1f6c41287330026002c195832f06161fb418080790f163fc45ce430b86520cb4223836506663852180c7250fb6004c194800b06561be403c806d06022e645d1835b17610c0637c81d5016a042c185908710221164224874b06021e840b48f690b7e10a42f08f7317511de6195832d065e1de44028343079e38b41b28e330fda1124445874a985b43d43ed80130652002c19783c30fda111c199912f00f21de48c28804984f17743314c1f987609f462c4b9f821a437a35ac1dd0d692e765ce8805068620445cf872500da1be25cfc32b065e2e8c2148b9e973b2e741a18804973b0ca4195832d1739305e0598766982b0d7c1b08e0a975707840ce81c102b12e9e1a18f5c8fef169c28b47c38a0e1d9a3dfc0991fbd1eee28387f68f6f14c42a641c7838e16823d7cc2718290dce29882ae84a30fa410d825085bb05bc1744001800219741b9425184a20b7419783290f570f8c70d42dd87da094612883290656388471b835b0f5e394a128c3e9003a0ca4005832d0f6e0b743e187ab0f76388472183891caa09446fe8281051a1efc0808cbc8f7711347e588151f963fe4223880a8f570b74194832d0db91df6722877d1c260e4460a46dd985a1eac709838f18290b763dd87b7003a002c16e81010db90b761f482dd028e1b7252cc24907550b761448491003a0ca41968ab51b7209b488082cb05ba19047538a58956b09f46ba4a599b923bec6af47bb8f760ca46f0832f0fa30f9c6fb47c3803a002c08186dc8f7f37440a38cbc8f770a3c3dbc32f06521ece7838d328f5f088c1f4477d87121df23d5c387072a307a3bec397183d0fa6194832b065e2ad43be829706520cac1f48ba1042e0884248801d0f560d746dc8d4f053209ac6c347ab86520cbc5cb83e7174d1df63be832906560fa45d0821d221e085c19787ab172e2e9c1f08baa8f570ca4013835d1a9e2964383477d86560cbc71883291c1a0f8471b46ad841e08922dece6521650fa619487ab07d22e5c68c83290656383422185bd15fa388a2dec3290442085c3be8db887d30fa419787ab07ce34b21f4c7ab0f661ebc2de827d07d116f6195832f0f561ebc3d987b71fe21f4c248801d04da0b2c904832d065e06ac7358601079e1f6422186e10eb6191c71e85a703b602cc283864f07161ab21f4c3e90656363c00e800b0b791ede248801d00160cac135827d1b1e0fa42dec5bd218a416a1f4c32f1b320fa463847b3892200745ac87b304d61eda3d9cb590f661ede13e8b708f670cac1978ff10fa62e9c248801d04da0b2c1e792088f5f00a401a8b588f570ca410c8211048a091c3ec84430dc21d6c2d380b30efa2ff46dc87ab00463d023bec2bf05721c243be83af0fb51eae194832d1baa44ec6e4875989aa1a72399c5070edd16e62dc80728e1b164c2c5854c8e0f12b48c146dd86520cbc64f44438fa21d6418686dd01661f0c60b8095210e1eec22c84430f7e1ebc3868733039e05941e180c90be61ecc3d585d70e0e197c90047af8f56006460b800b01561f4418187af2416421c3dd832906560cb41978333078e38741e7824d0f6e425c7cc91e50781482e3e890870f7648443e890870f761c3422487328e1b02a460b44438fa2421c3dd8c17012a1f0c3ac86dd003a004c00c800b1fbe110c222870d01521cca60bcc170fa2482c3df85ad0dba0cac196920f24261ebc04c824b0e660f1c73983c1242b16542b95213a41e13fc3e84c178fa2483c27f8c170fa2421c3dd9211888e1eba60bd20f0fa20ca460b84ff24221eba905c7c30fa2421c90787bb09da1104905520d812a0322905c7590a0e483436e47798232482a383c10706560cbc7f8920b0ef2042c383521186661eaa842c41d210a1042907c329065a0eac34587aea41b077428a520b86560cbc20a840aa4130cb41978791087e1f52903c81d0b4a2092902cceb04ea33f2843c32d065e421a368c6d10e6d480e6fd8e0307c237928dfc1e5237d480677587b6a26714bc2099132a3ff07040dd81a0994338741f58ca08dff39341f38e208da31bfc009832900161b4403c806d175247245cc83e9169147261f283e116812ea6194832f168a2ea41f78b94a30b0f3c70e4fcb82e23f2a897c333225d20562238814a25f0ca419591299c4e2e641af8e0ea2233e9c7b28f8a99d30a3c67451059c3a3d3c72850b18a3e0f5a7d6c2c51f5934ae8828d2aa10707848975081851e0a4413c8c3ca0fb0bf4795506f856612ec29d902e961f0e5c1c58b0ea083023c1c14ca9897614bc817496b873632a226fc4dd09be168245fcc4b04fa31c244dc0f301ea226a457c8af05760ae445f48af915e0afc4b54c2787ce309a7f9c0392161)))) (q (q (ReplayFast.packedGroup 6 0x1bc60fc81f70d9a3c6c116872f0f321e3c0e986d901661e742838eef0c361b5c33e85dd10ca11bc0c380c884bf07dc0f98cd303f235540fa8d3d03d2088410f8d6516c212a401385f508f216ec303825f1fb91ba631d83148d9b08b436682b70f9a209c37d85070b4e076c37446ed8a0e1b5a374c6d706391b863b986c70f3d1b5e31c86890c76177411681f303ee39243548f828da318cc773863b061a02cc0ed85c505430a840db44ab85ae12ac16c46cd83f207cc73346c783f207d416183728d8318ec3188f8e8d7700bc81046a989da025412944ab845612aa350c10103491a1628b80650986089214fc2d1053a0a7c342465f8db61b6417b86ce8c7b07e40fb90fe8b0b161440484490e7d161622784410e7913660ed918c8897368c21042d59c7243da116c7710cce1d54116872b06060b543ab82f503f207cc18ccd0d04fa360216ac771045a1cac18191b10eba1134223863c845b03d43ab82fb03a21da42d38585063218e434486330c4a18ec2f787710cce1d540b18f1f0cbe3ea416b82d50aaa160c26c807d089608b43b28ea708a21a548f98e488ccf07e40fb82ff1e35197e3ab82fb03a21da42d38585063218ec2f781f903ea3c7c12e87510cbe1d942258593056a041c08b90bd0e01197e0fc81f51b461d843ab82fb03a21da42d38585063218dc2f1877108a22e7c3ae870109fe045c78982b488971d5c17d81d10ed2169c2c283190c7617bc78f844b0ee216b4125856e88971dc43ab857709fe1d74262844b0c7b1d943b185e18b5a3c8a2c2c75703ea0afc15c87010eda0ebc3a8458183f207dc17e82dc898b114478e449189fe02a456a448f83f207cc633827d187d12262c082a2865305ec19443f98686197c33383b10b0a0fe2240c76f1fed11a61fe8f4a810f021c76a44438b32163c2a4443f8a5a13021f4d10518520e4471f43d184720bc21e7c0290d390cbe224844f13f10cae0e981d1039e21ca194c1f903ee15ac178430b83a2073c36d43018002072405e80bf02ba03340ac42519be20c5200ec5a72125006600c8b8706be379200cc35d06b62e42009c1d70bce437a005c4191ff1000612883010026002c000841900f209440008301083244cc1858fcb0032002c00e810106520cbc3e987090faa03cc1e78c9d07da32da00cc00b003a040400c832901e60cac1e8806d0dd20f3c37643d1a3922d22195c32906560cbc5d48ca706ba327200cc30109221204247832909120cac19787130e2e0f3c00c8ba90a8e305478b430b80160c0400e8419020244cc2488481091e1224197846906160f4438980f521ae1c5c843872887a303bc180913307a2421c1f487fd0bc21ba21f4c32922460cac19790d70fca1bb41e1806d0fe60d0c5a143d186520cbc21f91a086170c0420c8469001600740809133065e1f4c38480ef21ae1f5484387e2800309441e887d707d20c04195832f000220047f88ead0f061c6422186f10b4e3eba000c00106520cbc1fa841d098a054c18544c587ea10743eb8301058e00641e7880b210e20821e8c3d1088511861af8db287d30fa40938013001601e43ec86f500da00741948101175247240798b48887f01b437e43e988860944180871d08320fa21fbcc0106b62fe21f4c81907a300047b74365889a3c9a196cb7b06b62e0a18fc35d06c2371a185c149190101a620c91ca80330004194832b065e37046db835d16f90006180832906561184221825100321064000881903be1dac37a8ff70cf64624742866300ca01a41e887868003110c2d3800103be447433d8689065a0c2c18f8516865b0004230844303be447433d86891d0a46242d3801906020ca4195832d063e145c281850706ca0f0405680cb00ca01a43a983d1875e084410b83d0863f0c7c23084c30002110c0ef918906520cac10a821107a30a045ab431f860200641d780010886077c8c4911d063e01a43a986d70d82176c17a877480d30ae4221400180020944180801908321f0c1978ead1002110c2d387670de23b0c350869f07d219a4773880b0b8a08041d7878300cf14a41fb400184a20c0400c84190f861b1c1978ead1002110c2d38461063e0ca4195832d098a1d9c37881db182e0f2c1e683ad070a10fc100825b0f16186c03480671b3a0d7c2ee8e0b1c1203241e783d100fe000426a8614887f094418080190832110c1d782b90f050fa6354863d04a20c0400c84191032110c196832f087e1e6c5568fcb0e810066009800b00f2110c3af871d0b4e0adc38186cd0a0e00641e5871107d2186c35386bb1c92145c10084ed0986089412286e080331d7c230801d00260064194800b075a1cdc1e1870b06661b44897821d0512346a368c6d1088e421c38b473788861d7c36681db0e3a1c0c28385a708c20ca4195832d0e320f348bc8e291cfa0e1433d84c51d0a198c7c18d9d06be3a6470446e186520cb4361c3ab078d0fa605a83012266118422181db0ebe1244240848f0912177431880cb1dd601941f4871288e30f041e544618ebe1c24221830104a210643eb832f1d5a1f4c3f186e103ba16a4238832f0d861f5490484610e6d1b0e37081dd0d860c7c33687910eb6176c3ec43e988320fa239bcf250e6d1d3e283874e8f77162c2a547a18b56152a232c0b508c91e2e3318f650b891de61b08d6a8edf3a1c331475f857e) (q (ReplayFast.packedGroup 6 0x1bf630f819e836306c40d982d88de30784786819c8ddb09b473346e39b5a36a41f08da48daf09fc66f46cd817e007a362c1b302611ade0ee86b6868f41ac1a346bf94da2d7471d46a981e60afc086912506291a8618181a48d33010c80a45c98b921c1a25bc4b7238500060009176819b0004066465f800247ba329c00123e90dee000837a8acf00042b34533800214ca0bac00102e9187e0008fa48a570004295461180023d7a2f9c001233117360008e188b0700048ab457f800243522bcc0011ef9155e0008fb48a2b00042bc4495800218420afc00102bd12460008ee08237000408d448980023a02228c0011d05007e000801e8613000424a42d98c6e18cc31182d8852b058c12e82950c3e188416cc62509110b46005866706061cba167c10302b50a7e0eb91a8838f07140e3429b83b60c7214cc5070fed09960308d9484bf0e2c329425783be1a6205cc493017108a62af843c83a7077c8fb41698b5246aa05cc53504c902de1af85cc80df0bd4488401783a2432a005c1d304be01bc36d86e300160a64377400b845a01bc37985070db6074c366800b0d96075c59a84ed0aed002e36680171ff201bc0fc801103e6120c245825700161b7c268835923a6399a037c25f016e005c366806f01721fa414d81e30b5a3b44406845902d208a400588228453005c05c81db045a02cc186871b053a069404a824d045245942f9429d80360024080429b83a6205c14cc44d1e3902e60ed81d30171097e00b84910d99095e20a8ff8845308b405986cd061a07e40fa8f99227a17ca0e9c06f05ea02de03781f903ee1b3478d822d0db21e740ed85070dae463415c86e080df1f0436d806f0f7a074c05b406f83ba01ba0e9c0170d9a002c3e340b7802e006c0048557049a1a82037c22d0a0e02cc0f981f71fea39f433d84ed1d0a48341294017802e1b3c05b822d0e86141c39881db00dd02de0fc81f70d9a3c6c00b872f05ea1cc200bc01703f207dc3668f1b0db21bcc36d8aad0c6608b42d3865f0a0e058c35e81f301ea062405b8c691882087c139917a8313006c0048102816f1894116830d03f207d40fb8c5d14b631a462a8b3f05a2012c255868280df1b5c7a14017816e01bc36680170b5a155c276818903a63c8c40641d38cd608b20c4c55709da08b405b806f0cd6093403786cd181613fc3f440b99e861bb411640b780de1b340fc81f71e361bd43e080b7049a15da05bc1cf0d9a08b40f981f704a613b427f87ad15b202642bf82990f8e1b1c3bb406f83f207dc3668f1b05f20bec3c7401780de005c39881f903ee1b3478d87bd03a61f0411681f3016e094c04a865f089e3f7a05bc22d0a0e13b427f85830a2901be00b82fb002e07e40fb86cd1e360bd43974017802e0a74037872d0eee16a4366822d03e607dc262877f09fe094c04a8f570da901be14e81d304be07e40fb86cd1e3601bc39782290f1e08b405b82550b5207e40fb86cd1e3607cc262879309fe094c04a8f550db102de0fc81f70d9a3c6c1168865098a080c31d8793036202cc05c80b70bde0622114c1f903ee1b3478d822d0a0e1e72037c1f903ea01bc12e8d4084072194774825a80df097c116822904560a740e986cd03f207a412a820504ae0a7c03782d902c60e1427f86bf0676360a037c8650c7607e40f98cdf045a080c0e984570d9a0c340f481b70216043c14d8d6f059e13b427f824d17d6087c0168b6b20a201bc2fd86f10d8a0c22167c1f903e6337c0fb8253012a16a410f8b6b1eaa01ba14fc1f903e607dc3668f1b0e621bd436d87c10b4a304c3d684ff04a602542278ee484af08b412a825708ae0c341678451053d074e0ef81d30e6111462d485a50f810a7639f829d045a1ef437788170166403a14ec6cd03e607dc04a825309fe1f9c04c86ee802f114437784510f7a1cfc14e87e703f207dc3668f1b0f32097c11681f50132005c5f38257102e1b5c556429d83f207d46d187ff08b607440fb86cd1e361e640b1822d09fe1bbc059829d0c760c5415b837310350a76366822d061a07e40fa81b7020e0a72228c1f903ee1b3478d81f308a2058437a82d909fe094c04a88650c761774354872f0d9e05a47d3873d1e921cea354c16103f207dc3668f1b02c6059436c87971f4e3d243ca42d983f207dc3668f1b05b21e4c0b1873885b307e40fb86cd1e361bd42d481b10d523d5478e809907320b6237ac78f02c61cc2378c5a91eaa026416c46a98d52058c36746a983f207dc3668f1b0e5e13143c7418983ea07cc66481f91a821b340f481f7070a13fc1298d4d012a135c0c486bd09e2033c01882410b6d1146366855709fe114478e87310f821eb42d28c130db50b660ef82d904591146366855709fe13b4116858303be114416cc2d90e85114611684510cd61fa22c1c73108a21eb22abc5770d990b662838b34853b3e6415a4299845a02cc18681f903ea2f9c5f5829d0be5097e378825f0f7a1cfc11686ef102e3bbc7748aac84bf1bc411681f303ee097c36d87310f8202cc0e785a51dde186c77385dd0d3e0324354901084bf08b40f981f703be097c36787430166141c777861b1dce177434f80c90d52392212fc6cd045a07e40fa81f705ee058c69e8d5510ca18cc773862505b2160c2ab8259016602e405b86bd04be13146ac86e3053213fc36a8f99055d) (ReplayFast.packedGroup 6 0x9240db82cb019615ec2d387770f9a097418186f50e62062416d80f506d1032e0db800b045a092c283834305a60b5403580cb0eee09740da83030f9906d6165800b060a16ac37a873106ea073c3dc8559045a02cc00582f3061a0b5c314862d0c5618bc31186190b8a0a840da858705450a861508588819706dc005824b06860b4c16a82f3062e18cc31282d106521e3400581b700d60b54169834304960bcc18b86330c4a0b4419486390d120924065848300120974325842b0fde0c2c409442b80160bcc11681f920220dfc7ab432980160bcc18185ab0e5a192c1ba873c85a30b5400582f3062e18cc312863b0bde01ac0ed82cb04960b4c0bf83050b560b441ba8fe10f010b460b1800b05e6097416b85550add06de005824b06860b5403582f3036e0bfc16885ab0f1e0c5c194879706eb157c2b743298c7617bc0e7800b05e63f820dbc22d0a0e0d0c16982d500d602cc00582f3061a07e40fb87cd0f1a1e8c0ed85a7062e1604194863b0c661d3422c81650da206dc341810b02221554393880705e20b1c20b91c71df10d0e1ba83430f3d0dd6169878910460b5403580cb00160bcc2418009049609243e383170c661894325880f10520c0c3a3842b0fd60c2e1ba830a8857169c00582f3045a02647ab43678b9e4082169c2d5045a01ac059800b05e60c340fc81f51b461b1c1b3882310061f1c283845b03b6169c18b8fe30c7618cc21581b705a61a0c29390570d521c82215c1f503f2368c3638803020e043415682c10e410d9e14b86c70dc20d0e333882885ab07e40fa82b705aa0dcc78c8721057e1f1a16ac2d50016092c124836706860c0c3e6822d0a0e0adc035800b05e607cc0fa81db0b4e3d0c31d86390bba1a24342866286cf1f0415c878486870d0c03581f9003607cc24180091d1a040c635836703f207cc0fb877704ba03d462c8369987a31dc1158bba86cf08b428381cf00160bcc15c8f431e6e1dec31d8361184d0d0e39882b90e590b5616a82b90f1e199c3e642d98a5e153216ac6e10cce1e32167cf8920a1094613e8d7917d208ae1bf82059dbe42aa0f4c1f903e607dc6a9827d19a101ae37b82510036002436386d500d608140f4870d0a9e088c0ad81030926006c0f08ee305a9081600586cb05760d0c21541e980160bcc0f4406b84a2002c17986eb059e0b6403581e988321bbc8c586da80d71b2c12882cf0d8e1b5435e801100121b7c03c85810db20aec11681f903e607a40fa81f704ba2da46a98d3f19ba01ac11582050bee39aa16cc6c70daa002c17981f90e1a153c31e82230db2097432586290cd20b6436582bb1ae90b660f08ee300ce1b9a167c6eb0d8e1b5412886f305b2130c11182cf08560d9c386836888571b3c00d80090d9603ec077848e86d307e40f981f503ee049c77c82f10db209745b48d3f233e3372167c6c70daa006c00482bb0d960b3c1b3c6cf045a141c20c86ef0b0a426216cc6cf0d8e1b5412886f303e607d4112854f00ca1b6c00582f30572169c18b89fb0c761b2c33e84190e2a1bba128c6f300160bcc15b86db062e1bdc36382c70daa094438886d884a31b2c085800b05e6097416c81630991062e05986b68197002c17982510316142474a918b04a214243d8818b03ba08b42838f3b21a619ac7c88e7d06ce0c940f480cb09164242065c22d01960774222842b085a0da47d38e850cf644721b4c32503ba08b405985a508ae141c00582f3061a447423286750046013477386250d06184c255825a81970da40ee80b30b4a3bbc888861b1dce19f42ee869f08da1c540659011004641c2335c50904a21ec479d818b045a1694335861b0d4e3bbc8088697071a0e447ef45098db61bec372818b045a0944283800b05e63c7443281df166a18ec31986311dce3e3c7c5838d0a121b3c2228697a05a3abc74e466b8cfa3fd226dc2f32315062e34b881f09b609440c5800b05e61a6c335873a8d371a5c12884db0d3608b4059850700160bcc3fd87cd0fde169c8de900f236e0e44360469b91161a5c26d825103f2006c00881f3001201e43ef869b0e0a01b40808b3a8d3708b400582f30b4e46dc7ac863b0e1e177403686628d2f062c005869706061cea34bc4db04a2062c00582f30a1219ae3988f590e69136e0c5800b09931b3c1a1c3030df50c2e74683aa8317094438b83430dca1b640b186bd045a141c00582f303d20c2c36d8f370b4e19ac18d80f50c7618cc2f786311dce062c7c78f5d1f16136c245c4a706750d0e11680b304a2141c00582f303f200440f9848b06863cdc2d391bd201e46dc04c863b0c66177477386631dde096c02584d723e612a434a869b0d2e3a9c30286031d3e08bc10490ab09920d7c1ab825d19c50d0e0bf87bd03121ec40fc801103e6122c00483570f4e31b41a187b51ffe1c1403c87088b93042c08685c88e2f094400582f30e22199c19487cd0b4e46dc389c63b0bde005a388c00b05fe1bea194c3290cce204a128c2510e161d0a284c30300150946128881700160bcc79087c084a3209c3fa870b0e86002c17f879d0f82058c12891bf104509463798743039e08b4284800b05e61c6c15f825121d218ec2ee8631207e198c7ae810d021601b42e4470b80160c0c413470980da2cea383c48902ad1c0e02f90ec8e03026476942ed82f615ac80383db05d9))) (q (q (ReplayFast.packedGroup 6 0x10ce21987c28f3b038406e879d04d1201627183808e730afc75044e389c61ce2401c0ef025d200623d90688fff28cc1cb8ad28ffb372c5fb437f97ca0dfc6a147158b561c52171c5ab0ae509be1718a9104dd1fee2c9858b0a911fde3fb904e8ff3359c8f3904e8a4b16642ca85250afd1fde8f384e8833b06fc0ce47f59de6123a1d3c48d074d0e2e3fa838b1a360e3c5eb438b870e0e2c5ef47f597b234541ca8d288fe706ec0ce4301837a0c023f8c1d70fe11ef629087bc891f080424743e9870a0fa2103c1ed040d1fc62838a92885f0be421747ef83c247023f6c2ef1dd91fae54f82331c5d1fa6147827919d51f9e49882fb13811f9629190eb0d491f8e15682b303f214e2308d1210c211f7e15f88ca8fb7268415c89748fb327b44bc89ab226e24923ebcdbb1b8a0d745c042d185a20afc15c88ac8fab0ae415f88a88a6f14dc0e547d381c2072a1eac26707aa09a2037c06f13191146228840c85ef0bdc4c847cd811a08d23b1c76319411f1e22883fd00c51f0e25c85868f830d6c6eb446388c610aa3dec2e104d11eee17085568ef305c40e281c702de1de23dcc3f307d6377a3dac68303523c623d8d00707b61dea247c643091d1eb625b87748d53075c35447a78016068c0d280390c3d1e8e0e0809302351e7e654854a8a6f05d434944c18a6e13023cec30f03951e6e01e85148f3327743cbc44f12391e56220892a87430e8476c47818f0217ca3c9ce3b08411e46244801f085a05623c7c04d009635223c6c78d18111b9e22f86e703951e361c88e748f1736c45fa83971b491e26031861e8f0f14e47ad47858086182a3c1c53905691e0601e815a8ad30fb463d45658aca15a432f42f18aca0bc23bfc13d220512f625e854b0a62083a3bdc56b22311de626f856c8eef146c71c477588be0d623b9c01501811dc689383d68edf164c17082b08edb337413f8c3e8ecb1d94598836118391dae2438e388ed32ebc71283611cad1d9e08a80628ecb304460c835f165d1d8e1f9861885a30b4445e446388c614dc184469f917e1a7c692476186c20d7c70583e31c1d1d7e4ce806d11791d7622089ba8eb7110444241d983b220ca39ac4850e691d5e6638ca506c22d323aac41d0b5634723a9c51b0ea312e471c474da2c232ca3a3cbc1179a0e245e14743977a0fc45ff474187e20fcc6dd473f87da321239ec4b706ad1cee39d8ca316960d74655473b8e760d841ad8b428e772d041af8c988a7314e429a83088e73139421547379e5e445239ac48d0a791cc66798cff06b633d2397cd351a320d6c690472d96b234d41b08d188e5731ac59d836118e91ca66798cfd07de30fa393c5410a8a10aa390cb771b4a0d746d3471d96562fdc1ae8bf88e372854509836115bd1c665da8e1117360d6c5d2471796c61c5c3bc8b648e2f0d6c1ae8b668e2b14ac2a546f5827205140e5401980321bd46ed47118ae6164c387c4c109211c2e298854a8557080432184cb0556137c18447098b5615c2382cdd907e23222381c1c3037a068237dc5930f751bde2548d488deb37b41b08b888de7078475146ef852631e2375c52b02bd1b9e2028354829b343c1b08b528277053409d81ca827b04f40a781ca8dcb187c0e546e181b2007a36fc0f301ea20b236dc4910add093e244824e8db3159c21b46d7a0423aec04046d5a00e413a368c45108151b3e047808b0a111b2e16f82e304a51b1e265826a8d8310d435ec4e5070510ce21981c68c1b135c30646b78ace10f2359c42b0ade0c3c182469f852622fa0bbcbd319fa060c61f417382ee05cc00f469b971a0d746f5464b807a04d40a085550c9602ac0c984928d27023c1c04685837a3d8a341c311022e072a335c0bd0795199e58b86d7188104b607982bf0b520bec096464b8036155401e8579015518f6215845f21dd18d60f2811922fd18be02e8059039518b678c8e3b07b518ae00a81008c531454312c193039518668c783e307da3272309c08d039517de163815a8b9f466c5ac445f88be1c0a25bc45f096d168622f91ce8b13117c88444df88be137a2c3c45f18e5161622f9116835b117c0d6458188be3ada2bdc45f1961156622f91908aaf117c870455588be453228dc45f0a35149e22f8d128a3b117c6b4451588be43f2284c45f1d8113ce22f90f88997117c28e44c988be3fb225cc45f1fdd12b622f85568957117c7c6449388be1aca247c45f0971122e22f851482bf117c0af448388be3b12232c45f1d7110b622f8e628857117c2d041cb88be072a1e8c1d105f618d400b436983c243c40ac43438a561532194c45f0e060d5a18bc3cb06a60c362d7841323bd00ae016802b187d0c2e25685f885b70c948b642d7872e06aa16ac0031f850b4e41882b910650b4615d8968854700e407d42a187a20c1214ad09f070509468ee8650845b23544d541fd821a40220f9c3dd0ab615ca0f4cea90672000c0fe41b7815206920dac5990b1e1532065ccef0526457a035c4f309f214aa00dc06b019606d4169878506860b5400581f903e6092c124801b03d206dc12e825119b906de3ce8667104d006e3a1800b05e607e400d81f303ee002410f8221058e1c6c07d810b01de2cec63a8c1f00da132c34686931d4e180c8288cef17a20a5455241b581961c2a0c4c29318cd032e169806b045a002c0fc81f30496) (ReplayFast.packedGroup 6 0x9ba286c58b0f7502860508f468983143426046e18b5e258a360c08f0d8107e60fc86e08f8f000c3e3418d839e06321a3c323068d0aae0fc82aa8c5300f431446538016194a3ddc5950f751e563ca893098bb0a4485a8e6698b30a444b68e6698ab02a489a4c2f984a061c0c28bbc98532f241f58c28985b0fb45aa4c278c3e068a612cc791b5a060c5fa4c1f8f460ac2070c26b04d203846124a6d8d2629b48fd4c1d858246ca3c4ce731cf61e240d1448b8402190c24543c98d9a0f22377c2891a190a461488289050a0a2c62042918dde0a3c1488c3e88c716342314c1783ba44b260ace711b592d865b08ef6905320a48aa4c13842e38ea608c0410a29302e06e82669807300c14782911895302604e83a3180b3d3c04e4c0399220a4c685482390461a92593cb2905262c9a5fdc5a513852fce0d4819e93d711244f54beb997a0fac726475b8eb6221a368c0db0da12f9e0cc819509252f9623985b097370fc45cd4bd9952a060c526443388020ffc2194bcd8526322a5e1c30f04cd2f06149873a96df0d6c5b74bb587860d525d8c1010349245613e8b6c80b7016c0604447888e114c48a47738d4614543b981028f9b078c0d18c210f99040608080d703452ebe014803316712ea604f80a503c215e43834ba59e963af481d4ba387fa0f6a5cfc14b21392e6e1f68c8a823718ac080811b01b20ad217bc2f712392d3e187806e920724dc4e348b791860bd445b406f920601ba47dc3111b4644e41dc84ca8d9b02f436642f9920e0be44c147f185ea23ea2e6c58f2429055e2e6815689830d3426047e9826e072a315c0050c55027604e824b047a1bfc3f4824b048e2d3c18c451f89fe0f3204ec2210426087c11e824b049a2e6c0d2814b17460b0c2a28b9d049608f412681a502fe091c04e841303c6147c0d180d7020200845b28e6b0c02191c18c828f16c21eac73691cd173d0276276841d079a0e1427f839d0fe22e241fe8b65201a02725d1c1a5029639ec16484250842078c7bd853b1b46068c610917508222cdc2468473208a438a248c00b09f612442b94b9f9a0609f46bd4b9d9f9a25b435bc5211fd5147e0d2800b01b62d348458f0302e2121c23f83a70a3e068c35b8f75037e3b745bd42e783960b9c40d4b9b9f7e08f4123824b0c321fa43334b998426112e22582c8972b046c15a4b918abe42c25c6c18118651fc64d1895513c225dc3f888cc813b027418c4b6596ca0fb468b4b8980320a3c5ab4b8384ce168413480dd077a44fa5bec41306a92dee28d8f028f570fb45bd46ff8f561bfa5bdc3e31c3d24ae229844712552d9e1f68de485ef0bdc4d14b659a5e346a5b1ce2707ce393a5b0c3ed07c62e523d5c3ed0f552d3e1258b4f048e2cd24cac9c105ea26525a7c3ed1bc12d3679181f2860f0c1c6494b4b82e210e2238c39d08e12d0e4b6826b0226055a3f4c7e922e92cde0d28c212159201e2d286148fd30bbc35243198fd20c6204ec09d051e201a04ece6d013a174c3008e6b07da340a403c3ed100d09e613c8b4e818f0264063409da042027403f8d6296632cc459ac27919d12cc66bf827d1a15118e2c985990b36118a349c4e10d251e763ce826a8a6f13841db8536965f3434620818317a913962728ed895ab2cdc5cd8399165d2a06138828115011bc656a86f08b7300a402585b890530a2c13a8c68895712ac11988288113022437a4ad983ca46ca4bdc9bf057225ea29cc5391ea12b56052809f09123c12309c0890c2520a62558828814f029c0508488956703642ab49638a5e30ba45cc2df0559118638c876507320e5c894432d86a60d54242906c863f118418f832c90a72dfc4298db890cb003c06080dc8fab14b443246f78faa22e415d896284ef2a0c13b8ab289cf129c37b42e585ca139a090c39f09c63a6a05fc121017d2ab671d841c95270e5c5cc47df8fbe2682548c3f3168d214e1ae8dc2817f02fc8b7474190a621e239fc7410e7e31ea230cdbd08c22de23d1c1c90f4529b604581ca94b732141498cfc9427237415f89be92f325e45098395072e3762509cc0307262ffa4fdce6f180a379c1cc8de293f309e41488c66937740a489a4993814a027c308498d8aaa02aa4bccdbf1b760e645fb497585262cf24b4c51b07ad249e13a8ce092230a2413a8b4e8fa31f446f048d59ae209f4679423384660c2234dc69b1bc1232e00183588adb36e40d58cfa89cf139c2b6488596ba221245fc0dd04d5207e0218514903b207c40e46b9837a1ae2456c4b30ee9080e2838202886710cc0e548859c760d4c87984bb05652196297835890572d641af8d2090533e1c1844827885612dc29e42af8a720aba412c4b3221d208e28c917490434374215481f85120a1468546ef8dde33c240eccfb051e36aa40dc0dd04d920663ca832f12151e561978794902f0bd44c948139026268a40acc1f0526333a409c2fb12391fce3f9835890231dec11c91e6888311044eb44df89be4192387d11f21a21c3a407cbf317c520361ed8618901703d4079889290130a9c16f81ca900f09e46704667a102199a3fec9ad05f6249a3f9cef3096d1f4e0e087f28ec709b489f855681bb03743e9474d885a040230cc76307e218623a3c5af23451cce69582870e8d0e1e6e587330ffa0e1c5fd47478e8e1d341c88397193509fe623827f19c9)) (q (ReplayFast.packedGroup 6 0xe7429b429da242307a08dc29d023512ae00584aa802300443e3475d8eba2702173c52105cd12462488576984f002c0f08c269b630b1c2a7418d816602640b1818c9b53010c7444c2fa3a62dc20e6c1cd039e07444194c2998522f161f183f117892d161f18b44984b469c287c3e307e23122184ce69061208341354181985e30945ff81811909137626e850e8817103420584bb06ad0ea61d4809c9b3f078437e45a993b616a44d049f1857a004a4d6c9ad0b4e27c26ccc67320e9365612582909b1f10a41c686969b0f13541c88b048ce719cc32e4d83838606f40cf4d819d9a0aac71d4d75873640926b7c5250781047e08f82ac96c32d846e783e71b752d861f683e31b6d0ba615f8844837306e41744adb9b4a09d46bd45fd812a40e46b785fd04922b6c0fd830f0b2206fc1888477029609da2fed039142a190c01e90470bfa3a7c6ba8d81044240545b087ab0952419a6c0c2491aff07ec6bec30f062209da6bad05f00f135be122903c95b740e42cb8591049a09242b78a15061e0f34054806f07da2b6a545ca8b164535b66e682349ad705246b4ca1b1f3906e618781b9038605bc6084ba9841a14e2231c01b175108c60f0823108c60b1c0ac81e100360bf483e8f11014a1222118c2c701f203dc231816f061e078425682310a12020c17e8e72846308c42318e7905fa358a118c1e1061e05bc23180f701f208c4256c01b095a17ca6b1c16f173a0ba2231c6ab02de0c3c00d8d6308c607840b782fd1f9d358e20c83ca9a8b1b341e5446381ee03e4231477981ae1de2672cce51a892da613e8b689ab305d41ee47158e2a14022a0c541084123f62c682a90d8d0be617c82fb05ea23f26aac65f0df5353e04a822704a526360de81c902b1158e0a281391319119625980db20320ff41ec847f0ac605e41dc84649a9b00e40a49162979b0d7c0268bcc84cb12fc030826506b13526322877f848247ca047c08f0efd350e3528da29a7f1a947f883d49a7b135c26a8d6c9a73253415f88a49a5f264c73d82b29a5316ac3854d1d8a62264c73d874a9a2f3cf47774cb7848a44ea440c8810d6130de18188cb0aed2fce10e8252969b02a41e648cb89fe04041e6488189fe3d3a0cec1c5033920865f981a48f5b0ce4754847b11951e9e20187ac8f13220441b86a910e1040608086b08df3091411241218ade3474691410182020c0c12681a482030404090839d09c239dc7fc8475049a426a2bac39b1e6113a66b383c309d1048608083031ff211d42d68ed1186e15d47cc81210aba068c73b83c320810406080824d0d61118e36686f482030c0c2bb83031ff211d40d1816b02da39cc00584ff020203e40a48579078e118c65b85cd0781118e27f8303078e3fe423a85ad0f120d44248410186063fe423a81a302d62d3437c8d290202417c73d800b184e1e9c2108041092e0892080c30309f613d47fc8475034605ac5a681c51cf61be400585ad0202000c2108463082243bc41041019ff20c0c23a81008f13002c3c446f986061be4694800b0b5a15dc2b9854b09ea345a694c303236215dc798809c9a4b46bc1644d238df615ba68ec55d1a2f156c32f4b4d8b5a2d3268ac02d206242aa689d0211f2e47ca678ccc904fa3502587ce390dfd2b060d390071fb1292619390488d5710641e64631820a2a743f745d78cf606cc79c43f9816a1aac1fc85d681933a8431d85dd0c62444c0644a3b805e429a14fc2bf053d0a6679a82988a672c3c5248a3a892f2b04543849715f214cc8f1440f881e3972618d0171935103e618840f1c4930c61ca8393186133be24b86eb15f12c6e2598b1a979b009c861408981f203dc0fb801f0c3e0222073c1c301cd1d865b087610f55203e1ca880e91b30f4446c4973979a340a463cd3906be348a200c4010ea10b9626582e5085522a64b988c7022222a2104c4a9041133ae1ba86bd0add327e2bc81588fd306543f449158356245225bc4b706b11fc664f82fb0fe106a624381a91ff533a6177827699cb012c5bb44358782023c21a81c68e13158438449f786aa0d4c00189f699c33abc03f837096d735ec5b5835d1af9334e8fe8ecc999f0e947b64cc79b5a09d46c04cb783ea018400f4cb3933e462c4ec4cb193ba462c4d14435886a0e02655ce3b075e106a653c91723162412652c3a31e9d32862318410917f037445f4c9fa2ce241261bc5911f7109e6147827892fb0ae44be48bf917e44fc3634c0f863e0a245ab478d8f1a303a60ccc9f183230dc1c98c32993f327c71583951cb1327e1cc83971c4d0a56071808f08620a52356c48708fe13443564c9b9e9608925b8cb71193234d25b8c82b04fa2dc41af8d8e993309f46cf4c919e4e268a178c1a710220bc41ef408d8396037404649b99372243a0ecc1d303b131de0e98c7703aa21ca63cc16d1cee1cd440240e78392039c3664817902e26b263bc1d303b222f25e1c6031d8d07660ee81d88d8f2f0c3634779832a03ea29ec53d0ef131ce6f8888e98e309f46b84b7396b609f45b94c6996e209f45ac4c1597de09f45ee49f588ae116c22e89f495032a0429c448f891e083a5fac2bb12dd2d8e6d2839517e92a06155878692c703dc24547ab8f562d8a377cc15050a1bba498c27718b2399c18784ca8f7737445fe83951b7109de7f4829084df2a0413b408d811a) (ReplayFast.packedGroup 6 0x145601f85148a1300fc28444f3807e13ca265c03f099512e601f84b8892700fc249415f807e057a216c03f085910ae01f842a839700fc0e5471b807e1d4a372c8a91392266c4b889f111890cbe19787948d672d5c3b28717040a1c62321ce390a3700fc89f851a8bfb00fc3b1801510c917e60ea8f7881c3038478d45e7800a3a922cfc0391d1d03260ed8505016a032426c459b807e417c060874c8b2f073c0e888708b230ae44554553857e47e2272c03f0c261e42269c03f03c21b9224dc17f10150d9e8f88366838f00fc76b83b3065a0f1427286e7080611cc0e3432d87660cb2082c105192a126c6458e93177e126c6458105192a134c64b85711882361c6ba8c8e820b15c4620849b1916134c64b8591167e04145df90ab1b0e17ec6478eab073625ac64683a18aa641e2082cc930ae231042c88b3f004e134c64b849b19160e9473585fb0bfe3aac120810508fa3ad4647896b074230d464645918b2215c4620849b1916134c64b83a507362efc6c38c8e8b23126c7d88c8a8ae3126c0228c8a8a67104c1e544d3994a322c24dc3ed19250cee02190b4864f01d40aa430f91f20bec4b74287805a344a0e2c1c1117106fe0ea85e71fb503466f08e0105ae342a04ec07500ee05ca01fc09d038a00fc01d860b1f621c6c1d283f1037e0344526832714f100fe143803f01a22bba0e2c1bf14e200fc1458acc837f00fc14380d10c860804112809d0ae235a2068c045013900fe10c81bf007e0a1c0e2821f1446009c0688b23151639ac04e8ea90bfe09041c284f0838b087c0df81c5061e0a4c503430f95ea09f450741c5838a06fc01f809d061e0d7c149827d0c160cec5308a7912d60c9a19dc09d15ea15d455e8a311b0e2ada193c7ff14510c461e189f6861f06fc1158642838b333c04e41bf837e17f452683f1152906fe51682871532190c254803f013a07b40688a9b152a0e640df839b05b62a320dfcea901390346305809c807f0274021803b007e0084143864303da06fc60481c50e360c3c5168a0b149a2a6c5468a9901a20c9403f84d51f790c3e8118293013a010c13e8a54838b0274604804300420014143864303da0c3c0e28a7514d2293453c84a91cd60c9c2fd85f92092134c11a8a52838b02740218293184906fe04e8f4f000a0c3c19c847d046a167c2c8809d008600fc2cb81bf038a166c0cf86b304a50a1e110833b093602741888533204a0e1438d87590ffe060c1438acc8fff361c53247599a2a2b1c1438a648e370e6c04e431186760c4404e8a33050e29f4514453394fa027224dc33b013a1264110849b15a642846e6449b813a0e8c812433b86760c44261821d1416126c321833b1416012c1888a2d013a12640f690a11aea40945268bd9151a0e14068832500fe423a19dd01301390c46749809c839b07348be8c7284df060c689419d80ea01dc00f40ed82fe1aea04ec0ed033a0274511821b153209bc53a8af5043e2aec1398ad084df0fcc50a409d833a027410f8a1e813b09bc188871b04de0c44541819d1422285404e8ad305ae0d6c5208ac500ae418c52b83ef15990276125809c862309bc188833b142a29040a4905d062209bc19d8a4102922944139828714a909be121809c833b0274121819d15ce40f451b85fd1b9d067650a80ed013a067432184a9049609bc54d82cf872e3672137c64306c208ae25482ce833b2a6411c824b21562abc59185ff04822aa204eca15033a08ac299809d157e09bc8118ac88e3728dc2fe8a328a6708ac299457182922902299c2b71af90c460768311203e22c219dc0ed15dd08ae123819d833a2b9c1158245146209d480e422ba07a28dc2fe828f14690676076830f033a413c11b822b06762a6c1478ae08677285404a8533005e0cec147871b03550cee54c8a8d14160d843ac422b833a08dc10f8d7c833b0254129821b142a03b42c885970ae20c8432181ed033a0e5c1158a23141a12a426b833a84570e5c017830f04562abc56f8d1302fe01ba115c3970b7a190a0cec09504a616442cb8571061e2c8c5128ae115620d8403e806f02fe067451d8af5157a09d410c87fe81db087411580ed150a371c0df81c5034647445a74a1f942a0fb450f422b844235fc076ca7f01da08846e58af51b8e08e4522822b142a00d473585ff048209cc5548aaa948b28541f68a4495530e5c8f9422b84562aa26e7c27d1461372e0768a7f15ea092c55e827315a529fe50a821d20c103b6076821d206d03b61258a15043a28dc6e3822314fe08846e780ed0472372a076d0ab0bfe090430085d30bf60c8435d91f301da190a6e7c7ff072e37361438a7881db289453c804b01da47c26e5ca1507e6294a6e3c0950bfa087451b4b8d8b4e45020c2cb8d030a060c6064b8d971a380a6e0c3f117d510c60b584311e5a39da166c2cd0c190c2e191830a8b673c0484680d50b65096e283825a99c30b0c3de872698673c4c8674c238722338234ec4d700461a725e5c38517960fc46194bcb9e622f2a60fcc1f07220e241c68e27199e30ca60fcc1f18460e647234c778436056a60fcccf1c2e0e4c7234011801a0042314c5fd0c5106a60e081a885cf165c173464b8bfa192a241c5fd0905305e2d6837491fb166447e437d817a0df20eccc7708ce0762286c5970a1918960cb85fd0c491f1e0ef8c168a6f))))) (q (q (q (ReplayFast.packedGroup 6 0x43c419c8fb102aa11fc812834108320404410853c88130784445801f082a11cc20484f9017a18622c1c70306f914f68e989e289f3156440283bd078d102605e908306a309242f4432d8432094a137c01f082a078413781c30776055a137c01f111610541968473017a04040f0826f03961b9c22f81a102260ee43bb843905fa1fca137c01f08e61054080816f02e21fcc05e81e11116000c75485590c3102f600f84150832222c00d814b01f23cc405e861f04de3d2c0b78193020211cc19683c707720d4440d811f0812118e34589f288130e9c29e426f803e052c05e819501f2006c30f817102de064c0e1888b1e62052409c84190202018c4f9847308121fd41374409803e222c05e8171083210540a4847301f2006c30f81c30b0622aa137c68b070e278c57c8285003105f61238224817b006c445801f01ee03e40be86f4813f076c8da401f84de01d4137888b03c20f1c20480bd003610c40ac8369022600dc04f801e8863006c07c813509a502f60f0801b0392014405e8c9e8813087c137437d803601dc03a84d286af006c1dd805709a509be44581e104de0d5c79891ed1dfa18c423d875286af222c1e3826f076646fc08083570dba27ca1abc1e10036118c04f80a508be064c383426f84de1fbc18bd1eb022a118a137cfff111607841e384770b1e3cc437f80f9003603dc36683c103c2422c218837d0912072a0bec6cd078d055e22f8354826313fc602412580da075433c867b0bc63a1409881b30bf1047628c832e805700ac2d68e8d000e047427f837508110476080831701fe0a7408e85ad008a30940158e8d000e0014749801b070a13fc7d5856f21a21b6c2ab855d04de0f0c675812508260b2445882351415049614e84cd0841047608e82431f3d04762d6811d06ae04040158e8d000e10a4002817d0b5a13fc2b787fb00560c34746800700060c5c1e1847502ae04948a581ca885313fc60b44098b5a161c27f90d086af00ac7468007067e040418b80ff0b5a0f0c1d1837521a2161c2ab8c25141e2d744fb8da3059222c40c44317805616b409381e507860e941cd83a308ee01148508e8d067e0dd42b790d1082a001c2b089f72162155c61287a3062e31b45e68c74862f16b42b7837503ca11dc20a90b1070a30a461285770472088414489f0855f33dc67c842919f906263b6827d031109be25a87831b460abc0dd84770a8e108208ec5611f8100ae27c847f0b5a15bc2b0835704d215dc12482390932047450390d106ea128423d838504de00ac0f283c3073611dc20a880506a6309418b827314150c5e2d681e523a611da015c577049208e42d690d106ea0e1401582c9061a201413e8c248057348c4588705062e1d0c0158d13040a05da18bcd6107e2316a137c4f908fe16b42b7856106ae09a42bb82490472126408e8a07094211ec1c283171a4610244588cdd1aa635e46bb8c6717d200b413744098b5a13e424c847b094215dc1ba90d1140e04742b7835708fe15841348317049208e41c2863507362014612828914150c5e2d6821f062e07941e18477082a0d4c676431785920f0c18b8cec86af13e42d6856f140e1584789847f08f610241618213058225c4136800f07860d5c3528d3f08420a724b8c2b5089646023d1cef5168a2d22204c499140e0cdc2d684f91a4615bc2b08f1321121e8c56c897103760ac4352840892e316b423b842107861afa3d1c21512e1055e16186fa823b13e42bb85ad0ade15841248239140e43441ba84a1066e126423f847b00360f0c1cd811d0f4609a410f8a150592049c0f28157082a0d4c4028a11184928561e185ad062e0c344028a0d941e30923d1c499066e1284503839b023a0f0c27c85770b5a15bc2b0824904723c4c00d87a31419284663a8b3b179a31b2507cc7516762bf46364a0d84260ad435285fd081311d414ecdc117d60f8c65a411d878613e42bb85ad0ade158412482391e26348c08e829d0bfa079423a87df03d5047627c85770b5a0e1469187db06ea0f0c11c847f049243447898a0d100a161c20483fd002a003c060811c941b3094505c9f11851281e19b810101fe07941e1877293e31c146ae8b0492e3415c03c496f87860d5a204c3c308110476402877508ea047201fc03f19c104ee01f813a8e9b00fc3a64589807e1622256c03f09591b3e01f86ce88cb00fc2324563807e158a4b4c03f17cd023e01f808e8c2700fc30947a7807e1e9a47cc03f19dd12de01f84b6901300fc4044089807e02223f4c03f0fd1207e01f881e917f00fc45f4401807e10023cdc03f0f3522e601f8c1085cb00fc17248ad807e302a455c03f18f1023601f808c915300fc5364433807e10ca432c03f16f51dce01f87728a6f00fc29b4827807e2e0a40dc03f1565201601f89688fe700fc3f944df807e137a3ffc03f104d1dde01f87768f8700fc40d4795807e22b23c8c03f1009037601f80dc8ea300fc3a84763807e1d8a271c03f09c51dd601f87c28dcf00fc3734759807e1e423a9c03f0ee91bd601f86f4827b00fc09e473d807e1cf2393c03f0e4d1bce01f86f28dd700fc375462f807e18ba31ec03f0c790ca601f832888bf00fc22f45a1807e16822c3c03f0b0d161601f8584835b00fc0d64581807e16022bdc03f0af5156601f85588aaf00fc2ab4555807e1552293c03f0a4d) (q (ReplayFast.packedGroup 6 0x1c405a85c68093135402440738046012c5658dc9013602d42e385fb0c821a34039905120e633ec6dc896b1b86172411b84c71abe144419180230952012c0f6807d09ae3ef434383471d163da40b38aa4816b372404d84a91d56181483d80b51b7225ac6e1832320f241248d640b586420b5c8248cfb046e357a04dc35f06c2370c4b58db880930e2419284a9009607b456586870bea11e42e886570482191c30384ef216608242888db911ea2ff4011807f120e41d481585bb01360dc405a83b1039e059408780490cc90e261c88bfd071223d46dc490783da129c82948f583d63a422aac39b074a1552476cb6916a1232e5b0828916c922ae0ca81990395224e2099002806700d45d74031806600c4885451b8a363c0a448d0f11e09222e0ed8298909b03647ce43e787760f9a404c8090f851fd62a285b08f5b307c72c40e381c644c235bc2670d6e09aa3a1c42b05c2155a1f8c3e307e232e20f4c5270449060e7b68f4f1e621eb40f487f51f260d046988c2b1976060c4b587431c811fd63d681e91f2639423d6c3fd0f5907a67d883411eda3e4c0f483ad067211ec754800306b20ff43fa8bdb12d63a6469347f586823db47c981e9075a0ce423d8ea900060d641fe8f311cbe25ac6148d99195e0fc471f47f382360b222b2c5650b011d1e3a38783852615a23a3c0450ad20fc467e4743871e34522b4c7f3177a1d1c63d802f0ad21fd464387830e851fd610e85688e8f01142b4cc850ad21fcc5de8c3f194a32246c38c7f073632946448c3f0fe62ef46c38c7f12d631f485585fb1d564094643874707422cf23f9cccf0e7d1e0e1b0821b16791db600d847b090a2ea23a3cc891f620e6c63f8d87043630fa3a1c247048a08dc6448bbd18b61d0c1cb8d488e870cd4642873f0732333c5de4707805e00a401a8b288e0b1c1414489748e0b2d441458b388de703cc07a88908dbb06040df46839c7608346c0467b803604822efc8cb1f310fe6105811e857b04340ea806d07f106fe0df8467079906fe49089251246213448981bf057a46fc44989070b4e0b0c2ef42bd857a23b22efcfaf11e90af68df889300da241c2d380b30bbe3d0426182bd0e8e23d20dfd1bf1126241c209891f021a0afc0df467987b638ec0d34047808e160c07f45898dea1622338c5ad1ec10b5616a8fd48cdf0e6c1e0452f85120a2c62644b78b2614bc25b465980a20f022b3c005001a1b3c03c443b8856159c3c843d39baa37441cc8bfc815700f405589ba809f192c0278afe804f009c8cb40a5814a011a1bdc56708760f4c1bd405d80b20172318c1e50d0518a61dc91588b8711d40f345838dea04f4023455599f637545fe8d871b9112b6001800d001e12b482f44f9800a439a232cf0b23fe160a024c0490b8504862d5812088bb12a482c445b80a63f5222cc0f909a5115e0cd857688ab33f413e8d7688171b3400f83ca87cf102c1aa43c5826e050c31442dd93320b74409436d85861b1a1abc01b204e00dc24485b5003e0d5c1e2404f809e3f521b5c6f301f21b321a5c61304a50d16351801f20bd0a565ae8ff084bf32a42a8425182e201560f1819e809301241288a470092094402a83f114550156128804900aa28fc1f18a4680ab0154024863104a2292c22c8457052a28bc12f8a051f620e141cd8a47147a0dac52186591a9a19c40bf8454852b011402a425f8092094402a86311496009c12f8385073628f426a8b0a84bf3cc402a4251999e0152055c0ab026e050c2aa40558092094451c8aed07e22bac52f824515120a241478ac300aa2b5a128c04907da13e48f08a47048a2a5c144828f159e2b7402ac14b033603fa027c05300a21892024c04908ba013c12891e116320154576425184a2013c0248aed09f20f9c589825f1442086c10f8a9705122b3a12fc397069600bc12f83351612190414a8eab068a2bea1a5c35d06c22bec2328b1e84a30114027804904a22a5c1498a7284a3117402ac5751d322c22027c04908ba0fb41f183f100aa013c5748a6b0aea3a64581405587da11745378aeb1e620e6c74c8b06809f01241cc809508ba013c02a825114c625ac1b6425188ba15d4850847f20323a6457b40558c62116c22b8ae514be0a541fe83ab2116279460b89e6809f0e6422c84570696297c06d804f1512094422a866f1d5601548ed4251808242e202ac04d08ba116c83c8678809f013c578822105122b0a027c02d08b6013c55082510692015450b434b88ba01141a5839b0aea35d47d88a4f14ee3e14504434b88ba0d2c1b6ce9914cd0d2e022845d14fa0d2c74c8a8e869711740168e99161a013c55180551f0a2872024c63108ba116422d867b15e62c7459083e307e22c5453d90a10aea29f4798847f16222c941c2901900fe0db45808655094e19341a583490092418c513429587fa0ecc1aa89f5052a11d422f467b8c620fb45904679a3b22bc2318c2470c623d3c125867b0cf22a2233dc24b07da19ec54b463184960e8c318867b8cf20fb41478adc8cf30a3c56b463195120fb454b453d882616bc16c44f987da0fcc53944c997861942204c02f20e50d1622e845b009a0d741a2408f8116023a027c4a708ba116c0278e6b218e0d2a137c06d0bf23dac095408d89921f0a02ec05d0416023205ed04307ad007e0f0826f003e222c20480bd199e) (ReplayFast.packedGroup 6 0x160c34d80d10f5d038612983131002406c3b680e083bf07440c6821700120adc021803d03fe077c7a8876d0b1a164c29a865310260ccc140837686272be412941df8986185c21d81df044e094c57c8801203603820efc1df0626073c487443b92722532189c0b303be243c04c8f671385077e1898ab912f907460df8009031a03fc2cb8957098607440e9c9ab053227ba0e8c2170ffa07442c685ad20ae1f620e8d01b0ffa15842798652831b002415b803903fe08940ef820d031a07441e6843b13e507461e681df03a6063415b803903fe089410680090086001c0018e7f186210ec0e883a71c721d844f1443b8b5a12420e9c1d3072330dc07f41d3831a0adc01c81ff044a0024021803d01fe074c3ef83cd1cf6078c7bd83910d160e9c8568f0904ca1d821c8c8a91ace094a0e9c03d031a03fc61081e3079906361e6818d0496077c15b803903fe0024021803d13e6074434581d3076622120e9c4610fbd074615b8039008600f40018e7f186211844f1418d8472092c1798009056e00e4021803d03fe000c17f830301fe074c73f8c31031a1acc4e5418d85e603a41c8818d08c2454448d81d1063618ec2f781331e3e0264434418d87220bcc230890508c226044a1818d10dd0e4623084531235074e07483910876074c229892e83a703a422681d3091e18ec2f7892f02663c7c04c886a891f3d0c4fe444d930e242c4a5818d10e510ee1c8844d08763c74487443b898a113421d816317f617c221dc86712761efc4c44391837e27b44d5844f1e3a27b20efc3cd056e00e40ff82250006083c81d8009008600f400283911ada077c2428039008600f4002824b0876305c3ed83810d161aca21dc43b11610e461078487090a11ec81d83910a02077c11c896d0ef63c241c0868b0ec2272a1c8c5ad0ac2123a0efc48712da0adc7334009856e00e40ff800303be0024112820f0a5a127a16cc52d0f4100261e682d90a7e150c26784cd03be010c01e8009000a10641e3839101fe115461b84df0d15077e16c84ef042e133426782b71c760ebc2a184c30a62010c01e80e9001200141e3839101fe30dc68e84df05e61a2c3c481df09a2076c14c82bf11a513be29882b7093f127c2a544e584721f32268c8bb10e226944cd81d50166131e086826e83bf251415f88a283a707440ef81db03a603e4427449f8b5e0f3216cc3cd0b5e0adc0218007036a0b643bb86fe88f3133c2a7445b89ea13ec2954455a3f2154c2c8443b81f20c121e9cba1083a10841d8c5af0e150e86144910e82bf14c4267815e8727164c3b7881b05610e461da843a87131c1c8068b5500462f5a1bbc2851a050dbe10f91c680d716ac035842a86af04d422d4347843e088c8c3416782ce3fca066c01b079603341e6407980f21152190c1bf01fe126c2b8424f8a621842009c10d002507de1cc81be83d7361c6874165843e05920b3c2c7143505960b280450521059601d804502ca3f140a3810301b2399a0b2c03b1d5202a401d8d6900ea309a087c0570cb103b61e583cd06ee0f02066c6cd0cdd00de0ad800b175600dc12740c5870a4082061c1a51e2a06fa05ac14b1099026e07f86f30ad10206212804880fb03fc86c856880f71f1c195890a80f30adc144920480e7176c7fa40718b1a164c2cc8feb0aad0126024824900fa2072024c07300e201ec11c8dab047a01f467d81f700922dfc0408057013601e41468569028204d430984e5019a0f9a04dc04916fe00ec01c8db90ad20fbc6e84081870a01f42aa80b480f72ff46af807300f6375426b838500fa2c1467d407d8092086c5bf407b80922dfc24e8c8280e701245bf81eb00fa2a746dc83c700f601cc6ea807122d20ecc24f8dc880f701f40248b7f078e088c0f5804916fe2a746dc809b075a45a41d98dc900f63754126823d04962ff46af8dab0102196c32e82cb0baa03b417c407b80922dfc10d8cfb09aa19cc1b7907500f60d5c5fe407d80fa36e406183c7075a026c19a86411d563abc0628dc90102357c11e823b1baa41fc5fe40c580922dfc1d683b31b8642a4764409b805e00d404d40c380922dfc0f580c3153a36e2061c33100e6375412687ba816b45a42b6409b97fa091467d407d80922dfc0f58a9c80e33b2c024c0710092374c7498c8280e70e4c6e8407197fa008c039807119f632946dc90470c02174c652824b1b5608f46af8bfd0f7642ec6e8407380e201246e980731baa44ec6dc807119f62ff40248dd303d642ac2b685ff06ba09046e1807d20aa372203ec4b309a20ecc1e5853d02f101ce2aa902480e3012410e8dd2809301c46ea80491a8e07ac03e835f06c2026c6e18db91b922d7474883ad17fa41d4011867300e501f603e80b5018601146dc40c380e237548598645046e1dfc6af40b580fa01c40618cb680fb01c46ea80491a8e33ec82886010c8e02d40618db90b96193c03e40c380e207ac74883d2816b0194038804903d615b4748855517fa0cf443d815b0186266c4a889c9118a096c77485be80fb370c6738dc880e7084467d407180e201247674071994a36e41b08cfb0092351c828856d0bf60e14755849f1b92339c1d08dc28093130c0328201044a01c402482471ba901c610084c300ca01c40be8dd480e30804261806500e21be45fe407180e2030c062807280e3008c6e4809b0096))) (q (q (ReplayFast.packedGroup 6 0x400c23b858d0fe5002e0708011084200f40cb801101521d34005804f87760f1a005c213007a2e7c00890150336002c2a383a9048a02a47b684a3078e14940b382c308ae1514070819301d210fc255804f102e006437240e1802203845a684131731038600890be809f03842a3803d0152013c1d484571eda066c0cb823b173e0f1c00890150e9a0eec1db86c90ec20b72070c011084102865998a931765024600a86d080c30e341b840118022302404880610022052c07b80f9003e078400d80a107920f12050cc2103460cb40b6823508fa123419e80e30dfd02460088061026e03e40f08c091fa202a41968613209e08d41d5847d1d19018600880f701f20ba400d840a80bb03841594011812200446d88091002202241188127029201743c2824d02fa018412582470712018c4cc816f0142369c5bb86911b5d05be6878b530d223412050c091029200443c2817d00c2018c1268273029203e4048817d0f0a08c43558385184e06ac8578d7a80c7070400c405d80ba078400d80f701f2102c0d6405d8272052407b80f9003e006c02e80a107961b34269821100c5028602e8245008a05ba02ec1490122399c112805d014107065ab8281063d02860a48091044a258c129408980361e8422d8f128023028400889e280bb078402e8088817f271c15c897e8143028404880bf00c20894122804502fa05be00f811987960f341d983aa80c33d2c08c8060817f0284048801f017e0704850847f02de106c8dc896d16e105be0e090a108fa11ec79880f90c16028404880bf044a07844b1820b0a4e06540b6816f1f29082e08c80f70036082c66985791fae0de20e0c0a10122303c05fc09101ee03e400f801b008a08445d083cb0272106c36680bf09a5018607b80f9003601845ae86cd08b1028600f801b00ea15e43358430802303dc07c801f0036004403a8d45086100460088e7901ee03e400f801b1956106c105861f01120dac79f86be802303dc07c801f0036028420d801103820dac1e541c18836006c30f80bf0795004600f841b207607040e181950bbe46740088576838340ec09c81e100361bd431785270af211ec2428487011632847a68f08814302440f08ef9095a057477180490fb602846188881174102860228ba1006a1bfa048c1c101f23ccc07b801f03c2006c1e683cb01521b340e58489014202441fc823f07550fe600f81c103c20f3405481a28383070c0e0837d02de065407b801f03c2088410b821d02ba32ac1338e668023078400d80f903820df40b685f30c3e05c40b781950f0a03dc00f87e501c60f641fc8487082e00441fe8af904020f3427684710b9a11344cc8995063e05a430b843b0c2a04ca226c01913c510d637f878505390dde1448ab485b312d416c4327822a0c9a185c1ed061507fe2c9837681bf0a144fc403581be07fa013c035004d0af60e482bc86130b043b641f583ea0c22219c5cd0e21101e789870e8803070c21a43d3851231c21bbc58d0f4d0cce2d58d22864310cc38d4313807a158a174c1430fd10af60dd840084b709d41458c3c83ff101c3b591c4827b27ac0df4017802e235a098c1bf01fe04f200bc8bb002e30dc41b88d3037e0bec7a286390d1218cc773863b0bba169c45185070b8a3b0c33182010986019411282430641005e0ff88bb056e234c08081bf171a18ec2f78131002e305c46741ff83fe30dc0df41ff9176234415b8c1a827b126c2b4413b82b6404c2a74085896e1522041c5b50106021457f813b027a01220efc28b051231420e2c9a105f6246a023c0f9186e011c45382bf129d011e0ff803901f207140238c37056e077c17482b7039d077e43c81cf8166073a0e8c5db08dd073e7148ff50986074433a40bb9fca2662023c1cf03fe00e415b803d01f207140238c370176074c15f82f3116e3f9446f41d38166076c2d391b7053218cc26181d19dce1d3c11240bb857e229a023c1cf01f2011c15f882e808f073c00480f9008e071415b8007057e20fc15c85af03c6224c1e188311fa220ec41a876310720dcc5d380bb0402199430e825a839f30dc43c804701f200240e788a11296250c44983c312920af44a341cf81f230dc46180b3008e30dc07481d51382268c44984c71369071661b89c5186e0afc471404781f2034407c8d3922e602cc00482b70072010c0ff804709860894100825b0c3619f40e281e31fa222c415b83c30fbe1afc44283d2838b3fd4509404781f2000c45891731a72002415b8039008607fc003804703c63f440e287df186210841e9901b161d071671d8ecd042e1a943d540479c52284a004c03d03fe00240c684c3008e03e461b91731a7203440e282fd02de3edc8328253044e46ec55c41c5938e076c14c82bf116d03464e182bf11c1011e023818d042e0adc07f80d11ea2038678c8535215903460c684c3001203a430b843b01a20bcc070813392fa270a070c0b31116243c4d581cf08a602642f6813281a300240238007031a0adc0ff901b0dd9011e0c68217001200e4021803d03fe001406882f304960bfc07f80470876130c543901b12da20441c0868b037e165c0e94047856e001400181c5022e038402380c1076e118a070c15d03ca0f32068c18d042e002415b8039008600f40ff800303a203fc0ef80e1047a1e346b38eb30ff22c6c1db817b0cf2) (ReplayFast.packedGroup 6 0x6863aa842482cb16bc3cf40cfa18241da03fc01108c901866858061199e2f52030c1f10342061404a816516a60e8c1cd8d111a0e343406790a108fe15dc03f806107c6342406d83dd1ef632c203fc35f1a0a40641f18d0880c3135403f891d08923b6c74b8060819f07c41d1839b1a1a0e140b28b53012a041406783e51a1107c67988ca51a22025468681a5165e07da0d0d02514fa0c2c1c28d7514fa04140b28b53012a033c1f58d08819f34446838bd500fe033c83a837103420eb421381851e66001c1ee83d90a66406a067c32117aa341c03f80230caa195c32681f1019e337c1ed83f507fa34141a48185042e088433c43218096013466484691a0907c668383250b6e07b40f88cc919be11a41ed8d0507ea0d2410b81848343135403f8325004641d41b883ad084e06848ba8d0519be013425381f1019e1aba185cd0d020a0fbc1d18d0283d70e5c34e40ab801602aa0c2c1850991064e0ed846e830b06146528e06830b333c701802f020a30340c281a5073206fc1cd8df3008a07aa017c193008a0e5470384d11be600bc0c982111a9609146068dff06161b0c1dd83b906420eac1e6432188e611d419092028617379426a8ded003210241858640872b091c0c9c193098e380c6528b668327064c81c8de4832f1284850402f805e05946f28dff1a9a380c1f08dfa83270fb4701402f805e065c0c9849320c637fa017c21b02ca37946878c0d005e05fc263823d2156359430085d320420e5470144c7981a343c70384c709a315d4264cb671c05131e85585ff048237cc60f904c898b148c8ce44998d8e05ba0c4c0430311102e205891905c62782205c9d905f63c82076c1db016603b21fccf4b06b212ec7a8433f80222242184c01121050a76243820d12d90a066048309150107a67668787084504ee6048224824330241258e66821f00441fc40ed850246da073c0dd0286051407640dd858e037479491bf079a0f2c1cd80e701da428453e8149008a11ec08781c303d1043e0228a7d0292105c8c38c9b078103b60218f330a9d039e09d91bf079a0e6c1e580dd01ce043c20b80ed008a055408a8c3081db46fc1e6839b0796037407383c10b2a105c00d80ed021e35bc786843d0ab1039e20b801b0d0a00ec19f901301ce11fc26240dd81ba036400880430205037606e8fad034e0a7206ec6ab073646fc1e58ca5082e0f6c667812101ba043c26384c9093208c4878840b058a22b2264c5770a1a447a263cebf086d12668df832f058e011419bc52f14b503b635591bf0796043c786841708f6126419b8753230e03b4866410f8736105c0a9833f2026461c23d83c1021e0d62090d1bf098e070c355839b082e0f6c21c8ccf1b060114652801b058e1d1c090832f0a5d131e163898c838300440e08772898b1bec3b844b99c6a0fac65644b78f7204121ffc58d07fe1dda25aca91172d12c671d83db06e512b6379810489571b2c0e54491860a01bc082448f85fe1c22237cf350a25024e3358092887f34ec5ef83971a350fde46f918b11850ed6812808e870f34ec5f183951a3d09b6298900484c720ac69a423f80da10fa09ec92b027908ce2c582a08417082c119826c83033cec330846e81fb0b0c2c2408f870a25e41c3808f03020f1c1d9871d01fa1f5a0c0c979070a0e1c2708247047a0f1c1d683b3030241941e685ad076a006c47c84f30ac2092c11f8c370fe10606047849103020e545e98bf918022cac8649046847f2d8c6d6418197fe37146eb8d6119fa2e04264907881fb0e5424f408f870a0f1c1c389790766088c24f808f07ee0e543e08dc4811f25e4125838712f20e1407e84e1079a023c1c08f7b08ea088c1db801b047a0bbc11f8263030108fe11f8413074e0bdc3a886e281fb0e144bc8387044613841e683b322d2092c2a781810072159c2478381001e01d47bd80fc830306940c0891a891f123c7ea4491870e25e41c28b791b7a0f1c24886510c0641441238cf2893f092c6d2824709370a3c6794491875a0ecc83c8db2891f050401c81470292006c36783b70eb1115e2d584568913122444782b91119122615f82bb11e50a6e2d285070a2e15f48ca425981660a6c04f82590c651216079914288fb1c0437440318062310a231c9db1342263c792891a88b7006c3c0445985fe3e02193c6a3064d115e0da854d0e1a01ac789444d81521a8221fc1dd222a175c39b443181fe226c2b4440b80223c121fcc4f90b350f9e34c80111b5106861fe81a08793040407f8fbf0ce10f1615b870505120a2c622835d18850b8e1718c090d610b8e00d83a906060b8a1d4c55d0ab635521c6c0ff0dbe15a21bcc0110fdd0dae0f2841520150da635185150206036c1f34355a05e3be43a9435386a62dbc5ba435386ba0d846c9433d802217da01bc01103c23c4401b42e9834e1a9471d87ec854700441b442818c76074c2ee862684b33b9c6a7825884c7052416a425b8a0a16947e9423f89f613d438a42359d1e004484e420b891a098c11a41c18286079a0d6ca1b1faa25a415141a3839612e46ac41a186a60d5424391d6833712c457c418981b23e74008810282fb0884609416f83120a2412d40df81be20a20b3c01103c2068207ccf4f182d03de77c86b90c61038e00886f081c3007c1e640a195aa0282005c213169a002c0cb8011007a)) (q (ReplayFast.packedGroup 6 0x97612e827b84ca04bc13782b71f4202cc4a5426f80c619ea132c12f04ba22f420b89b105c6006c03181f10b560bfc4c3842f06ea26da12ec12f05c6006c031844f08d619dc2f58ef1091e07c417985ab1fc20dd44c2412f85c6018c097825d120a212448685a5070619ea12ec12f09b607c2097c2e3003607c417989171216213c09782e303e20bcc12e86210c663d0c496425d85c6097415b82b911ee32ac10b8d2884bb0b8c20b892903e20bfc47f914711ee14c41628cab042e1e82097c89900da0afc18a86370bc6121409741f183e216ac1d485728063169c018424d8bb611b211ec1e1003e464a0fac75f10e505360a684b083d33024196416d8b1605b20e3c00b1cc1024600380908373004418941b183f6283a0d7c1d504dd067e11d84e4831b0bcc16e40978192025a0b6c5950725057e48888ec82a70e7c0e3413b86e206e2098c4cd02bd048638d912b0eed029e10c801f079a078400880a920fa048405380110d3d048610f80a703c200447a982c11159029e053801f0022038622683cc814f054c00f81e1002205fc16385b1014e08840708385074a0e6c0d2819f061205ac160914907960eb410c82391cbe33b440a83b90b0e048473586010ba640845e2827a824309fc36b8bd0814f084c10c8153003e018c00880a5079a0f2c0548d83075612841d98766812709740d8407b8022056a031c51f0019006e195801a80672094396401b8f8e00cc03d400d814e0f3427e84f70496091c03185b105d60aac25f8c09003608940068003012616641f081af0b3a13140f440939812048425f401b814e0f3427e84f70496091c03185b1097e30242578120801b003460484bf00c6029c175824d079a0cfc1d18b611d121cfa006c0a7079a0e8c1ce84fd09ee08f4126824700c616c425f8c090262121c80d849d040204ec05c81e90036024c00681af02da029c12582eb00de0064658413b89da10ec0998617100e25ea098c0a7079a13f427b824b048e018c2d882ab097e30241f08121803624c2053c247014e018c15583c310022be41d384bf08ea30240988121049a36540c6824b166e3172098c0a705560f0c1d384bf194a11d4604801f082a0c9c098813b1e06232a09dc2ab07860e9c25f84750c320f5c15e84510a320c1403783068263001c00484bc814f0aac1e183a7097e329460480a7082a1102053c2ab07860e9c15583c3194a3024126824b011e1cfc5b081311ef63c22031cc09098e0f3405382eb0276461c125824d097e0e8c0318e73034a11c41328469046a011c5b04063981212fc26382eb048e092c1e684fd014e04ec1ce83a30dde07d403187988277091c09d40a7898e0f3427b84fd07c6092c12382eb1812085c17480a71ea2108a174c4c7079a13dc12584fd042e0f9425f854307c608f41238c0909da07641488e67073a0ba426585210dde10dc28184d11032236c39c893489a334bc5ce44c785560f0c1ff84bf0b5e0e9c2638247181212fc65284190826089450d90fb097b38e430c43ff994a30242d784bf042e12f48c3854b001e0d141ff8618867f0cfc21244c987b63ac2053cc09002207840aa80a704961f4a220c73f1e062d820f3c1450332079a155c24b049a132415583c7073a0e8c41186188557132425f80d907960f1c23a847309fa13dc26880ff05561b1c89f896c85573024220820d09ba0aaa268cc210ec513261238120898f14fc26f430797360c1a25fc2471812092c40e449d98120bac57c822489230a2c1448c4a86af156c8ea42eb879a13f427b82eb043630242488223042a153c6ca83570fc622c4024449185d6302412682a304960f3427e84f70436085422084238dde0f3427f824b047a3024674832e85d7092c17584c720c50bae1e684230a3e06dc2488c09047a088c25f86fb042a127417582e90c3112462568490898f12fc1a383cd00a2015c23844bf884a108e604821b029236521fac6b51fe9006e604801b0d06108a0fac4bf08d20fd4197400d801a00540fa42d385a60afc15d88628963018468144ad890a43648c582831edd0a0671d862d0962108213dcbf1179209ec5ef425990260c2a019c1db109d00c62838258804f00cc01380308037006c14041e9803607a2105c01b0415067600d819c88af006c22b43a980360ea2048c01b0121068e00d81a280d7006c035415f8036057a1a1c01b0685129e00d856486f7006c1bd40e38036038a04ec01b013905ce00d81728943006c6cf449380362e52237c01b194110ce00d843288cb006c36d44078036101a228c01b0a6d029e00d80a68883006c29c443180361142205c01b0df90fd600d86d887df006c375430180360c02000c01b00010f9600d865e82eb006c0ba43e3803614aa1f0c01b0afd0e56560832e87070b0c16388f31ee2223a1a9c6d509d10d26271838307861e42061c349170e030c6528b9281870d245c3804506922e1c061839b17160d4c5968d8716a5030e1a98b2d171e0e641a48b871e62030a1b8c04104690d4e6678b8706930fb45c7432586a6362c6c2835f16d90c8622089dc861703fc25641f793c2267c1858101064223240fb82bf08610c8618591bf13bd0c2e4ef840b133d07de0fb82f31966267c0fb82b713be0c2c48c8c0907a2275460b89e086170bcc00f88c9133e1aa444989d083ef27840f8cc090aed) (ReplayFast.packedGroup 6 0x1ec4ee801d119a007c48e8009139a031c032815b012f10644f14025934621fc0fb84d90c76177431b86230cd205642d3807b13ba0074466801f123a1f8404b8009139a18d42b480c90132031c4e980251f06027c03281b3015e02c404380d312ed025e2618159134601ec4ee801d119a007c48e887f03ee278c03486e1078625dc4e989cf0222025a069c2a50a523f1c2548d89040e034c1fd4159803a2334049c2c713c5007600e82bf134500764d181f712aa141c43f84d90c663b9c2e28fe303aa1f843ee801d1d4212a426b8fba80f7268c03d88cd057e3dbc4d1407b88ce075c4f1807b082e274c43f81dd0462264433689d702e2119c65882f302cd01ee43f81f700f60194049818b12a9024e23387990126119c5a682a2812701ec032815912ee278c0fb85a510fe0adc3cb89a304621a3c7a089911332024a03dc07b04e61e5c008831684e701ec23383790f3101ee03d82b7192101ee03d81f70b4a21fc0ee87e10fba268c78e82f7049a25520acc9e308ce045c162815903af268c3cc88131e3903ce0eb831d0c6e178c3628f40802703cc15f801284df0d4412842658a8e05ba0acc1e10022056212ecc491876311c6c78c50840b078c7e441cd80f2062419b41b9847230ea041cc2f028e020a0d7c53b05ca368a0d1c331082a3aa47c980070eee0fa20cec8c716b5064e13c80c2830f350c75e408783ca021a04ac2bf0091020e10f8290805b057404e819319e6127c6df802d02fe020c5fb8dbb011e061c6d28239040a356a041c23b0492020c6ad8da5070a0e7c6da8dbb051a15a46c782cd0c1a1a5c6db8d710596109c06d8a9f0a46085471d83de805b05740c9802d17ee092424d8da4805b05740c9802d047236940ae8193093500b604a808f19e600b45538d5a8327086c04e415d813a1d1c6b58048813b02745bc815d194a2e120aec09d16f205740228b5082bb02745bc815d199e2caa0aec15d16be42ac2ff824114062e020aec239051e030a055c3c3001102761f68b80810f045c0aa80098012027404380ab1e6205720bacc1f17961eb41c78e4a82bb052c0ae40878012052c00f8087013a3cc4604840e82bb30243be412b8a1613aa04ec09d13e600240a58670817f072c1db843c813b0b1c004c09d017e06e40f2801f1e62023c1e380090a2a0edc144868b048e0e2a04ec0bf08e63cc404e8e7f03ca007c0958629009e219445c88ca8257007c0f2809d1cfe02fc20c8473025605740ba81931e620bcc0df807d0b2e06741218c0e833b130c80d844108760a6409941939f9a3cc417c81930e4209d45b54175837e3cc40ba41938c52013c45c893082bb02fc00f81bf1e62106404e8e7f02ba05d60ba82ff13e505d6176807d21160bec4f484490e49057604e8e7f017e0d141fc812b1e6204e400f805d02ba0be410b801882bb02fc09c805d013a39fc1a283f9025606e47988217049608e412186b2825f09cc192412b817e10644e5410d90a608741d040bf8ce202fc8df89f2817f079404e86b9085a007c05f8e610a2a153c00483b4817f3cc40f28d9b017d03de1a48735070102fe04e80f70d720f1c00f8f610b1e04341e080bf010e1f6c047410d83ca027435c84bf02ba39fc00f8d910f361a2a05fc0bf10a5027604e8509028e05241e383011e621bfa04ec1491ec2035c0e1858f078e02741e085670339027601c805702ea079409a8147078e02741d985ad0b1a168c0e181610c9603a400f8f31027a043434581bf00fa0be42cb90330635043640083a706aa068c20640f186aa12cc25d855080fb26ac03e899a81131334296855080fb0f348df8871002e01f44b28945016617e42ec85e308aa3e8a03ec9450a620b0c4388067079a005c4d689a90b5e02cc28385f90bba1a9c28b84c30a9501ae20a8f6080cf01ac604806718660884035406780d60b1c0358c0900fa0b8c0f885ab0112104c60b80ff00ce00ac86888050c31019e07f841305e6005c124806721b2223c04c84531791019e00b81cd056e0c5431b866901e2225444b806705862232078c45308f9022603e826500d60adc0f882f30c7e04bc60485ab06ea2362035c0f100d61064137406b81e20b8c0f880ff00d609bc2098089204a18645c8824b223d01ae17180ff04de00ac39f826f00d600ac078841305c603fc095810d21b20a2430c827507b6087461e412b81fe22bc30c82170501043603584c3021901ae19986fb230e01aa086c1f105e6064c276867a81e312fc2d5870d0add01f603e80f0820f087c5a340f18b5612fc789911f0a92156c2ae83e481d703ac1b3407d85c645f4078841300fa041c484810d024e43640d780b311d1041e03681f105e6041c31d85dd024b17e40d9829e820f0afc18a40ef821a06ba03ec0f1024e0b8c2e1841300da07c417980ef024a01f415b82bb025606bc083810d12ce1d2c1ff867a82570b8c09380ff22fa02b40d980b30256179474280c7128a0f0c12e82ab182e156203ec1f105e603c409282e3024e03fc2e1841300da45f42d5807d10063e8460485e5015a305c868911f1d0a1dd42b080c704ba260c4d2842f134d09760158618824b01b414f82bf03663e82078c0f100da0b8c8be81f105e604bc13d82bf1cb6200a078c1f105e603c423381f105e6462c12e82e30b5624340938ff50b4a04941c187b70911)))) (q (q (ReplayFast.packedGroup 6 0xf0c21c813d1bc5028e0378219046e0bc41428c808107079403f8069043a08640418c770d0a3c34373873b063e0a0c00c408380d201040f2816680d3000400680a304a6020c00483c300fe05841d580690fee413c29180db1cfe0bb206dc2c112d9028e04180090146058404180090786036c0e381e51cfe116c239851a82c30794041807f0012058401e83c302cf007c3b9416187560d4c1294083803e000406b8903020a0a4c0a6407f810601fc000801f120501fe04180630aee01fc48140d78442087414840838106011403080c185260412041c0110086020c0f28009074642840228a7d08f60304061818500c20d7c1e1839b074a058419480d7020505866f78de91b0e301a090c2351ccd030604180010022240a041ca7d008a004402180c1028608d40e0881f0776020a060c0450312399a003c04508e611d400084190826001c0878ea91e663a341e1914f024230940908ccf036217f4803808d0a8200fc17281e8811b0a243c1400788ea11cc022808d0832043c2098003000a001c0b583c30182190c0b388bf02c1059e6678473194a011420c810f011a001c0b583c30826190c1cd82c3039a034c148816704720b2c2878293178a361c50c8c6082d7104c20c80451f260ce4812847f1c7205ac13582c3076105ae0d88ced0de63122046c419021e104c0228475199e41f402a90f11b0609440b5855902ce0ce4812847f011a28320b3c419021e011423983c30ec605861328a0c821f11d46678f3101fe010c1e1810e82b3018c08c4157938a253c09dc0b307e904be1c2868b204a05d2091cd171fe9041e42887490e8a01cc49941018736311a07cc18506c201146d240f791aa0f4c49340d383be1e0c68040c98786060a058cd9d096102be0f1840a80b30164107408b9d620a3c25b4017811620fc057883301923c7400b8844815f210441985a7015e20b4058883d22e61c4c8a040c9816220f4057882d088a022c41f40b1908a0004031855f223e210a057c84305c62112045c0011089021e0b881a508720f9c1d5407d8e960dcc11283710fa501ae7cc90568057417c7ea401785e607c200ac1e302763caa000c0170aee12fc2d6806b002e13d40158001070200540f980050d260f1c1db8f4f020211d42c48618800313ec0158017078e01f41f0806b1e9e30240f885ad0202021c2c980010782022c0de81c9092a088c23b82b30162108424b81f301b640a445880ae816300ac0048684800313ec0158017078e01f41f0800100d63d3c0f885ad069a2014058842100121862058c06b0b5a13ec01583c700fa0f8440284348117021c27d802b002e0f1c03e83e1000216b421983c1037a08342d68561002e00ac0698c09104e037a043c01723a901f600b835680d7005c2f0406989d208ec1d5402b9f3e005e12580870426005c88f855d0ab600ac1f28c328057005c2d680870792305c23a84130a8e01a401583c3223e086412484a3075603242034069a23e2e442a3855d078e09241d6821f043208e472f87a3185202c461281831f263aa40348f85000a12e47198381073234f45854017810e16b40358017078601f423a844b0ade15842fe407d810e01ac00b802b0b5a11dc0dd82c907863c4c86882b50e8600546758a58802f01ac04383c90b5a04041e382c908b201f421084770376108412482f3002e103c7548f1321a2001c3a18d24802f108400b880b13961e24036810680fb16b40c38da311f611d4352880907763fc2035c5ad1ec2021c2b78c1700d60f1c0158a590d7a1b04045857a80d716b4035856f0202305c8688f131ec2021c87283c9056e0f0c12480f71d52001c286807d030640941e18341182e16b408084010af60edc0d191d3088d01f60df807d07a227a207bc5ad0161021e09180f70786021c2d68f6100d60794080856f182e09241d586bd0d8200140458589016103de0918009010e16b403580b0810f16b47b0806b237e00ac7d88f3103063aa407c83c7010e1a14868800501ee0f02091c12302b204bc7d8834102ad04be33d81610b5a02c409781231c7622c20b0c10101fd056608080ff005616b40ac8457082602c20acc12f116200ac09185ad1c7602c2097c101025d055e8128224825f0e3407f85690136019c86d4123824616b4080856f182e156c0978157078609241d58ceb002a179c1ee861882af055c069c10101a5055e09185ad0ade15842ad8269042205ba097c02b20960ce2091c5ad025e06ec091811708ee19ec210412f9e260ac409785ad041a119410b8211094504be2d690d100563aa40038742822304bc5ab410d887e0e645d640c98d82055a058c56f17221862057c08f0db9026604c89bf10ee270c05780b1121e3ddc7a689af06c6096a058c9c3013226fc2d280b102c205ec4c580c781ea1a02058c0af138602644df887704523d241b189af089e0602057c3cd013302bc43b80b11356031c48780991316114c07a80c901a7002407f40c99792092408240c78202271a058c429138d02be4e3856b0b5a0bfc2b9409f8526328a03fc0a700fd022613e8d7280d30fc466183eb1c9d009616381e5083216bc00e8089004a39fc1aa80dd021a2e82012c419238d007603d89dd003a23344d1802513c601a415c8976804b268c43f81f700f627740129095139e0f0c4d1887f03ee136431d85dd02b2) (q (ReplayFast.packedGroup 6 0x119c0318859015223ac03d848f0fe23dfa054c2e30039009605580a1015221844ad801d03b63d0c012863b114e177403681248157000442d806712a502a617981f112b60bcc0f8801d10c20094453806d0142169c15f80f28143257c42e895d00ce07da04ac079129e0bd48c5894e80f324fc4a0807905c6239a03cc93b10aa000403c893c811f253404788ef10be113c17d8f0e811f253442f895d012a0044226895706ca0adc047843a812b253461b88ef025a2292047c08f0129025e02480090ad1025600881e1022e0df48d9408f815a1a1403283f481172074043c0090521020e33381a7011501e60f882f31efd01c606c8b9d00e234ba02dc4910091016653e822100b2333c10b84c300d2087414880d3047235d4097808d19ae073433c825d09e20a2c34a82af19ee308c5e9405982de090c06f404f844206d4386821d0446130c098826d0a3a168c02781d900b2016c024828b232a0afc11f850710ad016e02482bf03ea0a245ac405980b202544de405980920a2c15f823f10e9013e47188df002e38a4453404783ee21bc4a18e29133900f60d38c24801b087410b822302fa1d2c02f8c308017039c03f4009807a002c004806302320f2c1e683bb015203fc0a2879a80130024008847508e600040058083001a0d1421090ef080a100c1fe842b008e0f1c02783b30c4a1d3445582e7169601041298e67042606bc16440478016002400883450c5611d42398001001a00f405483c300b6036a004c00b068a03fc20a8bb5001100f60058183214211ec01e834512dd00f6005804503060e8c0c48043199e29741cd83cb077602ac3a680ff03ce46c40438e6703260c6415b83210eb601b43ae802f9ede237a005c00b008a011c0058243008200f480a8211043a091c12282190436023c5b08285005e09d40618d410b7a35ea023c371001700f407f8079007a002c023821304420bf40bf81ad049608e41248059012e1a947e682c31fe2108204bc389012e2dcc05089151859025e04b8c19017608ac13e837e817710fc086880f1a3d025e04b80bb066a19242ea80cf179e11745f040cf8d760fb466d40bb99aa347c6898bd6812f06ac735827d1aae28045f64047808e01e601e8f9d01aa0f9c0879084808f002c17e804700f21a945b0407980f20fb407b4047807a011c80a88ca8113073c509400b8016399c06c90fb0016399c06c803d0722003404b8217011202ec11d80b71cf6033c62c81a7091a11fc237841c819f03640068217017602dc01e817d1a3a107a05dcbf30d6e01c44c940b783c608ec0cf848d166d025e0058e67044a0a740c480d9007a003425180b718ba44d404b8252816f002c7338189001a128c112829d01b2122c1298235012f000c002820b041d002e0448c370112002c01e809700860f9c7ce80d51762078c84240978112002c1098221043e00f407480968163302457184b117aa0b3c688409787122e2460480970186061427389fb15c602c204bc2b7012e27147b782f513fe3f944cb409798122e241c482b7012e02dc4a7825705ea256c7f28940816f2e2412982270062048c4cc8fe51339025e00b88611812094c11382b7012e02ec443409782d240247cd81fd0536042c08480b7019e17046654089807a03fa034c0630002003202ccb570e322e24230876504720a1c38b403d8292052c01e8197214229f40c480e7015611ec7338225038604e40a5801100b23b340b682a10002106a01ec069042e0224034814b00221a8c10880970832018c2518111007a0b64694820e807b00f43cc8160807b092401e812082c3018c2f3830500f2094c13b80d9053a082a088c14b00d2084404b841900c60224008848f0f3201e406c82351cc21b2c37a914b079a018c1db83aa812f01a410880890022025c088800102bf0bfc23141118112278a04bc089012e03f600089e2812f00440a58e6701b239842f3808900d2018c2518253012e3e648ce829d0416069a04bc01102961e64377408982960524034821701fa0dc460740698292052c04b806901fa087404440fd863e0c94088824304e20062034c149029603f40b38097029605240a2821d203625b40ba800900d205ac11a4097812e05840a5813902be059c80d896d1ea216342c9819b1ffa025c0b389e282d705ac3da4175829632aa0b3c161043a052c09c815f01b2004420c83af094e018c730896d0d9644fc1de86f482c30dc47f3415f80ba3f3204bc1490296025c112814b1e32052411b824302be027406187db03e206320afc0110296090c11b815f083207c43cc818d198d057e008814b048608dc12382451e32049c3ed815f1e361fc43c7878b0da636920afc14b1e321f6c1218237048e0914093818d15b61e3c3c586d2812f08740a58149024e057c07b81610002025a0b0cd8d02c102260af80f706ba059c144808882d70f0c8a5411182220c7a0b3d10d04ea338a0b0c1ab234a1b4a089c009079903f61b8822481b71b0c37386c10e7902ae0088145103d023e4fd8285011d028e1e188848107106420980830b5e0d1480b87d50a95020e04180ab08ea18a405187268157002c07f40a3800203fc1a28c211ef63bcc1ac408381fe0d140f1819516fa0eec07e4035810602ac10c8e7f043a020c0f2801f000201fc60e8f0d02aa044c05180c30032061401a8d9106c2) (ReplayFast.packedGroup 6 0x9c041801b0b52049c1098025006202443f882fb10de1e943d4899d089e0932048c005018612c4664802b0b71020e000809280c308640138083056e0184163807e80c30014022806101aa07dc6678253044e009401882fb10de048c4ce4027800a08640138009026e050c048872d04c6010c1b44091858e009c1248009043202441c480fd1b1a084c05a4091804e050c09b8249001208641f38043103e428408181c308f608e40568369012102b6002875316b234d469b8bdd19b234b40f78d20810b00240424027858e00140138219058202b45ab80c7079a0f2c1d98a58818f00145ab872d06d611cc314872b09961ef43ff40ad804e0b0410c80ad0196106c06382ff0176001406f40c78582086407280c715820cbc06940e5800a086406fcc2f01b70ff461240cb81961a7c17f80ba81971a7c046c395011902b601382c104320dac0f280ad0196452461780cd8622060a065c00506d60794056857b007a30bc1dd89f6815b001477e8263019a1a7a013c02701b6086417982130492037c06540278432036c013836b049208e400284c90159036e16380db02be278a06fc0f5194d036e00081e501ba278a06ac00103ca204c06e807e81a700140ce40b5816a0cd40028d3508ba3332067c2f510d9032e0028c3918a2313c5db8c4308ba1022041c2c10105030624286df1136095c86c40ad800a02b45e840bf800a333205ac0051a3102c625587c2815b31ac0658815072e45aa055c32f011900c60fb884b00622412050c0051a1502360028d3280570e14055801c800b0234004802b000a0dda046c1fb000a00ac0b74085800208cc7b0402b851e084c1108005005607ec042808d015a0024124819301420612056c00504922c5a050ccf122b608aa046cc09044202140468009005640341098e6b0c02191c6048005005607ec6348c1522ba02841cb81910ed208ac6a840a1800a00ac0fd8c6922ba19fc1b08c98811b0014149802b03f6032c635872b04fa0b5c5dd4085999e0884109800503f602140468009166102361108213010a00240218005014202b40588199011a02d480183cc816b088410980850012010c16483cd08ee163408d40b18ef2002411080fb054203542c987fb1a4902b60048c09060630cc78990b709260b22050c221042602140898221042602360428009073609f460480051b422fbc6c38d96810b00141498c09005607ec59d80cb18ea09f46298bbb045633b44b58d8718dd00160028ccf010a001404680a1031207ec60140a1800a02d414780c0810b00140c4808d010a0014050823904260a5c01581fb1cbe39ac1498059197e0a4c2ff82410bf618146048c63016202b45018cbc810b02340508005047202ec16580be801f110c1b6800f010902fe6048293017d03365a1845f090e0d6205fcc63016228645e340b185263302050c239011a302400280b501620b0409f815122921ef40e580cd0002007c18282cb019e007c0008293078602fc09e80a0819f44ac8a590a304d5033604680b105820b1c002808d018e069c05a8239181246742c685990b420b2c17f82fd23d20cbc14980a0818f04fc8a4815103961ef40ff845f0836031c3fa82ff07760f52063c73d077e10aa058c08d042602c406682c9018e0a9c00284211fe244e407286a522ea43ac28682fd031e170c05f83c6818f001405a8183019e0aa4000830505be0b8406340cf83c62084243800388fe3a34001896e819b001402c802b007e0c34064c629000d02b601581fb015a2c9a063cbe50b8618f2058c08d047210946048005016a00fc16190d1158202c417e80bb84ce429413440b198120c1419782cb095a0282056d077177102360028189011902ae00083cc813f010c0664021852a03247f84005813e02b400281a7051e1f42002c0c7046a008400280ab01b2071c05d82211812027c0fd81e90946082c252828f005607ec06180b10309031e04f80ad051e3eca05dc0ad0156088404f802b051e456a056c09f03f60024147897307e60412055c09f03f6022a04fc09f015a25b424381a71f9a0024055822101b223f401582fd05fe03fc3518db11dfe0d645d089e2815b02ac160809f001203fc17e80ac8157027c07480aa815b1a9437f40ab8512025a04fc08d044202ac0468213011a30240fd84a3013e06ac1c28619101a0f1c8ba87e509820dea055c08d013e088405683f301560d8465f40ad818e02b41b08ba31e2d02b60158ba32341027e04680ad0442027c05d822b04260a4c62b40bb811a0a4c109809f03f600ac0138c091cd617ec05687570176315a063c02b178102ee302804b0952082414b81a7193a08e45248c5e815b00ac1498b40815700ac25a409587ea284a015c21f0056019404a40a19792331450c8c64807301e40a3803900ea01ee0fc8e66805700ac03d8147001200e411a83768057019410f802b012b0a240ae402b805601ea047c8af05a604ec168407b842a087c0fd816f051219e4640407989060d2a033c80d02dd0096012894d004a215c4a780671285009603c8001004a258203cc02512b2023c4b0402580f2009417180950462229c15f8f6e80f30094233806300f2123c4788025089e0094233806300f2123c430802508ce018c03c848f228a3c3a03cc0a1004a01ec2d38079012a07c403382f3108e058c063407b804a))) (q (q (ReplayFast.packedGroup 6 0xc04580090072018c01280110006092411c800d007a02240468091010600ac02c8265012a1ef40f58581018e0ee41e5402b8106024404b808d0012397c112903b01da024c052802b06461a4402680bb01d500f616882d3039e22ba006c2f300220764012800d03ee00f4023c4c30532011a01ec003001a00440d0801c801b002401c8003007a016400680fa807b000c0048011007a0bf420e8ecd0d4a033201ec03900060924008841d1d9a00f40d0800900c60c1436582e1019a45d40c783cc807b018c07e4039804a00440018065007a00e40148048807b088c001854f007300e40018086807301940128011000600e40148080807300440d682151436000c1b7803905fa00f4133816e807b00440018aac8073004410a8065004a000c01c8aad011d00e60608096803f000c2a74011802201a4001867b003e007201bc1f10039007e0088003003e16bc0f284190a7a03c406e80c5044602aa00fc0110006007c01b808b082e002401c805900cd00e620b822500723d2c0f080dd015900e620b8069044a3d2c05686ab0666034c1cd811d060900de008801f029e0374004800301c1007e0088003238e004400185f701ce02ac1e583b3103a004400185f701ce03240da80ab001a133c019833d1df21c34034823909d60fbc06f82a0802300dc008801e806f00dc008800301ca021a01bc011000600e40508037038900e60728011807a000c10a801102de19e40664011807a01dc03a80690006050409a801100f201ea008c03d00720004008807700ea0c140b9859f010900e601e8149026a0504074821504460194034800300ba00e401280030472018202ec149026a0ab482b906f00ba09842cc809f0189018604b80bf00c225ec099861704aa0fd201ec03d001203dc02c80f50156000c77c80f30022009410b800900b202ac02486a3202e38ec4bd8133039e185a07bc03d0012000c07a80c9000a0f9c5d2822481eb007c01e8009002203940e280a0807b000c07a803d00b2035c012824901ee056407dc3c5018d00f60018291000603ec07a8069049200f407ec119015900f611e8f0d02b603f417f841b007a033207ec30502de0b841e6818f065e073207dc0f50006009407bc1f713b6073c43e40e58b52009400182f301c903d6001868503ca2b640b781550f3a045435640f383ca39fc3ca40ed812602741af80a481cb07dc4d080ed10f901061ad804081c3105c03340039812088400140df834e032a06dc8c305f6227a018c21b008a00c2002c00504c500ce0028032819b001461240cb800a1eca064c0050e59031e002910c818b001439740bd800a1cc205dc00502ed02d600285ce815f001469540ad800a2d5a055c005221d02a60028eb0814f001462140a5800a33d204ac00519e5024e0028cfe812300145e9408d800a2d42044c0051a01020e0028cd080c3001466c404b800a3112021c005189d01060028d04807f00142584031813a1e2c6d28ce50da500a68b980b3012a0342013c04901a202248b94023802e02cc46e88e104062302007c005021a0e1a005c0050e51000e10f800b0006008c00782190012009c0db83cc804f00140f18001029a00240d282050e06333c5ab81b702a6441c40b400f8432002c05480270046003c21240278046000c00580fd000a002433385e908263bb4612402384320014011872d0006003c601884d1661008e002800b0432084c0118b591a3200a401580b48047220400e4003800a003c00582190006009c011800900622d5c395803f083a0ff4758403f8a8a00240f184130c52092426588208063001400180230012009c0058219001e00c420e82fd184a00f600486a507fa33b2018cccf00120864209808300aa0b0c8a44023804e002c001800f000a08643968263004618ac82f90a100860f9c3ea847b08620d62011c2fd04320014161872d01761a7a001c219001e002c0bf82c90426000c1248239084a001414b8b591a6a33345ee8cd9009608240118609079a174c06240038016003c01380310012078c00082130592086412482fd04a2112c210917505520a9c2088003014a2f942fe834f015d000e00481e30306015441081a9000500c600282190e5a098c00282130592086417e818713ee0f0c798826f1f2602f4696402780160c0c00e401f80020072007c00b003e029c00880e10039002e10c8005001e009c0058031029a00fc161803d210100c6007802703e2002c12c4027801e002c10c802700620004212803f180500c6005800f043200c201fc005029a0024396833b166900c6002802712060532013c2b703ee0c2c40987f10002009401882fb10de1e943d480731339003e00580ff000a086400582b7004e010401f800f083a030459c8c4f06be036c622400f8586086403085ab001d01861828239011a1dec055403f800a0864013804100c2104c0488b570e5618a401f40918826020c064803e8107033467640618b5e003a020c0050432002c0208001084a436c6254041800a002c16482970426086412483050596436c59c8c51189e30e45db80410371003e0028263001e1a7a020d07709ae183c1174027800a086400586f316723144627801d00020f341c28213187207b42548d9d05b60404621400b800a009c0308009026e050c041800b0e5a2e84020836881070b1c10c82b703ee) (ReplayFast.packedGroup 5 0x230417d889c802301b443b82fb10a10036002821b00060034007c007004a03440149173142601b4460871f0e4601cc8c582f51169001e002821d046e0914121821b000607c4003853d001e004404e800b002e01b443c88890026220a00bc0db116e078c6b18f2a802307c400882bf17e9004646182b91165003e10e83b0800f001412181f10436000c003800d813a003401788c2801b01b44438f6f10f1002e10d80f90139001e002824303e2087410882450436000c003800b001a230c15c807d1165003603682bf10f1002e0028243004a07c400580171186120446f400b857e27040ab8878800f07c410d800b0186001c1fb400b8e821f9c06d828302d208fa003c06d02520b4c2d98104800b0034000801d0006002c02c8007001e00141128ba507ce016a007c003002200340058007003e085488d80491162047c00781ad05aa02dc038400f8006016c003c003010e002c02c8003002200340038021044a002401282f30046003c07640238e0a03448b981d300da2302010c00902de333c034833100ca440c01d911b005a014402988b1017211d40584007801601640068011000616bc29e8021044a3d2c00340218012286c10a910300760d1c1278498801f11a47a580212075002e0068011000601a4005800f019202ac0248033004622c40be888506b20eec1e183b300be08b402d802b0c4a02ba011c069001a000c2d7826d0a7a1c340da84cf02f224c41a183b3047204aa007c069044601240628057007a45c47ea88b1110a0ecc1e187330459002e0018009004e00e40118027001201a400680110006092400780fb001622c4051822c804700240114027804e085400880090006002c3c988b0804f088c004800d0006059405e803f004e0a0c02180a706b6012a01fc00d08ea000c29e8011143600241248239007e360c02a81710ab202a201fc00900020c143d883d9015100ae1e1802b206a02ba01ec5af04bd00e606b8225015a11a4054402b80020f0c4f94027807e01040c240238006003429e8066801b0044001800d00461f7c0404023801a00e401280110006008c04380268047003401c80250022000c1798249005601641128201084a00145d283e7016a008a015c063084a011a006c02b03e2003400e401f80b2153a006c02b000600441488e67079a036462a800d0056007c02c80031cce004402784cd08f2018c12987eb019500ae00680390022018c0018249047200ac01e86f70112023404184d70a9e01646c683cf012900f6031803d00b2011e08c80aa807b089481d800480570bcc006801103b20094001802b03ee011c001800d0a9d00ae027854e801b)) (q (ReplayFast.packedGroup 4 0xc1088007024e038c000800b0062204c3f890011df20024786400b8002001412180070422091c00581f100d61f6a005c01d0003001410d82430006001c071821d048a091c000800b001e00340f8807f02320c7a007c21b03ca00d473f80d5083216bc078831e801b0014121823700060874000800b0436001c071806f05de00943f38f6f00210006002821b0486000c00380e3004a08741088247001e00040f8807f001a004c035897b0266243c30b898b01321f243e289b903a1004e002824303e2000410d8003000e038c01282fb1202041c497400d8002001412282470486086c006400f800a086c1218003000e038c012821d042208dc1228247001e01bc17780130022079401a8e7f01aa10642d780f11741004600d80110fcd004e15c8937075e0c3a008c1690e82454c4e287cb0f9e0932007c21d0436003c0f2803501ba10648ad400f843a086c022800d82320062003c0050486000c003800d001e30dc04d400f800e0072006c0370fbd001e002821d046e0914121821b000600340008007013a002c007806d01b6005445b400f80021d0400a80cf10f1001e002821b0486001c8b98003042222c471d80250166003c006800111c9003e15f806d1366030c14180ee801b001c002821d0486086c001800f013a002c0068c370022) (ReplayFast.packedGroup 0 0x5046e091412382430436))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24576 : (runProg 6 (evenMask 217) (s24576,get4 s24576 0) p24576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h42 h44 h58 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24576 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z5872 u60 60) u62 62) u120 120),Z917,Z917⟩,⟨Z2219,Z6979,Z2219,Z2219⟩,⟨Z3495,(R Z7725 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z213 1),(R Z4870 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1299 26),Z6182,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2528 113),Z7112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3764⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5136 u60 60),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1536,Z6595,Z1536,Z1536⟩,⟨(R Z2800 u120 120),Z7236,(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R Z4062 u87 87)⟩,⟨⟨Z688,(R (R Z5653 u96 96) u100 100),Z688,Z688⟩,⟨Z1922,(R Z6825 u110 110),Z1922,Z1922⟩,⟨(R u63 Z3237 63),(R Z7584 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4450⟩⟩,⟨⟨⟨Z35,(R Z4720 u62 62),Z35,Z35⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z6015 u110 110),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z7012 u110 110),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3572,(R (R Z7759 u44 44) u110 110),Z3572,Z3572⟩⟩,⟨⟨Z282,(R (R Z4955 u87 87) u96 96),Z282,Z282⟩,⟨Z1361,Z6255,Z1361,Z1361⟩,⟨(R u113 Z2577 113),(R Z7133 u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3828⟩,⟨⟨(R u79 Z556 79),Z5161,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6695 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2956 113),(R Z7260 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4114 u60 60)⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5715 u60 60) u96 96) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1957,(R Z6851 u44 44),Z1957,Z1957⟩,⟨(R u127 Z3263 127),(R Z7625 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4748 u72 72) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1112 86),(R Z6082 u44 44),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2349 42),Z7042,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3632,Z7806,Z3632,Z3632⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5010 u60 60) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1428 84),Z6454,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2645,(R Z7165 u44 44),Z2645,Z2645⟩,Z3922⟩,⟨⟨Z602,(R (R Z5453 u62 62) u87 87),Z602,Z602⟩,⟨(R Z1763 u106 106),Z6738,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z3107,Z7321,Z3107,Z3107⟩,Z4176⟩,⟨⟨(R u79 Z747 79),(R (R Z5749 u62 62) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z6891,Z2029,Z2029⟩,⟨Z3326,Z7654,Z3326,Z3326⟩,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4812 u62 62) u72 72) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,Z6134,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7074,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3684⟩,⟨⟨(R u65 Z449 65),(R (R Z5054 u60 60) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z6526,Z1480,Z1480⟩,⟨(R u113 Z2732 113),Z7217,(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z618,(R (R (R Z5508 u60 60) u62 62) u87 87),Z618,Z618⟩,⟨Z1834,Z6782,Z1834,Z1834⟩,⟨(R u127 Z3154 127),(R Z7430 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4346 u87 87)⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5787 u62 62) u100 100) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2141 42),Z6914,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3432,(R Z7692 u44 44),Z3432,Z3432⟩,(R (R Z4587 u62 62) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5959,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2236,Z6984,Z2236,Z2236⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4902 u62 62) u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z6195,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R u113 Z2532 113),Z7116,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3773⟩,⟨⟨(R u15 Z517 15),(R Z5142 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6615 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),Z7242,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4084 u100 100)⟩,⟨⟨Z692,(R (R Z5660 u96 96) u120 120),Z692,Z692⟩,⟨Z1930,Z6830,Z1930,Z1930⟩,⟨(R u63 Z3247 63),(R Z7593 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4730 u60 60) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,Z6030,Z1037,Z1037⟩,⟨Z2300,(R Z7023 u110 110),Z2300,Z2300⟩,⟨Z3593,(R Z7764 u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u86 Z293 86),(R Z4981 u100 100),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1371,Z6298,Z1371,Z1371⟩,⟨(R u49 Z2598 49),(R Z7141 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3832⟩,⟨⟨Z579,Z5179,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6714,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z3037 63),(R Z7268 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4120 u62 62)⟩,⟨⟨(R u15 Z726 15),(R (R Z5722 u96 96) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1969,(R Z6870 u110 110),Z1969,Z1969⟩,⟨(R u63 Z3274 63),Z7637,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4515 u96 96) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4757 u72 72) u96 96),Z88,Z88⟩,⟨(R u88 (R u86 Z1116 86) 88),Z6094,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2355 42),Z7047,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3641,(R Z7813 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5018 u100 100) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6470,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2671 u20 20) u50 50) u60 60),Z7177,(R (R (R Z2671 u20 20) u50 50) u60 60),(R (R (R Z2671 u20 20) u50 50) u60 60)⟩,(R Z3966 u60 60)⟩,⟨⟨Z606,(R (R Z5458 u87 87) u96 96),Z606,Z606⟩,⟨Z1789,(R Z6744 u110 110),Z1789,Z1789⟩,⟨(R Z3118 u122 122),Z7344,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4183 u60 60)⟩,⟨⟨(R u79 Z751 79),(R (R Z5758 u100 100) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6897 u110 110),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3352,(R Z7662 u44 44),Z3352,Z3352⟩,(R (R Z4547 u60 60) u96 96)⟩⟩,⟨⟨⟨Z154,(R (R Z4839 u72 72) u100 100),Z154,Z154⟩,⟨(R Z1283 u90 90),Z6146,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7096,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3719⟩,⟨⟨Z459,(R (R Z5091 u87 87) u96 96),Z459,Z459⟩,⟨Z1494,Z6547,Z1494,Z1494⟩,⟨(R u113 Z2745 113),(R Z7222 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5604 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1886,Z6806,Z1886,Z1886⟩,⟨(R u127 Z3165 127),Z7450,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨Z811,(R Z5809 u60 60),Z811,Z811⟩,⟨(R u42 Z2145 42),Z6959,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3451,Z7697,Z3451,Z3451⟩,(R Z4610 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4704 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5982,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2241,Z6992,Z2241,Z2241⟩,⟨Z3521,Z7739,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z239 65),(R Z4911 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6210,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u113 Z2537 113),(R Z7123 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3799⟩,⟨⟨(R u15 Z531 15),(R (R Z5147 u62 62) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6623,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2860,Z7246,Z2860,Z2860⟩,Z4092⟩,⟨⟨Z697,(R (R Z5671 u62 62) u100 100),Z697,Z697⟩,⟨Z1934,Z6836,Z1934,Z1934⟩,⟨(R u127 Z3252 127),(R Z7601 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4738 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1057 86),Z6050,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2339,(R Z7029 u44 44),Z2339,Z2339⟩,⟨Z3613,(R Z7782 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z305 15),(R Z4989 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1390,Z6342,Z1390,Z1390⟩,⟨(R u113 Z2622 113),(R Z7148 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3868⟩,⟨⟨(R Z590 u44 44),(R Z5189 u62 62),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1712,Z6722,Z1712,Z1712⟩,⟨(R u127 Z3051 127),Z7281,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u15 Z732 15),(R Z5739 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R Z6878 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7641,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4766 u60 60) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1122 86),Z6106,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2363,Z7051,Z2363,Z2363⟩,⟨Z3651,(R Z7838 u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z415 1),Z5025,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,Z6482,Z1465,Z1465⟩,⟨(R (R Z2694 u100 100) u120 120),Z7190,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,(R Z3980 u72 72)⟩,⟨⟨Z610,(R (R Z5464 u87 87) u100 100),Z610,Z610⟩,⟨Z1810,Z6752,Z1810,Z1810⟩,⟨Z3122,(R Z7390 u44 44),Z3122,Z3122⟩,(R Z4318 u87 87)⟩,⟨⟨(R u15 Z761 15),(R (R Z5776 u100 100) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2087 42),Z6904,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3375,(R (R Z7678 u44 44) u110 110),Z3375,Z3375⟩,(R (R Z4552 u62 62) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4850 u72 72) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1289 26),(R Z6154 u110 110),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7102 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3746⟩,⟨⟨(R u42 Z472 42),(R (R Z5101 u62 62) u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1499,Z6559,Z1499,Z1499⟩,⟨(R (R (R Z2778 u22 22) u50 50) u62 62),Z7227,(R (R (R Z2778 u22 22) u50 50) u62 62),(R (R (R Z2778 u22 22) u50 50) u62 62)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u79 Z648 79),(R Z5608 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1896,(R Z6813 u44 44),Z1896,Z1896⟩,⟨(R Z3225 u122 122),Z7568,(R Z3225 u122 122),(R Z3225 u122 122)⟩,(R (R Z4366 u62 62) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5815 u62 62) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z6967 u110 110),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨Z3458,(R Z7708 u110 110),Z3458,Z3458⟩,(R Z4620 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4712 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5994,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2287,Z6998,Z2287,Z2287⟩,⟨Z3540,Z7746,Z3540,Z3540⟩⟩,⟨⟨Z262,Z4917,Z262,Z262⟩,⟨Z1343,Z6222,Z1343,Z1343⟩,⟨(R u113 Z2570 113),Z7128,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3813⟩,⟨⟨(R u79 Z545 79),(R (R Z5154 u100 100) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1629,(R (R Z6675 u44 44) u110 110),Z1629,Z1629⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7252 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z4108⟩,⟨⟨Z709,(R (R Z5707 u60 60) u62 62),Z709,Z709⟩,⟨Z1944,(R Z6844 u110 110),Z1944,Z1944⟩,⟨(R u127 Z3257 127),(R Z7618 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4743 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6063,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2343 u110 110),Z7037,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3617,(R Z7788 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5002 u96 96) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1395 26),(R Z6430 u44 44),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2633 113),Z7160,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3885⟩,⟨⟨Z595,(R (R Z5441 u60 60) u87 87),Z595,Z595⟩,⟨(R (R Z1759 u100 100) u106 106),Z6731,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z3062 127),(R Z7287 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4154⟩,⟨⟨(R u79 Z742 79),(R (R Z5745 u60 60) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),Z6885,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3320,(R Z7647 u44 44),Z3320,Z3320⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),Z6126,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7069,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3666,(R Z7849 u110 110),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z440 65),Z5047,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z6514 u44 44),Z1471,Z1471⟩,⟨(R u49 Z2718 49),(R Z7197 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,(R Z4002 u72 72)⟩,⟨⟨Z614,(R (R Z5504 u60 60) u87 87),Z614,Z614⟩,⟨(R Z1815 u100 100),(R Z6759 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z3140 63),Z7423,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u15 Z765 15),(R (R Z5783 u100 100) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2131 u106 106),Z6909,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3394,(R Z7683 u110 110),Z3394,Z3394⟩,(R (R Z4580 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z4858 u62 62) u72 72) u96 96),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z6162,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),Z7107,(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,Z3760⟩,⟨⟨Z496,(R Z5126 u62 62),Z496,Z496⟩,⟨(R u26 Z1506 26),(R Z6586 u110 110),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2796,Z7232,Z2796,Z2796⟩,(R (R Z4044 u60 60) u72 72)⟩,⟨⟨(R u79 Z659 79),(R Z5623 u60 60),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1906,Z6819,Z1906,Z1906⟩,⟨(R (R Z3229 u110 110) u122 122),Z7576,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩,(R Z4428 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5865 u62 62),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2214 u44 44),Z6973,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3467,(R Z7719 u110 110),Z3467,Z3467⟩,(R Z4644 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4686 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z5954,Z934,Z934⟩,⟨Z2223,Z6980,Z2223,Z2223⟩,⟨Z3496,(R Z7727 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4893 u62 62) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1300 26),Z6186,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2529 113),(R Z7113 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3765⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5137 u62 62),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1546 86),Z6607,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2806,Z7238,Z2806,Z2806⟩,(R Z4064 u87 87)⟩,⟨⟨Z689,(R Z5654 u96 96),Z689,Z689⟩,⟨Z1923,Z6826,Z1923,Z1923⟩,⟨(R u63 Z3238 63),Z7586,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4722 u60 60) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z6018,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2293 u100 100),Z7013,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3575,(R Z7760 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u86 Z283 86),(R Z4957 u87 87),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1364,Z6263,Z1364,Z1364⟩,⟨(R Z2593 u122 122),Z7134,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3829⟩,⟨⟨(R u79 Z557 79),(R Z5162 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2958 113),(R Z7261 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4115 u60 60)⟩,⟨⟨(R Z721 u110 110),(R (R (R Z5716 u62 62) u96 96) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u104 Z1962 104),(R Z6852 u110 110),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3264,(R Z7627 u110 110),Z3264,Z3264⟩,(R Z4510 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4749 u60 60) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z6083 u44 44),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2350,Z7043,Z2350,Z2350⟩,⟨Z3633,(R (R Z7808 u44 44) u110 110),Z3633,Z3633⟩⟩,⟨⟨Z354,(R (R Z5011 u62 62) u96 96),Z354,Z354⟩,⟨(R u84 Z1429 84),Z6455,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2647,(R Z7167 u110 110),Z2647,Z2647⟩,(R Z3934 u100 100)⟩,⟨⟨Z603,(R (R (R Z5454 u87 87) u96 96) u100 100),Z603,Z603⟩,⟨Z1770,Z6739,Z1770,Z1770⟩,⟨Z3114,Z7330,Z3114,Z3114⟩,(R Z4178 u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5750 u60 60) u96 96) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2058 104),Z6893,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3327,(R Z7655 u44 44),Z3327,Z3327⟩,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4827 u72 72) u96 96),Z139,Z139⟩,⟨Z1274,Z6135,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7077 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3686⟩,⟨⟨(R u65 Z450 65),(R (R Z5055 u62 62) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z6534,Z1490,Z1490⟩,⟨(R u113 Z2738 113),Z7218,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4014 u72 72)⟩,⟨⟨(R u15 Z621 15),(R (R Z5598 u96 96) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,Z6783,Z1871,Z1871⟩,⟨(R u127 Z3162 127),Z7436,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4350 u87 87)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5788 u60 60) u62 62) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u58 (R u42 Z2142 42) 58),Z6915,(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨Z3434,(R Z7693 u110 110),Z3434,Z3434⟩,(R (R Z4588 u62 62) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z951 84),Z5962,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2237,(R Z6988 u110 110),Z2237,Z2237⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4903 u60 60) u62 62) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6198,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u113 Z2533 113),Z7118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3774⟩,⟨⟨(R u15 Z518 15),(R Z5144 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6618,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2846 127),(R Z7243 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4086⟩,⟨⟨Z694,(R (R Z5661 u60 60) u96 96),Z694,Z694⟩,⟨Z1931,Z6831,Z1931,Z1931⟩,⟨(R u127 Z3248 127),Z7594,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4464 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4732 u60 60) u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z6031,Z1038,Z1038⟩,⟨Z2303,Z7025,Z2303,Z2303⟩,⟨Z3594,Z7766,Z3594,Z3594⟩⟩,⟨⟨(R Z295 u72 72),Z4982,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,Z6302,Z1382,Z1382⟩,⟨(R u49 Z2609 49),Z7142,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3854⟩,⟨⟨(R Z587 u44 44),(R Z5186 u62 62),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3045 127),Z7270,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4130 u87 87)⟩,⟨⟨(R u15 Z727 15),(R (R Z5723 u60 60) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1975 u110 110),(R (R Z6874 u44 44) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3291 127),(R Z7638 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R Z4516 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4758 u72 72) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z6095,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2357,(R Z7048 u44 44),Z2357,Z2357⟩,⟨Z3642,Z7815,Z3642,Z3642⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5019 u60 60) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,(R Z6473 u44 44),Z1447,Z1447⟩,⟨(R (R (R Z2673 u20 20) u50 50) u60 60),Z7179,(R (R (R Z2673 u20 20) u50 50) u60 60),(R (R (R Z2673 u20 20) u50 50) u60 60)⟩,(R Z3974 u72 72)⟩,⟨⟨Z607,(R (R Z5460 u87 87) u96 96),Z607,Z607⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,⟨(R Z3119 u122 122),Z7350,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4184 u60 60)⟩,⟨⟨(R u79 Z757 79),(R (R Z5759 u60 60) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),Z6898,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨Z3357,(R Z7663 u110 110),Z3357,Z3357⟩,(R (R Z4549 u62 62) u96 96)⟩⟩,⟨⟨⟨Z156,(R Z4845 u72 72),Z156,Z156⟩,⟨(R Z1285 u90 90),Z6147,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z7097,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3733⟩,⟨⟨(R u26 Z462 26),(R (R Z5092 u87 87) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1495,(R Z6551 u44 44),Z1495,Z1495⟩,⟨Z2750,(R Z7223 u110 110),Z2750,Z2750⟩,(R Z4030 u72 72)⟩,⟨⟨(R u79 Z645 79),(R (R Z5605 u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1892,Z6807,Z1892,Z1892⟩,⟨(R u127 Z3166 127),Z7458,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5810 u62 62),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6960,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨Z3452,(R Z7700 u44 44),Z3452,Z3452⟩,(R Z4614 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4706 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5986,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2274,Z6993,Z2274,Z2274⟩,⟨Z3524,(R Z7743 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z244,Z4912,Z244,Z244⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z6214 u44 44),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u113 Z2538 113),(R Z7124 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3800⟩,⟨⟨(R u79 Z539 79),(R Z5148 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1619,(R Z6659 u110 110),Z1619,Z1619⟩,⟨(R (R Z2882 u24 24) u40 40),Z7248,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z4098⟩,⟨⟨Z702,(R Z5679 u62 62),Z702,Z702⟩,⟨Z1941,Z6837,Z1941,Z1941⟩,⟨(R u127 Z3253 127),Z7602,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4478⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4740 u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1058 86),Z6054,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2340,(R Z7031 u110 110),Z2340,Z2340⟩,⟨Z3614,(R Z7783 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z308 15),(R Z4990 u62 62),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z6402,Z1392,Z1392⟩,⟨(R u113 Z2623 113),Z7150,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3875⟩,⟨⟨(R Z591 u44 44),(R (R Z5190 u60 60) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u42 Z1723 42),(R Z6727 u110 110),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u127 Z3056 127),(R (R Z7283 u44 44) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4148 u96 96)⟩,⟨⟨(R u15 Z735 15),(R (R Z5741 u60 60) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2004 104),(R Z6879 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3317,Z7643,Z3317,Z3317⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4767 u62 62) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1127 86),Z6110,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u42 Z2366 42),Z7055,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3661,(R (R Z7843 u44 44) u110 110),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z426 1),(R Z5026 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1467,Z6486,Z1467,Z1467⟩,⟨Z2700,Z7191,Z2700,Z2700⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨Z611,(R (R Z5469 u87 87) u100 100),Z611,Z611⟩,⟨(R Z1812 u100 100),Z6753,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z3123 u122 122),Z7411,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4320 u87 87)⟩,⟨⟨(R u15 Z762 15),(R (R Z5778 u62 62) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,Z6905,Z2121,Z2121⟩,⟨Z3378,(R Z7679 u44 44),Z3378,Z3378⟩,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4855 u72 72) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1290 26),(R Z6155 u110 110),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u104 Z2497 104),(R Z7103 u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3756⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z5116 u96 96),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1500,Z6563,Z1500,Z1500⟩,⟨Z2787,Z7228,Z2787,Z2787⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z656 79),(R Z5611 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1897,(R Z6814 u110 110),Z1897,Z1897⟩,⟨(R (R Z3226 u110 110) u122 122),Z7569,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩,Z4422⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5816 u60 60) u62 62),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6969,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨Z3460,Z7709,Z3460,Z3460⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4714 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5998,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6999,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3542,(R Z7754 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R Z270 u22 22),(R Z4918 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1349,Z6226,Z1349,Z1349⟩,⟨(R u113 Z2571 113),Z7129,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3817⟩,⟨⟨(R u79 Z550 79),(R (R Z5155 u60 60) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z6682 u44 44),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2952 113),(R Z7253 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4110 u120 120)⟩,⟨⟨Z714,(R (R Z5708 u96 96) u100 100),Z714,Z714⟩,⟨(R u104 Z1951 104),Z6846,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3259 127),Z7620,(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4745 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6070,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2344 u110 110),Z7038,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3618,Z7794,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z320 15),(R Z5003 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1397 26),Z6438,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2634 113),Z7161,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3886⟩,⟨⟨Z599,(R (R Z5443 u87 87) u96 96),Z599,Z599⟩,⟨(R (R Z1760 u100 100) u106 106),Z6735,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z3063 127),(R Z7288 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4158⟩,⟨⟨(R u79 Z743 79),(R (R Z5746 u62 62) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2010 104),Z6888,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3321,(R Z7648 u110 110),Z3321,Z3321⟩,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4809 u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z6127,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3668⟩,⟨⟨(R u65 Z441 65),(R Z5050 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1473,(R Z6518 u110 110),Z1473,Z1473⟩,⟨(R u49 Z2719 49),(R Z7198 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z615,(R (R Z5505 u62 62) u87 87),Z615,Z615⟩,⟨Z1821,(R Z6760 u110 110),Z1821,Z1821⟩,⟨(R u127 Z3151 127),Z7424,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4332 u87 87) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z5784 u60 60) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2133 u106 106),Z6911,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3395,Z7688,Z3395,Z3395⟩,(R (R Z4584 u60 60) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4859 u72 72) u100 100),Z194,Z194⟩,⟨(R u26 Z1296 26),Z6163,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2525 113),Z7108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3761⟩,⟨⟨(R Z506 u90 90),(R Z5128 u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1512 26),(R Z6587 u110 110),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u86 Z2797 86),(R Z7233 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R (R Z4046 u62 62) u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5648 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6820,Z1911,Z1911⟩,⟨(R u63 Z3232 63),Z7578,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4430 u100 100)⟩,⟨⟨Z864,(R (R Z5867 u62 62) u120 120),Z864,Z864⟩,⟨Z2215,Z6974,Z2215,Z2215⟩,⟨Z3488,Z7720,Z3488,Z3488⟩,(R Z4646 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4688 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z5955,Z935,Z935⟩,⟨Z2224,Z6982,Z2224,Z2224⟩,⟨Z3498,(R Z7728 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4897 u62 62) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z6190,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u113 Z2530 113),(R Z7114 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3767⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5138 u96 96) u100 100),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6610 u44 44),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 Z2814 63),Z7239,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4078 u96 96)⟩,⟨⟨Z690,(R Z5658 u96 96),Z690,Z690⟩,⟨Z1924,Z6827,Z1924,Z1924⟩,⟨(R u63 Z3241 63),Z7588,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4724 u60 60) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1020 84),Z6022,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7014,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3589,(R Z7761 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4964 u60 60) u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1366,Z6270,Z1366,Z1366⟩,⟨Z2594,Z7135,Z2594,Z2594⟩,Z3830⟩,⟨⟨Z562,(R Z5163 u60 60),Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6703,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2961 u122 122),Z7262,(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4116 u60 60)⟩,⟨⟨(R Z722 u110 110),(R Z5719 u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u104 Z1963 104),Z6854,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z3272 63),Z7633,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4513 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4750 u62 62) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z6086 u110 110),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2352,Z7044,Z2352,Z2352⟩,⟨Z3635,(R Z7810 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z364,(R Z5012 u100 100),Z364,Z364⟩,⟨Z1430,Z6458,Z1430,Z1430⟩,⟨Z2653,(R Z7168 u110 110),Z2653,Z2653⟩,Z3939⟩,⟨⟨Z604,(R (R Z5455 u87 87) u96 96),Z604,Z604⟩,⟨Z1787,Z6742,Z1787,Z1787⟩,⟨Z3116,Z7332,Z3116,Z3116⟩,(R Z4181 u60 60)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5751 u62 62) u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6895,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨Z3328,(R Z7656 u110 110),Z3328,Z3328⟩,(R (R Z4545 u60 60) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4836 u60 60) u72 72),Z141,Z141⟩,⟨Z1277,Z6138,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7078 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3688⟩,⟨⟨(R u65 Z452 65),(R (R Z5056 u60 60) u62 62),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,Z6535,Z1491,Z1491⟩,⟨(R u113 Z2743 113),Z7219,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z5599 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1873,Z6784,Z1873,Z1873⟩,⟨(R u127 Z3163 127),Z7441,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4354 u87 87)⟩,⟨⟨(R u79 Z791 79),Z5803,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2143 42),Z6919,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3436,Z7694,Z3436,Z3436⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4698 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),Z5970,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2238,Z6989,Z2238,Z2238⟩,⟨Z3517,(R Z7736 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z237 65),Z4908,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1305 26),Z6202,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3793⟩,⟨⟨(R u15 Z519 15),(R (R Z5145 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6619,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R Z7244 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4088⟩,⟨⟨Z695,(R (R Z5662 u62 62) u96 96),Z695,Z695⟩,⟨Z1932,(R Z6834 u44 44),Z1932,Z1932⟩,⟨(R u127 Z3249 127),Z7599,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4466 u62 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4733 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),Z6034,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2304,(R (R Z7027 u44 44) u110 110),Z2304,Z2304⟩,⟨Z3595,Z7770,Z3595,Z3595⟩⟩,⟨⟨Z300,Z4987,Z300,Z300⟩,⟨Z1388,(R Z6330 u44 44),Z1388,Z1388⟩,⟨(R u49 Z2610 49),Z7143,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3861⟩,⟨⟨(R Z588 u44 44),(R Z5187 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3049 127),(R Z7278 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4138⟩,⟨⟨(R u15 Z728 15),(R (R Z5724 u62 62) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,(R Z6875 u44 44),Z1977,Z1977⟩,⟨(R u127 Z3293 127),(R Z7639 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4759 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6102,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2359 42),(R Z7049 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3644,(R (R Z7833 u44 44) u110 110),Z3644,Z3644⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5020 u62 62) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,(R Z6478 u110 110),Z1452,Z1452⟩,⟨(R u84 Z2682 84),(R Z7183 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,(R Z3976 u72 72)⟩,⟨⟨Z608,(R (R (R Z5462 u60 60) u87 87) u96 96),Z608,Z608⟩,⟨Z1808,Z6746,Z1808,Z1808⟩,⟨(R Z3120 u122 122),Z7351,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4186 u62 62)⟩,⟨⟨(R u15 Z759 15),(R (R Z5760 u62 62) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),Z6899,(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨Z3359,(R Z7673 u44 44),Z3359,Z3359⟩,(R (R Z4550 u62 62) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4848 u62 62) u72 72),Z159,Z159⟩,⟨(R Z1286 u90 90),(R Z6150 u44 44),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2477 u44 44),Z7098,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3735⟩,⟨⟨(R u42 Z466 42),(R Z5093 u87 87),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1496,(R Z6555 u110 110),Z1496,Z1496⟩,⟨Z2753,Z7224,Z2753,Z2753⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z646 79),(R (R Z5606 u60 60) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1893,Z6808,Z1893,Z1893⟩,⟨Z3175,Z7462,Z3175,Z3175⟩,(R (R Z4362 u60 60) u87 87)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5812 u60 60),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6961,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨Z3455,Z7702,Z3455,Z3455⟩,(R Z4616 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4708 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5990,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2275,(R Z6996 u44 44),Z2275,Z2275⟩,⟨Z3536,(R Z7744 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z247,Z4915,Z247,Z247⟩,⟨(R u26 Z1309 26),(R Z6218 u110 110),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u113 Z2540 113),Z7125,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3810⟩,⟨⟨(R u79 Z543 79),(R Z5152 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1627 u24 24),Z6667,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7249,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4100⟩,⟨⟨Z703,(R Z5704 u62 62),Z703,Z703⟩,⟨Z1942,Z6842,Z1942,Z1942⟩,⟨(R u127 Z3254 127),Z7606,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4482⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4741 u72 72) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u87 87),Z6058,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2341,(R Z7032 u110 110),Z2341,Z2341⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z309 15),(R Z5000 u60 60),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z6410,Z1393,Z1393⟩,⟨(R u113 Z2624 113),(R Z7158 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3880⟩,⟨⟨Z593,(R (R Z5191 u62 62) u120 120),Z593,Z593⟩,⟨(R Z1735 u50 50),Z6728,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u127 Z3057 127),(R Z7284 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4150 u100 100)⟩,⟨⟨(R u15 Z737 15),(R (R Z5742 u62 62) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2006 104),Z6881,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3318,Z7644,Z3318,Z3318⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4801 u72 72) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z6118,Z1141,Z1141⟩,⟨(R Z2372 u62 62),Z7057,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨Z3663,(R (R Z7844 u44 44) u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z434 65),(R Z5027 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z6494,Z1468,Z1468⟩,⟨(R u49 Z2706 49),Z7192,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z3998 u72 72)⟩,⟨⟨Z612,(R (R (R Z5472 u62 62) u87 87) u100 100),Z612,Z612⟩,⟨(R Z1813 u100 100),Z6754,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3124,Z7412,Z3124,Z3124⟩,(R Z4322 u87 87)⟩,⟨⟨(R u15 Z763 15),(R (R Z5780 u100 100) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,Z6906,Z2125,Z2125⟩,⟨Z3380,(R Z7680 u44 44),Z3380,Z3380⟩,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z6158,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u104 Z2498 104),Z7104,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3758⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z5118,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1501 26),Z6570,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u86 Z2788 86),Z7229,(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z657 79),(R (R Z5615 u60 60) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1899,Z6815,Z1899,Z1899⟩,⟨(R Z3227 u110 110),(R Z7573 u44 44),(R Z3227 u110 110),(R Z3227 u110 110)⟩,Z4424⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5824,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,Z6971,Z2189,Z2189⟩,⟨Z3464,Z7710,Z3464,Z3464⟩,(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4716 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5999,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z2290 u100 100) u106 106),Z7006,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3543,(R Z7755 u110 110),Z3543,Z3543⟩⟩,⟨⟨(R Z272 u22 22),(R Z4919 u60 60),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1355,Z6242,Z1355,Z1355⟩,⟨(R u113 Z2573 113),Z7131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3823⟩,⟨⟨(R u79 Z551 79),(R (R Z5156 u62 62) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R Z6683 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2953 113),Z7254,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4112 u120 120)⟩,⟨⟨Z718,(R (R Z5713 u96 96) u100 100),Z718,Z718⟩,⟨(R u104 Z1953 104),Z6848,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3260 127),(R (R Z7623 u44 44) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4746 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6071,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2345 u110 110),Z7040,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3619,(R Z7803 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z341 79),(R Z5008 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,Z6442,Z1400,Z1400⟩,⟨(R u113 Z2635 113),(R (R Z7163 u44 44) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R Z3895 u72 72)⟩,⟨⟨Z600,(R Z5450 u87 87),Z600,Z600⟩,⟨(R Z1761 u100 100),Z6736,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z3068,Z7296,Z3068,Z3068⟩,Z4170⟩,⟨⟨(R u79 Z744 79),(R (R Z5747 u96 96) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2013 104),Z6889,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3322,Z7649,Z3322,Z3322⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1236 26),Z6130,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7071,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3670⟩,⟨⟨(R u65 Z446 65),(R Z5052 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z6519 u110 110),Z1478,Z1478⟩,⟨(R u113 Z2727 113),Z7215,(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z616,(R (R (R Z5506 u60 60) u87 87) u120 120),Z616,Z616⟩,⟨Z1822,Z6761,Z1822,Z1822⟩,⟨(R u127 Z3152 127),Z7426,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4334 u87 87)⟩,⟨⟨(R u15 Z767 15),(R (R Z5785 u62 62) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u106 106),(R Z6912 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3397,Z7689,Z3397,Z3397⟩,(R (R Z4585 u62 62) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4866 u60 60) u72 72) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z6170,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u113 Z2526 113),Z7109,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3762⟩,⟨⟨(R Z507 u106 106),Z5129,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u86 Z1534 86),Z6590,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u86 Z2798 86),(R Z7234 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩,(R (R Z4048 u62 62) u72 72)⟩,⟨⟨Z669,(R (R Z5650 u60 60) u120 120),Z669,Z669⟩,⟨Z1912,Z6823,Z1912,Z1912⟩,⟨(R u63 Z3234 63),Z7579,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4432 u100 100)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5869 u60 60) u120 120),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z2217,(R Z6977 u44 44),Z2217,Z2217⟩,⟨Z3489,(R (R Z7723 u44 44) u110 110),Z3489,Z3489⟩,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4690 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5958,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2230,Z6983,Z2230,Z2230⟩,⟨Z3500,Z7730,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4900 u62 62) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1302 26),Z6194,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2531 113),Z7115,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3769⟩,⟨⟨Z512,(R Z5139 u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6611 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),Z7240,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4080 u96 96)⟩,⟨⟨Z691,(R Z5659 u96 96),Z691,Z691⟩,⟨Z1929,Z6829,Z1929,Z1929⟩,⟨(R u63 Z3242 63),(R Z7592 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4726 u62 62) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z6023,Z1023,Z1023⟩,⟨Z2295,(R Z7022 u44 44),Z2295,Z2295⟩,⟨Z3591,(R Z7763 u110 110),Z3591,Z3591⟩⟩,⟨⟨Z291,(R (R Z4965 u62 62) u87 87),Z291,Z291⟩,⟨Z1370,(R Z6278 u110 110),Z1370,Z1370⟩,⟨(R u49 Z2597 49),Z7139,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3831⟩,⟨⟨Z565,(R Z5164 u62 62),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6713,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3018,Z7266,Z3018,Z3018⟩,(R Z4118 u62 62)⟩,⟨⟨(R Z723 u110 110),(R Z5720 u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u104 Z1966 104),(R Z6869 u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z3273 63),Z7634,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4514 u96 96) u100 100)⟩⟩,⟨⟨⟨Z87,(R (R Z4753 u72 72) u87 87),Z87,Z87⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z6087 u110 110),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u42 Z2353 42),Z7045,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3639,(R Z7812 u110 110),Z3639,Z3639⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5015 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),Z6462,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2670 u20 20) u50 50),Z7170,(R (R Z2670 u20 20) u50 50),(R (R Z2670 u20 20) u50 50)⟩,Z3958⟩,⟨⟨Z605,(R (R Z5456 u87 87) u96 96),Z605,Z605⟩,⟨Z1788,(R Z6743 u44 44),Z1788,Z1788⟩,⟨Z3117,(R Z7338 u44 44),Z3117,Z3117⟩,(R Z4182 u60 60)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5752 u60 60) u62 62) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z6896 u44 44),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨Z3351,Z7657,Z3351,Z3351⟩,(R (R Z4546 u60 60) u96 96)⟩⟩,⟨⟨⟨Z148,(R (R Z4838 u72 72) u96 96),Z148,Z148⟩,⟨(R Z1282 u90 90),Z6139,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2454,Z7095,Z2454,Z2454⟩,Z3716⟩,⟨⟨Z455,(R Z5090 u87 87),Z455,Z455⟩,⟨Z1492,Z6546,Z1492,Z1492⟩,⟨(R u113 Z2744 113),Z7221,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u15 Z630 15),(R Z5602 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1885,Z6790,Z1885,Z1885⟩,⟨(R u127 Z3164 127),Z7444,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4356 u87 87)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5806 u62 62),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6921,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨Z3437,Z7695,Z3437,Z3437⟩,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4702 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),Z5978,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2240,Z6990,Z2240,Z2240⟩,⟨Z3519,(R Z7737 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z238 65),(R Z4910 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z6203,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R u113 Z2535 113),Z7120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3794⟩,⟨⟨(R u15 Z524 15),(R (R Z5146 u60 60) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6622,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7245,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z4090⟩,⟨⟨Z696,(R (R Z5670 u60 60) u100 100),Z696,Z696⟩,⟨Z1933,(R Z6835 u110 110),Z1933,Z1933⟩,⟨(R u127 Z3250 127),(R Z7600 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4736 u72 72) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),Z6035,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,(R Z7028 u44 44),Z2318,Z2318⟩,⟨Z3596,Z7773,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z302 15),(R Z4988 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1389,Z6338,Z1389,Z1389⟩,⟨(R u113 Z2621 113),Z7146,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3866⟩,⟨⟨(R Z589 u44 44),(R Z5188 u60 60),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6721,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3050 127),(R Z7279 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4142⟩,⟨⟨(R u15 Z731 15),(R (R Z5730 u60 60) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z6876 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3296 127),Z7640,(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4764 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1119 86),Z6103,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u42 Z2361 42),Z7050,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3649,(R Z7837 u110 110),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z414 1),Z5024,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R Z6479 u110 110),Z1464,Z1464⟩,⟨(R u84 Z2688 84),Z7189,(R u84 Z2688 84),(R u84 Z2688 84)⟩,(R Z3978 u72 72)⟩,⟨⟨Z609,(R (R (R Z5463 u62 62) u87 87) u96 96),Z609,Z609⟩,⟨Z1809,Z6751,Z1809,Z1809⟩,⟨(R Z3121 u122 122),(R Z7357 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4188 u62 62)⟩,⟨⟨(R u15 Z760 15),(R (R Z5767 u62 62) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2084 42),Z6901,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3372,(R Z7674 u110 110),Z3372,Z3372⟩,(R (R Z4551 u62 62) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1287,(R Z6151 u44 44),Z1287,Z1287⟩,⟨(R Z2478 u40 40),Z7099,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3742⟩,⟨⟨(R u26 Z471 26),(R (R Z5100 u60 60) u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1497,Z6558,Z1497,Z1497⟩,⟨(R (R Z2776 u22 22) u50 50),Z7225,(R (R Z2776 u22 22) u50 50),(R (R Z2776 u22 22) u50 50)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u79 Z647 79),(R (R Z5607 u62 62) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1894,Z6809,Z1894,Z1894⟩,⟨(R (R Z3224 u110 110) u122 122),Z7567,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩,(R (R Z4364 u60 60) u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5814 u60 60) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2154 42),(R Z6966 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3456,Z7703,Z3456,Z3456⟩,(R Z4618 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4710 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5991,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2278,(R Z6997 u110 110),Z2278,Z2278⟩,⟨Z3538,Z7745,Z3538,Z3538⟩⟩,⟨⟨Z249,Z4916,Z249,Z249⟩,⟨Z1341,(R Z6219 u110 110),Z1341,Z1341⟩,⟨(R u113 Z2568 113),Z7126,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3811⟩,⟨⟨(R u79 Z544 79),(R Z5153 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1628 u24 24),(R (R Z6674 u44 44) u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7251,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4104⟩,⟨⟨Z708,(R (R Z5706 u62 62) u120 120),Z708,Z708⟩,⟨Z1943,(R Z6843 u44 44),Z1943,Z1943⟩,⟨(R u127 Z3256 127),(R Z7607 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4742 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z6062,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2342 u110 110),Z7034,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3616,(R (R Z7787 u44 44) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z314 15),(R Z5001 u62 62),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1394,Z6418,Z1394,Z1394⟩,⟨(R u113 Z2632 113),(R Z7159 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3881⟩,⟨⟨Z594,(R (R Z5192 u60 60) u62 62),Z594,Z594⟩,⟨Z1757,Z6729,Z1757,Z1757⟩,⟨(R u127 Z3061 127),(R Z7285 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4152 u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z5743 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2007 104),Z6884,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3319,Z7646,Z3319,Z3319⟩,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z6122,Z1142,Z1142⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7058,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3665,(R Z7846 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z437 65),(R Z5028 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z6495,Z1470,Z1470⟩,⟨(R u49 Z2707 49),Z7194,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4000 u72 72)⟩,⟨⟨Z613,(R (R Z5479 u60 60) u87 87),Z613,Z613⟩,⟨(R Z1814 u100 100),Z6755,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z3139 63),Z7413,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u15 Z764 15),(R (R Z5782 u62 62) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2130 u106 106),Z6907,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3392,(R Z7682 u110 110),Z3392,Z3392⟩,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4857 u60 60) u72 72) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u26 Z1293 26),Z6159,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2503 u110 110),Z7105,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3759⟩,⟨⟨Z486,Z5123,Z486,Z486⟩,⟨Z1503,Z6571,Z1503,Z1503⟩,⟨(R u86 Z2789 86),Z7230,(R u86 Z2789 86),(R u86 Z2789 86)⟩,(R (R Z4042 u60 60) u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z5616 u62 62) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1901,Z6818,Z1901,Z1901⟩,⟨(R (R Z3228 u110 110) u122 122),(R Z7574 u110 110),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩,(R Z4426 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5837 u60 60) u62 62),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2212 u44 44),Z6972,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3465,(R Z7718 u44 44),Z3465,Z3465⟩,(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4718 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z6014 u110 110),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2291 u106 106),(R Z7011 u44 44),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3563,Z7756,Z3563,Z3563⟩⟩,⟨⟨(R u86 Z281 86),(R Z4920 u62 62),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1356,Z6250,Z1356,Z1356⟩,⟨(R u113 Z2574 113),(R Z7132 u44 44),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3826⟩,⟨⟨(R u79 Z555 79),Z5159,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z6691 u110 110),Z1659,Z1659⟩,⟨(R u113 Z2955 113),Z7255,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4113 u60 60)⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5714 u96 96) u100 100) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1954 104),Z6850,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3261 127),(R Z7624 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4506 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4747 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1111 86),Z6079,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2347,Z7041,Z2347,Z2347⟩,⟨Z3620,(R Z7804 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5009 u96 96) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1406 26),Z6450,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2636 113),(R Z7164 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3903⟩,⟨⟨Z601,(R (R Z5452 u60 60) u87 87),Z601,Z601⟩,⟨(R (R Z1762 u100 100) u106 106),Z6737,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z3105,Z7320,Z3105,Z3105⟩,Z4174⟩,⟨⟨(R u79 Z745 79),(R (R Z5748 u60 60) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2022,Z6890,Z2022,Z2022⟩,⟨Z3325,Z7650,Z3325,Z3325⟩,(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4811 u60 60) u72 72) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,Z6131,Z1247,Z1247⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7072,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3680⟩,⟨⟨(R u65 Z447 65),(R Z5053 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z6522,Z1479,Z1479⟩,⟨(R u113 Z2731 113),Z7216,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z617,(R (R (R Z5507 u62 62) u87 87) u120 120),Z617,Z617⟩,⟨Z1828,Z6781,Z1828,Z1828⟩,⟨(R u127 Z3153 127),(R Z7429 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4340 u87 87)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5786 u60 60) u100 100) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,(R Z6913 u110 110),Z2135,Z2135⟩,⟨Z3399,Z7691,Z3399,Z3399⟩,(R (R Z4586 u62 62) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4867 u62 62) u72 72) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6174,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u113 Z2527 113),Z7110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3763⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z5134,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u86 Z1535 86),Z6594,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u86 Z2799 86),Z7235,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z4052⟩,⟨⟨Z671,(R (R Z5652 u60 60) u62 62),Z671,Z671⟩,⟨Z1920,(R Z6824 u44 44),Z1920,Z1920⟩,⟨(R u63 Z3235 63),(R Z7583 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4434⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R (R Z5870 u62 62) u120 120),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2218,(R Z6978 u110 110),Z2218,Z2218⟩,⟨Z3491,(R Z7724 u44 44),Z3491,Z3491⟩,Z4678⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24576 ok24576)
