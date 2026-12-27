import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s27578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087244346) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 136347764326444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1585337444088922204) (lf 990907373118521426) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178789) (lf 801730898323456036) (lf 3178789) (lf 3178789))) (node (node (lf 24740152582155) (lf 9150341744470226436112) (lf 24740152582155) (lf 24740152582155)) (node (lf 11437512784544503480342) (lf 8855446078252865290324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315742763) (lf 12348424200) (lf 7315742763) (lf 7315742763)) (node (lf 3408215) (lf 1098971775351947306) (lf 3408215) (lf 3408215))) (node (node (lf 1677910035) (lf 963853888912719896) (lf 1677910035) (lf 1677910035)) (node (lf 7315628101) (lf 1004423672578670604) (lf 7315628101) (lf 7315628101)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515)) (node (lf 89619861700624) (lf 990902981044699210) (lf 89619861700624) (lf 89619861700624))) (node (node (lf 122056126677134) (lf 92367298707496) (lf 122056126677134) (lf 122056126677134)) (node (lf 16577650899) (lf 14966784048) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227619420) (lf 81370840170516) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 113260637044780))) (node (node (node (lf 7158066364012550996100) (lf 1117009268907638868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91276186993368266130636814) (lf 8265096203806836424750) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1876163) (lf 134155384815720) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 909817291662245924) (lf 3457327) (lf 3457327))) (node (node (lf 9731956875) (lf 7822203192758487072784) (lf 9731956875) (lf 9731956875)) (node (lf 12416524441) (lf 1117024657305698416) (lf 12416524441) (lf 12416524441)) (node (lf 68727060930605) (lf 134152767569928) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539297) (lf 120958627840048) (lf 3539297) (lf 3539297))) (node (node (lf 13745439023113) (lf 8855256894083166552088) (lf 13745439023113) (lf 13745439023113)) (node (lf 1974417) (lf 81370236354580) (lf 1974417) (lf 1974417)) (node (lf 136905641205973) (lf 990893082487259148) (lf 136905641205973) (lf 136905641205973)) (node (lf 1116982327450206224) (lf 1062960569982206020) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 92370051022980) (lf 1008898683830009896) (lf 92370051022980) (lf 92370051022980)) (node (lf 2039961) (lf 990889780932476978) (lf 2039961) (lf 2039961)) (node (lf 2105591) (lf 1062950677062189076) (lf 2105591) (lf 2105591)) (lf 136347495456812))) (node (node (node (lf 1105927) (lf 1117015865977405536) (lf 1105927) (lf 1105927)) (node (lf 26941189333009) (lf 8265069186607118663734) (lf 26941189333009) (lf 26941189333009)) (node (lf 7047258181) (lf 81367081844744) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 1098969576328527910) (lf 3522871) (lf 3522871))) (node (node (lf 10035244966473436872712) (lf 1008885487811117072) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 614467) (lf 14965850120) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 6051198665889813790732) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 990907372917112880) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426299748362) (lf 8855419023669752184856) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 120410953375891) (lf 101166076387364) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 9002956940865608237068) (lf 16577880279) (lf 16577880279)) (node (lf 1080953530968047640) (lf 990902975675990090) (lf 1080953530968047640) (lf 1080953530968047640))) (node (node (lf 8486285992611741450374) (lf 954863182198259756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 138003407855771) (lf 6375915588) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018097) (lf 9003001981259928535060) (lf 17249018097) (lf 17249018097)) (lf 1080959579020197934))) (node (node (node (lf 1138699) (lf 7895891089861657165840) (lf 1138699) (lf 1138699)) (node (lf 100067571941522) (lf 1117010363385823290) (lf 100067571941522) (lf 100067571941522)) (node (lf 7047274535) (lf 990882084149297160) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 93465468076074) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 1008885489690476560) (lf 14161240211) (lf 14161240211)) (node (lf 7181393995) (lf 1004393985764278284) (lf 7181393995) (lf 7181393995)) (node (lf 13577380161132323242088) (lf 8117306059743079727116) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3383707) (lf 9002920932959310135346) (lf 3383707) (lf 3383707))) (node (node (lf 270359) (lf 1116985074618040360) (lf 270359) (lf 270359)) (node (lf 64327135043605) (lf 122606687141926) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 747678906567671828) (lf 141303956283577) (lf 141303956283577)) (lf 981877088682983464)) (node (node (lf 11342758052) (lf 1008922871206674476) (lf 11342758052) (lf 11342758052)) (node (lf 8389369941) (lf 122609640030278) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 7748398213060121411620) (lf 3293449) (lf 3293449)) (lf 107214598537270)))) (node (node (node (node (lf 1204357) (lf 1008919577168183374) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 8264961095818015064110) (lf 59926403964965) (lf 59926403964965)) (node (lf 1585337444088922144) (lf 1062972121699680338) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326245) (lf 101166076461092) (lf 3326245) (lf 3326245))) (node (node (lf 9887652990688889487364) (lf 79168729874448) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 8265123247394833252438) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906726091) (lf 6979715080) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 9003001993354556440618) (lf 3359067) (lf 3359067))) (node (node (lf 5838921751) (lf 1116976278525018136) (lf 5838921751) (lf 5838921751)) (node (lf 1695823) (lf 1062926485121916940) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 76970511958028) (lf 16846315699) (lf 16846315699)) (node (lf 878297594512916496) (lf 1098999267706437724) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 1335331) (lf 8265096200508301541416) (lf 1335331) (lf 1335331)) (node (lf 15101255893) (lf 111057050353712) (lf 15101255893) (lf 15101255893)) (node (lf 1056891) (lf 801722102096216084) (lf 1056891) (lf 1056891)) (lf 117660831105068))) (node (node (node (lf 2483101701) (lf 1008923977362178134) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892547) (lf 738667307118723080) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 990882084955062308) (lf 3244337) (lf 3244337))) (node (node (lf 11745222795) (lf 9150368766067990708240) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 122604941836296) (lf 32439015923739) (lf 32439015923739)) (node (lf 131957302051044) (lf 6979878920) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342691) (lf 4698177584) (lf 3342691) (lf 3342691))) (node (node (lf 1261021641035644936) (lf 1080947480969297944) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 50033618231379) (lf 1004413777510744084) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 909804095509397516) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 756694357796782104) (lf 1098993765584617540) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 1368103) (lf 819750793317302316) (lf 1368103) (lf 1368103)) (node (lf 67626206978123) (lf 1099000916571226162) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 990873288056537108) (lf 2056431) (lf 2056431)) (lf 819750800632234030))) (node (node (node (lf 4765048839) (lf 1117024662070427760) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672361) (lf 8855401025763917086774) (lf 62125695672361) (lf 62125695672361)) (node (lf 7315693605) (lf 945837291111350280) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 91266444984358) (lf 3473723) (lf 3473723))) (node (node (lf 1204243) (lf 8265069165716397735952) (lf 1204243) (lf 1204243)) (node (lf 6778691653) (lf 120952655151112) (lf 6778691653) (lf 6778691653)) (node (lf 16040943791) (lf 666609715228344332) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 1062970465587003440) (lf 3449251) (lf 3449251))) (node (node (lf 14698111123) (lf 9150666008041444212760) (lf 14698111123) (lf 14698111123)) (node (lf 8929206032956583854226) (lf 122606552924196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 1098955282677825548) (lf 2039929) (lf 2039929)) (node (lf 92361929850915) (lf 9003074068540780544074) (lf 92361929850915) (lf 92361929850915))) (node (node (lf 26940786663461) (lf 1080963973643681836) (lf 26940786663461) (lf 26940786663461)) (node (lf 9224371956933029609626) (lf 115455096930372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105569) (lf 747687701318516772) (lf 2105569) (lf 2105569)) (lf 95668451377198))) (node (node (node (lf 5033385995) (lf 9150269686876188377104) (lf 5033385995) (lf 5033385995)) (node (lf 1089971177395601554) (lf 1117024657037197370) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66528037642343) (lf 91262686642184) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244363) (lf 7453286339975785627690) (lf 3244363) (lf 3244363))) (node (node (lf 1677893651) (lf 756688303235072024) (lf 1677893651) (lf 1677893651)) (node (lf 129207314800843) (lf 1004400582834143244) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132188991536) (lf 6272640659568023879692) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3506559) (lf 9003001997752602951730) (lf 3506559) (lf 3506559))) (node (node (lf 221199) (lf 7822203205952626606120) (lf 221199) (lf 221199)) (node (lf 14295916693) (lf 122606687420454) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 765693303735009300) (lf 2056315) (lf 2056315)) (lf 1080971124227833896)) (node (node (lf 32438747504683) (lf 1080981565829988396) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101305045) (lf 129749620613190) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 9002776810074652622884) (lf 3457297) (lf 3457297)) (lf 116561319460922)))) (node (node (node (node (lf 1204359) (lf 113260637421646) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 954858784151781422) (lf 59926672416781) (lf 59926672416781)) (node (lf 942181) (lf 122610311299164) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 945846087204765732) (lf 3326247) (lf 3326247))) (node (node (lf 1171471) (lf 981863889644126224) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 9150666042126304673878) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16846250187) (lf 990889780730806280) (lf 16846250187) (lf 16846250187)) (node (lf 3178845) (lf 101167015542832) (lf 3178845) (lf 3178845))) (node (node (lf 14429659287) (lf 7600842268271616311320) (lf 14429659287) (lf 14429659287)) (node (lf 13893197967) (lf 738671709124853780) (lf 13893197967) (lf 13893197967)) (node (lf 8121131123) (lf 1062926485121531916) (lf 8121131123) (lf 8121131123)) (node (lf 107212047859728) (lf 111055641034820) (lf 107212047859728) (lf 107212047859728))) (node (node (lf 417827) (lf 8265105207707556298792) (lf 417827) (lf 417827)) (node (lf 2040023) (lf 120952655151152) (lf 2040023) (lf 2040023)) (node (lf 1007735) (lf 8707664924895688933396) (lf 1007735) (lf 1007735)) (lf 123151745310764))) (node (node (node (lf 4630618117) (lf 1080983770423492698) (lf 4630618117) (lf 4630618117)) (node (lf 96218677297294) (lf 981880384600621102) (lf 96218677297294) (lf 96218677297294)) (node (lf 1925283) (lf 101164465094664) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1098968476817358884) (lf 3391797) (lf 3391797))) (node (node (lf 1187857) (lf 7896026197850478526480) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 122606552645640) (lf 516155) (lf 516155)) (node (lf 16108069092) (lf 1062960569982205960) (lf 16108069092) (lf 16108069092)) (node (lf 3342697) (lf 6979878960) (lf 3342697) (lf 3342697))) (node (node (lf 12416393367) (lf 8855364980474223640600) (lf 12416393367) (lf 12416393367)) (node (lf 102157552558725185994768402) (lf 81370840555540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147507) (lf 1062926485121695756) (lf 8121147507) (lf 8121147507)) (node (lf 878297595049787416) (lf 129749620686916) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 88859811120682653817520134) (lf 963865983540641836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 104576584825608357357961242) (lf 14966784070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058960071049438) (lf 1098959680724058132) (lf 1153058960071049438) (lf 1153058960071049438)) (lf 954858784151683107))) (node (node (node (lf 13745036271623) (lf 136352529088632) (lf 13745036271623) (lf 13745036271623)) (node (lf 11216124826914795126824) (lf 9150593966940080570422) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443613413) (lf 1098959680723648520) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 9003001991155533185062) (lf 3547567) (lf 3547567))) (node (node (lf 5570453523) (lf 8855401004873196158992) (lf 5570453523) (lf 5570453523)) (node (lf 47834057990151) (lf 129749620613128) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 9002677717688710758412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3219847) (lf 1099008059235991600) (lf 3219847) (lf 3219847))) (node (node (lf 1269901) (lf 819747494782402600) (lf 1269901) (lf 1269901)) (node (lf 64327672045651) (lf 990882084351082532) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623476) (lf 828752501322055700) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 783718705078321192) (lf 1098993765584797778) (lf 783718705078321192) (lf 783718705078321192))) (node (node (lf 57727649128487) (lf 123151745237036) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510321755) (lf 6980100164) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 747687705076613156) (lf 3227907) (lf 3227907)) (lf 927848737836482614))) (node (node (node (lf 11476770955) (lf 6715371526736136437776) (lf 11476770955) (lf 11476770955)) (node (lf 7852040213) (lf 8265105228598277226574) (lf 7852040213) (lf 7852040213)) (node (lf 66528037642281) (lf 91266444738568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 9002812842170206535722) (lf 3490127) (lf 3490127))) (node (node (lf 10182981044251920580612) (lf 8855193843688383250456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1053962173196812426) (lf 122604942295052) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 9002758782482003574796) (lf 1990771) (lf 1990771)) (node (lf 123156241842243) (lf 12348604484) (lf 123156241842243) (lf 123156241842243))) (node (node (lf 778255) (lf 9150368779262130241576) (lf 778255) (lf 778255)) (node (lf 16443482325) (lf 122606955561002) (lf 16443482325) (lf 16443482325)) (node (lf 8255332411) (lf 8707628896098669903892) (lf 8255332411) (lf 8255332411)) (lf 92367298781224)) (node (node (lf 90067113590792198824411146) (lf 1080983764853276716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 778331) (lf 1004418179181199434) (lf 778331) (lf 778331)) (node (lf 3408153) (lf 90164651491364) (lf 3408153) (lf 3408153)) (lf 119859854393402)))) (node (node (node (node (lf 1335435) (lf 1008922877850550356) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 7822347324439237607470) (lf 26941189349415) (lf 26941189349415)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1098968476817063972) (lf 3457325) (lf 3457325))) (node (node (lf 5301739535) (lf 79173159059472) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 1080983765658763354) (lf 12416639145) (lf 12416639145)) (node (lf 68727060930667) (lf 12348588040) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440993) (lf 1062947375842476080) (lf 3440993) (lf 3440993))) (node (node (lf 14429642887) (lf 9150368770466037219352) (lf 14429642887) (lf 14429642887)) (node (lf 1695889) (lf 122605479002132) (lf 1695889) (lf 1695889)) (node (lf 8121131109) (lf 9002812825677532119052) (lf 8121131109) (lf 8121131109)) (node (lf 1008895936393117712) (lf 134148203790404) (lf 1008895936393117712) (lf 1008895936393117712))) (node (node (lf 1466531) (lf 8855419032465845207080) (lf 1466531) (lf 1466531)) (node (lf 2040021) (lf 134155384815664) (lf 2040021) (lf 2040021)) (node (lf 974943) (lf 909828289731313684) (lf 974943) (lf 974943)) (lf 131948912074796))) (node (node (node (lf 10000375941) (lf 1080987066810892384) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 9150666020136072118318) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929278100447367282850) (lf 1062926485121237000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 91264028901414) (lf 3359031) (lf 3359031))) (node (node (lf 26940249612301) (lf 9150404794865009737744) (lf 26940249612301) (lf 26940249612301)) (node (lf 2097336) (lf 14966784008) (lf 2097336) (lf 2097336)) (node (lf 7584211023) (lf 1098999263142838280) (lf 7584211023) (lf 7584211023)) (node (lf 3457393) (lf 134148203790384) (lf 3457393) (lf 3457393))) (node (node (lf 3959644179) (lf 9150539907251877609496) (lf 3959644179) (lf 3959644179)) (node (lf 120410953392339) (lf 1099000914557960212) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896951) (lf 8117477196528920117260) (lf 7986896951) (lf 7986896951)) (node (lf 954846689523949592) (lf 1098999263142838342) (lf 954846689523949592) (lf 954846689523949592))) (node (node (lf 100617059360903) (lf 1116988373152940076) (lf 100617059360903) (lf 100617059360903)) (node (lf 138003542139083) (lf 122610311954524) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 945837292588253204) (lf 8658067553) (lf 8658067553)) (lf 963877534318641198))) (node (node (node (lf 22541666230281) (lf 6715299469142098378768) (lf 22541666230281) (lf 22541666230281)) (node (lf 11216124826914660876304) (lf 1116992771468492854) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1892455) (lf 801730896981164040) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 801734195516145706) (lf 3293509) (lf 3293509))) (node (node (lf 14161191059) (lf 9150566924451595370512) (lf 14161191059) (lf 14161191059)) (node (lf 12027736550504384708614) (lf 666609717040283660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70926084186217) (lf 828752500785184780) (lf 70926084186217) (lf 70926084186217)) (node (lf 3441021) (lf 97863514751026) (lf 3441021) (lf 3441021))) (node (node (lf 1810581) (lf 963862685005742120) (lf 1810581) (lf 1810581)) (node (lf 64327135158293) (lf 1099000915631702052) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 8117306064141126238228) (lf 16712130805) (lf 16712130805)) (node (lf 927833893154439208) (lf 1099008059235991656) (lf 927833893154439208) (lf 927833893154439208))) (node (node (lf 57727112224777) (lf 954876376337989676) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389369947) (lf 134148203995204) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 6567806592340562624548) (lf 3482023) (lf 3482023)) (lf 1008913531129298998))) (node (node (node (lf 11476885643) (lf 7895963147455695224848) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 9150666037728258162766) (lf 1499191) (lf 1499191)) (node (lf 13282196226605860028456) (lf 990885382684229640) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277139) (lf 1098979475557613610) (lf 3277139) (lf 3277139))) (node (node (lf 14295441557) (lf 819738698689380376) (lf 14295441557) (lf 14295441557)) (node (lf 5033730061) (lf 1004413776973873164) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 7453250294686092181516) (lf 7718199347) (lf 7718199347)) (node (lf 756694357259911184) (lf 12348883012) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 1826971) (lf 819747499480105000) (lf 1826971) (lf 1826971)) (node (lf 1761367) (lf 1062942977796333610) (lf 1761367) (lf 1761367)) (node (lf 138004951548122) (lf 81368424251412) (lf 138004951548122) (lf 138004951548122)) (lf 100066497314860)) (node (node (lf 95668988559498) (lf 1117015860944044076) (lf 95668988559498) (lf 95668988559498)) (node (lf 1827035) (lf 1062960569982378058) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 1062939679261065252) (lf 3359007) (lf 3359007)) (lf 131954482479162))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954876383787122766) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 819750793585803310) (lf 26941055131661) (lf 26941055131661)) (node (lf 1585320401457348640) (lf 1004423677276291154) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 801730900605157412) (lf 3195173) (lf 3195173))) (node (node (lf 24740152582149) (lf 756683910557270032) (lf 24740152582149) (lf 24740152582149)) (node (lf 101717107957927) (lf 1008922873085821012) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181262891) (lf 4563795976) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 9002920928561263624234) (lf 3424599) (lf 3424599))) (node (node (lf 1677910023) (lf 981868287690637336) (lf 1677910023) (lf 1677910023)) (node (lf 6241689613) (lf 76972794044428) (lf 6241689613) (lf 6241689613)) (node (lf 16577880275) (lf 801717702841729036) (lf 16577880275) (lf 16577880275)) (node (lf 79169333854224) (lf 1062960575082758218) (lf 79169333854224) (lf 79169333854224))) (node (node (lf 2214797329) (lf 8265069178910537269288) (lf 2214797329) (lf 2214797329)) (node (lf 14430134423) (lf 6375899184) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227553884) (lf 1062930883168043028) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 116553870049315))) (node (node (node (lf 1089541) (lf 116561319788628) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 8855392014166615818286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1876131) (lf 1099008059235991647) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 8707773020082839044132) (lf 3506479) (lf 3506479))) (node (node (lf 9731956871) (lf 8043564121643404345360) (lf 9731956871) (lf 9731956871)) (node (lf 16711622825) (lf 122606552866852) (lf 16711622825) (lf 16711622825)) (node (lf 7584194605) (lf 111055641018376) (lf 7584194605) (lf 7584194605)) (node (lf 3162467) (lf 12348882992) (lf 3162467) (lf 3162467))) (node (node (lf 18143619751945) (lf 819738703387082776) (lf 18143619751945) (lf 18143619751945)) (node (lf 16175079569) (lf 122605479165972) (lf 16175079569) (lf 16175079569)) (node (lf 1117027414004498644) (lf 101164465848332) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 1116999919636250640) (lf 1098989367538040900) (lf 1116999919636250640) (lf 1116999919636250640))) (node (node (lf 125355601207458) (lf 9150666016837537234984) (lf 125355601207458) (lf 125355601207458)) (node (lf 1117015867253227672) (lf 1004423675128807474) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2105583) (lf 1098979474081218580) (lf 2105583) (lf 2105583)) (lf 136352529055788))) (node (node (node (lf 1006706695) (lf 123156242071648) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688745) (lf 8265096208204882935862) (lf 62125695688745) (lf 62125695688745)) (node (lf 7047258149) (lf 801722100888010760) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 801732000116785190) (lf 3359035) (lf 3359035))) (node (node (lf 10035244966473436856328) (lf 1080943082922786832) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 680003) (lf 122609103093768) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 666609713886167052) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 1062964968028782640) (lf 3375481) (lf 3375481))) (node (node (lf 1269907) (lf 8855446045267516456984) (lf 1269907) (lf 1269907)) (node (lf 8929206034056162730178) (lf 122607895871524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 8707854071681992327180) (lf 16577781975) (lf 16577781975)) (node (lf 1080971123154092056) (lf 8707854105766852788298) (lf 1080971123154092056) (lf 1080971123154092056))) (node (node (lf 8486322021408760414342) (lf 963870381587218476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9224371956933029675210) (lf 14965850180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 1062930883168501780) (lf 2105593) (lf 2105593)) (lf 1080971124630487086))) (node (node (node (lf 1006739467) (lf 8043465042451602014224) (lf 1006739467) (lf 1006739467)) (node (lf 133053122240674) (lf 1117012562409111610) (lf 133053122240674) (lf 133053122240674)) (node (lf 6912794663) (lf 90166933094408) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 1062942977795948586) (lf 3260743) (lf 3260743))) (node (node (lf 14161436819) (lf 9150666003643397701648) (lf 14161436819) (lf 14161436819)) (node (lf 58829979639883) (lf 76972189679628) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577312605488510992432) (lf 738667311682322444) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408255) (lf 9002956961756329164850) (lf 3408255) (lf 3408255))) (node (node (lf 270351) (lf 92367298592808) (lf 270351) (lf 270351)) (node (lf 12544308438262509879316) (lf 1004413778718703654) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114361) (lf 7748380189865518874644) (lf 16712114361) (lf 16712114361)) (lf 1008898686447255592)) (node (node (lf 12349415590) (lf 1080980466318344236) (lf 12349415590) (lf 12349415590)) (node (lf 12839492374438441861204) (lf 120952655151174) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3326217) (lf 8117333094534983532580) (lf 3326217) (lf 3326217)) (lf 113260637044794)))) (node (node (node (node (lf 1335429) (lf 1008919579315667022) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 8855256906177794457646) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843421) (lf 1098993765584724050) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 1062950678135930916) (lf 3162407) (lf 3162407))) (node (node (lf 9731940491) (lf 927820693310373904) (lf 9731940491) (lf 9731940491)) (node (lf 135802102669479) (lf 8855446079352376918102) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906726059) (lf 129749620228104) (lf 15906726059) (lf 15906726059)) (node (lf 3391835) (lf 1062942977796407338) (lf 3391835) (lf 3391835))) (node (node (lf 10268893331) (lf 83571205570584) (lf 10268893331) (lf 10268893331)) (node (lf 12322920488879339945998) (lf 1062972117002059788) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 909804095509233676) (lf 16309182643) (lf 16309182643)) (node (lf 819744752043212816) (lf 129754720993384) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 303139) (lf 8855392010868080934952) (lf 303139) (lf 303139)) (node (lf 1761493) (lf 122609103093808) (lf 1761493) (lf 1761493)) (node (lf 1056887) (lf 801722102230433812) (lf 1056887) (lf 1056887)) (lf 119859854393388))) (node (node (node (lf 4630585349) (lf 1080981571400237142) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 9150548926545760272430) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892515) (lf 747674506507681800) (lf 1892515) (lf 1892515)) (node (lf 3309873) (lf 8707854084876131860516) (lf 3309873) (lf 3309873))) (node (node (lf 11745222791) (lf 783705508321542160) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 81370235961352) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131957302051044) (lf 129749620391944) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178857) (lf 111055641018416) (lf 3178857) (lf 3178857))) (node (node (lf 1261025489527685128) (lf 1116976278525132824) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 63227757764691) (lf 1004418175557320724) (lf 63227757764691) (lf 63227757764691)) (node (lf 134706416615636) (lf 945832893065232396) (lf 134706416615636) (lf 134706416615636)) (node (lf 878294296514854936) (lf 120953259130948) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 30239724216359) (lf 95661404307500) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033349713947) (lf 12348809284) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 81370840334356) (lf 2023663) (lf 2023663)) (lf 878301994572759086))) (node (node (node (lf 11208351879) (lf 131949717749795) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672337) (lf 963870384137617462) (lf 62125695672337) (lf 62125695672337)) (node (lf 7852564549) (lf 990873288056143880) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 1062940778772856870) (lf 3506491) (lf 3506491))) (node (node (lf 1812111379) (lf 8855391997673941401616) (lf 1812111379) (lf 1812111379)) (node (lf 5704818693) (lf 122610311200776) (lf 5704818693) (lf 5704818693)) (node (lf 16040911055) (lf 7748299120674179547148) (lf 16040911055) (lf 16040911055)) (node (lf 3506553) (lf 1098999263142838320) (lf 3506553) (lf 3506553))) (node (node (lf 14698111115) (lf 1080947481775046680) (lf 14698111115) (lf 14698111115)) (node (lf 8929206034056095482002) (lf 1004413778584485924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 9003074034455920082956) (lf 70926621122665) (lf 70926621122665)) (node (lf 92369915838504) (lf 990907373722501202) (lf 92369915838504) (lf 92369915838504))) (node (node (lf 22542605918217) (lf 1116992771199516716) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956382669815962) (lf 122609640030276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 6567788577942053109796) (lf 3162371) (lf 3162371)) (lf 107214061666350))) (node (node (node (lf 5033517067) (lf 684626316519211024) (lf 5033517067) (lf 5033517067)) (node (lf 3422855189) (lf 131949717749818) (lf 3422855189) (lf 3422855189)) (node (lf 62129454243881) (lf 801731996492808200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359055) (lf 7748434245155675324458) (lf 3359055) (lf 3359055))) (node (node (lf 1677893637) (lf 6420223625954293252120) (lf 1677893637) (lf 1677893637)) (node (lf 1053962173398212802) (lf 101164465774604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194349) (lf 747674507178983436) (lf 16175194349) (lf 16175194349)) (node (lf 3539327) (lf 1062947375842918450) (lf 3539327) (lf 3539327))) (node (node (lf 188431) (lf 8043564134837543878696) (lf 188431) (lf 188431)) (node (lf 134705007206611) (lf 1062972118746890278) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 765693305077186580) (lf 8389615723) (lf 8389615723)) (lf 1116985077504344104)) (node (node (lf 58827026571307) (lf 1117010363385823276) (lf 58827026571307) (lf 58827026571307)) (node (lf 123160135155924) (lf 129757338239046) (lf 123160135155924) (lf 123160135155924)) (node (lf 3522833) (lf 801730896981262372) (lf 3522833) (lf 3522833)) (lf 117658683621434)))) (node (node (node (node (lf 1335431) (lf 113262784905294) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 1008901980485533742) (lf 59926403915789) (lf 59926403915789)) (node (lf 942183) (lf 1062970465587028060) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 990882084149559332) (lf 3162411) (lf 3162411))) (node (node (lf 1140973579) (lf 1008885487811002384) (lf 1140973579) (lf 1140973579)) (node (lf 1107986675685277846) (lf 8855446081551400173658) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16846250155) (lf 97863514603528) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 97861098684464) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 7822203197156533583896) (lf 12282159251) (lf 12282159251)) (node (lf 1071978770998050958) (lf 1004392886789505044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 1098955282677366796) (lf 8389566579) (lf 8389566579)) (node (lf 927831143100301328) (lf 115454224416836) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 1351843) (lf 8855401018067335692328) (lf 1351843) (lf 1351843)) (node (lf 1761433) (lf 122610311200816) (lf 1761433) (lf 1761433)) (node (lf 1007727) (lf 9002812830075578630164) (lf 1007727) (lf 1007727)) (lf 123158389325868))) (node (node (node (lf 2483200005) (lf 1117012567442522202) (lf 2483200005) (lf 2483200005)) (node (lf 130853629149350) (lf 8855446057362144362542) (lf 130853629149350) (lf 130853629149350)) (node (lf 1990851) (lf 76970377445384) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9003074047650059616292) (lf 3424565) (lf 3424565))) (node (node (lf 26939175854093) (lf 8043600150440423374864) (lf 26939175854093) (lf 26939175854093)) (node (lf 516151) (lf 14965669896) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 990907372917112840) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 129749620391984) (lf 3375473) (lf 3375473))) (node (node (lf 12416393365) (lf 8043735262827291246616) (lf 12416393365) (lf 12416393365)) (node (lf 102158438002440724053245970) (lf 122605479460884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 1098955282677530636) (lf 8121147495) (lf 8121147495)) (node (lf 819744752580083736) (lf 134148204068932) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 100617059377319) (lf 981880382318559276) (lf 100617059377319) (lf 100617059377319)) (node (lf 104576584825608357357895706) (lf 122609103994954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 8707773011286746021908) (lf 2105473) (lf 2105473)) (lf 954858784151855150))) (node (node (node (lf 22541129293831) (lf 6198790635077291409424) (lf 22541129293831) (lf 22541129293831)) (node (lf 91882494582086001678942224) (lf 1008906380411404342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15906676901) (lf 747687700647411720) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 1062940778773151782) (lf 3178821) (lf 3178821))) (node (node (lf 10134659219) (lf 9150548910053085855760) (lf 10134659219) (lf 10134659219)) (node (lf 12027736550504854511682) (lf 129757338238984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1974385) (lf 6272631652368769122316) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 1062950679075455026) (lf 3375485) (lf 3375485))) (node (node (lf 1810587) (lf 92362869407784) (lf 1810587) (lf 1810587)) (node (lf 51132995624981) (lf 1004423674189283364) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 738671707312914452) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 878297596123529256) (lf 1062970465587101788) (lf 878297596123529256) (lf 878297596123529256))) (node (node (lf 57727112241161) (lf 131948912001068) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725987057755) (lf 14966128708) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391)) (lf 954870335600754742))) (node (node (node (lf 13624254603) (lf 756683906128085008) (lf 13624254603) (lf 13624254603)) (node (lf 169332575715364) (lf 8265123242996786741326) (lf 169332575715364) (lf 169332575715364)) (node (lf 13282160193960349040680) (lf 1062940778772611080) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539279) (lf 101166478819370) (lf 3539279) (lf 3539279))) (node (node (lf 10268876947) (lf 9150341748868272947224) (lf 10268876947) (lf 10268876947)) (node (lf 8634058124478159274122) (lf 76972189859852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 765688905688498188) (lf 7852679251) (lf 7852679251)) (node (lf 734170311808974864) (lf 111063023042628) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 86441664369572614215221262) (lf 783718702461075496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832803989) (lf 122606955577386) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 9002776801278559600660) (lf 8255135803) (lf 8255135803)) (lf 107213659013160)) (node (node (lf 90068884532267570048622626) (lf 1117012562409111596) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 909817289648767012) (lf 3424537) (lf 3424537)) (lf 123156241842234)))) (node (node (node (node (lf 1597579) (lf 1080980466318344227) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 8265069182209072152622) (lf 61026184060971) (lf 61026184060971)) (node (lf 1892581) (lf 129749620686943) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 1062939679261245476) (lf 3359023) (lf 3359023))) (node (node (lf 5301723147) (lf 6715398548333900709904) (lf 5301723147) (lf 5301723147)) (node (lf 12416639129) (lf 9150666047623862812768) (lf 12416639129) (lf 12416639129)) (node (lf 7315742765) (lf 120958627840008) (lf 7315742765) (lf 7315742765)) (node (lf 3473761) (lf 1098976173398310960) (lf 3473761) (lf 3473761))) (node (node (lf 14429905047) (lf 783709906368053272) (lf 14429905047) (lf 14429905047)) (node (lf 16175079631) (lf 801722103908155412) (lf 16175079631) (lf 16175079631)) (node (lf 8121131093) (lf 101164465553420) (lf 8121131093) (lf 8121131093)) (node (lf 1008913528579162128) (lf 945866977925742660) (lf 1008913528579162128) (lf 1008913528579162128))) (node (node (lf 1351717) (lf 981877086065737768) (lf 1351717) (lf 1351717)) (node (lf 1745049) (lf 97862910771250) (lf 1745049) (lf 1745049)) (node (lf 909407) (lf 945857086750343188) (lf 909407) (lf 909407)) (lf 131954482479148))) (node (node (node (lf 11074117765) (lf 1080987063388209219) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 1080959576402952238) (lf 26941189365801) (lf 26941189365801)) (node (lf 1876069) (lf 1098955282677071880) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 91264163119142) (lf 3408183) (lf 3408183))) (node (node (lf 26940249612297) (lf 819734305340571664) (lf 26940249612297) (lf 26940249612297)) (node (lf 1597507) (lf 6375899144) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 129749620686856) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 990902974870536240) (lf 3482023) (lf 3482023))) (node (node (lf 3959644171) (lf 954846692208443416) (lf 3959644171) (lf 3959644171)) (node (lf 133605361361107) (lf 1004393987374891044) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798647) (lf 909804097522712588) (lf 7986798647) (lf 7986798647)) (node (lf 954870333587488792) (lf 1099008059235991622) (lf 954870333587488792) (lf 954870333587488792))) (node (node (lf 127005875364007) (lf 95665833492524) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510733373595) (lf 12348883039) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 9002956945263654748180) (lf 8658034801) (lf 8658034801)) (lf 981891932828155950))) (node (node (node (lf 9739988966106397196292) (lf 684626312090026000) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 1008922871206674490) (lf 1466419) (lf 1466419)) (node (lf 7449944167) (lf 101166075904008) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 101166478655530) (lf 3342661) (lf 3342661))) (node (node (lf 12013723795) (lf 981863891926204432) (lf 12013723795) (lf 12013723795)) (node (lf 1663051) (lf 1004384090159480844) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 738667309266403340) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506557) (lf 1062947375842623538) (lf 3506557) (lf 3506557))) (node (node (lf 1810573) (lf 981877083783659560) (lf 1810573) (lf 1810573)) (node (lf 64327672045637) (lf 1004396186532397094) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 738671709728833556) (lf 136905775554745) (lf 136905775554745)) (lf 954855490918711336)) (node (node (lf 57727649128457) (lf 1008919572671741996) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510321749) (lf 134155384815684) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 765702101170208804) (lf 3383707) (lf 3383707)) (lf 1080963977066709046))) (node (node (node (lf 13624369291) (lf 8043537100045640073232) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579116744491030) (lf 8855401042256591503444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1925227) (lf 93465468026888) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 909820588183814186) (lf 3293523) (lf 3293523))) (node (node (lf 14295408773) (lf 83566776385560) (lf 14295408773) (lf 14295408773)) (node (lf 7315628107) (lf 945832893937762316) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 8117333081340843999244) (lf 16577896691) (lf 16577896691)) (node (lf 756683906732064784) (lf 129754720993348) (lf 756683906732064784) (lf 756683906732064784))) (node (node (lf 1237135) (lf 954855485616898088) (lf 1237135) (lf 1237135)) (node (lf 65426781003847) (lf 1062972119015325738) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 81368558469140) (lf 68727329366109) (lf 68727329366109)) (lf 107214597963820)) (node (node (lf 128654538793122) (lf 123153624596524) (lf 128654538793122) (lf 128654538793122)) (node (lf 1827031) (lf 1062972121162809418) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 1098968476816900132) (lf 3440927) (lf 3440927)) (lf 136350381572154))))) (node (node (node (node (node (lf 1106053) (lf 963883583041880142) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 7822239238048180518958) (lf 59926672416811) (lf 59926672416811)) (node (lf 12987084341976450695200) (lf 115455701016658) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227941) (lf 8707664933691781955620) (lf 3227941) (lf 3227941))) (node (node (lf 3020038157) (lf 783705503087034384) (lf 3020038157) (lf 3020038157)) (node (lf 101717107957911) (lf 9150666041026793046100) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040960235) (lf 111055640854536) (lf 16040960235) (lf 16040960235)) (node (lf 3490135) (lf 9002956957358282653738) (lf 3490135) (lf 3490135))) (node (node (lf 3691192343) (lf 1008889885857513496) (lf 3691192343) (lf 3691192343)) (node (lf 7315431437) (lf 122604942589964) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 101164465389580) (lf 16577880243) (lf 16577880243)) (node (lf 107212047745040) (lf 1098993770148298834) (lf 107212047745040) (lf 107212047745040))) (node (node (lf 6509830169) (lf 9150512894450206359592) (lf 6509830169) (lf 6509830169)) (node (lf 16577650839) (lf 14965833776) (lf 16577650839) (lf 16577650839)) (node (lf 14020088513050675347548) (lf 1098959680723877908) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 116553870237740))) (node (node (node (lf 872488965) (lf 981902379597906006) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 9150539919346505515054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925351) (lf 1099008066416705644) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 8117513238520078680100) (lf 3178801) (lf 3178801))) (node (node (lf 11745239183) (lf 8264925050528321617936) (lf 11745239183) (lf 11745239183)) (node (lf 16711622809) (lf 14965850175) (lf 16711622809) (lf 16711622809)) (node (lf 8389500973) (lf 115454224400392) (lf 8389500973) (lf 8389500973)) (node (lf 3195235) (lf 129754720993328) (lf 3195235) (lf 3195235))) (node (node (lf 10330320810210796666888) (lf 954846689523875864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131956429406352) (lf 81370236370964) (lf 131956429406352) (lf 131956429406352)) (node (lf 136355885498596) (lf 1062950676525318156) (lf 136355885498596) (lf 136355885498596)) (node (lf 89619862355984) (lf 990907372917112900) (lf 89619862355984) (lf 89619862355984))) (node (node (lf 1026913085091496068) (lf 1080956277868068904) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51133398278219) (lf 1062972119552196658) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 81368558632980) (lf 2105567) (lf 2105567)) (lf 10939760684))) (node (node (node (lf 2617319431) (lf 123158389555296) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 8855392018564662329398) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852630117) (lf 101165002031112) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 101166210678822) (lf 3391803) (lf 3391803))) (node (node (lf 9731956877) (lf 1116971880478621712) (lf 9731956877) (lf 9731956877)) (node (lf 1663171) (lf 115455096930312) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 6567707499954620760076) (lf 16175194287) (lf 16175194287)) (node (lf 3408249) (lf 1098993765584617520) (lf 3408249) (lf 3408249))) (node (node (lf 1269899) (lf 9150593950447406153752) (lf 1269899) (lf 1269899)) (node (lf 8043744303020015894674) (lf 90166329376804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 9003001976861882023948) (lf 16577650871) (lf 16577650871)) (node (lf 1116999920173121560) (lf 9003002010946742485066) (lf 1116999920173121560) (lf 1116999920173121560))) (node (node (lf 8486322024707295297670) (lf 981884780365135916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191345281055680184474) (lf 111057050353732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952545) (lf 1098959680724336660) (lf 17248952545) (lf 17248952545)) (lf 1116988376039227438))) (node (node (node (lf 2885787659) (lf 8264825971336519286800) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 1080987063388209210) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16040911015) (lf 1062939679260966920) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 1098971775351783466) (lf 3293511) (lf 3293511))) (node (node (lf 7748434236364146507923) (lf 1080943083728535568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 58829979607051) (lf 122604942131212) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242032) (lf 8707601870102859120652) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3441023) (lf 990889781536456754) (lf 3441023) (lf 3441023))) (node (node (lf 778273) (lf 6715398561528040243240) (lf 778273) (lf 778273)) (node (lf 14832804051) (lf 1004418176765280294) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 747678908983590932) (lf 17249018041) (lf 17249018041)) (lf 1008913530189774888)) (node (node (lf 12349415588) (lf 1117009263874179116) (lf 12349415588) (lf 12349415588)) (node (lf 15101305051) (lf 122610311200838) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 765702103586127908) (lf 3293453) (lf 3293453)) (lf 113262784528442)))) (node (node (node (node (lf 1597573) (lf 1080977171206242382) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 9150404811357684154414) (lf 26941055082509) (lf 26941055082509)) (node (lf 2105569) (lf 1099000918718709842) (lf 2105569) (lf 2105569)) (node (lf 3227943) (lf 1098979475154960420) (lf 3227943) (lf 3227943))) (node (node (lf 9731940485) (lf 954842291477250064) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669463) (lf 9150593984532266614870) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040943819) (lf 134148203610120) (lf 16040943819) (lf 16040943819)) (node (lf 3440987) (lf 1098971775352242218) (lf 3440987) (lf 3440987))) (node (node (lf 10268893319) (lf 6715398552731947221016) (lf 10268893319) (lf 10268893319)) (node (lf 12322920488879339913230) (lf 1098955282677751820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 990868890009862156) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878301992559493136) (lf 134152767570024) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 319523) (lf 9150539916047970631720) (lf 319523) (lf 319523)) (node (lf 14430150809) (lf 115455096930352) (lf 14430150809) (lf 14430150809)) (node (lf 1056879) (lf 7748434233061047418900) (lf 1056879) (lf 1056879)) (lf 123151745122339))) (node (node (node (lf 1409392645) (lf 117660831416406) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 8265123225404600696878) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990891) (lf 765688905285599240) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 9003001990056021557284) (lf 3326257) (lf 3326257))) (node (node (lf 13892968591) (lf 819734300911386640) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 122605478772744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16108069098) (lf 134148203773960) (lf 16108069098) (lf 16108069098)) (node (lf 3211625) (lf 115454224400432) (lf 3211625) (lf 3211625))) (node (node (lf 1261025489527668744) (lf 7822347312344609701912) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 47834460741651) (lf 990873288258060308) (lf 47834460741651) (lf 47834460741651)) (node (lf 136355885383892) (lf 990868890010025996) (lf 136355885383892) (lf 136355885383892)) (node (lf 89620398571544) (lf 1062970465587003460) (lf 89620398571544) (lf 89620398571544))) (node (node (lf 56628540203047) (lf 927837185984806956) (lf 56628540203047) (lf 56628540203047)) (node (lf 67626072694811) (lf 14966784068) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023647) (lf 1062930883168206868) (lf 2023647) (lf 2023647)) (lf 95668450836526))) (node (node (node (lf 11208417415) (lf 131952335093872) (lf 11208417415) (lf 11208417415)) (node (lf 62125695639569) (lf 8265123229802647207990) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852564517) (lf 81370839941128) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 1098969576328691750) (lf 3522875) (lf 3522875))) (node (node (lf 3422724115) (lf 9150539902853831098384) (lf 3422724115) (lf 3422724115)) (node (lf 11953940565910645915652) (lf 6980100104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 666609717644263436) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 129749620686896) (lf 3539321) (lf 3539321))) (node (node (lf 10403094669) (lf 1116976278794076184) (lf 10403094669) (lf 10403094669)) (node (lf 1744981) (lf 945846088077295652) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515496) (lf 6272631656766815633428) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 92363473387560) (lf 8707854110164899299410) (lf 92363473387560) (lf 92363473387560))) (node (node (lf 57727112241189) (lf 100063880069164) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810525) (lf 120952655151172) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075)) (lf 100066497347638))) (node (node (node (lf 9597722763) (lf 756683905188560912) (lf 9597722763) (lf 9597722763)) (node (lf 7852154917) (lf 8265096221399022469198) (lf 7852154917) (lf 7852154917)) (node (lf 66528037642341) (lf 101166210138120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 8117369126630537445418) (lf 3440975) (lf 3440975))) (node (node (lf 46730922074117) (lf 7822176175558769311768) (lf 46730922074117) (lf 46730922074117)) (node (lf 981897982089117834) (lf 122607895674892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 747674510937079820) (lf 17248952557) (lf 17248952557)) (node (lf 92369916026920) (lf 1098976173398753330) (lf 92369916026920) (lf 92369916026920))) (node (node (lf 778263) (lf 8264925063722461151272) (lf 778263) (lf 778263)) (node (lf 121510330785941) (lf 1099000915765919782) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 7453250299084138692628) (lf 8389615707) (lf 8389615707)) (lf 92367298560035)) (node (node (lf 32438613270539) (lf 117656066375724) (lf 32438613270539) (lf 32438613270539)) (node (lf 1826911) (lf 134155384815686) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 101166076002340) (lf 3326229) (lf 3326229)) (lf 117660831105082)))) (node (node (node (node (lf 1597575) (lf 963886881576763476) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 1080959575597203502) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 843843) (lf 1062972122370768988) (lf 843843) (lf 843843)) (node (lf 3309867) (lf 90166933356580) (lf 3309867) (lf 3309867))) (node (node (lf 1140973575) (lf 1080943082922672144) (lf 1140973575) (lf 1140973575)) (node (lf 1107986675685179542) (lf 9150593986731289870426) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772246187) (lf 1062947375842476040) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 990889780730806320) (lf 3375457) (lf 3375457))) (node (node (lf 14429642899) (lf 8264925054926368129048) (lf 14429642899) (lf 14429642899)) (node (lf 1843407) (lf 1004396185324437524) (lf 1843407) (lf 1843407)) (node (lf 68727597867093) (lf 801717706465624076) (lf 68727597867093) (lf 68727597867093)) (node (lf 963877532305375248) (lf 120952453644356) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 1368227) (lf 963862687556223016) (lf 1368227) (lf 1368227)) (node (lf 1843413) (lf 129757338239024) (lf 1843413) (lf 1843413)) (node (lf 1007711) (lf 101165002424340) (lf 1007711) (lf 1007711)) (lf 131948911886371))) (node (node (node (lf 4630683653) (lf 119859854671962) (lf 4630683653) (lf 4630683653)) (node (lf 130853629149326) (lf 9150593962542034059310) (lf 130853629149326) (lf 130853629149326)) (node (lf 1990819) (lf 909804095508938760) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 8707628905994274553894) (lf 3506485) (lf 3506485))) (node (node (lf 26939175854089) (lf 8264961079325340647440) (lf 26939175854089) (lf 26939175854089)) (node (lf 516143) (lf 122607492284424) (lf 516143) (lf 516143)) (node (lf 7584211051) (lf 1098993765584617480) (lf 7584211051) (lf 7584211051)) (node (lf 3408241) (lf 134148203774000) (lf 3408241) (lf 3408241))) (node (node (lf 101165338640532) (lf 8265096191712208519192) (lf 101165338640532) (lf 101165338640532)) (node (lf 102158438020455122562727954) (lf 1062930883168428052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 945832893065248780) (lf 8121147479) (lf 8121147479)) (node (lf 878301993096364056) (lf 1099008059235991620) (lf 878301993096364056) (lf 878301993096364056))) (node (node (lf 96218610196615) (lf 1008901980485435436) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510733439179) (lf 122609640865874) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 9002920916466635718676) (lf 8658067577) (lf 8658067577)) (lf 954870335063883822))) (node (node (node (lf 22541666164743) (lf 684626311150501904) (lf 22541666164743) (lf 22541666164743)) (node (lf 11216124826914795126800) (lf 9150666024534118629430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16443547813) (lf 765702099425329160) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 1098969576328986662) (lf 3195205) (lf 3195205))) (node (node (lf 10403094675) (lf 963849493416689680) (lf 10403094675) (lf 10403094675)) (node (lf 12027664488512300269574) (lf 134148203995144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856946225) (lf 738667307924226060) (lf 62129856946225) (lf 62129856946225)) (node (lf 3391869) (lf 1098979476094484530) (lf 3391869) (lf 3391869))) (node (node (lf 1220749) (lf 927833887449907240) (lf 1220749) (lf 1220749)) (node (lf 64327135158341) (lf 122606553202724) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623464) (lf 738671707447132180) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 878301994170105896) (lf 1098999263142936668) (lf 878301994170105896) (lf 878301994170105896))) (node (node (lf 26940786647049) (lf 136347495383084) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241869909) (lf 129749620613188) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443)) (lf 981891933365026870))) (node (node (node (lf 11476787339) (lf 7600815242275805528080) (lf 11476787339) (lf 11476787339)) (node (lf 169332575715348) (lf 8855446074954330406990) (lf 169332575715348) (lf 169332575715348)) (node (lf 13282196222757368004648) (lf 1098969576328445960) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162451) (lf 101166478835754) (lf 3162451) (lf 3162451))) (node (node (lf 14295408787) (lf 756688308603781144) (lf 14295408787) (lf 14295408787)) (node (lf 6241738821) (lf 122604942311436) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 6567806579146423091212) (lf 7852679219) (lf 7852679219)) (node (lf 878285499884830736) (lf 115461069619268) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1269911) (lf 7896026211044618059816) (lf 1269911) (lf 1269911)) (node (lf 16443416725) (lf 1004413778987139114) (lf 16443416725) (lf 16443416725)) (node (lf 16846315739) (lf 801722100888240148) (lf 16846315739) (lf 16846315739)) (lf 95668450738220)) (node (node (lf 90068884478223274941366282) (lf 119855089664044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 990882084149395492) (lf 3490073) (lf 3490073)) (lf 123158389325882)))) (node (node (node (node (lf 1335443) (lf 1080980466318344259) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 9150512897748741242926) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925349) (lf 129757338239080) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 1098968476817080356) (lf 3408175) (lf 3408175))) (node (node (lf 5301723143) (lf 783705503892357136) (lf 5301723143) (lf 5301723143)) (node (lf 16711622839) (lf 1080987064193646688) (lf 16711622839) (lf 16711622839)) (node (lf 68727060930661) (lf 12348882952) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490145) (lf 12348588080) (lf 3490145) (lf 3490145))) (node (node (lf 7896026202252887867526) (lf 7822239225953552613400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1974497) (lf 1004400583371014164) (lf 1974497) (lf 1974497)) (node (lf 8389566565) (lf 101164465569804) (lf 8389566565) (lf 8389566565)) (node (lf 1080953530431176720) (lf 990902974870536260) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 3020234789) (lf 8855446054063609479208) (lf 3020234789) (lf 3020234789)) (node (lf 2040033) (lf 122607492431922) (lf 2040033) (lf 2040033)) (node (lf 115457138689183988937637950) (lf 990893083024130068) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 136347495268387))) (node (node (node (lf 11074183301) (lf 1080987068958376032) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 1116988373421981742) (lf 26941189365777) (lf 26941189365777)) (node (lf 7315726437) (lf 738671705165299720) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 91266444820518) (lf 3424567) (lf 3424567))) (node (node (lf 10035172900632860393480) (lf 954842291477364752) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 565315) (lf 14965833736) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 134148204068872) (lf 7449731119) (lf 7449731119)) (node (lf 3506545) (lf 1062960569982206000) (lf 3506545) (lf 3506545))) (node (node (lf 6107127819) (lf 8855401009271242670104) (lf 6107127819) (lf 6107127819)) (node (lf 120410819158163) (lf 122606552743972) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 8707773006888699510796) (lf 7986667575) (lf 7986667575)) (node (lf 1008895936929988632) (lf 8117513259410799607882) (lf 1008895936929988632) (lf 1008895936929988632))) (node (node (lf 6715398561535624495238) (lf 100059450884140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138003407855819) (lf 129757338861676) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 990873288862040084) (lf 8658034785) (lf 8658034785)) (lf 1008901984982138926))) (node (node (node (lf 9740061023700435124228) (lf 7600743184681767469072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 1080980466318344250) (lf 3959873587) (lf 3959873587)) (node (lf 7986815079) (lf 90164517175304) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 93463052156970) (lf 3162439) (lf 3162439))) (node (node (lf 14161207443) (lf 8855446040869469945872) (lf 14161207443) (lf 14161207443)) (node (lf 6107553867) (lf 738667311078342668) (lf 6107553867) (lf 6107553867)) (node (lf 70926084186161) (lf 738667309400621068) (lf 70926084186161) (lf 70926084186161)) (node (lf 3539325) (lf 1098976173398458418) (lf 3539325) (lf 3539325))) (node (node (lf 120956615032972) (lf 1008898681950535720) (lf 120956615032972) (lf 120956615032972)) (node (lf 51132995510293) (lf 1004400584578973734) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 8707601874500905631764) (lf 16712130745) (lf 16712130745)) (lf 954870334661230632)) (node (node (lf 101716168335525) (lf 1080977167783411756) (lf 101716168335525) (lf 101716168335525)) (node (lf 68725987057749) (lf 122609103093830) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178761) (lf 765702101304426532) (lf 3178761) (lf 3178761)) (lf 1080971125167358006))) (node (node (node (lf 13624500363) (lf 8264898028930557345808) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 963886876812034132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8255283307) (lf 1062942977795899400) (lf 8255283307) (lf 8255283307)) (node (lf 3424597) (lf 990885382684442666) (lf 3424597) (lf 3424597))) (node (node (lf 954846693886673028) (lf 927825091356885016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6241738765) (lf 1004418175020449804) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 765688909446594572) (lf 16846332147) (lf 16846332147)) (node (lf 878294295977984016) (lf 134152767569988) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 1826967) (lf 1080956277062320168) (lf 1826967) (lf 1826967)) (node (lf 12618104422856248672278) (lf 1099000916034355242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 945837291111579668) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 10939220012)) (node (node (lf 128654337392778) (lf 1117024657037197356) (lf 128654337392778) (lf 128654337392778)) (node (lf 1827023) (lf 1098989367538212938) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 828760198977306660) (lf 3490079) (lf 3490079)) (lf 136352529055802))))) (node (node (node (node (node (lf 1138821) (lf 981897981551394894) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8043600166933097791534) (lf 24741897609229) (lf 24741897609229)) (node (lf 12987084341976450695200) (lf 1062964968028889170) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 9002812838871671652388) (lf 3309861) (lf 3309861))) (node (node (lf 3020005381) (lf 819734300642869264) (lf 3020005381) (lf 3020005381)) (node (lf 135802102669491) (lf 1080980467123880020) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846266603) (lf 120952453464072) (lf 16846266603) (lf 16846266603)) (node (lf 3539287) (lf 8707854088174666743850) (lf 3539287) (lf 3539287))) (node (node (lf 5838675991) (lf 1080947480969183256) (lf 5838675991) (lf 5838675991)) (node (lf 7315628045) (lf 1062926485121654796) (lf 7315628045) (lf 7315628045)) (node (lf 16846315731) (lf 76970377740300) (lf 16846315731) (lf 16846315731)) (node (lf 783715955024183312) (lf 1062970470687408220) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 6509830161) (lf 7896161319033439420456) (lf 6509830161) (lf 6509830161)) (node (lf 1108007568553951382) (lf 14965850160) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025498824900700) (lf 828760197903564820) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 117658683621420))) (node (node (node (lf 1409359877) (lf 1008923975214694486) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122137102) (lf 954858786836348974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990887) (lf 666609712007053320) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 9002956954059747770404) (lf 3211569) (lf 3211569))) (node (node (lf 13892722831) (lf 8855220860888101011472) (lf 13892722831) (lf 13892722831)) (node (lf 1116994424628641944) (lf 76972189384712) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 131957302051044) (lf 120952453627912) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309923) (lf 134152767569968) (lf 3309923) (lf 3309923))) (node (node (lf 1261025489527685140) (lf 1008889885857628184) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1728595) (lf 122605479182356) (lf 1728595) (lf 1728595)) (node (lf 136355885498580) (lf 1098979473544347660) (lf 136355885498580) (lf 136355885498580)) (node (lf 107212048400400) (lf 115455700910148) (lf 107212048400400) (lf 107212048400400))) (node (node (lf 125355399856260) (lf 1116985074887098408) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133398278171) (lf 1098976173398679602) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 945837291111743508) (lf 2056439) (lf 2056439)) (lf 13087244332))) (node (node (node (lf 4764803079) (lf 1117024659922944112) (lf 4764803079) (lf 4764803079)) (node (lf 26941055115281) (lf 9150539923744552026166) (lf 26941055115281) (lf 26941055115281)) (node (lf 7315693637) (lf 81368424022024) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 945847186716393510) (lf 3440955) (lf 3440955))) (node (node (lf 9731948684) (lf 79173159174160) (lf 9731948684) (lf 9731948684)) (node (lf 1728707) (lf 122609640030216) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 828743704692031500) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 120953259130928) (lf 3424633) (lf 3424633))) (node (node (lf 1794203) (lf 1008889887736987672) (lf 1794203) (lf 1794203)) (node (lf 8929188018558074372242) (lf 122606552907812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150697582724241866934) (lf 1062926485121990668) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 107212585271320) (lf 1062960569982451786) (lf 107212585271320) (lf 107212585271320))) (node (node (lf 1384489) (lf 1008906378532012076) (lf 1384489) (lf 1384489)) (node (lf 9224371956933029675162) (lf 122609103093828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 9003074038853966594068) (lf 2105585) (lf 2105585)) (lf 1116999921649516590))) (node (node (node (lf 2885804043) (lf 8855121781696298680336) (lf 2885804043) (lf 2885804043)) (node (lf 133052920774802) (lf 1117015860944044090) (lf 133052920774802) (lf 133052920774802)) (node (lf 16577781927) (lf 1098968476816801800) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 828760199379959850) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 1116971880747565072) (lf 1220629) (lf 1220629)) (node (lf 99740291233317385788735498) (lf 801717705861644300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323209264) (lf 9002749775282748817420) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473791) (lf 8707854092572713254962) (lf 3473791) (lf 3473791))) (node (node (lf 221207) (lf 783718698031890472) (lf 221207) (lf 221207)) (node (lf 16443416787) (lf 1004423674323501094) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284664) (lf 9002758786880050085908) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1080956280485314600)) (node (node (lf 1400875) (lf 116556554731564) (lf 1400875) (lf 1400875)) (node (lf 14832853205) (lf 6980100166) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 8707628904894762926116) (lf 3375377) (lf 3375377)) (lf 116559171977274)))) (node (node (node (node (lf 1138823) (lf 1080977173353726030) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 819750798014988334) (lf 59926672416805) (lf 59926672416805)) (node (lf 843877) (lf 120953259155548) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 909817289648930852) (lf 3309863) (lf 3309863))) (node (node (lf 79174300680324) (lf 963849490866208784) (lf 79174300680324) (lf 79174300680324)) (node (lf 828762948696850582) (lf 1008923972597448790) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040943787) (lf 97861098684424) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 9003074050948594499626) (lf 3490139) (lf 3490139))) (node (node (lf 12282175639) (lf 783709901938868248) (lf 12282175639) (lf 12282175639)) (node (lf 16040714443) (lf 1099000914021089292) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 76972793659404) (lf 2007157) (lf 2007157)) (node (lf 89619861815312) (lf 1099008063799459948) (lf 89619861815312) (lf 89619861815312))) (node (node (lf 352291) (lf 954855488301465640) (lf 352291) (lf 352291)) (node (lf 1843415) (lf 122609640030256) (lf 1843415) (lf 1843415)) (node (lf 1056863) (lf 801722104512135188) (lf 1056863) (lf 1056863)) (lf 123156241842220))) (node (node (node (lf 2483134469) (lf 1008926176385433690) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 9150566940944269787182) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 76969035268104) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1062939679261524004) (lf 3375413) (lf 3375413))) (node (node (lf 7600842263877932630150) (lf 7822239221555506102288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 90166329114632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906717924) (lf 990902974870536200) (lf 15906717924) (lf 15906717924)) (node (lf 3309929) (lf 120952453627952) (lf 3309929) (lf 3309929))) (node (node (lf 10268893333) (lf 8265069170114444247064) (lf 10268893333) (lf 10268893333)) (node (lf 102158438020456222141603906) (lf 1004423673115541524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 76972793823244) (lf 2023543) (lf 2023543)) (node (lf 107212584615960) (lf 1098999263142838340) (lf 107212584615960) (lf 107212584615960))) (node (node (lf 88859811084653856798556166) (lf 954858784151683116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 67626072629275) (lf 12348809286) (lf 67626072629275) (lf 67626072629275)) (node (lf 1958111) (lf 1098959680724041748) (lf 1958111) (lf 1958111)) (lf 927848737299611694))) (node (node (node (lf 91269532598407) (lf 131954482577520) (lf 91269532598407) (lf 91269532598407)) (node (lf 11215841098488869093392) (lf 8855446061760190873654) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6778560549) (lf 1062930883167813640) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 954842294161932304) (lf 5570207763) (lf 5570207763)) (node (lf 56630687948871) (lf 129749620350984) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040714415) (lf 8707529812508821061644) (lf 16040714415) (lf 16040714415)) (node (lf 3187075) (lf 134148204068912) (lf 3187075) (lf 3187075))) (node (node (lf 1269909) (lf 783718697226567720) (lf 1269909) (lf 1269909)) (node (lf 51132995625029) (lf 1004418176631062564) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 738671705970737172) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107213658357800) (lf 9003002015344788996178) (lf 107213658357800) (lf 107213658357800))) (node (node (lf 26940786663433) (lf 116553870164012) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332555817045) (lf 122610311200836) (lf 53332555817045) (lf 53332555817045)) (node (lf 3219847) (lf 747687702660694052) (lf 3219847) (lf 3219847)) (lf 107214597996598))) (node (node (node (lf 10403029131) (lf 6420223621556246741008) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 8855392031758801862734) (lf 7852154901) (lf 7852154901)) (node (lf 62129454227497) (lf 91264028819464) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457359) (lf 8707664936990316838954) (lf 3457359) (lf 3457359))) (node (node (lf 5704458261) (lf 8264898033328603856920) (lf 5704458261) (lf 5704458261)) (node (lf 1053955576127045770) (lf 76972189843468) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541484) (lf 8707610877302113878028) (lf 140753663541484) (lf 140753663541484)) (node (lf 117660831105059) (lf 9003074055346641010738) (lf 117660831105059) (lf 117660831105059))) (node (node (lf 516111) (lf 8855220874082240544808) (lf 516111) (lf 516111)) (node (lf 134704470319253) (lf 93464864260138) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 8117333085738890510356) (lf 8389615675) (lf 8389615675)) (lf 92369916493864)) (node (node (lf 58827831877675) (lf 1008926169741606956) (lf 58827831877675) (lf 58827831877675)) (node (lf 794719) (lf 945866978798223434) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 90164517273636) (lf 3375385) (lf 3375385)) (lf 119857706909754)))) (node (node (node (node (lf 1204363) (lf 981901280086278228) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1116988373153038382) (lf 1433647) (lf 1433647)) (node (lf 843811) (lf 1098999263142862940) (lf 843811) (lf 843811)) (node (lf 3326251) (lf 1062939679261229092) (lf 3326251) (lf 3326251))) (node (node (lf 3154255887) (lf 1116971880478507024) (lf 3154255887) (lf 3154255887)) (node (lf 1107986125593821334) (lf 9150666044325327929434) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1941613) (lf 1098976173398310920) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 97863514603568) (lf 3408225) (lf 3408225))) (node (node (lf 12282159239) (lf 8855220865286147522584) (lf 12282159239) (lf 12282159239)) (node (lf 1974479) (lf 81370236190740) (lf 1974479) (lf 1974479)) (node (lf 8389599349) (lf 8707664920497642422284) (lf 8389599349) (lf 8389599349)) (node (lf 981891930814890000) (lf 129749620408388) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 1400995) (lf 8265123222106065813544) (lf 1400995) (lf 1400995)) (node (lf 16711950549) (lf 134148203995184) (lf 16711950549) (lf 16711950549)) (node (lf 974959) (lf 101165002440724) (lf 974959) (lf 974959)) (lf 131952334995500))) (node (node (node (lf 4630814725) (lf 1080987063388209187) (lf 4630814725) (lf 4630814725)) (node (lf 130853629116558) (lf 1008901982364893230) (lf 130853629116558) (lf 130853629116558)) (node (lf 1597603) (lf 76972793364488) (lf 1597603) (lf 1597603)) (node (lf 3522869) (lf 801731996492890150) (lf 3522869) (lf 3522869))) (node (node (lf 26939175837705) (lf 8855256889685120040976) (lf 26939175837705) (lf 26939175837705)) (node (lf 2105529) (lf 12348809224) (lf 2105529) (lf 2105529)) (node (lf 7584211047) (lf 120953259130888) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 129749620408368) (lf 3441009) (lf 3441009))) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 102158438020456222074355730) (lf 1062972117538930708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 1098955282677547020) (lf 8121147447) (lf 8121147447)) (node (lf 89620398686232) (lf 1062964968028782662) (lf 89620398686232) (lf 89620398686232))) (node (node (lf 127005338443943) (lf 1080959575597105196) (lf 127005338443943) (lf 127005338443943)) (node (lf 138003542139091) (lf 120958627864668) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569)) (lf 963865988708352046))) (node (node (node (lf 13745036271621) (lf 6420151563962208682000) (lf 13745036271621) (lf 13745036271621)) (node (lf 11216124826914795094032) (lf 1080963974449463350) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134156258156708) (lf 90163174998024) (lf 134156258156708) (lf 134156258156708)) (node (lf 3260741) (lf 9003074048749571244070) (lf 3260741) (lf 3260741))) (node (node (lf 12013707411) (lf 8265123208911926280208) (lf 12013707411) (lf 12013707411)) (node (lf 12027736546106338197510) (lf 134155384815624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856913457) (lf 6567779557548658819084) (lf 62129856913457) (lf 62129856913457)) (node (lf 3416479) (lf 97861233049650) (lf 3416479) (lf 3416479))) (node (node (lf 14832279693) (lf 954855485616783400) (lf 14832279693) (lf 14832279693)) (node (lf 46734814781461) (lf 1062972118612672548) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756607080) (lf 7748371182666264117268) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 92369915953192) (lf 9003074078436385194076) (lf 92369915953192) (lf 92369915953192))) (node (node (lf 57727649128485) (lf 8321974316) (lf 57727649128485) (lf 57727649128485)) (node (lf 68725718605909) (lf 129757338239044) (lf 68725718605909) (lf 68725718605909)) (node (lf 3350935) (lf 765702099828031524) (lf 3350935) (lf 3350935)) (lf 1008906383028650038))) (node (node (node (lf 13624270987) (lf 7822176171160722800656) (lf 13624270987) (lf 13624270987)) (node (lf 169332575600660) (lf 9150593980134220103758) (lf 169332575600660) (lf 169332575600660)) (node (lf 13282196226605860044840) (lf 101166478606344) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195219) (lf 101166479114282) (lf 3195219) (lf 3195219))) (node (node (lf 10268876933) (lf 783709901133545496) (lf 10268876933) (lf 10268876933)) (node (lf 7315480645) (lf 909804096918732812) (lf 7315480645) (lf 7315480645)) (node (lf 8255332435) (lf 765688907030675468) (lf 8255332435) (lf 8255332435)) (node (lf 756683904920084496) (lf 120958627840068) (lf 756683904920084496) (lf 756683904920084496))) (node (node (lf 1269903) (lf 8855256902879259574312) (lf 1269903) (lf 1269903)) (node (lf 1098999269653364884) (lf 1004423674591936554) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250203) (lf 101165002260500) (lf 16846250203) (lf 16846250203)) (lf 107214061027372)) (node (node (lf 90068884532266470469812234) (lf 1080987063388209196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843423) (lf 122609103339594) (lf 1843423) (lf 1843423)) (node (lf 3244315) (lf 90166933192740) (lf 3244315) (lf 3244315)) (lf 131952334995514)))) (node (node (node (node (lf 1597587) (lf 1080980471888609364) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 7896161322331974303790) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990885) (lf 134148204068959) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 8117477209723059650596) (lf 3440943) (lf 3440943))) (node (node (lf 5301985295) (lf 7600842263873569800208) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297257) (lf 1117015861212676192) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389533805) (lf 129754720993288) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 12348604464) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 8264961083723387158552) (lf 1253401) (lf 1253401)) (node (lf 1843345) (lf 122607895740436) (lf 1843345) (lf 1843345)) (node (lf 8389566549) (lf 909828289194442764) (lf 8389566549) (lf 8389566549)) (node (lf 1080971122617221136) (lf 111057654333508) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 88255274378863047984037892) (lf 9150593959243499175976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843353) (lf 122607492448306) (lf 1843353) (lf 1843353)) (node (lf 2105595) (lf 101165002719252) (lf 2105595) (lf 2105595)) (lf 136350381572140))) (node (node (node (lf 90169886736517) (lf 1117015863829921888) (lf 90169886736517) (lf 90169886736517)) (node (lf 62125695688749) (lf 1116992771199549494) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852597349) (lf 747678904554258440) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 1062940778772693030) (lf 3506487) (lf 3506487))) (node (node (lf 10035244966473436872716) (lf 981863889644240912) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 581699) (lf 6375915528) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 1099008059235991560) (lf 16175194347) (lf 16175194347)) (node (lf 3539313) (lf 1098989367538040880) (lf 3539313) (lf 3539313))) (node (node (lf 6107389979) (lf 8265123213309972791320) (lf 6107389979) (lf 6107389979)) (node (lf 133605361377491) (lf 1004400584444756004) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 9002920912068589207564) (lf 16712130743) (lf 16712130743)) (node (lf 1008913529116033048) (lf 9002956974950468698186) (lf 1008913529116033048) (lf 1008913529116033048))) (node (node (lf 8486322024707362447522) (lf 927841584031383596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410684874907) (lf 134155385372788) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 8707854076080038838292) (lf 8657969249) (lf 8657969249)) (lf 1008913530592428078))) (node (node (node (lf 9740061028098481635332) (lf 7822104113566684741648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7717969971) (lf 1117009263874179130) (lf 7717969971) (lf 7717969971)) (node (lf 7047274567) (lf 909817289648668680) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 990885382684278826) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 9150593946049359642640) (lf 12013756563) (lf 12013756563)) (node (lf 7181295691) (lf 1004392886252634124) (lf 7181295691) (lf 7181295691)) (node (lf 70926084153393) (lf 7453223273088327909388) (lf 70926084153393) (lf 70926084153393)) (node (lf 3359103) (lf 1098976173398474802) (lf 3359103) (lf 3359103))) (node (node (lf 270363) (lf 1080956277062205480) (lf 270363) (lf 270363)) (node (lf 64327672045589) (lf 122606687125542) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 9002749779680795328532) (lf 17249018101) (lf 17249018101)) (lf 963862690173468712)) (node (node (lf 101166412513444) (lf 1117005965339246636) (lf 101166412513444) (lf 101166412513444)) (node (lf 8389402717) (lf 115455096930374) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7453250307880231714852) (lf 3211529) (lf 3211529)) (lf 1116992774085738550))) (node (node (node (lf 1155085) (lf 8855193839290336739344) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 8265123246295321624660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315742795) (lf 97859890708488) (lf 7315742795) (lf 7315742795)) (node (lf 3359063) (lf 1062942977796112426) (lf 3359063) (lf 3359063))) (node (node (lf 1237015) (lf 954846689523761176) (lf 1237015) (lf 1237015)) (node (lf 7315480589) (lf 990868890211549196) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 8707628891700623392780) (lf 16443662547) (lf 16443662547)) (node (lf 79167790276624) (lf 129754720993350) (lf 79167790276624) (lf 79167790276624))) (node (node (lf 1826959) (lf 1116985074618155048) (lf 1826959) (lf 1826959)) (node (lf 12618104422856248573974) (lf 122607492284464) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619436) (lf 990873288056373268) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 13086703660)) (node (node (lf 1053937981793255562) (lf 131949717749804) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843297) (lf 1099000918181838922) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 801730898189238308) (lf 3522847) (lf 3522847)) (lf 10939760698))))))
set_option maxRecDepth 524288 in
private def p27578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b6327862c8c13193c30445e38c9e178a001c6930005179634985e48cf71a4c33d46b98d761ae2337c6bb0cdd188635d86208c331aec30c467d8d9219f2319c6c90c651a0e36486828d831b5c36a468b8dae1a2a322c6d70c8918c636b86308d471b8435145d58dc21752344c6e10d1119fe370867e8cd71b8433546438dc2190a31cc6e10c71050636081408cd31b0433446298d8218a2313c6d10c4d17fe36785fe8b971b3c2e546758d9e19d22cec6e70b391b7e375859c8d531b8c2ce46a78dd21672352c6e50b391a8e36f859c88331a9420c45ff8d4610622fec6a9083117ee353841882e717f40b945f98bfe05ca2fbc5fb02e517562fc8172828317dc0a040038baa000a2e8c5d10005172e2e58002855b0ac415642af85620aba1bec3f306f90dfe1f9837e861b0fd4186433585860cd280bc3ef080910061f7840088070fbc2014ff1832e3fc27e3c1931f8d40560c3840683ef120c0fb4fa3858a3e8a7d2c2c51f493ea62858fa89f370b147cd4f8183323e027cac2b11f293e7e1628f9e9f230afc7c84f9987f23e62356c03d0d5906860c981a08347064c0d1431387fa0c4a0fcc19703f107ee0cb81fa87870fe41e142f3858a0bca176c2c505d90bae16282ea86870b1c1a141c3832a070a0dfc195037d07160ca81c483fb065c0fe4f6780ea3d9a130c19904c10d2e163834a868b0b1c1a241bd832a06f21c3c3fb070d09a60cc826884c7066413142678332099a0ffc19703fd0bbe16282ee85e30b141784349858e0d221e5c3f907950f1e1fc83c6878b0fe41e243c987f20f227f7c4531f4d3fa61638fe89fb3065c7ec4437886e3fba132c19904c9404e09390118d3217ce36485f2a01f3f846b1500d829e0602805c03505993ef67de82cca013109c29246858d3e1a1231ec6c90c79401e02581809c9f13142774d639ac6393a802c5b1045e0602801c0ab01520082166c2bd0599391e214801503810d1e16383469ac7400c6b183611c8d400e1ac83551ac13c961ac8f24a0030d841ac8f269fff052c05081809ffb16f41f983b106521a2434586e10dae1a54340840502c20df21d8c13f0ae60ca41d84fe39fc638446a983531c2510261f784089ff7130425f8438851f043c147454d87de16f4202854d1ff31a64363c6c90d8d34fe17b83051a7d3fde6e08f2f06ae3d3a1a3c50b068d393e6b38e4f06ae39327facb39181a0d5c5ed4ff39d6a36141ab8ec4868f038c1a34ff1858a125421c4fef885200540e14fed8902019420c81f50d52185e327861682fb05f409a4feb87f60fdc1d14fe987f20fec1a14fe788ce11942d84fe5858e03641a34fe39fc6355c1a78d589fc70d741ab8e249fc30b1c1a34fdf88be011c23a805f1fbb1abc2f0c6930bc13f6e04b82269fb3125403e81fc9faf16d428b8580834f064c22a81a69fab110423a4fd3831e01940f84d43899a132421c4d398b920ae2694cd291a7234b417b8d429a7334a469c82f51a613f4622082cc9f9f064c0ee8293038934e617d8d299a7a34e41808d2899db076c0e78cec9f9b31cc64581d1197538e671c81d31d613f2e17e82f91e5907de0c7806b03ed3f160c98fc48cb31a4c32c4fc988aa14927e3c03b03413f1601d81a69f87158c1ba85269f8311442924fbf86e2149a7dec65b0bdb193c2f64cb3996632e41aa8ca69f773eec1af835319693eee659835919713ee621284270af13ede20e841f0af13ed625d82b5048a025c1124fb38daa1b5c35a4fb189761284272440787de16fc2034faf80d607d27d6c4a3093e27ea7d5cfab089a112479a4fab9c2e111470c4fa981c60d2a13fc2b304fd177e2ef86549f4f00ec0d24fa580e60bb27d1c147028a0bb27d0c3fb023200840a181808c371b8430d41a5832606920e0c19503813e7e03982ee9f3b170c14e82b89f3701cc1784f998aea0cec1e3469d8d3e1a727cbc03901aa00827cac573027e0ab2132c50b01c609927c9c0a5018d3e46231804905b13e3e0cf8f8d80ba180c2efc6d10bbd3e2e32986ab059a146c23a4f8983b2067a7c3c5cd0ca53e160eb8201033d3e0e0a881809f0314241334f7f820e14d409585551efb17d434f86ca9ef7131411b4f798566041429b82810aaa18e437086c29eef3ddc107820d18713dde614821118c93dd6162849500fa0bba06ac0d501a60602356c19303ba0682305c6ad0c153dce1fe84cf06253d8e0cc8f628ccb04640c0461188aa3cca2ebc5d70c21197634986648b9b173432e4e7b8cba1ab636786aa8c271b3c309467985f63aba088c111030111fe240847f1cf5174e2e986788b9f173c356465f8b9e197a7b8c4531e613dbe367860a9edb064c0d340c3818617a634d84b18d7617a208cc11502320082256c4b1083a12b2731c117022600822edc10d021600820b7c16f02d215bc15785830bb3190c37086d28a5b12ec2df83f1012e061c20386950d36176c2ec86890bd21ae41d980bf05fe1392293c52d083e149a679cf6b19e6084c7314f6b841e08341008cfe9ed333546fc820b1bad3d9e0ca822903f13d967198dfb0422339a7b1c0d70a0209927b0cf611dee0be47804f6185fa0c0c7794f5f9ebe3c0c1828ef29ebf0bfc17c8efa833f062c0cf4f5d8b4a3d6e025804d0301309e7ad8c27004a00a46604c279eb630f40178c269eb7009c01680331851) (q (ReplayFast.packedGroup 6 0x3f2878c41f0012069284ec4bb213943be158856f0d4543b60cb8195046543ae2e3902ca1d3170427745058a12141213ec53704ba09f22c1c56f0b0514b6122852ca1cf3fe42ab504d813e4132872c5a10b5613ba84ac1870132425420450e3830a40468088126a11316e484450e18142028c01050df8b720f4c80b4f5d8b463d7411b505d830e417286ec53d02120a0286dc2a3219d4366083853506f9435e31e8646a1ab191435450d39d9a32ec0ea8e2ea1a3113c16650cf8b860ae2866d0cd219e38240ea8ea2a19f076c0ec8deca19b320464e81d718b5432e34c869b0d8e1ae42aa859709c142fe20490c70c821a827cbc071032e3e5a7d6d0bf1f5a27da864c9c9218f041429b8280a18b431410982111bed4316687820f19c533668628d05041e3362862c213042237b2861cd25041a382a860ce2f1d9a08346a350bf9f5a129454e50bd8a6a42d4365869d0d0a10240b0837ca177046c1c35011a022102285cc56d1fa142de0c2812aa16b14d42a850b3820a041c4e150b1820a4292857cd290d763c741828f4281c3038406e8180a15b15bc81350ab820e4292854c49f12c5429e251849f140142962de903d830a40f2851c2990b8942862df84a10ada0f4c2c15071821241c283bc07120df122c0ff45e98bd202fa81dc1090a7a05cc31f827ea06b02ac0dc82368dd3061c81a80c08b0b1ba42c24f99808a06c252fc4cf20ed291e118817b052d1ba624f8f990dd20f341ef83e107b212b4837903b010a34440aa8d83148e0e5452f4a47895a42841ca8527148e3b4412e82711d3237e4131841f1f89428669c82991f8e37e40ce8395131941be24f84ad13f2299c1928a95010a13a40a38d11146a3ff47ec807107923e5624981fc8dd3127c37484ad1d92056c688808513f20fa42938f9513c93e6624f824b1f320f7c1f089f920770e544f24f99849616dc7cc8d3913aa422c2b782990542160c4e589090db20974082863d04fe14f41c789ea9f33092c4ea89f90ade40ea7cac51f1da116162c283df07c22a6c1ca8a848b0b12b44fe84a5010a1614688815b1d91161653490a11a7212b44fe84a5010a41bc52a825d0b9215bc12389a3205a252408290a30b0616142c5851f04fe2a1431d83e90c8a3b9c7ca8f99152d428e36c863d04fe14f41c78a90a0df27f414c829b13462524123906f02b63442850ca690ade2a6c0c3902713f9427e0b382aea13b0914272509b84da323284cc2671f02142c1e350978b4e3e041495095861619be337869aa12709747ca509187ba061484450878212421a847c2750c6217c2846c0d704c1422e126824b12c1422680b8fcb9f961602843c3f3056214f412e908584fe420e32086dea103026404b8a1c82df07a40b74fd18b723f4283fc237036a06e4153507da00608da83dc2c7058a0f1283ccdeb0d9e3a6283bc0ad046d41d62808fc0a0e705ac06050718a7a09fa837c9fd134601641238c868ce717e43394a638ade15b4531506985320ae42d085a320d141b6250824b0dd316e480a903b0d36164c374506b8b9e1062834c1b3046e05ec14a4f9984c6098406f8f989ffb02b47fe506780061852832c5cf0ca9418e7e59016a0c311540d1505f8d061a6282ec099017d40de81b82cca0b702642f550598cfe1a542044fa1811a3e820a1c143028a008282bc1a903c5415620490110259414e6868d0705ea342a828c2f91d6515062a085b0a09f0b74826c4bd0615141628285b0a09712f41125049807a3db2823c5cf0c054116822830305fa3aaa822ceaf05f23aea821c48b03f504461fd8110a08303dc0798020a07f07a4157503d88124044095503b8b7e3f3c80a5039846208dc26481fca06f182432d50358bd210227dac24b012e07a405f8fb50bcf186c2f35033818e40c60bd8134876715cc16e83b2a05f027c186502d85420ae2815c53d02120dfa80fc4b9203d40a609f83b2a04f16e41ef84a51fa140760af82ae8d9f114c0d1458d828e0f22274c56f0d9e12ec0f486b30c36190c80e822482df15bc2c1816f0da6186c11244e389d2163427150258d3a1022811c0a5046940860528ffea03f0264185501d82d20aba80dc4af1c9d406634e86bc9fff131411a4ffd899e08d2113c4bd044d3fb62e986569fb71b043544fd1a02e3f3e2c18fcb8d821a5a7d8c1d31bed3ebe32c85fa8c2f185c2fe4f8b9d4a3a741828d049f0b1a8c34a40c3830e021406190168d7f000c2fd45eb817e13942f586be9cc30d546bc46eb9a1e3b341058e608dd31ae427246e7898a08ca372c64305591b8e071850b04cd1b862258f8a8daf063c7f646d59f9e0702296c3d10a591b4629a8ffc880b16f420246cf8b6e3ec2364c3f91ffd0ec61f883b08d770bfc7e5469f80563f42349c2b51fb51a3e2418fae8b8b171415c465188863e12112c2b5044907ce0c781f283eb063c0fa42e785820b9a169c2bf05a50b6615f82d885030acc14041b1831a06c20d7c18d035d089e15a822684430ad4110427d856609f213dc2b304f50aae15882aa84470ad411141f1831e07c2199c2c306650b5615f82d485af0afc16b432f85860cba19bc2c3066d0cc6161833087670fc41d9430b87ea0c2a2fcc6510bf11936328864c8c83194432046378ca218da2f5c6510bd505ce34f81728ce31a7c338464f8d3e1a3a2fac69f0be9) (ReplayFast.packedGroup 6 0x442459b8b1518412c661418262962b110c5918037165219542e7865b0c1211446088b150ca22c62594c3f9220a46ec5944c21967230841fc808915b6442459b910516520b0404e8c091626110c0c59199164600dc8db841d083e46f4166865322f617fa8dec34d06aa3fa459551b7962600dc59c8c2107f244145948443236e46ee16682f5069a45bc59751b787f2441459482c10886062c8cc86530caa17fc2e78483162a304622191990916304488e84aaa2f7120c58a917980e207f2884c08915b60fe41fe910905ee2c8a179c3f907fa01cc17951099f4a2ca2604c1a71812442487d8b36a213069c59181a707fa30241fc8fa505ee2ca2610c3fb07f213cc27a8b2b21ea2c720d3c1a702ae30260d3808902b22b6a574cae915e12a660c7843d2211069e8bd8c210112069c87c8a9902aa2c3a54cc9f50af6055458549f582aa2c020d3d17b184216bc2d284ef013a069c5c089f509b62ef24facbb907ee0fe454c83d11539069e01e81a70b5e05fc3569049034208dc21d841d083e071c8bc89f5182a2e4c60c8b67179e2b2c60184db008a0d544ff8a3b047a177a4fac17f0b5e08dc1fb83f907fa0bac8db89f518120f447d64c0997f60e9460449f593ea2a6411f8a30a36f2e2c17d8b94a2f7308404483f907fa2b6c59b8b2f1f4a0bec5944c21811245dc87d8ada8bcb0d9c8ba4089984245cc04485e5060a2c8a1b5c36b22e91796044917b0bc9464628d8a868113308459b808916ae0fe41fe82eb083a41225bdc21904a50226610809d236e022459b91b916f6464460451b988be2faa5bdcb7b0886062c1fc83fd237211ec1754b7b892a2dec01786011f122b4a8dcc2c30bfe13e42798ba517a63092044c089060a2e125bdc213040e2dea8dbd173184102266109173011230822f2c305060e2f3a044c5af0b4a13bc04e91ad0c0e1794106802f07ee0fe41fe82ed00c202248dac0b1064946b60178443041a075c0cf4c21a35a056461051b388c201140e981ae9f13110c7c451b1891607f21b6c36d22d946be22f8b48a35b2ca417c8b22a333117c5934c2198420c0c8cc51ab88be2f728d4c1db171d19ce339830aa34f001c0fe51a58882076423a50ff81321ba231ad0ff0c69466617e8bc6a32b117c5e1517987f60fe48bc518fa332300a8c1c3f707fa177c239913f8162134c1924c2198422fd280cc45f17c9308617c8bce983b40642724c1183ae2c625fbc3a5227d2f4e2808b5581ae099a599c45122b5027604e918f06e24652582c04908c60b5a04ecc2117a6460c04e8bf7183a0bd417c8c11160a055c5aa8b32a34706142de901723433fe42aa519f86e60faa8cec107030a16e48cdd013202d46661b4916ca32f10740fe51278836449a5aac27116a9463e8c7916f18214656608918fa31e2fdc17a8bd2a3270dc48b7519187f60fe41fe82ed05d6005c216834aa31f0fe41fe918f1f4a2c1224ac3f907fa01f424a82f2a31f463c8b98c1ca31f0c145e9518d819e3ef67de80f0813b460c17b8bf68137026c04e85caa3171b1c2aa518988aa3f128c3c3fb07f243d28c2c9470a2e25125aad0fb16a9412e04f904aa3070fe41fe8fa522e62c141828c1ca3034064273517f8ae64354849517d8d3a18e414081610811416e32d85e320b644528bcc0d906952ba65748b04a2db0fec1fc916ca2eb13fc7f4516d81b20d1287ac2c71f512ba657481c70d9e2b7c0eb8ae495d345e4220917522e6194c32d865522da3dbc33a85e30b9e2c0487a917b0a922bb456d8ae9161e45f41388adea2fb114c0d181dd15ca2aa45708461008a44f6239913d00b92ba61fc83fd1f823efc293842d09fe1404580834d15fa2ba489f83a505d62be282dc6550b9e196c2f186530b9a117c8a6804708e6017425c824b0306416a8bdc37322dd45e601b803515be2b6c8bbc453209145d68b9916d160245bc1a68373059a00d456d517387f20ff48b8c48905d545be1fb83f907d543d687a8af4a2db0bd41818af8a0a716e42c35045a08a414a8b5c3df0aa23fe480b5169854a0ae28b3c1950326077a8b2c3ef07ba145420291639ff21542885c1db2215458602481aea10b14dc842515f838631ca621cc4304da09bc61e4c43988609c462c515d891212ba8adc48b095d456624482eea2af12541785155826206028a9c14707d545461f5914f828e0f2a8a6c45f008e0b5a8a5c283038545262308f988baf175c2fe5147850609a285dc5452175451601780291865094e0d782530c1b18a43065143802e023a8a0c5631f7d44fe06884f9066944f612281aea277158c29451398ac6149a89bc41d085a148a89ac3a50669195e32b82cca267003c0475131808a177a897c213033d44b622f8472a25713fc7f05037806e40dc0cf45df80560b342ef805ca25319742fd41f78906185c0fb5127884a12ba892c425094d448e21684a6a243041c85a911f9efa049a88ec4d308e5446e2448f9ea23311442915117872a0c9288ac04700bd444e2168524a223001400880fca21f098c130842700220712886c24b0bd5442e26d8472a0d741ac23a5047a08e11ca884c4810bfd4096812863e8a5b04fc2b9852ca20f003c0e2510589123e6a881c45f05a544061da8f9aa1ff17d409350fd8912129a87dc4531f8943e601e81a6a1ef117c02382d8a1eb117c7ea50f381b2))) (q (q (ReplayFast.packedGroup 6 0x2f5c2288081168e09ac5d68b9d0ac603c628085248127019c0408b4700aa2af40498b848103019c1a2845b1759019e1a28067038e02040788b1515b6418426c8b3d03b62ac2078c5011631020620b806781e211040be803701022bb40448067059a196c30491ad170102060be803701e211042b18b1515b6019c166865b0c1209ac0408aa9225e2ad483a8ad2810305f401b844100c62c5456d8067059a196c30480550caa173c239819f0ca60bcc067818b01e20afc02385df0b96092c0408ae482fb03c4031844102fa2b7c6048067006a2aa4166865b0caa178c2e7836e82fb018c044806706f62ae402a8441011200b416686550b9e11d423985bb0a92194c2e680e70a1e011c8a6817d05b2177c25c8feb216a02641b886cb177219c417e830a86f7018c02a8441011200b403382cd0caa173c23a84730b76196c2f186530cea173417980cf0a1e0fb41d58aa31562011c8a6911505b2177c25c812102460dec85a80990d861b342fc86a3075a13dc19a43ab88b60d121b7c05508ea15240738179222a047c7f5837102b90bce078806308821794287805515fa02240168067059a194c32d86550b9a178c2e782f308ea11cc2dd8ac7008e445416c90d9216a19fc36142f38bca46a456340f180c603c4179803500ce17941b78ac708820b3432a85cf00aa011c0ed918286df17945c742f386de2b6a078c0f105e62b6c59b8b1517790bce17980f108ba152c1d58b568a970bcc2a585ad23262d4a2d6c3f9220a0bd45a5454b81e20bcc608845d806a110403382cd0caa173c03f805508ea11cc2a484d308ba018c02a8441006a019c16686550b9e11d423985bb0cb618245ab819f20b62b4a22ec45122463f021d5c1d717290bce078834500760bcc87d8bbc85e7115417940f1868a0eac078845500760bce0ee81a481e30eac58a8adb006a018c2208067059a19542e7865b0bda194c33a80cf0ac60d1415f80551f7e03c408f845d08e6071c153828309b22d4c59f8bf7032213e45a585ff08f60bca26cc1d704d62dfa22ec4db06022e4a1d5c3ab082f2e040ed8ab88757110402a83ab1812019c22e43ab80c6110402a841707562b6c22ec035059a19542e7847309b62e021d5c45d06020eaa22ec3750882015401b82cd0cb619542f186090b9e067c23a820f0a923fac08f91151565105e033834f15b605645dc43ab82b22d4a1a2c34501122b6c0aa8ae0868b2d7c1a283f707f20ff41f5841716cd0d160338b5f068a110416686550b9e015422e8b6706e22db41d58b6b04e22cec36781c7223a12b21d5c3ab16ca019c5af834508820b34329845d16ce0dc45b684f309b20bdc5b144d980c60afc02a849522e62d6c54c8b6a88bb2d7c1fc83fd082f0bd45b191731f4a2dac1838ae087570fec1fc82c71f522d7420b91750755105e1fd83f9058e3ea45ae8367075709bc5b64345806a00dc6048b3a80cf018c033834501de0eac1a6917506ba0d5c601914117690eae1a691750066110c5e58abd06a607647ef8bcf0a923efa1a2c067068a09c45ed434580ce039c1fd83f906c23fd41638fa90755019e20b845d00ce2d1c1b08b5880cf0d3407383fb07f2019c26c83611fea0d145b644d9869a0fec1fc8b5f17960d160ee834521e23fa2033c34d01ce019a22ec417069a45d45a78b65176a116e22a81dd0345105e1ab835306b22f6c5e791411759105622a913a88272d641d5c26b17510e9e32e860680cf16941fb83fb0b5a05f42b383a280c7018c2208bc280c72f0c15e83a7069a2b0434f86550b9e018c5a4805516c2019c5d843a780c62d2460483a7236e2f0a1d3cbc3057a2b0434f86550b9e01541fb83fb074e0e8c2a48fd503b62e1a1d3c2bd15821a7c32a85cf16c2018c5a48c0901ce01540be806783ba1b3c033406380c62fb45c38ac100aa024c5f58271166d024e01484432216083c35886091f11018e0318adb162a2ec2031c06317c2024c1ab8bc28127024c1358b9e81272b045d8856300c62f84161844300aa14045e1869f0caa173c7e08067970e442c5f5406380c617945f6406387f60fe41638fa904da2e7a02ac45f1582117c02a808915b6055457a405588be019c5f691950056103c1b0826f059a196c2f68b9f230e2f8402a80cf01e1015622f806717da09bc5cf918717c24654015840f06c20b343298675082603a419a812308be46540338bed06c209c48d780e900c62a9409083ed08ba104c015840f059a194c33a826f173e461c5f0833306fe1a1c2fc86830caa173c22d8415082e04f41d583ad0b9646ac352917300aa152c8dc84d908f1018e015840f059a194c22f8415082e010c2e5809300c6177c57a81c71f8d019e8dd845f232a00ac552845d081e104c20a841707da2c548cc918d069a0dc41b382cd20322f8432980cf0cea0ccc19a83a5074e46ac24a8fbd024604841bf86870bf2010c2e5806716e53ef622f918d06ce2f841a691bb162a466406791950056103c7de518d88be46ec58a91990ac64654015840f07ee0fec8ba83a317c2047c1ab918ca377117c5d851b786c20d5c5f6917517c145ee11b9076a2db3dbc2ee5109885a107c2574c2180e207fa1b7c36f176a2c562b18b149823075c0ec8ab2966f2b6c044815515d12ca62f18666962b04cc1ba8fea86df0dbc8b64adb9812022404e8adb1626) (ReplayFast.packedGroup 6 0x19c420481f30e061bfc443824f111604147bc8625024e01147b7802701d206bc04d8463061907ce8dd86cb0bea1b0c028805703e6271c1ca838f1382270c60fc51b08fb03bc89041f38c72115420e843b056614dc0828f79024e2b940c680ef01d209bc12e8611183e0af416686a30ca611f430985cb03e601840fe8e8ca37715542ab85350a6e146c4e1838b1381460e1828c36a26301c41184e558162115421d8611226239528afc0ef024d43c620480ef2025430622a8f8903423f1c0028009218244bc8788cbd0a2e42e2878c41f08aa3f1c0d0800921e244bc4368243110a133c8af851b222e22328afc4550c220c146a450f1816e099c66650c1883e44bc6b2829d1c8709a468a8c93197a09bc6264d65a116225a68ac41f0836070c1348ccd016e21b40e790c11aca09bc7214ccd9a9233341378d1484a7094c8b250c9835206cc8644d67a05a241a61fc38b13d1094e4f684db08aa10ec61f81c703ba0a8c150829913fa241c87880b1225e096431686b104a646f463a846108e5094e26d82590c5a1ac43158659237a136c20e843b04a61a7c239830101de118472881571acd43c626d89071392041429b90f0a27b09744e950f189b6225448381831dd746f477585b513fd3bae2a886cb0d3a17d4204812713ee03bc6e1c39513c502f605e82ff0615094e7268461008a094c10b821918423a02635c39d13ed30fe26d84551f12257c0d08fc703a2076c0028009187e0a744fe912f112a09044db84cf18d6146c88b89e298d730ec1828cac987f107c20d81c304d230fc63a826f18d527b64f68f0b1dd644bc775913d19760774729804508aa3d647b880b1038e10ec0aa90f11b853bae89e8cbb03ba394c02281c708aa3d647b8841f08763bac6a380b70546225c28d85de9dd73d6414c81551b86098c1378eeaa27b11547ac841b1f1206847e38dc3000a351c65d80b7225e21b40e7826f1ca6452c77549ed93da44f422a85ab0b46159c4fe91bd1e1d44be897914582f6031a89ec9ed22793f767ee805ca27b457c4fe91830836115489e81dd228a46f48dd514588aa107420d84d1042e46f48a25183a2be27f40ad9183237b145c4ff513d9f12257c0d081d103b6001465f8c73227a313a8afc41b05460a744af81a103a2076c002915e93db27b48b251a9899e0c928b2c5a3057127b620e841b13da46a48b251bb861e40628dcc897236f09144dc51af87d20c928b2d16505320a8c0ee8455083a106c8d691af09a20c3c80c85171376091444c51af88aa46b420f8217228a145c44c89cd04c6275c12e8c95016e345a8d6ca010b0a225a4f6d16505420a8c4f6916503ba46ae20e841b209e10748ccd179212146564f3851713c927b60aa815b230627b48cc889893db11548c191951216280428d89e706ee0e541c5832713f6062c4f651a99f26413a8ccc517112d465628b8584a307115420e8f351eae0bd47ef8f48a2db03841a54f4387b20b747a1516588363f1c0d0800522ca07048b4916ca2cb459422a8fc71f2646348c190b8a31b09342388896a307258443685171a9602dc65f5165883611547e381a1000a0a740e1916922da3e4c8b290b8a2db107420d84d1129e091443680a7018d459610b9165228945a60ed8fcca2cb147c8a4c39912ad451679a8e571a9632fc0e880b7200d44f6137914b192944d608d81b3052944be20e841b2076031c2d680a509a1448e29b8554a23b447470982fb1c1d447617b83011c3d442e06785caa20b3fe420450f186c2177a860ce55039e32f285cc963049a2262848c0a5046141fe83f8e0f05fe336a83fc30505ee337a83ac071011d416631c8f16a0ab147c28d8a00a09f0c64268503b82ee031a7d4c3191f51406679a8f4905f2352a803c02b008a46cc8b6805c9fd702dc4364fe992be12944d24fdf861e3e7a7eac10720793ef610b822b0d1e379a7d4c21709a1304620e841b18213e2601e81a09ebb1a8c78bc6c30aa1362e02286530cb619547b785e30b9e44f2608c22b0382003c0ff4beb845607ea370c2bd0dc107de16081f697c30fcc81d4bb5830a41525d8c0ab20fd1b5e10586d6973f16d48b24b95887a442a5c7c3d321712e1e86290c0970316e48484b5b96ba2d6a26cc18709b12df6017912e81270d4c0494b738882402a5b5c0ab1eb92da604f904e876704fc1d9440587de101258ac20b16292d962e382b896c700a47c44b6183a645225afc03722891a7e15e869e8d1f063c34741a781ce069a1a2c34516d12d76120823d0e952d6e37c823b0e012d5e26d895e962b019457ec48103e92bd61da82f095a70f9c5694ae58a6e09fa570c07100da08d256fd0170cde0c32569c3391573051c1e34ab38b5616a42868ffa955305d40ae40a381460602552c35b06c236f2551caa304da09ac6d84aa39b1609c476f46878d0e3bb41388d8e8d0f09b41358dc48bdb3c5c78c857b1e2917a67f381c3021a401a2f2c50504cd16b61fe80a70301152e0c1818511bd09d612e827489ef131c21c44d9848a025c2f4901488bb12842db84e488b7026425c830c882f01ec1dd82f087db170c8b443ada066023404583ab8bb604d21bdc18721bd0dbe2de90b485e72ffc24a8b7c85b30774367418b8b7a061482c90d882fb09c41378b3e8127033c89a40818d8e1542033c06701262f5c59b80670126)) (q (ReplayFast.packedGroup 6 0x29d45458a4f153a041c8e0c535056601428dfc5bd0c6e10245248a5701031a6429a8517010146f629b851b2357458c20451a9830646a45408a4f15ba03bc0828634a35316f431b8409148a1a643198adca33346a44b751918a2e42d22e8c1850ba13fae28b9190955f021469445d18a6e2e7a129c17704a608c22c2c5851541014628b85b501320fd40c185510d961b0c2fa867102e643bc351812702560c2c06580690ada03ac0288141828217424b7c96f10fe08ec453496f847a091c4b748d590ce22dc31bc1850c6d1b3611e8a391416245c51981870c6f14dc08285bd233103a622a80570b462abc0ee8feb205a04848d5824b237a0e54125823f049203a42dd838f11aa21ac46785350a362b742a886370d9946f6251840b072a233447383e10a3e3d5a8ddc3e11ead46ae124823f049611548d488a901d222aa8ccc4090d3243062f9863d0d8e4302878c56f210d4306572812704de1542833c5dd00b93fae1518aae9bb3097457240e98942145c0748cbf1cae401c79a4aa59b562a946e24aaf8492092c7c48fc7155e44bc4408dd91c1716ec1cf8393073621f443c88770a360dbc85e86cb0d8a1a74318840106a609da6ecc88108aa214c6e9887715fb2bf41ca887c9ba703bc28d8dc509b6371a57ec5bb030a102434c86330d8e2b7443b838b10f242d428b888295bb03bc28d8276955f0e741cc83a1053a44bc438887d10ee214c08285bf0bd3061487841018b7e061408390f081d3128428b8f5880af03a402b810103ca43344af454d820a12cc2a68129216e03bc4fb89e313fe274c1c485b50ade421c4f4454d8a6e17bc31c913d04fd040e2da85170aa1040602b80e90b4604040e3902d05320a8c0f08907139227f40d490c70c7e1a74081831f13ee09562de813b830a1022081c9c9020a0acc20f841b0b5e22540c18103136e071404b804d0096060409b815102e62b7405b8aae820727241598217099e08ac12889dd04c618941fa80990c2605cc4e9825d0276381457e8dd88203107420d90c10202241c14d8103225e0c646e984d08207257c2d485af0b4622540818c63039e02dc6e8854d19c5040e2d485af0b4607440ed8c6518ba314c2f48151020504064af841d0836040426889b704820c6444a410192be27f421d8217020202c412a831f0c5627dc32c85bd030a102434c86330d8e115c28782770aae03bc07581db059a3172080c4cf13ba085c4af89fd0f2a1e64259889500b2318c0e88c531822315462e810100b627da081c305185104062de90a5212a2ed408081030d1e01ac01a906680af03a470580e900ad3ef6449824d12b938864ab81f7849a223202bc41d0836015c0e381e103ee02c4897831909a23f7c10b822b049e18943098f9109b637943478e209f233ef471141f780ae07841518299083e107421d841b235a3e4426881c51c860c3c002800f04c607fc04781f709b6388417f8ce283ef38bc7028de71c4611a40c8825f04ba07da7c8c057099e0a8c775c32500b70e54293845680af1074775821700ae0fb414d805b225e374e8cc86158b5216bc2d1854d82a217a202dc11f1aca016c30a84db18c637440e7886d12a202ec29b839b073e04cc4ab8e1512ba356c28d835d0a9918567178c651ba63e448b491b3008a183c2f0805f004e05546ae405b823e106c2d485af0b4630442f481c3008205447c884db18c6379467180b7004a2c5402d85e10c293e467178c6519ca46347f54eeb883a106c26883191d1b3bac121824d1109015e20e82171d1a015c7c89199225d015e21d8e2f18ca374c8b484612366011447481af0c1e02dc02b865919ca05546ae8e1701de0b32746c41d1d1a136c7c8912f1fbe388417b8e149f23127c85c4e8d842e10747178c6503b63e44058912f049e3f7c74686249f2338bc0ed886d016e33942d485af0b4616ac22b8563054e0a240a890048cbb23dc12188e88c1b183c32e8f90835f06bc306824ea3070a240e150c18ac6115a775c86d048a253a746ce230c263ef272ac855048a23da721c9a9048a221a705ce0b09b638226c7c5f50ce20c340b181269a2b009c62e425380f240e2074c5a304a603a415c8d8f13fa34540e381dd05420a647218907237a44bc22a8cbd1caa03bc0aa8dc49c87241c44a81831392041429b8eea9a2b11546c789fd1f12257c0d08fc7000a002489788951c86345402c829b120d390e8de8cbc9b1f115420f82a3053a3e240d08fc7000a00248978e4281d3168c07482b8999b215412688e893db3be41828d2281d327b412980e9218213760ee8121a35644ba074d0c1053211540748cbd1952107c8c1815504c631341378c9281d3430415182a1053246b426e80e910aa23e412280b50a6e23dc26788fd09661554365867106160484308c5171215048617b861081d343041518299235a071c26e8455083e03a409041f380c20bba090d1bb0d961b0c362869d0bea18e4318812104ee146c28b81f3017622620f9c409024e041c08289c3138e0e244e04121824207cc05b8887237e2b920f9c0e704c63332074c41f096605541318d8f01d2107461084dd08aa46ec36586c30d3a17d431c840903e6091444381051ef22b94093821904de3a320f9c1f3110903a66c784b3042e133c0744d8f8176048c4438d8f237f097444440e989ba46ec365869d0bea) (ReplayFast.packedGroup 6 0x7840f2822b03fe0a64883402f80ae048464b802f0336168c0f280b9205a0a641518907139227f418a863713ed02e602b8121192e00bc2d1843b033607940f081a9083a106c26882170366071c81682a3024902d60cf86050c520942059c11b052900be20e802f1ed62fac0cd81e0805f168c816802f099e066c0f281e105320a8c0d48e43237216ec29b84570a1e0c542a886cb0d861a7431c8281218e05842048904805f107420d84d1042e168c81681c7033610ec0f281e105320a8c115802f09b607d430086050c2618a458a8cfd090207ca017c41d0836134410b81a9083e10ec2d485af0b4612cc2d5802f033e180430286130c52093c8d68263016a02cc05b80b9159e2b446398c951fa61a3c1548cb105de01ec33990048177431c4df40b5845606a410b85a90b5e168c25985ab161230e45838cff1a2e02d405d868f1a7a0bbc030807b03e24014154867381fe19cc0b988fd137e18fc8634b15842e08ac1278b15016e31ea0fac19f16fa00a461b41f3962a1a3c0fa81f31a7539be1cf8324805f00a40178c389c1714542ab4125920e22544e489fd04a2060c86381050c4e18fc30185f5033e00a40198124992f048402b819b083607940f082990546382c64b81c49c1716bc025804d1f05325e0cd8e0a98e731f41158c72992714dc08280508dcb118c8b0452181be099a090c521024244ba36fc08b02a21b92090c521083a106c82785a30572048420d81510dbd31366b8826b1cdd310e0cd8c4318a209ac64b4c1199263132372c5a30572029436f90388c9b1a241d9463b893e16dc2b783df1fa2160c6df815f0da609ac372452180ae18ec32681c90a42083c7b5820d182233ba290c5a3057246ac3268e8d099e27741fa81d50392075c25989d313fe0ac42b78521120e0fb414d89fd139216d48c1452193a615bc44a81831efe27dc82d85b90a1e2e044f185211f8627f27bfd08f13fa145c2da8f7f13d20e244f180ef0259423e14e83971392278c082825d0a3e03bc8478124a35719341248e8d099e093444583f503aa07240eb841f0b4612cc44490b9057215bc2db91ab199a416c8dd8893237e0a748cc4c9384d6324a8dfc889110e098c12e8c92a377143c2db8185170222342908fc31ac946ae15883ed0536359444391838a6e439e841827c825b155c36585f5025304b40b081289f87439c2044f77a2422e1e1c789588c9b416c746841f083a168c15c864d12be083c7b5820d03fa005c1338d1704d63f0c667464d899e085c0cd864d041e3dac106824b170e34c46088cef200e3dda326c5a3057216a4259895512a642e41fa82b10ade16dc8c183ed0536149c3268960a30742e42d189530ade21b415c88e9230625748d4c56323330e5429351838306143c1ef9088a23b046c4ac463b8b460ae402b8e8d0c7607540e481d70836054463886df8b5216bc2d185ab00b6401231dc15520b61b7c4af820f0402143c20e89a522f225f46b8856f0c7609ac15589a30c8616d4845c6d30afd1b7e82d850f02aa107436f820f0402092c441917910e616dc6b8856f04d615fc2ec82aa8dbf416c74684cf12aa0fd4436850f0b5212cc0a8815b2172254c2db82b10ade158c8458527223a0a6c326c9510a6e421c36f89590c9a2b4c849895aa23b16dc267895510da333488e839512b944c6898827122f23a3a898d1791ae144760c185a90966425484482db07a60f244ad505b8336115a775cce512ad3a360748e8d12be225412089b69c4728e411e88e29c37220412589a29bcf136c6914d559a4e0844787405780ae4592672c24b049221da631c04d038518d631a8de698a738746aa826f1c012bf651d823d11c916162c288e294f701cc047496f9c2e339417c8e2281d325bc125823f049221ba02bc05701d2107420d904f083a133c7c98f9f08ae450441bd11d1c46385c17a8e2a8d9b314c0e88c6280b701348c1405781d2016c02b463b854a148447880ef1315137e6ad84db1ab9016e2d184df08ae158c57e81e10352016c471902d0532219c45b90c70c6e18ec46e8631072a2b74465405b95fa115c2b184df083a106c2d1902d0532016c26883150d99016e26f84570ac62bf40f084cf045629ec05d805b0532168c81685630a1e12cc2c28837128624842de8537235520de8d4838b106d2bf622b856309be2bf2705c4cf1dd52bf602d919889bf107420d85a3049608fc12484570ac62bf426f84d111520c548168299114a215c31b889a89bf078422b85631f7e10ec1158a7b237601fc0aa9131049238bc70b8e1b1c56357426f802b06ba416c5b94afd8ac63f0c4408e0b10a62bf443b80ef094635728ddcb8709b6379e6f3820319c944c626d82051bc9334e0549130955f262c12388ca8c1711848d9860b08e529ee632820518a918d6108820519a513766218c6681d303a420e841b063213447c984dd1f8d03a607491bf062a115402b840b073a0e7c1c783950c6a238c46588e51fd629ea31ac455083a015c2598585155e0a647f58635126e252c53dc4a5237518d60c191c30c6a29ec40e8a4514de206c8e08a868c6b2b740778634a387041c0828a48955f06847e3800705de2aba8dfc05701d246642d182a3237e2374471902d053223528dfc05701d2466415185a3064a133c81682990d9920ee28b91aa906f060c8df88371076)))) (q (q (q (ReplayFast.packedGroup 6 0x231485688e684b300bc18e825884bf447c2a84259835a171415a8251017a00bc26185a30966096442e886507ea16f442d886b057247642b782990da619043514259835a094405e802f0986168c15c829904b2232445a88e107ea14dc2da84a5230509660c28637115a42b445d41ad805e02f44d985c504a2071c26982590c5a225c261888b0dfe1c0c42a843b1a2e428c4438537035a1b0c0818898835b041431c866b218e2b9482681ad04be0b7c2fe4d178b46224c31b888714070a6415c489f8a6e43ba442c2990aa2190629b88588b8b094401784c50986227c1fa8857110a02f425986412146171444d82a3056622a429b889d1a2e22aa320c4c5114a19044d988a88c830614501425184a208f401780bd098a19047ed89b312313f6e128823d005e130c262864112220fd405e84b30dba2454851890d056614dc487891b1a2f15bc2da8517094a3f6a36ec4c5030e243c856891a8c83094411e80bd005e476c320831d098a26cc51a4641a3b6094411e802f017a13142d182b905320c745048a1323ba04145728641146e12942b786dd0b6a345a8eeca0904ba284a8edc18304a208f405e802f23b613148ee90db215a285a8eec4c5136628f28edc18304a208f405e802f140713142d182b9053218dc50190ad141d47662de84a50a2e0f7c2c34f7f8b7a102278bd0ef1e2d2b7e31c8f7e84a300bc05e825115be0c744825063802e00440574adf936624240c385bd11f6242c2b783df20c63f5a128c251056a00bc05e85a303060ae486d829915be476418e89f8a3b3130c259831d210b27ec809c5b513b627444e383f50ade0974082908495bf2b7c4ea8a01139615bc12e85b907be041480b86990d2a18f47bfc64304f608641554adf8c6e27344de851707be15bc84449b39efe0a8c22a81e4935b404c2014251817a071c01784c509a623dc12886250c5a184c35884c5038e107421d84eb1376131418e89b5098626b404c818309a616a425983df0b72405c56f8695225a19ac18582db05ba1a3c4d9858d03f6056c67e82ff1d15475608d8296817b00bc18e80bd098a4754123823b10ae22940c2889d215a22aa8eac4c523a647548ebc87d047a25b205ec02f063a130c26285a90966475c8e591cf030a471c2dc80bd1116221444483df0ade405c34a86970cd61b048268b690b020b6c448851f0b1a0f9c44640bd8b7206141208059135a26ac04c83df0ade405c7e886950d3619ac25880bca3af00bc262831d098616a4474894f12aa3e344ae895312c615bc2dc83df202e1a5434b866b0d8241345b4858105b6256c28f858d07ce255a8eac3ff23aa214c4398f8d2159475611e8187215a259a8e9c973047a220a8e8c96312a625444ae89590ade16e484351cf912609044da51cda0c6414a8e5c855048223da8e4c961112e09044dc51c7913209044dd48dd91ba26728bfc53722fd471648b823b11e1197632e8249047e23aa666cccd0492092c42951c18bfe17728dfc10906f93f6e7ed857ea377269412388e4a37318dc4e451ab8a6e0acc2598a65153a09742b785b52107420c572518389662304470856f21de145c845517f8ade43bc845512f830a16fc31b84090d2e22b445d86c1225d45f62df91ad22c3061431b84090d2e1b044de89cd225f145c2b7857e9dd70acc8bf49759f1a25d40778eea92eb3f4c2df84090d3217cc0938105020e25d2885c29903c9441e71189fca1ab168c2d5908f853a159a673cde90406339a46ec8dd048e27da82dc875049625527e9c87d049625727c6c185030621f270dcd650492386a551c1db03aa2a8a343c68715472a8c7c68e30805f12b40174c43808e43dc594cb2900b9137662184dc9bb33f4c11e8a0b1bb228527e9c8b7118637660828dd89f8715fc2c8855091c7268c12388e29f53080c66d4f8d84de09c47014f838a2e27ea7bfc5a30b560a8c2b34f7da3723d7e11f824b1151390e7218d73847e092c44d4d5b9ab6092c12289b49ab7229411f88929a7b18343724d178a2e15fa67fc5b907ba405a669d0d50555325e70a81d5195131ee1e483c302923f82639c5bd18a7061485f4c4d8b7e10225bec5bf08012a8e3438d5a87572a8c62941219ae608046af405785be0c2a017c05707560484017820f03360784100822b1ed606cc20f8b7c97d7094c0c04b7d84c60554626402f805e107420d904e962b334c81c4605808e15367ee912c8757048402b819b03ca15341d582a1120d0eae09080570336079415181210a9a27f402b819b03ca181414c83aa960f146c82c4acf8aa242d429b89c28c530f842c340bb88121a6434a863d0cd60c3405d89de8a9b015c0cd812103ca0a8c090802f063e015c0cd81e50a9a18a4339c2a1120918a60f2829903c206a42d185bf205a242447c853708ae143c2a886cb22fa1b0a2a6c057033604840f282a30c0a1534090802f00ae066c0f086050c5206a418f89f9138e16ec86385370c7e18e42fa86c3025209c42a8454d824200bc02b80b1038e107421d841b0b7e2ed4019854c8c53107420d81b3209d181602b802f024202c40e3841d0876106c014854d833e18143148fa9049d0eae2a689c88553037c0c041f59efa04aa0f9cf5f1a4a346c17b8d1e83e3442c3004125884610841d540b980522d8c0238f8c805f048402b819b192e00bc7b5841d0836) (ReplayFast.packedGroup 6 0x18442a74043830a42cc81e9011004e01740218047008a02ea2f4c5bf025a133c08090690b4640b42f483ef0b5212cc47e88f910aa240415981090a6e061c04c8409212a1a6434a82db0d061a8c2ea837d075e04dc19383cb120517a6096810120d218dc2df818508121a6436389c30a6a155426d9160825b0e4409685ab020242ac2d1902d121227e44e585bf071604142f489e4825b15242dd81010b5642ac2d1902d099e12cc583812d120a276c4e381050a6e26fc1c589e0937f146c07785511b1e1b2a096cb07020216ac85585a3205a071c267821709660e2c4df88fd11f223fc09686950cd6116c12786251ede44d24dfc1010b5600bc1c58b070b7642ac26784b3137e02940638fc5176a06a40f04bb5830a102434c85f30176314c0b5915f138126fe08085bb030a102434a866b160e16ac85584cf0c6e221c22d89be960f16ec08085ab21560de42d1902d038e085c69e8bb5120a271c1c58537218e2c1c4f04bb586f2085c08081c71a7a0e2c2dd85ab020242ac1bc85a3205a071c267821709664354058824f0c4a17347b78bb511fa23e447f91358a36153a5dacc53030a3dfc4e086990a3603bc363847d21ee2ed286ac5ab020242ac2d184c50b7640b486a88f911fe14dc096851b22c543562dd8c53030a27047bf851b0d321b1c23e84db22f942fe8488f93217301c481c47a38f3e1e8c21c47938f1e1e4c21c50ab853244d2551caa309b9162e29e81090b5216ac341863d0b153ef61cc89fc9c4314d40838185081240f434c81db2315382e2d182b9053602942d786159f2618541299154970f065c0ca90908cfb06147bf86990d0617cc29a810706fe429409382d1004e0172080c5570201162e1be9071064e096c2864557899a154e36f8f9284b311c428d847d0d961b1434e85f50c6204b448280ef15ba0754094412d989a2df40c283dd121504062628101025a0e7c7de412d8b460ae414d84c507da04b41cd8e20825b35942de8259112a04b44e442599aca09642de824d231a221c89186cb0d3a2df41ee90b884b316f44368951025b061c8de410182020e54080839d098a388408091e31aca0964096889500b2146c07781290be217d431886cb15ba075c23ec5570b16154a096c4c504b238848f18d65005e34e4705812d0b76093469c84c9099e16a42d5838f0cfa223c3658535020e1a141be8327065222442869141078e0f0c0a582ee825b35942dd918d23c6068c15382830a3603bc2fe812c84b335948f18b8710da060c4af85bb1c4242e428a847c820304041cc8101098a09647de4e0b898a1324266802f1c161c1412687970f36350a382c7050e0210e2705c74b0e9e350a12cc4c523c609640c28d651efe1a6436385bd071642ac33ec24d231a223c29a855484b313148f181851aca3dfc34a85bd07de12cc4b1838b12b214d48778952820313148f18fbd1c4209641c8867d020222544f489ff00b2041c37f4101849a0404447467d8b4619f44bac563057119f626290d512e9096626291e31f7a38840c284cf042e0e8c6b285bd1efe1a6436382590cfa0d8c4ff467da17246347054259830a3dfc34a866b0d3219f42de837912be416c436896308b60f7428a8d3d217e254485d832704b142ae44a89e900b242aa8f1cccd120d3ef67de89f692eb257c4ba88e89acb35944fe4e219c42278a8ebc5b923cd471e2b785150b01259e05781808b1316f428d91e28a9f16f429b85510d961b0c34e86710c7210240b18161061a1b9414040bd84ba14dc13980bd0c5e059c8f540bd84e618bc31886430d8a0ab42c4854e805f259c8e380bd005e13148eb824704760e7c19088a4a3af259c8e3802f098a475c05e51ed84ba334a845c56f21de129484551d7a1d60e7c19091d6a3d718e457251e98a6e3c5a8f3c3df0801259e8e380bd07da00bc87584c512ce0c848f2d1e5048e08ec45451e592e208f44404967805e471c05e89670476091c2de83ef0b460ae414d84c509660c84455889b23b214dc36990ef1139259e01791c7017a168c15c829b21d60c8426291d30b7a0fbc2598967047a21c48ec85370da643bc43949678b7a0fbc26284b312ca25cc8ec85370da643bc4b351e38aa21b2c34e83db0801477e28d8517131d473e8e7895ca38f471c01784c5017a43ac8ef51e18a3646528efc39f12ba0c848e751db87be447e2de8517223d47462d484b323a22b4c4ad51c7a38e0e6c05e51cd92a2254c29b856f21de1b4c7eb51c78b4602f415c829b07da00bc87584c51f860c848e48fdb215a45ae2de851b07ba447e20086990d2e1b1c36085510b223f5a856c88d0482255a7edd1c712c53f0e1f784b3135e26e44d4851b0b7a0acc29b85510d861a8c4d5856f13753dae03a81fe932b0e2c4ca4175879605d41c34dd1946e28f431b8a0e9a2f061408289ac98e3145c28f8a24913f227c36949b38ade0aaa445c4a50c520614813856f12fd161e1f0851f0b0d219628b8fc28e07145c32041c983ae072463846ff8b7240f22e2c6c10b8918a628b8628817b02f4190802e8c8316d41ef81850c6b42242c8916a8c5316d41ef8185239917f60ed81cf03aa37422e2c5b50a2a18a22a5cf6b0c690d8e0c28b9f0a2a16445c0425981de0d8a128c5510b2215f20d6c38f116102f60d6802f017a26cc1288259063a21a416fc54b11be)) (q (ReplayFast.packedGroup 6 0x12cc14c89cb020a28044ea85b90ade09748438adf13d61a54569837b13e517de02185f7239e459402189b5056a01a44fb84c3120a12cc14c90848bef459426585bd07de010c2d484b30bee050448588fb053215bc47c90870a6e24047758ad3120517de38185f68ce71ddc120874e8c4f2d743ba45f780863f6c14c86371399132e26587911211132e2d182b900d2010c25984cb13ee26d448291cf13f6130c15a82992025132e265885511fe242c47d818707ba15bc28d9088899716f43428299054a0d8c7ed42a5a15a26ba0a0d1cb11d101a60a083950282010c03485a305720a942d484b30996280c816867311f2242448588fb07de16fc29b856f1dd6421c4818ad31201132e02180690b460ae415284cb0cba0a6c3ca85370c4e145c2fb83ef0b760504259911f0aa20f4c36191d121de1e6a0a0c783008601a42d182b9054a12cc0a08a03205a19cc47c88ff1216242447d83ef0b7e0acc29b851b0ade3d720a0c5a3008601a415c82a50966197426581410bee189c14d85bb07de0f747e1824323990a9686d82a50cb901a6034839d008601a42d182b9053a436c3ca81050bee16fc0c2862704b2050424f83df171e3f448e8856f0f37090c4d546658b5e031c04681510116199212cc18501de0f748cd40698086134c0348259084e10b4827478582b23d5a12cc2590f070c7c034425984b2010c01785a909661e1429282630f0626e44fc89cb140227542df8185020a15bc12e908715be27ac34a8ad321be27ca3c1c043096616ec3c185bb0b521e660c284090c6e1a644e687990d8e145c569836f13851e664e689bd138a145c2b783d321111e564d4824312a11e1612c8043005e12cc29182630f0a1e464fc89e5140227543c6c51f0ade2e023c2c5bb0d0a1e0e4da89d1138e27ec7c182b504ba15bc0828537174e420a342c1850d0a279c18689cc8d0b0fbc28b8363138247a44e7463f9ff211f212cc2590086168c50184cb0c4e0e5402185170c8217da315c5170c69189e4b18243137518962b786d30b01184e34586a88c23047c1ff83a284b301a402185a31406096418f85f792ba090c4da44f7890a12aa12cc14104b2132e4dc824312c109661ff811f06c609644b14141935e090c4ab406980d20e640a0839500d105060218f7d0b46134c746902d1caa356c31b8a031c85040626584f680d3010c2698e8d21b6010c03485a309a63a348168e551efa16ec0808d390532390c08285370c21040602185a309a63a348168e5500863df40348d5b0b760614080830d1c85040602185a309a602ee5018e8c80d326bc122888c808700bc080804300d202ec1cc81408beb0e5c4fb4141898a0ebc26285a31ace13144fe85bd0f2e1e6c6a18185028102ee08090db098a010c08080690b4602ec6b384c513fa278c4f483af020e14d40c285bd0ba902ee26280430176153e1c989068177131402189e3020201a401784c9099a16ac05d83af863e27da05dc9fd0b7a061405d89c9061b041429b85d480d31314021802f0202168c0348d67098a0c341ca89f6861b0e64262889503061e5c3cd8d4313fa16f40a0cf7f0d320e2c4f490690b162722034c4c5008622544f18069075d03b62da85150aa1032e36586c30ce218e41868d3d050101a62628043073e241c1ce84c5008627f41c789e913fe00bc26280430f2e1e6c6a181010a2a16d429a81070306133c26289dd01320fd43cc8795096641a44e482b30b16448433685f70d4a032c076830d061601a42b6856f05a205021d7c02f0202010c1d784c50a9e0e84483454f808613144fb89e30a9e27fc07784c5008627a41ee919c8a9f00bc080804307220ebe26784c513ba27dc44a8099096627f40c385bd08121a54335830d0d3218f43cb879b1a86168c2d58d6713fa071c10b811f21920e8c1bc8d3d218e272408d83af2175010e021839d0a9d0cee19d8ab8867f0cfc55c454f80860c7c2a745e982aa3e4a2a7c0430202153c26785a3205a41a447e890910aa23e42dd8099071e24042f4839511fd17a60848537099e23f42d484b30a36154436586c30d0a19c431c837d06164374193832905b606a448182530795153e2a78043020213142679069235a0e542dd90b3096617a415985370bea184630881830ba9184629b80ef0a361544362863104ea22222c5c6c70b16143c85a45f5911a27643c1878500a2279a2f4d0b3110e270c4e081830a6a1756077851b04bd153e1c78042875f142c14b424f8aa204b6287850c82571b0c09540bb836602ea095c50f0aa102ee08d82972176015e0cc82c70a1610e2021c10121b604b4267810120d2168c81681c7098a13242668217005e12cc021890513b61e443c689c713f21e4c85985bb09e202ec12788930c4a189c30986031f263f7c7e284ab035e06a48638f79025618fc236846902c619c402b85fe835f029485f412b8b76431c7bc863f09b617d40f08f9116c604aa05dc5a3205a2414259853705661e343c8805113f5010e09684cf020241a42d1902d038e085c25983ef0b7e010c4f5890913be272c0838185056614f420486990d2a1a0c31e86a306fa0dfc19382d1059e02ec0d790dc81770fbc2d484b3013242542ea82db075e04dc1e589f2808716fc09684cf020241a42d1902d038e085c25985e90162093c312862b1ede178402188fd11f2) (ReplayFast.packedGroup 6 0x10cc26285bd014a13342598f930dbe1994834894b125224f48788920835f3364861412d825a04ac262804315420614813856f14d104b60658057025616f40528435086613142d78f930aae41a404581510cca40e40c081a9036a047462980db025a2922095c0cb098a010c017812b035e3e4c7e2815509ee128c4a683df02b624ac31d8e2a85a3137c167c20f040235c20d7c0cb00ae04ac16781850b7e029421a843300860b440828665035e06a481290dd04f6097453042d194b2409c2b78a3e859f168c50180430492222c4d3412b85a20b3c06580570b460ae415385bf075214dc7c980a5086a10cc2d485af0b5619940a881af030206a40da80ff023a0a0406e80db0c7204ac28643a9a3b6248a172c3e70675058634b86c10d321b1c0b042d181960b3c2d182b9054e02947c981550b7e015c21a843307fe16bc0ad808b02a202343329039030206a40da83a318a6008406e80db06ee04b42878641149504b60c28f7f0d321b1c2d485ab031604b485a42cf81960a9626685a31406154a0b0c4a110c9032e8b284c50196161406582cf098a058446a4163820a14dc860416181960b3c02b84c502c2248429b85bd067e1a64363858b0aa224f428d838b126d058602184c50c6e061c7bf86990d8e295c0a08517148a0dbc1c58a4881970b3c02b80430b52092c0658869117204140c285bf0812404434b80ef0d82233447388c5094242842c184cb11b1032e2df804304960b3c152805705a2216429b82b3099e21741f785a90966032c430858b0cda1a6435284090802058c1e6830b05b60ea42c688628197216429b84cf10ba071c10b84b306f2032c442851b0716217a065c6cb0d3a10240b1816101950b4616881850b7e092c7bf86370d3222c436385350aaa136c89742d18716092c31b88af028222ea167d069054b131402182cf054a219c12388f0854b010c26282cf04fa0a94094838b0b7a0b4443f8e2111a10b462de8247067e264c34c85350d8e154428b8276859f010c262827d0b7a015c27884cf09660924125905b199a1bdc37d81851efe1a6434a86830d8e19ac1528129071621e429a8107031619f41bf90b5214a404406785dd059e0b4428c80270cea026c2ff85cb066a0b9418542a5828209da02bc5ef005e015c1528b871a860b1416384c5008616a44248745030a3e4c0a883cb094620cc5c788508bdf015c15285ef005e2e1c6a182c7014a16a42d785a30b563e4c85f815102aa06a4802815b01fe14941bb86270e6a0dec39d46278b7a0614629901101de1f4a2f7c02f054a2e1c6a181b3001a00bc7b681e086fb3dfc29a91a0854b1314021802f20d20a946a185ef008613141be45ef9092092c391437d86fa1f7431b874286fb092c38686370de90a96152884704961c82152c2a50fb618dc3a042a584961c2c31b86f280af155c01784c5008609f402b85a3054e0ae202bc5bd098a16ac02b837d1a860a942f78e210dfa092c3b445ef8e2a092c415437d832e06540cc8a46854b1d0c124872a84fb386c4714057823642ec26484cd0b560b1c02b8d43032a0a5a13bd1bb0492092c4414141830a16e41ee90170d2e1b0434c863301de147c829820f04ed04a66728aae808704a486d804280d303bc0c283db1359010e09483a100d20c84021411784ba23ea021c1290086045c1ce91ce822f010c0a08129022e09f41cc82a484fb168c15c80430e0a04140c280ef024e17bc31c867f00d2189c21a84330252010c017856307221d3c29e90710d0a0df208bc04300d2189c26081290b4616ac14e81170a02159a034c129074201a41cc812880d301a448389e3008601a44db81290b460ae486d829d12be27240d58c6b020a03bc0c281270bde18e489e827a825304a41cd827c8e0b26a44a88241110d09f613e839f02510dee29b8588867f061c204427d867e13040948043005e168c87582b9053606fc0d1827d1372258415c829b139606ac4f28a010a4e147c6ea81d518e909f609485a30572478419f837b0536130c259827d13b6271c4fd89d107ea14dc2da8f1684fb04a42d182b900864784875829b0b7a3f0c8b58963139a275c29b81ab20b209f21bdc5a305720a6c8758043096627844d7895713820fbc2de82b5035614dc4f389cf0ade439a19fc12900d2010c2d189b713fa27dc4f185bd057240b414d895f139206ac29b851b0aa21b0c31c827d13a50c8e1f2833e825304a41bd8069063a241a094c37b072a04a44f2806913fa010c4dc837b1402275428f856f01de1c144e590a306464722382c10504ea097456f862e82530dec1ca837b063a04a2339c0ef04bd04a603485a302511346213842d09a104a64f189ff23c2274c2b780ef07c23f5c36c85f30c6604a456e827503aa2724501895e8c270fd41d985730c25189e01784bf09821c1402186730c4d1d3e4478959048226c212fc1050a6e097a313c4c1097e010c01787050c4e3fea342c32704b62aca2fbc2c721761e22265c3cd0675045e1498291022e07021bdc37b121624148ed890884b316e412c437b89960dec034832113f9132e265837b00d20c844fb44cb899616f42d487990b7a12cc34244cb8b460dec50183210b7a01a44af8e2113d242ec4ff8363223e278c1e9833913e104b6193812c86f7010c2d184cb0bee472444b82b913f2242402189b90b52))) (q (q (ReplayFast.packedGroup 6 0x12cc48d85b50a2e422c48742df90ae010c12586dd122d093e02b8161049e441c18e824f0086132411e82de899717642c144c980ae0584127910711520c7402b8a3500ae28f42dc84c3143a00bc3e287c71ff6060c84084bf008616a425984af07be129480b86950cd60c2c16e8a2f05ca132a127c0bb063a093a19dc043005e1322127c0bb1a72093c14c8043067608f40b0805711ca22dc29b81030d8618e46ec424f808602ec02b824e867712cc02b80bb0676058418e8a3b114e282c2da81830a6e04142ea8a23071228548788a28867702ec69c805700860a64127c31d01d102ee12780bb06760c84021823d047621f426188c907ea23842da80430966145c1d488b50a6e460c10788c104ba43bc31782728753168c501424f8676010c05d823b02c2015c01785a309ee26745018a4f049e09fc53281e91f5a2de219dc0bb02c2015c1d484bf09820c8419d44df8a2e16f431a433b8b7a06141f78043047a00bc2d485a309660ae426f829906761c9439388c7117610e429b81051dd6175446d82e5119d0cee2de8185047a0ad40a085170c6a16f40c283ef079a0f4c278853702c61a942b788bd0e1e1c4419d88be89e31c2c38688af11660cee19d843889bf061411e823b23a6050428b86f910ee1bf443984390ade0b9484483d310f50ea6021823b0b460ea450187030c6e295a1d4c70313490c36450824712d10b466a682051ab902ee02b816101760c845198703147502ee0b08057005e16a425982d101760c3426183a90f7a1efc51b8a1b14123fec2da83f50a6e0b945098eeb14590ea66e886370b521ea43d58ffb05ca447c1e98a06861b28cc51d8a0b07de06142de82b30a6e28542b781630d4902ee02185a301760ae414c830d114a091c4b6430d830a010c01785a305720a6418685a90a2e0ea43848707113a3fec2b782e521120f4c45143a98b52091c3a987511ff60b9488f83d312d50c364b9824711550b460b0805709660b4426f84c307520c344528a371412060c2da85150ce50c362de830c875322843d887b3144e28141d48a1889bf28cc51d8a230ba2282a168c0570086168c26f8a0305a2091c452814111550b46168896c89bf22841238a0312d10a961028cfc82c3015c021823f0492134c01785a90b4612cc27b816112e228f450184a10b6e28341528a35099612cc1c48a1721e228aa265c057147a010c0178c710a4e132a152ca03141a041451e8259144a16dc50b856f210e28ac5698a2f21421764849416180ae0a9418f8160899709fc264ce8f0402080c7198fc51a9509fe24781fa82c3015c2d185bb008608fc124816112da28dc5018a090a6e041428b85510d8618e48ee827e82c3168c021823f0992280c0b08dd08993010c11f824902c225ca186c18506c60c3450742d192d20d8c4b942a59efa010c11f824b09a63a341528d5b1a720a6444d81050a6e16ec45585170aa21b0c31c827f04ba2272152c043047e092c4558161830a16ec0b08c4c84eb16d443240cb81da1714362405780ae131406582a504ea0e544a14275854a032c02b8275072a2512152c02f05a20a9426284f7019613240218527099625244a58feb0bd2129419144cb8a4e00bc16882a5098a13dc06584c9008609d44a689390bd2128428f832284eb010c12482d10196015c26784b3063e09d2191ce33040208348988d4a84eb16ec49788ef230a251c49383f520d212842b78275123d0b460658057008600bc16884c5099e16a425987430e822524498894310ce252c4948d4307ea091c2da856f11e241a449085371dd6421c4a0832312790b4606584cf008612cc1258ccd10d22174435885b20d216ec1fa84a10a2e15bc42c8275913e15fa065c057098a032c13a8a9b063e1612152cfc51f2509d60658057008609d418f8b87014a0924259899f10822a7c53390690b6e15bc52890870cca2a3213ac02f098a13dc021824b0966237c70d88e7118a41a425085b70ade22e4843825d11a60e24466852701de147c777908d1b8d032e02b80cb054a0c7c02b80cb054a00bc26284f7099e010c25983950a4e3fac16890691fd609d407788cb148a2074537881b150e0ea61598c9284eb0e3c8e183a904ea060c46188e511a215bc2da908684eb049c12f85f10b6a18c413a8a6a875322dc52b8a49030616d489042d184ee04a407784a507c21e146e342a5898a13342678a7507ea093c52790690aa62372127c105235506b6107820d199d04b628a825e819716ec0218057098a1324267802f0b5216bc2d185ab0196029415c84f7054a0a9c18f8f931fbe02347e281550116056c0a891791f5a42fc2c6900505a206a40da83a9218e18e43618537170e029426785a90b5e12cc2d580ef025a06b4219802101c2036c12743a994a629047a18a4c835b350c29282c706ed04b65218a6d14b629fc29b83f51dd5032e2628043019641a41258057099e00bc25984f7025a0e5412581ad0a6e092c29383a9119e231c28d8dd3094609748468eee875316ec25085171846154436186c521de1b042c388bc835b16ec45d88ad0942145c2b7857f0db21b1c85a81ac825b16ec46488b511c20fd429b84a1230504ae047854a8197010c1248057098a3f4c02185bb0496092413b88730942145c2b7857f0db21b1c85a838f10f1015e262812b025a25240658057086a) (ReplayFast.packedGroup 6 0x1a2c340412781de0614093414982960522471c57511c60f2248fc57508720ba41e44915980e0d5c5ea49118722149a481c423086a148a471c2c508a2238a0a4c149004124060bd838691fb05dc1e545758aea15dc21c48df8896237a475c07b05e123965ca8b8291c7122421c42e787ea0fc4035848305cd238606b80fc91bf0d541668fed07e20fcc279832e91bb0fd41f9910291b73fb446cc3f107e6033c19848d58b9a43da469c04705a923463048b62918f009402e437f989a417c1bf4617831e185a462c07d22ad2306673820d0402340245fc009228522ee0058019011d22e67ad81c4916b10bc21084ae916322c4138826d1b1122ce2828b189163354c1378dfe915b141413148a99152208c28d88509153147c28b8820914f36fc6d682f51b65229611982350156070a451c00f0152070c7bd48699eea21a4177489f8a0e140c2d8489b86a23842445c3551c4922161ad83611ab121ce73d912c90d745647ba8869815208d227ecdaf04d63b7227dc4fd09f616c2432c0f501f6400a113c5b907ba147c2b78fcb0801027e04f822690c712f40d5869290c312e4272485d8b7e0cfa42dc4bd210d20ee8ef883a90b30d3c1ad8f5090af03dc07990030302051482048478e224004552483b931a147c4d34239832a08e2419c26b1b45207608781348e231c44799468f8d1e3abc76583611afd206e1ae8eac8cdb106c892410b8332042c087866c8f7b3abc76083571afd1ece2d4859f09dd1ec6033809c8a9b011c26d843d03b61532274c23f09d11b461e786d08f23152c3c84769889e1da237bc4970ded1e6e25e902e85cb15d417240b38a8a02ca3ccc48d1fbd1b7e36f8c4c8f2b133c162879502e51e467b4879119e6081c68847958032350a39ac3591a551c467a883571b891c1e38387351abd1c1e1aa83611aad1aee38886bb1fe51a3e3478d8506b635e2347c35f06ba3ad2232c465037d185e24186170d1d1a162df86848393072438347919ed208246794789a1a61e1664581d91bf11b361ad834f19691afe02486be8bfb08643a741c98bfa07243664783889638c20e6cd951b460d546cd41cb8396316c0e68c9c8397072c6e681d31c11072e0ec81cb1c891da622384411c5d11262218449089e3cc23a9ced106c2360a0e6c1cd18d91d3e0e990068e8b1d141b083571e091d1677e83591de91d06024818d00d61afa39dc73b188e31241aa8c508e771cec1b0835719691cee656835919491cd61ab8e268e4f08246b447078e4e32243838c568e4f1c9c7d88dc88e4f07640e58e3c8e233fcc1ac83611d591c1e0ec81cd18d11c167088d5306b2386237ec047008a38ea37dc033188d1bde2238faa8deb39741048dee8dbf16fc8c046dd9b6e0d546d446bb9cc235f2342cc1d080519fe65080b71a4d19f628f90888ce716f441d436f8b7a44141b7466d84d210cc2ed430f891a0c3c175466595ca059c15646478a2a0f74844463b9a5242bc35d830706063c82028c535020e01420d8c049036118d67c2833e83eb041c0fa90b48c63127c2c1462f87ca1632313c6c3020518560c38f7e8be31b042be437d8b7a0df22f7c49f1e1d17a628b851b119d176634e833e82eb16a42d581748b8b114425342a98b5e036c154458b9b7a38a41358ee48b0f27b47854585808e177c77d45579c66154e6ae826f1c0914361368d9089e3117c5ca44df80523e3a1c4c5350a6e292219dc01704cd0c8e0f081418b5216bc2d1814082e7123417740bb8a023f22037c06f00da060202bc0bb098a133c02b81731cdd0c362d7822b045a2faa16fc30d047a21da127c005000e02ba10ec0df04c102ee05d802f0b46015c0b982b90346010c07484c1053606fc25f91e509d6093c16f8c2102aa0e6c10e42df808603a401781a309d609fc2a5417380ae0e7c0b9424f8bfa3f3410786cc82e7015c05d81731c16168c02b80bb0086092411f897112da0ae414d89650a6e16241cd896882e7015c05d80430b5e168c190817313460ae414d823b1472029430a417380ae02ec19085570b46010c0b982b90536093c11d8a0b0a6e16241cd8a22849f168c15c829b12ee14dc2c4839b1315087629391df064608141078de882e7267411d8a3282c301e40c041419fce071205dc5a3205a015e021805701760b7c0a0865d23890506127831f008602ec02b82df0282252411f89188283168c02180bb00ae0b7c50184b30282245c48d8915121e24342dd851709420fbc8bf4141856a08fc4908943129624a429b825d07de16f40f4856f19a502ee16f8043071208ec0b08057005e16a427b80bb134a268c0d1851704fe25f47f4833b0a9607a4292852702b63a1c17283d9133102ee16f8389056a058402185a90b4612cc501814109be02ec54d8aa114aa29a41f781850b7215bc082825d03d2421c1558a910c8e192c569863d152e09ec09f821d02e5050616f81610086137c05d8a9b1542050454244df863e093a264c18509bd0e2602b82df02c200bc27b8a39008628ec2da84a5017609fc50a856f0a2e0cec2bf85270db20e2436390b514510ea62da83df202d0b7e190824f85be093c021823d047e219c11d885310d221ac2da84c310ba0fd415a84b310b60ea42b781e910b214dc8f642df80ae093c021891910ae091c12588eb122e0b7c48a90a3121a14dc261891107ea)) (q (ReplayFast.packedGroup 6 0x1dfc2da851707e2189c09f877b053217dc7238535216a1b0c32190ef055e086c10f8e4092870b1c0ad8942875306141d449d787ce24d22c0c5b50aa216043624715858e14d429b8714904b0fcc1f888248fa30b1c3e890bb10091c36163870c929314dc4a447ab858e1eac85d87b88fab209485d87d48be317c434b49d1838608da4e2c0a706251fc62b7856d0fe11e4e2198421003610bc214879303fe1e424e1c4b90976202c49b87be937f0fa440149bd82f216c24d6c53f0521185e10c8616866f0fcc1f8833691ab23543294971889e067a0d8c463036125263f090bb1059160636085809273061c3424437886e24e24a3c19d1bf110de05284330842006c21782c712e224d481c8949086e436c4a3494992e224d42198421003610bc1638f9d128f14940fe90212046251c02b8377115225224b8c15b1f2524e64b88939003600344ccc08f12630b1449849718b8e1084217901a92df070c210800d034a07224b6c28b038525ae14d810f0c920a4a3ecc29b021e425a38ac7d9217620a2386c70d21761c524b3c5bd08012596716826b1dd125364a688410b7e21224a6c5bb0b7a20f24a3c421085e0b140aa894692930b14163868f1d7e3b2c76283a5102d251e254863a928b351465c80b71d95250e0aa837692770f9449a4939864a24de26782c5015a0c4a49ac14720f524ce1f083d51069179e82e85e7209520560568f728fa71f4c85d8814925b106c21380cc924b141c1a1491d9b7e3b9c1378f5691db127c34248b3a0fe25ba458c5c705360ae21dec5b1077a218644f8348851f0a6c147485f8f221d2a3b4c9d10c4e271a3b1c49303fd1ce61db85788d7f0f7c1ed898e8d670ef41bb46798eb60f6c3b1432d91620cb2338c485090e16c2337c06f12cd192e227903684fb09f46b246498b420ae2319c41d222518c67ca82b70b61112622487691c2e10f470a46219536293c54e862714c913de01784f680eb122c03a461f814e02841774075a36207ec03a82368c33029411b45f98cde21722a0c48b22f113f602184ee890315148ea44199d3609ac6c2432d89fa3862032ced11a26082c7324003808e117c1618025087a063c0328481083217ec32f8003065a43da29dc3051d263b641828ed7191e14e6012892285e312441dc82f08a5701dc18882ec8a0b17348a644cd86124532265c41d085a14aa05cc1d90171116e230906a867f08648d942ad8f6213ea13dc3fb0a8109ce1ef8fd0844714141344221867a0f1210ac0d501fa04bc80641ef856604142fc41ed85ee19e20f3c45303c905a6832869e82cf08f404b80be827309bc6fd41378b6e18c2055c4410bbd020e49d861f1272436c7ce88ed11fe2474492825d0ade08844898083048e092442f8937063a408449a81e7094a0f7c2dc84ca810724ec30f893921b623b42e188ff05723e7448e892504ba0884489856f033a08540f381ed03de3ff44968223055a424c0b4816702be04dc09c893307f20aac42f8083126e131411a82330156070c459841b034637aa041c3f504ba1ce42db84a1097221842f586b70d7a1acc04186330c7a19c4877827304f6116c29c853b0a3a1afa155c0a5212208d40c084cd18c5088e49d861f1272436c47688ff1f3a2474492825d0442244c10a81e71ffa24b432486b9044624dc25c845c8447187c49c89251f3a247412e864b0d3a24ec86d88ed11fe0884489831d204224d442f85b9067d085649d861f1272436c47688ff1f3a2474492825d0ade067415586490c32129410a42218ade08ec0d581e904420aac2cb86490c42088a30fc93b0c3e247431389248c3f187c47f893b0a2e152429382b90b8e24dc4a188ed20d2244c11f8ea692870924753461f91fe24ec28b85490a4e0a64476819d056e24942b7861f126e250c123823b10be244c18e9021126a079c1ef91d9094a1b4c321901d1fa1250e6fd86cf03423f1c7688e4f000e344c10581f91cc9187e12484a11bf61b3c76842218ade07a4110816902d60abc86b828082c307e403a8160844307a42b782210c3e187431e8645213e0a024a0c24509761d162df918110b907363a281cc92631254030492b89120bc2494c431084612ba27ec19b116213f2493c4470882112c7ac478388821e0a265c4cb0555248625184a5150d1a0685389fd094a2a82253c4310846129a24ac42f0842129a11cc197047103367fd84ee80c3102c31d4049819a2f3c3408b53181200d404e805508820af4166865300922d9c3d88c1912422ee40ee806117ea12548b98b7715323052030c68116a60be417b8b011fde3052024cbcf0b5e05fc1fc83fd0352012403082ed17ea0be417b806b160230548bd8b76819b1a045a98c09179e0d344948357124e3062024cbcf0d022d4c6048035019a0af40c685cb00922f92493d17518051afe0c686be924702dc2a64681979e249c2698acb089e1a0404e892300aa411c5b149279596249c22780370d020fdc1fe832501622e4c0ea8f8e92530d841aa918f165d249e0238be48d031a044948b33124d24a65bb82011725249e60c8271165e2e4c10689f48d0330541078b92819b033c0668680924702740eb8b92924313d427986819746461c60146398c72364c1aa8d8c8c730d841ab8ee28c4f097429b856f0c72189a332c5c709dd18e631c86430cc90f5e1eb83b08297) (ReplayFast.packedGroup 6 0x372c6f581cf18b10aee1f4815c847716f489142258ab2157c2d8421b840a2dea0efc4eb09da13ea09fcd0b1d560c1475e40ed88960b32034c0470155005615181de8007000c86d8069002a03b4214896e80d3000c1d08003073a0e64076872b0eaa1d743b2810500d103b6076829d000503b68678002803717042b3400d8a6e03b2001c00d079e006c00680030806086c2198421058a0b1c291813f100214541648f3f1e4634fc1ab81571b6904fe16282c71e3a3cf41aa8f44803704fc18e801a827f00341e78403000604fc3fa85bd08021a5c360801b001a086c1e188010ad2167c2d485150afa125c277413f80360c5c00182250fca0b7400d813f06421c5a09fc2dd08061e2c09f83b0844b20bc16e880a8037000c00d87f881233d84690401f9d9207b475d401b8006100c00d85350a6e0b1c3f690bb0f9d006e00680030806200424f80ca801b086c3f480038436000c00f82bb001a127c18e881e801b000c00f821b057624ec40b83d907e2024420185b50ade10cc21085230562006c00688a9044a15f436d86d30c9e1a8c1d984b3137e0c6c11d89988577086c21984210a46000c20185b5003e22a440c83df044a0aec16988b51e690b4e162849702b60b2a15dc56f058a0aec164815b1a7d0b2616288b51e910aee1ef82f70be2475a112c421085e0b14194401f800610cc210821b0a46100c00f8015003610bc15d8429058a0b1c28a83e1044a09a421b81ff038a0b2410d80030806145421984210a460b140ad88b50597406469f8f2305fe34ca164cf451e9e3cbc79c8ee91d12394427c80d105920b2c23184830e81089611289350816089416390bb0436007c1e187d90745089616390bb00060f8420185150866108410d8523044a14d429885330c561bbc169840b07d50b4e15d82c51e8a3cbc79c82dd05c20b2489482d2844b000c1f084030a2a10cc210821b0a4610bc162822506533d1479782f7095e3d5a112c2c72176000c20184330842086c29183eb044a056c4984225904a0f842da856f05620c6c112880706521a8c25e83b1886e1eea194c5150b6a1892112c3e10a2a16d4112880507661a2436991c6844b0f842b782c5058e0ca41eb8f291e7e1a2417b86d30af9052e0c1825e817f02fc0a583d680070b1c00190bb105a100c10d8823079e0ffc41a86d107620ca4422868d0d06436411243ff8436208c1e782c7000642ec41683f30a5a100c2d982b1127615c442288130b7a15ca1e7c3cd126a24ca001c21b1046000c422893b1266000c422893b106a100c10d88230fc20c5440985b307661a34341849482cf0ac42dd8166800714b420185b30436208c15883ef07fe16f42ce8835079e1b4441684050d2a1a8c2598613102608ec18b80028c270f3c368882d080a193434a459d880616f41f7852d0b660ac449a8571079a204c2b9c4010d2a1a8c25e84370f9515c649a8403127621142de83ef079a14b42d982b1126e1f2c20086950d460c5c25d884e892b02fc24a4405880a06141c987468a5b0b1416385690ae6453c41a4495871e20b2112c39f0e8d07be1c285468123100c10d82c70121059e25c8612827f061c30a80850d3612c40b340bf865246fa048c5350a6e1f4a001c40304360b1c3218495126e000c40f883d10621f0c38f86d107de04fc04b81871056185485d86a10fba07bc1c987428007190c24a8937129a0ac4201821b00060fc42b980910e2a20643df89c30e36167435483d5012e091425886b90d16139481483b105fe20a405f839303061cfa048c13f0ae60fc449b894d0562100c10d82c507a21004350869d044a1a9c25984bb06261ed438480910da2061c3d587b903de0e4c39842258a6a14dc3d5852d0e19000e158840304360b141638817105e1eec315871707b60fbc2008097048a250425d818709b21a5434d86850c361a8c25882ff060a08942b880c11e22000c78d464386120c92315c2c70a6a14dc3ea4495929a0ac4201821b1006202c407880707de1b441e785730fa2100429b869d0d4e12ec21b87ae8807086c410849510820f6c201884916fa1a5c36087fd026e2142201c3210e4610bc210843308521e8c24a8841043620841ed818708061a6c258808502ce18aa1e5c0570cc90f0e16282c70796454c1e14495863a086c21984210816148c424821b10420b1c428849507c2127c7a68f2d06aa3d5a315c4370f8d17de2208b7308be3eba11dc2c51389086e10d823b0f4d16ce1638535129108ee210821b10a20e6c3a384330a4a007c16385b304760a643f082690c560ddc1e685f707d221142de840502c61a62315c01b085e10dc0ff87cb084200347b689d7106a0dcc31582c5058e190c3978773074a1b0a3b9ce8504da39aa397ce8304da39a2361ce6d04da3a22321c2c5058e37846ef83730d8508ee00d842f086e07fc10d87cb084200347b68773047606743218dd68d870e946f14643886e1f2c315c1e9100117de0c283e9108916ce210800d1eda086c5b2801b085e10dc0ff87cb0842213c254823f055f396c6f682091d49087e46a869e8437086c21089d7073610cc2928943003610bc21b81ff084200347b68433085234e415c85b30b8e12a43c887930e5e1e8c3c5818507a618aa10dc421001a3db400d842f086e07fc4eb84330a4a10a43f88943116a1e443d187770f16))))) (q (q (q (ReplayFast.packedGroup 6 0x7c67b7833e81270bd4160828f013a122c21683fb07f22dc45c2818f00d60c8404988bf004600e401d834b15b62af45a38bcb1786011c0f88650858b2f2c8c38b9c81270bd4147848b16e2063c5c2817f1ffe10b426983f707f60fe419088bf011e0d2c0078bcb074a024c5ed87b1043228b41ef8a3081270b0404e8055084a11ec21f84f30bfe17ec355867b08e6024c0e381d703a230240e08dce851f07ac11c8bfb05ea2f5a11cc30105f62f1a0f5c3f907fa3e940f58bd7060e2bc20f5c30106062c2a0f4c3b90d6506ae29e91be8313154c138850c82bf033c1ab8332812f12940c3827280270c1c759400b8026002a00cc2711b0d002e0058193032a08e40e486f880170b141d8800b0fbe006414c91668033064c0ca81c90ed5002e0f483b1017a025c186800b051e1f6c25d85bb073e1f5c0c383ce80170ec40f4830d017a025c00587db0e6612ec2dd8183079d002e1d881e9061a06ac00c80bd033200740c98189032a065c00582c70532057c0e483290ece1bb46fd8dd71bee144428c81eb08d2175c5b0430d83561de414782c705320c340af41e983d202f21d8c0bd03d209e416281ab1176101404283b0880b06640c983c399aa340c1368d12803306640c9819500310ca61948e65083203f40aa834d1a26081c3258eb4865309b41388e591aea03f40aa834d1a06081c3258e9282bf06640c9815e861b1cb402c874a858b064c0ca81c9058a0fb40d580bd0ece1dbc12283990e520074005875b01fa147c0778d84858f06640c982419d4e37b41368e9083d309143064013862e004a0d5c013062e06ac17080bd0ece1dbc3a584e90ead06ae21a8423058a14920afcc57213631fa00cce37061a3722009c013003206ac2fc81ab0026057c408901f003202f42df80610d7a427417d82ff09b106ae392815f8026057c0098019017a091425d818708ed018634e885c8033004c00c80bd1086176c3c74019803210c417788bb00c1057e05e85eb0e01044629a8102802b36146ba826d1a9d004e16380bd080a004c39287a50ffe204442181e9010a179a009c405058e006405e8217002602bc15a8199031206540af801510121bc43c787f3097a07a4825861d0c8a26cc12e87d709020a3c19488270e7a014441f4015817a06640c9819504821f8c3be86130fd612043e681110bb214dc3fd80150eae06ac0ce8dc882230fec2b683c30fde1f9c0a3811103021cdc07f82588c2709043f18435003a006421883790c2617642b4856d0fde0bbc2c6914f07ce3f82309c5350a7a1fec19487cc8bb302f425e85b907de0ad431a4241830e15bc12090270f0109062b785b907de02f415a81990326065425e85d90c461a9c82581e90c261e1c24087790762090400a874a8c2710d42118431085614d429e87a306521de22ecc5b90bb1057e05e87130e321c0438785b90ade07a482586230c3a1a74322903f02be1022202c613058e02f40c981950b8e101481682b9002a0a641d8823d0e321bcc39086370e150ec63d283b10ef1184e16380bd0e3a183405e880d107221342dc87970fee07a482585d90c45183611e8796858f183418e82c68c1b0c743cb4061925201822f5c4e90e1d176e27487f2880f0f7c20345b38286057223cc08b011a125216bd12905ad0cd6067833488ef0f7c47641b18c1a06c2207c479081e11da001c00312591676001907c8aeb000c47145738006247a2b8c0030ae9033600180cc8293000c0a4455f800621922acc0031f41050e00181428a67000c42b4101800604021d6c003075914c600190e08a5b000c82044e780063e5a254c0031cc5125600185da8233000c08c40218006008221cc0030871120e36784ee886f3d7c71144339eca08341078d4a861b09b47204139827237aa120c24110c509fe186827e885f00dc4b84429889e1e0a210c29b103910165ad80bc880701c47ca43ff8006085c05e900287d300dc37043d785662f821eac5bd21790f3e04284a30bd50f0e2b4856d0ade2b4c3f743b385f6329a194c199032a0ca21d8c79f0c4e1df2194c29d13590a3e0cc8195051d059e2dc8408817b02f40ca81972122059a18dc47109cd0b860c98195039108e60c9819503c1059e05e823902ce0c940ca81970dcd0b76251849f0f4908e605684cf047102fe29e80be82cf108c05e819514be065c37390ed086a1e542d48193032a18bc1ca838f073a07240f087610eb61d7c3b587590eae1d9c1ea853502cd0b266c18df904d63a62163c431084612ac0c9819711761e42148c2ef208902f63ba82910f5202f43e287ad0c4e1f2205ec0bd0ea20b160c98195002902f614887a90f5a0b2416281c705221ea405e87ad054e0b22148c2c70f5a10d40cc8193084606540cb84810f6e0a4414e82990f8a1d4429a87c90a4a15bc2da81030d8a1b042bf8775033a37a41028dfa852306640ca8649052102f60cc8195017a0a3c3d442d38b6e12842bf40bd87da0b1c3d684350332064c0cb80bd04ba3b547338dfd1f823b4c10487748593097416440bd8f8a0b1c3d6819903260654150875104ba1dd40ce80bd1b9607446f542c78f92145c3e282d305460b1c3ba42d38f92145c3e287ad0332108c2188195135a1ea412e877516ca1f0425484a11da50b260cc8193033a37f2163c751058b06743d681990326065414e87a904ba) (q (ReplayFast.packedGroup 6 0x8a428c91b100d6169600b811c8b3b349c1068e0c8b0b37941018ce2855b0ab47e045538b0a154c466824b1509161628f851b11ce092c550456783fa15960a2815c8aa717a41258fea8a7f02740a784048a6702b4192451980f246c2286c3850239142e2ae8565011113ee0138c4289d300ac220860489cf31f40af8e7e87f330e46a38cef1a62057e0af823f07f1136603d915888f7106c0e1446788ce25b223bcd6b1ade0bd46b6447380e60bbc2128fa308d301ac254817e88c7161477f4435805e3f12211c1c3028612a403544198b4e167c2b344139ffa0c920afc3f904961d3a0a6c15f029a0132202c11d00d50ff622884ae87f701c40fc43f9808a11840ed802b0882182c239823d1fb90f5e06481c482730f5c09c43f78cea2fda1ebc27108310f0610782051bc508266fa8e5f04123b221dec0170b390ee61e089bc8227044c07243b18b82393a174c2e90aee23f418943a583360c340ea81d719790136026804b00d5038e071850b228d0db6225900a86d7005c07e4345868a0dac6dd835b1b4d0dae1a783511b5d0d1636e8dc0867f0a2c144825b00f201aa199c53f211d0c366fd8ecf03b232320efc2ef05da12441e340498092077a112c04904490bce02488ac858b012433742c3809219c2155c04907790a3e024886084b7012431842158092085211cc04922a90586024816084470124111421980920aaa0f8c0490bc9069e024853280df0124037418d8092227a0c0c04909f505fe02488b881470124051415f8092139a070c04901c103560249004819301247f3409d80920352044c0490b6101ae024818080c732bc65183031869017e024889f22d901562e7912c809301ac10c805f04b602740248441031a01542298f6d0012069c14782d9068a057c064808904c22dfa024c25b00be086416c817f0b5e08dc2298f6d000e41bc04e805500c601240ad8ae9068a0ff41fc9171061a03245ed8b85058a2f1c5b8843f09e60b0c1018616831b018c024815b0432017c12d8ae9013a0b641a286cf038e057c13c806b06662d8430785e10cb2231c34f823880d7017c12d845303e212bc23d821905b20d140c6809d02be069c56d830d01922b5c560806b157a13cc2fb425b8b4a16bc27780630092056c0bf80c707ee0ff419241f1857a0afc5e1415f80be069c18680c907f60fe40af8ba921ea3fd20afc05f034e2b6c064835906c20b1209ec299024727dc4fe91b9120d02260e8825a80d70fec1fc8ab521ea2b1a02fc0630092056402f839900c645bc024405f85e62c4c186808916b20d641b58ab1008e009c59e806b00be178c32d80ed168d017e02f81db013901ae1798b3d16262ac4013836b008e0c3404480cf16b20d640f882c300d6086406483f707fa047c0918b4708960b34329865b0caa19d42f185cf066a057c09e8b3b05060a9c04e81c70bbe44fc896413d9ede1734023818d08c6073c58285cb00ba3e6404c813d07ad0bce179827115b50bce186833f013a2ce41798ff516e6196c2f186550b9e2b5c1b58055089e0c3459c803300c601241fb83fb07fa011c0ec805d234a445423980b10a92047c26991af07450dae5a4830d164e09c45f6433f861a2f6c1388b2285e7018c024832706d60db4044425b9b161a7a10cc3f907fa086412d8b431f8a2bb41798bbd22e22ecc17c8bac85e70c145d6425b861a2efc1fc806300920fdc138919f163d086620e806300920864229815b07f20ff417581f284330c345df806300922d0c1388159163d032619f80c904de0c345df40c9867e039c12d806300920e9419f80630092450404e826f04b62b5c1d881c703ba2db45cc80c91f8a2c3c5ed80b70bfa0be417940c98876114c0648bdb09b6182c10c82f705e50ec6137825b1f8e1b3c5ed8b0f060a032219fc33f15b50e968a0806a867f018c0ac8048865300140e0430d80c6464c024428f851e00d40158aac851f2c8c0138abc847302dc5c2408987f20fec03590f501122caa0f8c4f309ea2d3c8c38b3e83d7026425c84a12219063e89381c282fb041c8714179830a0dba064cba504de3092044cc0d04e22d3a035c06b16722c4c1368b1c80d705f42094067885a107c255406380ce02241fb83fd00c60bf417a828f15d20c940588abd170a2f0c0238179013a076c16083fb07f2063c03581f1168e302422980270956017421685dd0b960324067834b1795019e8b981ea80c7027404483f707fa08e45e38bfb0606110457c832501622b0c5c581db00ce2dd42459077042e12ac3a7845100c62ffc023835b0bbd019e04e81db088217f40f8806300ce2d2c0238bff18120d7c2ef40898b5e1694277830d07fa0fe404482eb178e0c341fe83f901120bac181832915f10cce022804700c50ca604e844107fa0fe41758b8b00aa134c87d8b4b03ae00dc23986af0cb20b341ae8b3683e300a41008651017218040f88062861b0c3417a82fb17ad0c3617e8ae921f6027402a82f509a62e1455e8b4703aa00a422184730d62182432881798a822dc2049c9a10a2e267a044c28f0912024c0448bdd02aa05e2163c005226505e61478adb085a1224049848b16ea2e2c044809d08f60fec1fc8321117e0d2c5f88353178e0afc0c7803516e617dc32d84f30c122ffc3289189169502261e6817915f20224073815c81270a3c17e809315d1) (ReplayFast.packedGroup 6 0x91e0d680750432091c0aa8fc7035e12b416780ef073204a2123c1ad00ea015c11982350096070c20d82490cda091c0d1854a8493063c3324247835a01d402b8233046a012c0e1841b1f4e109c10c827d04ee1494131851707ed08667c98151043106be2ce82470492219a0d3ce0d1bfa09bc6a84075842e02f40d783ed00ae01d4087c421021e40d40d3407580ea06bc1f680570cca06b412b8f930a660e6c2b2425780e2055420181af07da015c0d6815122f2109421683930a8e022412d8b6b206227420d7c0750a163e7402b86650a163e740d6853304ae3e4c02b850b00ea15940d7911714be02b419f450b835a142c299c1a10346001c8cb450b80ea06b412b8f930a16170c72782b904ee0e642b181290a3e10ca285c0570cca142c15381ae880b0e3c202450b84ee09f415385530a2e355212bc50b1f3a18bc0aa81ad1f8e142c201807500ae199412b815b1fb245e42c686330a66172469c839501120a1c45f8129051e17e212bc1ad0c5e01d402b866504fa142c7e382370c6a0cfc866859d04ae3e342de84090d2e1b048ec82768c6b0cfc69c462f842e02f40d68071014a142c7ce8057046e40d40dd8423811a108a285c40300ea06b431a862f045a199431c85c30a160ae231cc27704fa3f1c8bc8517085a18cc13183f68c5f18bc85c46358c5e01c405290388c5f06b4114815122f201ac2128c628c5b054c31d462b89463fa230bc3ab069a015223dc1a10346001423d434b8696176a03ac1ad095a449c262851916ca46c403a805b015201aa2cec853049623c21fbc2a70b3a383476a815510650d061c9854685a303240e1425790fa092c4ce41ef8c5e1614315843f225a0b443558e111c2637fc1fb8e0e835b06b40f784c5063a3ffc37385c721b62d940ee861721d606cc12b82f30dce012c054817b02ee408410b80bd007e00841a080e484af06b40f78ffd098a0c747ff80a90cca456437381a90b8e436c5b282ad03ba185c46090eb09a6071c10b80bd0abe056431683a306f2095a316c201041a33e467d82f519ed095e2c2862b087e44b435586b10b9a18b487b8257010a30a2318cfa91bb518be100820d04da33d2168c5850c5601541688c5f05fa30a2315ccdd0406377230bc1ad098a19940f786e70352436c5b281dd036640847fe81c702b6055488d88bf04c219942e382ad0781178619685e1040209ac1388e708bc317841378c671c62015470e45e198b2380402a8e0287830484343832d075613742208054824304841e082010bc239f41af8e808bc30d741b08e8887830f04709835f1c310f061ae83611c5904860908477040222146a9420f87820d7c1ae8f35041e38621e0c3c10bc23d5a307c35d068917ee1a283611fed0d06047815d06ca0e8c1a083ea8bf30cb47f1834504d618e22a1c0ef068909ee13d8543087116be5318fd0886b10b40fe41ef835a07bc26284350cc915c67df83bd8bf20ef46aa83610c1d10d6229915a877b17e42fd8d550c1e0844225861683df07940f081b5036606dc0d481ad098a134c0e390eb0cca171c1518519055a07bc2018f9522b60bcc2d78007002e10ec7db838b01fa05741db83bc8827233c46688af0c4e22f21decc27077a1374343832d075602dc02a860b0bf90ef626e86870c0a0eaa0f7c519045201ac2e384c50112456c20f81ee835b06b41de84350ae234e420946258c2e081473a8c771ce6015473b461d9cf2081478746138076023a21ac0a5204610d406345f7a2ca408a1dec1ad0ac23f6425683bd03e5154e22a8633234e3db21dec1ad0ac23e4c86d805720d212b40ee83bd000e096c0fe8425085a18cc2a385f70716154a2fbc5f70c3a08443098f588c3b34cc6a4815f1875185e77f8efb193e015478546139cae3cd40af8cbe8bf717e46aa8d1b06c217ea307cc991de23bec77c8d1b004e248a306c03b20e910561b38414877b085c05e8f6d083a00bc1de81fc8ac315847e2460b86ae0d846a0460181c23f822feccc919a20d5466545fb9a36348c6188d1d124e01522fcccc7042236822fbce57042233c22f5c5eb06ba0d7c77e45eb9dee0d8478445e586b636722b8c1dd0546015c11945038a0600d41b08f5519723ce44a28c428a07329c7958f151a5a009405b8c42835b06b40f242d198c2080463c41ad83c20a84151805717620adc83485e5095a0b442a5822905e615941c5853f035a07842a58229036e0a841518057176200fc2819141086609bc1388e050422335a2b2c5270aa610ca281c2a3056e41a428181810a8e159412d4503842e02f41bb8457031a017c7f8857102920f22168c1e1036e0a8c02b82b720d2179425681c702aa2b840a8815b05a23ff488b85028bd3137434383ab00aa0cb2281c5530a4e0b3c7fe805705e6085c05e84490bd60224192838f0a8e140c2f445eb8a4e115c2248553059e15c4192838f124a17a626e868707560cb402a835d1fed0156023869f0bbe1954125805485a308a412d917900d610b40f742cf859e0b422f3c8bf011e04740374491892202222f2c1e1036a06cc0db81e521b63e4c02b8ae12046096c0528217017a15648bc842d0a8d158620e9178835b06b466082111ab9156e2ad8561011117861b0835f1e59176e1bb83a28bb3121c11245d79a6e0d5469a45cb890e142a2d8c0750465122e24584388b5f))) (q (q (ReplayFast.packedGroup 6 0x486011804b017601240859127037e0724051839109d615242e384d3117e055411182b90d0e137420786af0cb2172c257841f065a0e640af900f0d3d015e025904280ab003c2d24049814601540248fc080ab028c2e382b90046015c051804b0176171c24191e502c606bc8ad84af05860a2c14381c90242055402a8429065906be02580bb0046015c05185c70906479421d841d03f601540d781219182145c8e940558176028c02b83170b8e056c0aa911b117e07c4196868709ba0eac0ed812100a9058e01180a30b8e449c1538163095e10b41a082c282c7008c02b80a3009602ec2e38483224e06fc0e482a7062e479420e81310736477c0fd88c1028b054403782c5000a023a011c0a30b8e0ae405185c709d6012c14c8203011214bc151831d224e0c5c87581c70176051487d917708a63db40ee81ad095e00140048023049e10b4286854700d60de41c5838122a607bc11e81630306150c5128a210ce6289a0f7c0bb0826211c1a28fbb1ac6140c621815f06be3c620a2c2a30532028c18e84eb224e171c18b90eb038e134c02581e1035205fc0e282ad02ee05140a38519000a0044110915904462304102834d0716017c0a981ee840b03f48a983c08407449c24384af08a607840bf81471f6d08063188201041a33da07fc18d1fc103ae2c28201041a33f2074c13302b902ee19080a3809603ac256820f1f3a028c0748247086e0a64885851705720a942d0861d017643e41498fbf1551028e25680eb0096451481d80a302c2152c07f82190346106c0e082030422081426d8c2d03b63fa210cc0eb207645142d6820f095a012c0b0854b05323e7450185a1052602ec0e380c704ee0ef20bcc51702f1083e025821901d2083c12390db086e189c11f88c3047a285211fc24b047e227210cc4ad01d6012c8a2903b018e028c0b0854b043206f40d1841d0406187c108820519f20bdc67b4219895a03ac025914502c2152c81d81c721b6086425680eb009645140b0854b01fe07741678211040a30b467b815f19d108660f182190ae20572167c4ad01d6012c8a281610a960774101c4ad01d603fc1fc820309ce38d2152c1f903f6001c20e8f6c841f35cc107424795fa092c11f88aa843341240a7841b02fd083e45b823d141506b60c08fc881ff03fc1528d4681ff080c1088e8a81d7012c07580ff01d20a648858d39007646240a8810b117e056c047815500e63f1415c806f0842107c2cf811b07920d2a085c5c3066503fe07580ff032600ec12340ff81d6442c07f808b011a054410c40ff817a0b8411f876681d7042c01d80eb02a2012c07488bf011e436c007807300da3f1402b841b02fe078c1508313080a0c92075c0b10216462401d8193009612b40a8831f0632031409480ff1f8e3f140e390db083610ec20e841f005e05fc6108f9f03c60adc150808b02b6055408c8547011215a47db83c5064e03840108fe100820d3407581ad0c42083c5508a5514d229e454885b910b5083e1c4820f0a2e19cc1ea81851279083e52b8637129506b65198a3b1472245c252862881d7012c11f81ad02c603ac51b8a13146a189c50441639232243448d8627121d03ae2df80eb030a40f402e84090bbe177434c8f6f02c617b425086e51c95058e50781631479042e085804b01d2071c0f081e507f60a8c0aa8221038a19b420d84270a4a0b3c22488bf02b60984107422182a20132085c4ad08920884025831f018a022c046815102b605540fc806b059e0b640e4810b07320fb41a180ef131608fc4b4410b895a0f9424a810b07361d9c16e89030cf224721f2c04b054e0d0c07786248687197447842d9809a06f2107c20f0bc1088602581e1018a0c7c18c81e505420adc0ca90db011602340a8815b08d211cc03580c9009a04647dc802104420e8a064c0c902fd09de0c980a1007a056429880d90493077c31d424782a2022c10cc4a9025106b623b8205114d063e145829f00ae0222094c0c500d502a663d834280eb3dac212817e809701d40d6804b025213142e386650dce3ffc0d48f9d16ca0b641458283055a0b0c257843b015223040d7883b031e0d342f441af833a16140ed8c29040631520c7c217017a157c41d40a9825213142e380750dce012c5b2828b011215a47ce866503520ab414182d9204222c418e81ad02aa02a426e868703b623d4477809710a502a609484c50cca01d40ad8fff01523ff48ac804b0b8e1b9c5b2828b058612bc0aa843b1f3a06a4156828305b20c740d684dd0d0e0cb40ed86170242263c41d898d0c822622094c04b00ea12b4094896b07da108402b80d7046a0ffc01e80390a9504a60258f9d095a012c03a81ad00ae408c11a827704fa05ec28b81290b420adc149861d0176149c07890cd069a10ec3124129835a01d402b9023046a05dc0258233035e3ff415c828b011204a47e381a3034200f40ae8fb707ca0c92094c05700ea06b481184ad1ffa152c0aa82cf01de445c094404b80ea06b40c783ed00ae08cc11a804b049206b40c7807507da015c11a82330096070c20d81a3084e08641fb854b02aa0b3c1cd81290a52056c107418f80ea06b412384f70a96063c03a81ad09ee0fdc2a544f78346068420d802f000a070c11943f78cda13dc45242578096070a123c1ad00ea091c2628665031f1b9c7ff804b031d) (ReplayFast.packedGroup 6 0x392103c023040d0d2e011834a808b073c02241eb8b6e07aa0bbc4870a0d01d60bb8074800710ac001422d891e08b2245c197091517f600583210f2d17ee00583210ecd0b5e15f82d6808b136c022420582a208122bac4510ae905be011816e896f12d425b85fe8ab7156c48545f99afe09bc74a4565804626ec44c824513fd156e50089cd0c6e27ea2a9c0fb01ea00821a8c5530aca156c1a8454b93c2270463989e481ab151c06a422d845a3daa284c54b0a1224aa2f8c9cb1212345c4fc45ed836602ca282c5050ca5091e2d08246889b037c130442992ca3702064c3c9043a0322213c52102b90bf60049147084e452a167c44d0852386421f8e1480c708fc03182cf05ea30ca11fd04503aa0bf2117d10f05e608bc11f45eb853205fc0f045e9954600522f3c1db03ae31822f2d03b02fd178643c88831102214c0bc887c86470a6419145518b7a15422ecc1db03ae31722e5c73b016e14ea2d7cffd118a20522d5c7bd06a6206a2d2c02b006a30f22cecdef1d6207646414593988231fc1378c8c879f0f3c0de43a5874a319c0ed8e308b1b37d476381d9190d15de29880c68a4b01dc8ac4417882e14922b8cee105f234621b5c00706d5141e2838738889b10a422684431e65154e2b885530aed156e0ec855a8acb32cc2b881d90ac91616008914a831b06347f2435190b20d422bbc89b1c310d4679383511e6515c6716888b1c2515967aa8f2b06aa3d2a2adc6cd194a0d4465645599f022ae22aac1470789154e1ad834f1c4d134613184d105e5091e2d385ab048d152e24488ea8a8b0be41828f468553046c2a2838b055242ea2a1c711200236e41aa8daa843729ec10d453b8bfa182c39a8d32801f003c0b945339a760bdc69740d781ae07c2296ce9d1a0a0c0c75042ab87020aaa05fc95112c6254c4ab895b017e2562292c31100d5023e047800f0bcd148e0118d831ad2082c6614519804621b227bc4f72259142e2f58d950bca368a16ec2dd186109de1ef82768a1301dc0354307860e142418183051e0d142669283011a41140e1c5838122a1139e20f8f6c8437140c27383010435140e77d8f0705ea3c0a27ec177009d13de46886b089cf3bdc17d8ef2860f3bec77b83071a35132e65082711889131e854895e89530bd475e4495863a12b2154c2a900d5084e6458c57042630ba249c30923691246015803518890f3e0a7804c85a70f3c2c982d2891b037c13344838e0e1c1205ec023017911de0a8806a88e7106c804434584ce13440f840bd817a1d2c121879681bf036c06f4333813a03f2156c2ad068a0d7c1994433828e11ca048cf61012210cc17a8d1e88e70f9c0ae42eb88ca0baa1dccd79069e35f2154c3b90551112e6bd844b1d7111a62808262882735dc753826f1d21004e2098d0700263aba209c41306020c0c68844139d920c14686413f882604fa232c48d09211186021822288bb1a3c1da86ba87f30fe401a8031198507e60fc8790889709c46f844378996171200ac139002910ce7b08d1a8827104c8288d1088270bdc209442182e60bbc17685770ab5104e17f8d0687ef00dc1fb440f9da2360c1378e988813022430c8762880b255c23889e487f73a9c6bb83611d390fe6683802d1af10fde0188cd487cb36046fb826b1d2d0bf61f283f71c260bf466d43f785ea0be467043e599be383c1818e1e8413008c104412d8b6a04b2114c0230dd5030e01180c280eb08a403a43d5804613f21e7c02308b90f26284826285d3131c17443c1806e43421decb8700150cee20f841d067607f2125c24b079d0e262dd90ca816b008c05a43599aee37b41388ea6840f353c6b482071985010e0118042869737bc75982131a0d0d0e6bc8def04d63a4a1a0ceb51bde09c46bc433386a6183c7944329801e070216fc1850b5d086e17b8f0081bf037c0354045808a118410d42dd99320c1464f42cf85fa018a13dc3df04f50abe1578c3505ee30e2157c30505f232c2156cff70bf63c941a242a981c20a3a149c1d51c5109ee2dc8fcf23ad09de2dc85f1202d091e13d808880071704001413981ce04e211fc2a904c108f631388fa84431314232407b80f60bb210cc04d03810846045808d004101260a38048841f0edc1f54049809226f2106cd27060e3c22102cfa30c5905260a483c48303060429142039bf6081c7324201850a04720fdc1a30342106c19441af804606bc75941ef914607ea0d7c0230de9063e01182ae82c73974683820b1d650196011806482bf008c72d8ea5041634120a0c0351a9d04ae681853b1d31048678c8da506b23c4a075c5bb0aa902ee225844f0dee38ca051c1510251015e04585588097124c0fd4049858615e2017c15300d5008e05180230096015c02485c109de00bc075802f017503ae0d18f6d03c600147ce814081770a8c0d140878a5a01dc31d40578146008c05d800b009601242e0800309de16a425f8057010e07040e491d312ea012c05d80a30b82008c005800309de16a425f8057010e07040e4839905be0fb418b810b0722147c21988bf02a20474162408783c207940c781c480af001400781ff0255012605183cb0047008c2288049014612bc27585d88047008c36780570146012c05d80230092042c89381bf0a92134c0e4812101d6103c357865923a6230428f820101da1a7c5af80871851)) (q (ReplayFast.packedGroup 6 0x940f081b5063e03140ca816901c604320b4c0b1026b005401184dd002a0cb40158044821b028c0ad80570bb502e62d484032045011626e8687075602e42a68556804b009487d8135004a3f1420f841d087607740c981c7018a08b41a6837701c2436c14c8263011640e41088c2100820e5405883191f3e01142c9840f03fe05a423f80271d623a4c75a8eab1d52017422f819109ea0b048e0404581460c8405880230ab6080c2ef8045021a145c13786811db508b6012803b0326436c18f80a307460544094808b023107fe21c8d7883970e0c300413582b6009619084ad026a009421980c70a5604fa09ac0250866031c81d815d0a560f3415d80a30642008c86d82990ab60b2c28b89f912121a0416f4045988e35ac0228dac804b0c84256903b02ba45142d68f93038e0c8486d8299056e0a9426880a30642102c1d18379004a008c032840f0d02146c490402587d6028c05881810ab6009428f83b505950486232861e804b14ec39d8543004a310c1aa8120824b07747e3410d88523cd2051c3a1014605540ff80a3863e0434051839b064204d4819808d011611e40ad8125032e10c40c981cb219a12ac33c8208821b04cc08641ff8632028c07980f7064215dc05e81590905043608680c5026211da086c10d07260c7c05183212076057415b83cd018e0294256829b059e07fc0e487910c1504361cd831f0146031c36781a3083a187c14d81a3027e05fc1c0802303b60aba051c2a122ce07941d6803d01e6028c116810d0421028e07980f7014608b61e2838483ff02840ff822d084a10b42a38408855f255c4a8895d06f625820bfc2af02fd0a46148859c89173fe407543558bae0c1479b83551e75120e06380130a4a4112162c2c509b6162a0e5c1950326072c3a5444584c2098c00484e6831306247778e3304d6371a05dc0bb1f5501e603c84350919091e1238386887b249c21e8f33088a3cc221ec43d087e3cd2022cd61008a36aa21cc5df188110ae7668cbb039e394a214ce4d1e6632b40228e808777129c42f407b877601ea1e2c1930aed0e061c08533076f151417f8f1e8767141434f438583c206542bb43819ee215146a342938bce0a4a167d03b1f260b62162ce2b1b7e09ac77342c3933a127c4d0427b84f60dcc0aa80490b8e0f54009427b8b8e01241ea839b07160c5c727827b058e22fc0ad8151058a0ddc08e86e305323f1c00a427b80920c5c2e383d504f60d94009427b86ee171c87283d507ce0bac09f4257910e225c29b88551126468c44b42038406095c13d42918bb2325a13dccbf060232e212bc25704de313c1808c4a84af32541808c90840732ac1d98ca282ff32ac65182ff186505260a4889682d31bf42ef4117822e23e20a4c023236e27f2073c76913f1012602484ac80b722fc215404980b60a8c02440e58016039401040b58a9623fa02dc04900b60c5c15080b501ce0dac0aa915902b24112073c0b500b601242e391091f820a8414c849509d60e8c07382f30029039e24a84531f8a12bc24384890586140c82240b58092171c18b91090532449c005838b0a8e0b0c21c845303c213ac04480b506d20dcc0a780fb0af201342f5886b029102d62e3912722120a642a384eb0112002c161843908a605a202dc049063a0a6401182a10ab644247e081c704060b3c0f080e70746060428f83e1016a055402d8159128902d689384d304ae0e04241873b055a00a48a980b5042e05fa12bc257055a099421442578b8e010c044802307d60edc02d815b0b95039e14c82a10046010c18e855b0b8e442489384970716151c044856902d2039c12b85f107be27e212bc5170b6a15fc36c86c7159d08fe0ef83c482d30d348848fc10532134c0e383c9059e1a1c1d5832d09ba05a489642038092010c01185c7062e44247e08299224e114c0ee9049095e122c7b682c30466151c1c2824f07160e040c0802f05590126024856300920e84101420790fa0f744414203895a0c5c18e8049073217042ae84eb0112449c14e8203053a15742e084eb011215a416191270d9e125c0df81c90792081c011801502aa05641b58290840f258c13d895c8407228c7ca81f79ffe095c1194181938227944f38627139d05de448889307a62262036c06d015d054e2fc8eca822707dc4f140e992a6258c4a8862712c101262568049062e13ac276831d058e22fc7f7912702a205542a081f101d204c414d82c503861b9a074d1091f82125c0a985e9040d035e4ab895d0b122582031cc2f03a633aa024c0490959016e444888d1132089c44940498d9e0c7418b84ed09d6044c8939109092e002c7e080d710d603a42d8829b05060a2c02d804902ba01ac2af8f6700c620ec103802304060f0a031c063047e141a06bd10902263f048938497001605dc0e480e90536060406b84810bc2081c01180850785081e474895d12c218a44b14181807e2aa40ae84fd0b6503a6153839301d2151c0244177837e0864145804882a7008c00a4113822611441b881808227449c88482070b62054c0ac805b009a2c6401f802f0386119c1ff808902ee044a103c3cd224e4424821815302b208640e4860b0046081c09c81f120c61232305c95d12c2447c4b1450798c232e41368c90891f0fbc1f983f514e10a4e1498cb6885700e407e414387360e8429340e58286) (ReplayFast.packedGroup 6 0x18641188043008a04e2037c0a5018e032c14481b9037601bc0a640b5814a031c05185f7057201c42d18619035202d483490350376053205acd39016a008c2b0835883170c8429382c102fa12b48ca8023063505f67f58a848137145c7864027830a041c29a85bb189a0dfc81e86990d2a011c363866b020e14d40c2837f031616ec85a837d02fa40f4279846d004e026c83341a7a29a011c5944019834e0064160826b00fd0066136801886cb0a0c1e441d1a31207920e7d111015e0cca0e4c1050ba9043602582a680c707240318365039e071c36783050219073e03181d103b6073c72441d180c632a40e88c6e86cb0d9403181c9038e0da40e88fc718550da60e481c71f8e30da1b2c0630392071c7e38cec80c707240e3836500c63f1c687406386ca018c0e381c91c721b3c1828ecc86cb018c0e381c903a60d947e38cea86cb018c0e381c91c72074c18286cf1c7d0d5627f841480c70d540318c8a86ab07240e386ce80c732240e483550076018c1828c8286ab071c0d081c8869304cc11641a583ba07e40d2431b8946360a17dc321014623c2081c10310fd08761b28312805b00b401380351865036e1908261043a134406d85ac855716ec18d422184420bdc17d8f2b04420bdc17f815b1a5d08861108d3b092e0eda110cf1f0602056c7a04195888244b20a6c1950845051615580fe826303140a640d791d2028c436404ba1d622c413386650442012c0e48fc701ad012e1cf804b21d63f1c133866501af171c26183d50342001c0b9813e80970fb4875826707262d940988665098643942e38e4f06420e6c02580d7028a1e4206bc95912c214d406b426784ce2d92189d101076a10b429580e106910b066d783131b8e0c046e0840b18a236c46e283131b8e36bc1608d850056136c2a68493061d0c4e25682c198a20b046e38d85062633446e285391b610c4e1898db50582371c17b8dae86270c4c6af803b064229ea160cd85058231440ed8dc4858337146c2802318a2134c1aa82c11abd0d561aa90fb19a10d5662884d31b8a361405b8daf09d236c2189cc511b8a134c6c2802305810c3e22081db10e64532160c2c11b610a3e24483b515ea0c3c00b8349051e107c27690fc82eb05d48a783130b4e2402123c119048d0d1618084a8866b3a4c6bc826f1d690c2e1e883d913410b8e01281e485c305541ac42df86e20ff48848485223211441128487095d0b6e1b0836c8597008c0ea84de80ff3a6c776807f09b63bbc26984ac80ff01fc7038e9b1dda075c22180231dba10bc30185cf225a3b7a160c44303b213da03fcedd00fe346487d8eef0602056c774407f80fe3b7418285711dde114c8ae4297876a231213dc02316ad09e6256826786420122131cecd19160ecc75b423f8c7e095211dc00b0012004445f85b2840f109c45f8266839745e42b340e3881e038c0a940cf839601aa04dc0cf004e117c2e68675096e17fc8a6833505c6026c18541f9883e106c2c29146832f0c8413d4167830a059a0c9c16b0dd1049e082812681b311c407540bf8b7a16e450040a7803a05547c480a7017e03d411d829d059e072205fc155018e007403a80be814f05540638f931f12007403a80a7017f0b8429840a781b242ec1e781c8803b01d40518155014e036400e90bb07220a9a053c0c7064214c40cb819307750076053801d040e08ea053c0d9003a055406380a701423e4c81d815906420a7411f8207017e3e2425681f88477028c18f83a2845b0da4879420780ea03d42988155018d01d619080fb019612b403a40cba1b6149c0124075807a00e403a81c92076031c7c98219084a187c0bf813f03aa22ca03ac23b007200f410380c70012001415b81590196119c03a40cb8642080c05182a7207645142d68f93056e08b41a28791052e25844b1852f019508ee01c803d0642081c81d91450b5a3e4c00385c3053a13441678159045a1e440e4895112c6254c31d83e10a3e09742108ee8840f00e407d803d1f260c840ac822d095a1e444d7895713c6090c009413b84c2098c00b843482070c8408182c11101040e190813b10ee040c1c58878827704ec190831d10fa146c45888710a6e1544365869d040e259a09dc32110a60c5c43a8321063a040c09d886f0363171c727413b864221f41ed85bd02761a54335861b0f3608ec13c81b10a32027a11dc5bd08021a643638871216208ec27d8d1685830c84081839110f1040e08187b3064217042778e4f098621bc43a8883063a21f42dc83990d7e100434c86950d0619ac8268b6905b621ec8a78327035621c414e8b6482070c8444188810a6a040c190869d063a475c43e41038d96040a15dc5150c7e33fa157ce9718fe07646f5427f99aa30bc0ec8d0e845b451406380a502c1080e31584c683ff0e1c1d141918ea63aca086d169085501d6090863a804b04340128321032219b48bb829900e906460868025032200f47b680c7083a187c0ac863a832300940a78159021a3e4c06385eb084a187c31d41699a260c1475a413581120a2c1eb410d82aa0092071c1ed06023aaa025c04b04fe022203acf9300e900960128079864212b203ac5e503c10116142807900d5009614c802503c202c40718c271f26031c03a8791008a0adc0644045808a0052071c299004a078405882b701c6032409a40e3a1b6)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc32f800100b902d6000806700562c841a9815b179900ae000802b01a219dc32f805d82722aea015c03117a62e6a000c001069e0d5c1a68327005602d4068402b80ce166c0b281710b1e03b40158139008e199c2e685e30c121aac0a6815716362cb40cc816b00762c440ec8b63032a092c02e416b8816019c1fa83ef02d642ec0dc8175043a29020dcc0310a1e0fc40b2858f07de29341c98391127e097c54a417585d205d420b8073023105ae205803107e60fbc2478317086e2a2c59a849f151d055e033803102ae2f4c5d0414d80ce2cc40ab8c0e81db019c55581571591000600086530b9a03b2000c3f107e602d4198832f0002104416640b58cee197c076406782d6102c033814d0606083c59681b9029a303c05a8be283730534018834d03720d741ab8c0109fe06ec228913b176d06e6107814d00ce0c0c596416b837206ec169816a837305ac16981b907de0fc41f98a8907160faa0dcc16b062e08c41f3816b062e0f341f783b51f5a083c0a680310a1e166c2ca858f07de2cd45f48915016a2a0454184e11f6615f20b5c20f029a019c1fa83f107de29cc0b5830505560ed41f38a6d0372245459a41b98372019a155c3f507de0fc45398147041e05720b5c3f107de0fd4539814d00ce00c417c830505562fe41f3816b086d083e107815905550b4e18b84ac8557053403382f906062fca118c14d00ce0be418284ad17f1087e89b82ee843b00c428783f502ca163c1f78393072224bc12f8a76841f056403381b90377053403383050606304a0d3c667034e18240428b62829b019c5e08bd111ba1984334814d178a1734355845f157606e44728bd4837300c4228848902d612aa0a6c03105ce0bfc5b78b3317a903b646e81391599019e577806715b203b40998aea81db00c40a68b0906022bfc5798aa70272198c2e9840b00ce2b641ba80ed15f606e41d190bb1ec62b9c068c4f901a20cda0dcc0310ac62baa033caef00ce2bfc1808b09006206e457b848907f9019e0338371006106e6033803103720dc457f41b985ea2bba033cb0300ce2bfc5798aef06ba02d2033caef00ce0d5c57d80ed881600c40768b0905ee2bdc1da83ea81db102c27f84372232083c275822480cf019c55340b583762dca033caf315de04e42e6865316e62c0a018c031016a03b403381b915de2f341af8155164106e603380ed006206e405a406781da0b4c10e815501da0b4c10f80b50462019c1558b2c85a703b403380b507e20fbc5ea8bcd0af60b4c34883e285a7173410f813917810aae1808b3483730d6c0dc815515fd08c611882ab06022f8a155c06717d108c609c8f8705b5087e0768067033a2aea10ec03100ce2c241808afe833b2b241808ad081db056c0188aef02b22b640188035016a0d8457980ed160500c6033803117aa2f045e88abb0a722e0a018c19d016a00c4033830517d203b41b0835b166a0564609419d80ce0c1460d4067816a06741188067043a00c417c816b11be2fbc24484ab180a114c5a68bdf158a117c46e81d90b9a0fa210ecafb11be00ac5534067833a019c0a6c14d00922baa0a6c3f507de0c7c18c821f13b5019e11883f507e20fbc10e848902d6019c181814d063e0c6430f8a73091e136419c80ce829b019c02482ab062a05341da8bb685570c942928395071e18020b5c3f507de0c840b58317063a0214464421d84620be4256821d02d508c61fa83ef17a22aec5d58049004a0c7c18c86cf130607645a2421f80462b8a10ec023171103b607681bb9f0e23720dcc35b06c22cb20cec4ad063a067405a83f507e20fbc0ad815517222c5c1af83172236123c5398a6d067215520cec02302d5062e011816b095902d65cb8023016a05ae1fa83ef063a0c5c4ed40b5816a12b4611414d8b360fc40b281710b1e0fbc4f788d704962a4a05acad5029a2c345ec844705ee2ff418080b5182d05361828bd882730fd41f988d2820f008c01b83f507e60754023819f074e0b5205ac02b02ae0b0410e8c0b06ae23642e98656814f3f1c7c981fa813709ac138807e8133029c51080990722026404d8913143e041c02288a1144e1bfc02c90db12d1029e1ce809881370e8404cc0990136012c489409b8132029c308811f144a0114450838f144205ac34c85f3029a01644b4809b027202d20b5ca25071e0954510414d871e28845128045114216f485b816b02721ba2053c31d1441026651180a71226026451080451142217434d86b90d321b1c09c8a25029a25a423882ab01d7165c075414d9442244c512809b016b0e8c74e8ea31d3e0de410f8c80813301144508183144a16ec18a8a19013212e412589ae814f0e7c5108a23008a228442e869b0d721a5c3608a2718e20b4c4d7409b853218dc502404f8372013a022c045013602d429382e2808b026c0228969219a029c022896900c6028c05a809b219a0a9c1418a250642288c23883e50273008c4d7409b813601140518083016a28941908a2308e225a40658d3914421c0c513409b8272011405a8a250a4e289c012809a827301144b481fb00c502d602290db12d2170c1908a23135e008c0ce8f9d140a036c5138a1104ba128483c4045814a01bc02280a521b6031c2e180b91f3a2c540a8804d05a101be05183330072031a022c18b0a4e029405180c7016a032c1538fc700de) (ReplayFast.packedGroup 6 0x1a640c385f30576242409389ca80df31943258caa8033004403780430c3206d481180a5077a3e4c0988ae1011a084406f81fd083a18cc7b68025003101be1cc80a500de004402180a50c3206d41de80c70422038410b804502b60ab405c822482cb3f1c8c4802481b7036c052844c822741548ca410f84d63102074c63322f1035e01e8348806b00dc2d24033806a00cc68a40bd861605944cd40ab8d7e26841f08988805736546cf8d7701d200ac6d08c4501ae331c05b81db05f2366424485c5017a02ac0238d96817b02f40158da1069a0a3c0e640e981ae331c62284d31aee02dc0ed84e91b2d035e0ad80bc805712446228d9f005619542e78d7709e2365a05ec0bd198e36741818d94817b36746ca80bd1b2a3674256831722360bd46cc40bd86023682015c447059a00ac1a682c11b2a0c1417b8301198e36646ce807305e21e641128d97188a367c6bb84db061e0c2410f402b8a1e0d346ca81cd0a160c1417b8cc706263662008c02b0022008c05e895d1f3a254469c85c30086254c179825d072e258c4ab851f0ac601fa05ec02b0b8602f42ae82b8817b008c0158011017a25642e18043011215a44a9896301ae0f748a440d78562008c015801107da23a40c280e90b7e405c7e8869509aa034429e8f9d12a102f61c8802b804600ac4a98023005602f42b78962817b02f415880e901ae008c015886d0226257442e869509a609f42dd80d109aa135c1c440bd8056008c07484d301ae09f42c8886d0226257442e86970d821a6436385bb12c6145c2bf827b08f900ae06b802301d20934269827d1d1a02f4021817510aa2264015810f110d00ae011802a82eb03a406b8023049a226406b8113004603a4126889309a609f42388517047d035e08980e90046028c06b865d02ea090c4da89b90e0626ea0bac02312c6044c4ae8961014603a406b87030cb9035e0ca80b1022603a426980231f263f1c866896112ba035c4b182550a2e05d413d823e832b028c08980e90086008c0cc865d032a090c4da89b9030a11c411f837d0a3626c41c58044832b010c0cc80e90046044c4ae80a30cba258426982550d321a5c36386c112c6080c13a41758d2e1b0434c86c7004609d44b14113808634e4089819502ea06660cc861882eb044c0748175049a008c1cf88548333028c81180a5067e0a9a0cac0e909a63a34051865c82270e540ca80e902ea134c18f827d0a36044a0cac0e902ea090c2698195072a01140894195869a03bc29382c102ea3e241d2417581d2008c4b085bb12c60e7c474839512ae145418f886d030603bc7bb40e9832a008c0ba895f009623a40cc8951020a2574074896304b24522074c02302ea03a40ccc02302ea257c02588e912c63e744b08517032a19044ae4195804605d418e895e82eb05d40c9c043031b2d9413c866482eb008c00889fd13a627fc2da818d032622540ca862713920a6c4838059030607d44f4838f13ee0d8c0ba4195804627fc008851713f9064e01189ff002227f428b83af0046028c483864113fd063601189ff002227f469c89f70a2e06340518641120d063601189ff002227f428b8895031a19fc83090cc831b3f1c86641758716278a085c063038e11ec86681c708f600442e1822f0216158c00a40e5867a0392085c563038e170c00883ed029e01340e1847b045e0abc16c815504fe0c3413684f51be20afc08583910a7d042e6fb843f08b2085c7b38dd70dae449c3c240118b8606340e38193053a018c1678175021600440aa84610ac617a20c6c5c302e2064c14e819502160e641c8856300c6010c11785e902b206341a881138046044a0cac1c70006393c0df806283274334085c1c700c64184085847a8317132c62d417585a202e40de4171838e09e436790cc82db102c8a8416b9d6607b475540b3868e02cc132416587be265a00dc3a10642099c0b283b102d60c5c0368391117e439400d829f023a11da0b5c321058d05961338fc716ca0c842e083d50ac622fc163831707220e840aa8165098a01b423b82010029006e0e8801a82cb099c874415783de07f20a6c897028300c4443413980521bea083c023042503b612685bd00b2064c852400180021a92068c0010d45033e0aa8790816b02d40a08dee816b00dc0198d7880cf45dc0f2405d8b560ee43de4031913200ae3138888800300045e08001006200ac5924031816a00045f38067006201745ef8367227102d60008bae80cf000455f405d86ae236c34f402b82aa019a000c00100562f245c6805d169a113c0838ac480bb00040158b8d00ba2fbc05a8c07158a04e42e686ab09e2301205ac03108aa457202ec00100562f2401882f7180e0b7c17a8c00805700ac55d813900ba2f542e686ab170613c45e8405d83162e0a015c05d005600c41b384ff0a52158c5dd405d805600c41b384ff0882117c46e85cd0d5614a402e85490ac62d048d28ab680bb019c01885291f4e15240e38474805700c41b3802b006211440338c1b04420c041898c0e805700c4228841d06ce13fc033802b00ba2fe47cd8f9f077e0c44067405d80ce0bd40ad8c128057019c17b83010056056c5f9402b91ba173435586530cce178c22f803108aa11441b380670b3205940b6858f06262d4401b83c1033a46940ec85d522290006000805d00562c8202ec0b511b2)) (q (ReplayFast.packedGroup 6 0x8601082f2814b269406788f1017a262c0688977020a09644ce80a510fe060c077812d017d03467ce80bd014a033c478898b134a21fc0c180970b6a307c4c9838f133a033c47889a5017a262c3c6897c819f269405e898b073e26741ee80a510fe061c4be856f0cf902f64d28399012e145c1ca899d017a190447840bd8732025c4d28517014a21fc1ca899d030e0e341b78992814b269417d804f12fa15bc18f899d030a409a04fc0810441008613080210899020626d805b804602ca02bc1a5000a0bf2027c9ff0102015c483805b13fa027c4f180ef009e27a48ce8c6a813f016c7de408180b627f41f083df0bea278a02dc05b13ee27fc04083e11b8502064ff804f13d214d44e985170ade160202dc9ff0b7a015c483804f13d202041d440578736278c1cf89f713a6089c4ff404f8a9e013c44a839113fa0e3c4fb81850166095434d84b100ae257c02c90732149015e1c78391023e04f41c789f7072227f412a86950c3602cc0278895030a047c4ff805b13c617445cf89c90a5e165c08d82950bda06a405e404f87220e3c027811f0245013e1c889fd071e27dc05985fd0236095434a861b019e0c644ee809f136e02940278056819f02cc7c989b7013e0c644ee409f813e06a485d86e3090102f634989b68167004405e8299016634e44fb40bd93fe272400890db13fa189c4e940b3816602f41cd8906817b27fc00890db0e0627f2059c01121b627f405989fd13c60f6c48384c913fd02ce4f180a3112a061c4ff86470ade274a02dc90702f230fa024c1d30501009e49089e31242127c4f3401d804e02ac00e83e112ae25ec252856f073a025c41d85b50afe1b6436390b5071e261a00ec02701560e7c00e898f110623d44b1808501de01241ce852710760b0402d8d268093009c4c780ab073e23d4077801d1106258c0428011227201241ce883a80930b0402d8d12804f0e5401383df003a0f3405e814705ca01240ae8fc70022257403a84a5059202b613384ac80930b9443e800b01f603d40aa8147213200444ae81a1094a02141e180491a21009e1ca80268073080c1644027817a051c1e6801d110626840c382e5004e26940598011095a080c4b1898100ea3a640428fb5064a09744b980ad099e00e44bc40b3802212b4049c2031d49009e00e8883079a02f44b1808500220b94013806d02aa01d400a834300360c047e082c8804f00440a382e502ba01d47c48375078500761e6831f015602f404989a1014623d419089a50eda1dc41a680b1095a080c00e8097004e2652049c31f017a02ac1e683df064226742db80a311de0b0c0a38011095a007404b809301660c844ce85b709ca12e418c898281671adc35a86830d8202cc2bf8569078d00760a380110b86433c00e829d02ba036c7e382c8817f0e7404b40b3864e0ce486c899080031b1c00040878f0a076c0eb8c6480cf021c033812f1f1203cc07b814f00d60ffc0b080cf026605540ac808701f20fb42938113041a3c3a043c13300ce03cc07b812f029e01ac1ff8087224e0862043c0f900ce03cc09783a102aa05640088f89010e02cc2ac85092089021e293824080cf04cc03381e302aa03e407b80a3001605640a78215009a021a036c06d21f61992036d0fb0642130c26282c700da010c01d8a7b02b646240aa8f6d083e12340714037806e04e2010c321004102e619181e4815313140fb409792c2025c4cf831d1346269c18f8881010a0e7c479818303d60c544c2409792c225fc4d3856f0b7212941ef85830db61a7404b88810146059c479407596aa081a024d1270ae900e611b828900d5006600c8011054200f40f24019802200f40f2801100ea0a8c00c80a9001a102c054800d0086172403a80390012001c0248315072a18ec0a280af840a0922054c011053201d4003800501520c541c780af0a7d02a60088299054601d4038c07d0046048c0388d5a80fb008c0a440718046050412288f70c6e26a201fc4ff015100c626284c109860ca40b94021898a130c831401980920f2a006c01105420a641518023001a156c09180b9006227e400882a30046006444b81870532272c02182a117620ef405f89d504ba01c403e803f0092034401082b705e601fc0d68633058a072c1e9823513e605ec07240d1801200ec13083df058900fe1de815d0b6600fc0ee825280fb0ef40038ae10b6501c60218bb100320ef42af8553046a01c4024807d0c7502fe01183e713e61a042b682768063008c091855b006223e44e38185047e19cc26d859104ed00c6011855b003200c401180e6806314dc01180310c2a3fe42a840b98046156c00c8517112e27e44e58909030e02fc05c802313f20064256868107be3d4c19283e70b5d02e6289851d020a008c00c8897030e1e843ce85b70022071c26d84d70172164413940bf8046101c4fc40b985661a6434a863d01a20a042b5845a801b004415182a10532006401180df0226156c05c800d13ee224c4fc89c7120a16dc29b81830391003601180bf07ba100434c86970be61b1c36083dd004604c4093800d121104c601189c91396136c12840df93ca27844e0863711fd02e60088023022602e44fd89f7112627844fc85b705320a844e3890501de052a05cc0230226004405c89e5047e0a8404140b9804602fc00882990542156c1ee840104ae) (ReplayFast.packedGroup 6 0x7c259803102e6018c03b80cb129e1d343a4895511d2000c04b896300d60ad40868051223901ce039801704ce1e4400781a303421074003831705dd01ce18b8f7480db02540604017800a064c133807a801f005c0f2806d001d005e002800f803e0c5c03e800f1eea01cc04985c705460a64875818d05d605cc00b800700fa01cc0c982671eda107c22a8269032e0dac22e840f030205a4095826f0a45003e0c6800f017101f61338193027d01ce0c9807280f33bf469383051e1d01ce1338f8a80bf09c40154045808a02b464f404580be0112032c13b054a0cec83481a280bf3264180815b1935011624b82dc806f12d449c40358e8a31342cb848a8067015c291836100c9009e00882a10742012c05680230736050c089808a803f099c0d840018b6a14d40009190802b00d401b8032800b00140aa8279056e01f40598011008607c415182a105320f2c00a91990d0e02040c44015801a01c2002c15b04f2001418b8665097e007a002c15b02aa00141cc85630d1e0112002c15102b6055413c8015000a01cc3cc8027062a0e3c20681df018e03fa013c27902b600540aa85270d1e00143cc8151056e00e4188847704720e8c15481150446009a00ac15b04f20e5415b8039002a00140aa815b06ee0e6c1c58799062211dc070805f03d2022414680c30a19005601c815b04f218cc00280151f35009e013840e804b009403c40cf804a0532020c02502ed002e0058040809b0094026401b804a006a022c025008901c60128070819b009483140cb804a040a063c0250475031601285648187009416340bf804a29ea059c025117d02c6012886c8157009444640a7804a2262051c025112502860128854813f009444b408f804a221a03ac025111100ee012888e807300941924015804a09e40a382e502aa01d400a856306ce462423986331572072c3d98ffd0bd60094163815504f200440e0806300710056005802505ca0adc03a8155028e09e41bb83390076115c06681010ae610940e58ffd011e004400a408f804a09e416381e1026a07a400a809f031100ee0128fc700760a8414c808e80170094005403d807a02aa049c26721c901fe03e90fb004a00ec0ad8a7b000901f6012860d0126010c0368023016602340928fc721f600940aa918904660a84151829900fa145c038844500fe045c6e983950301024e021808d024a3f1420e806d004a45e41198564811b43ec012803b02b6086a045cf0f01023c3203dce9d1d4a056c1808ea080f3159428b807c80df01bc039800480df0094309406980463a64681820b1cb1015e011816280ab077402b404d86d6073a023c39b022501061b580be805f095434b86c10d321b1c28b827509b608fa016c28508d1009603c832100aa00bc0168041008e008c0268069004a032c319834d00de0594063861f02fd01a603c802d193e01360238023064202cc18f8079005e00b402084db093e024464e4047864201e4017802d008201546418c8b0602321c7df8025190101060088203191500b60178079064202c40168155009a0104008804704063acc76680691d6d0106016804d02ca078414c802500f2112418c8055063e0c8405884730c663efc7cf801f106e003402082ca809b00b40178079064201340f28011012501360268fc6805b00b406380a1228a40ec2d6807901460564009863b03be0064116402d818e40ec017805500f2028c190802d02ba0adc7df8025054e0044101813f081e0a1c0904047869a00bc02a80790642032c293801104060642016c31f018e02848a2903b0b5a00bc02a8079014602c415c81f30b420bbc1768633087a00b41a681ff076a0572016c0470b0e00ac03d8ef1005a1812023c5df008e34741828efe80f7161c7c582dd09b6118a026c15b0116031423b808d02a2055402a831f0146459c0f181e5023201348c483a3042203741bb402f819e018c05380a3038e01541538289063201e418f832100223f1c3c4829105ee030c180807b005d030e0618220819f018c0e380792076031c7c98219084a187c06840a780c6071c05390cc80ab036c86d90cf0b860c647ce855d0722015403c815b019d036e86790db0b860c647ce855d0722015403c80d1802204fa067c0110009030e6f981d91909021e04390d2808301040e2405581460bac23282ef00aa1b2205fc247074502ae03388e081230a8c14c82a10ab502161838091091214b400881e7095d006e00882a30035020e3938d4e806700cc6a9407b864a01ec0944045810a0fb4041839d017e011405580c307be0fb40418059008a16fc7ea839114f9030e02c85bf202a1a5c36080c313ce04dc4e740aba1b601144ab898f015641b205fc39d21b62624054c5c305720a740854085a1b63e740858876808b278c02288cb010a008c49084ad1a2202a405280231f8e251a054d0db02fa149c7684045809e0c7c0228a81150e248418c85b907be29bc25e816f14b900be149858c8043117c684401f800a3e7c009401b8022003414c8070800b007c1a2816a80070294133839d014a17ec05f8399005e17047ce800300360084054879109de130c0558004805f2574474895712c61e344a9400580220c840d08f8920c20014004824f02a60e4408e802e817f17047ce800302ae107421680cc817b00446208c7f04de09ac646906118ad))) (q (q (ReplayFast.packedGroup 6 0xa6c00583ed023e00141cd8393001a006200dc027003a008200ac017000640b42d182a1004e002c0048023206200ac00a813b0286104a004c00700060fb401389fb13f2145c0a180508007006c0018009007200440128f89002202f4012805500c50026003801b005e000c0088009008900be05480028037001c017801b012100be00b800721b6006c01780230056156a017c00713f5006e00b80ad005e006c037402f802e02b40f28045005e02dc0468de71a4900b60278a01005a258a004c059001100b601a89cc801b013c42e869b0d7201940c384b1007e1a6431e86830b7e11c4235800d0f3a272c4f583dd021206ac815853d00920cac87f82d7093200da00ecfc71f15006605a8005004a007488a85dd0b9a1334025401380260062015d069003100160028df6804b001462b4021800a37b200ec0051be1005611a8018801b10140274005815a00340028010801b0054005800c802b003c0028024801b00340ea81d700390036006819b002a0abc0ec810e800b066c0f2800b00090056006819b07c9001600a80052352006a002c00b002a45040028070802b09e40028014803b00346084015801a026c0cd818905820cb4136830519890036005800d002a158c0789139071600840fc801c804300b415b84730a0214840cd81e105320d9406a80c8802b066c0f290cd000500360068005033600ac001819b03c90036018801504f2066c010800d03c20042010c00f004201aa018c19b002a0d04018800d85060adc00680c8806300c40cd834103aa07840014031988e09c46564015806202b40cd80150057062c0ea8358802b001c0cd8015089e067c303865900560b6c03c403180be3bf200ec063000700cc018801d007a010c00190150d2e1b04003813712a5010e0038962807b001c058403380220e541ce883b0a4e0142018c00712b9008e030804c8033010c0038031136a00cc00c90db004500c600b839d007a127c01880530ade001c28a85b70afe1b64363838f022226c2029c0071355010e00389ba8047008c01ec0071371008e011802f802e02b4037402380b6009c011802f11ed00a601482550d321b7c36380ea8073016402e4033802e071c0568011000e003c24f89ba80630e5404c4029830e061402b401f801600aa00cc007129d002e01480270022006400582990546007c01c83950065007e014801100160036009800c8017079400f8155001600c413c813301ae0dac2058315015d00c669c800b801600c40f18f888063006c014400b8d5a3e24014801900ce03f404e80670052006407e90f3015a43e40aa803d083610940db800b006210640b6863a807b00a400c806701fa034c88890f3015a00f40aa80430c76012c40a91510b4e1b52021c3110095004e029839d071e02b4206840b062a18ec0098f750022010c1198869036e06cc216854708c90196237849d09c5017600b8007015a242c24f800f1216015c122801121b623dc8348909047a23e202bc0070141014e0028d38809b091425d862320ae1a4a01fc05300d900d629b80d880670c540264017800e013a004c04f1212241423881870069001e056803302b60024019805702aa008c0078007002e08241ae81ae801300cc02b834d02aa008c02e868f0806019401f912b001202fa032c057004600cc1a6815512221a3a02bc057000e008c01982e1000a00ca02bc033000a00cc011800f000e43340c78057000612844c7839901d1015e00381e48067001c3c880231fb204fa00bc0070046020a003c0070066055400b4033a2ee001e03b802300fe02b4003805700ca0cd2003c02300ee01fc05680071b023b3c114826f00e5001e011807700fe00cc03e81c702e2018c003802b1d4e01ec0af400788f6068400381fb00fe01dc02a828b00460144040852304de01a2040c22b04b500ce01183fb006609e4007407d8882008c03f83f9059a19542e780ad001e0c14251912d1a1101ee13780651d2101de056918900ee008c8a0801280ef008c7c5407380ca3a5a00fc375003d00ce01184970066125c00bc023002d00ce34786bb00660a5c09f4071802609e4296406f893e003a001c0030149016e001805a809f000c0274039800601c2006c003001900960018202804309c4028401f872a000c05680250036003c00f804f093e000c007806f0d023eb402780a70122080c076839b1215007e0128005004a02b400d801f0042015c03280730669008600182bd004a006c056800f00de10f4340834d00e601441fc85170a220b3432984a309360c1442585ff0042343a00fc00300720c24012801b015a003c1a680bb000a0d2c1fb82cd218a041c32985cd229a007c225406f80060a74151810b04050096012806f02aa02b4039c373002501be0568359011a3e2a012c011004a02340f240258732000c02d80ad010a0f9c01c85af004a17bc062401b8006009c00d406b860a330a028cea704f2003c75a8305000a344a025c003007100c618880cc805305540568016803f09e40aa801782b2004a007cc8b001e000c6fc8029010e3b3400b8d110026102c01c8eb70612069c8a64017800a3a92007c00f1d66005c00981591b061d4c1ab8ec306aa3a9200bc15523121d4a007c0031d66098c1848039081601bc00940038006005c03e4003862e2d94039800f04ce134c7d1804b031a) (ReplayFast.packedGroup 2 0x4405884710051000600b80070006015c0518005013e033c14c802b056a12ec00f80ef057202ac053859f00ea13242b7804100022b4c01d4005a1b600ba001c017000e0054056800307da006c14d800910ba1a64363802d000e000c00a83ed004e0014830804700a1001600380ad0006005400d80270012)) (q (ReplayFast.packedGroup 1 0x914009400980020e540018007000a44e40898050800734e4000c017000e000c0568001004e003c24f80a68003005c00380030146015c002809f0002) (ReplayFast.packedGroup 0 0xc00280070002029c04f800900220a64047862700e9000600b80010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27578 : (runProg 6 (evenMask 217) (s27578,get4 s27578 0) p27578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h78 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4512 u93 93) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z5417 u86 86) u126 126),Z1077,Z1077⟩,⟨(R (R Z2475 u40 40) u44 44),Z6659,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3488,(R Z7218 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z250,Z4782,Z250,Z250⟩,⟨(R Z1366 u28 28),Z5847,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2707 49),(R (R (R Z6794 u28 28) u68 68) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3718,(R Z7452 u98 98),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z513 15),(R Z4946 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u38 Z1941 38),Z6088,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2947 113),Z6945,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z3986 u86 86),(R Z7663 u28 28),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5257 u93 93) u126 126),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u108 Z2218 108),(R (R Z6356 u28 28) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3200 u30 30),(R (R Z7092 u88 88) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1150,Z5490,Z1150,Z1150⟩,⟨(R u113 Z2528 113),(R Z6708 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,(R Z7269 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z328 79),Z4806,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 Z1437 96),(R Z5872 u126 126),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2768,(R (R Z6828 u28 28) u68 68),Z2768,Z2768⟩,⟨Z3764,(R (R Z7508 u28 28) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z567,Z4988,Z567,Z567⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6131 u98 98),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3005,(R Z6978 u28 28),Z3005,Z3005⟩,⟨Z4042,(R Z7746 u98 98),Z4042,Z4042⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5309 u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6435,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3249 127),(R Z7116 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4307 u86 86)⟩⟩,⟨⟨⟨Z88,Z4716,Z88,Z88⟩,⟨Z1188,Z5628,Z1188,Z1188⟩,⟨(R u49 Z2544 49),(R (R Z6734 u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,(R Z7319 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R Z378 u40 40),(R Z4845 u93 93),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5996 u68 68) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),Z6884,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,(R Z7553 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R Z643 u14 14),Z5048,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z2122,(R Z6187 u28 28),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z7026,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4110,(R Z7812 u116 116),Z4110,Z4110⟩⟩,⟨⟨Z966,(R Z5345 u86 86),Z966,Z966⟩,⟨Z2340,(R (R Z6535 u98 98) u99 99),Z2340,Z2340⟩,⟨(R u127 Z3295 127),Z7169,(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4358⟩⟩,⟨⟨⟨Z194,Z4745,Z194,Z194⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5696 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u49 Z2598 49),(R Z6760 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3645,(R (R Z7408 u88 88) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z450 65),(R Z4900 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u38 Z1879 38),Z6040,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2880 u40 40),Z6913,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3881,Z7611,Z3881,Z3881⟩⟩,⟨⟨(R u15 Z727 15),(R Z5206 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2156,(R Z6260 u99 99),Z2156,Z2156⟩,⟨Z3110,(R Z7058 u98 98),Z3110,Z3110⟩,Z4234⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5399 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2365 38),(R Z6580 u99 99),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,Z7196,Z3357,Z3357⟩,(R Z4468 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4634,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,Z5439,Z1083,Z1083⟩,⟨(R (R Z2479 u40 40) u44 44),Z6668,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3496,(R (R Z7235 u28 28) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4787 u86 86) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1375,Z5853,Z1375,Z1375⟩,⟨(R u113 Z2732 113),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3733,Z7485,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z531 15),(R Z4950 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1977,Z6095,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6950 u88 88) u99 99),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3992,(R Z7684 u28 28),Z3992,Z3992⟩⟩,⟨⟨Z811,Z5294,Z811,Z811⟩,⟨(R u108 Z2269 108),(R Z6371 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3232 63),(R Z7097 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨(R u113 Z2532 113),(R Z6714 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,(R Z7287 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z340 79),Z4811,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,(R Z5956 u68 68),Z1464,Z1464⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z6845 u68 68) u98 98) u116 116),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3774,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3774,Z3774⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4999 u93 93),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R Z3015 u90 90),(R Z6993 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z4054,(R Z7758 u98 98),Z4054,Z4054⟩⟩,⟨⟨Z917,(R Z5314 u86 86),Z917,Z917⟩,⟨Z2303,Z6448,Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R Z7133 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,Z5640,Z1195,Z1195⟩,⟨(R u49 Z2548 49),(R Z6742 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3594,(R (R Z7359 u98 98) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z406,Z4879,Z406,Z406⟩,⟨(R u38 Z1729 38),(R Z6015 u68 68),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u127 Z2847 127),(R Z6891 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3861,(R Z7562 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u79 Z657 79),Z5054,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2134,(R Z6200 u99 99),Z2134,Z2134⟩,⟨Z3071,(R Z7035 u116 116),Z3071,Z3071⟩,⟨(R Z4189 u86 86),Z7817,(R Z4189 u86 86),(R Z4189 u86 86)⟩⟩,⟨⟨Z971,(R Z5349 u86 86),Z971,Z971⟩,⟨Z2345,(R Z6547 u98 98),Z2345,Z2345⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7174 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4749,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1287 u93 93),(R Z5705 u93 93),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2652,(R (R Z6765 u68 68) u88 88),Z2652,Z2652⟩,⟨Z3665,Z7415,Z3665,Z3665⟩⟩,⟨⟨(R u26 Z462 26),(R Z4921 u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1911,Z6052,Z1911,Z1911⟩,⟨(R Z2885 u40 40),Z6917,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3885,Z7629,Z3885,Z3885⟩⟩,⟨⟨(R u15 Z732 15),Z5215,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z2166 108),(R Z6284 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,(R Z7068 u88 88),Z3124,Z3124⟩,Z4244⟩,⟨⟨Z1025,(R Z5405 u86 86),Z1025,Z1025⟩,⟨(R u78 Z2387 78),(R Z6595 u99 99),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3395,Z7201,Z3395,Z3395⟩,(R Z4488 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4646 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,(R Z5447 u93 93),Z1092,Z1092⟩,⟨(R u49 Z2511 49),(R Z6692 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3506,(R Z7251 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z300,(R Z4794 u86 86),Z300,Z300⟩,⟨(R Z1389 u95 95),Z5860,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2743 113),(R Z6814 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3742,(R (R Z7489 u28 28) u88 88),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z545 79),Z4958,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 Z2007 104),Z6103,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u26 Z2969 26),(R Z6957 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨(R Z4004 u93 93),(R (R Z7733 u98 98) u99 99),(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5299,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6387 u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3237 63),Z7105,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4299 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4700,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5502 u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u113 Z2536 113),(R (R Z6719 u28 28) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3564,(R Z7291 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z353,Z4832,Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6861 u68 68),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3800,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u108 Z601 108),Z5033,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z2105,(R Z6159 u116 116),Z2105,Z2105⟩,⟨(R u63 Z3019 63),(R Z6999 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z4064,(R (R Z7766 u98 98) u116 116),Z4064,Z4064⟩⟩,⟨⟨Z941,(R Z5321 u86 86),Z941,Z941⟩,⟨Z2318,(R (R Z6460 u28 28) u99 99),Z2318,Z2318⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7144 u99 99),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩,Z4341⟩⟩,⟨⟨⟨Z146,(R Z4732 u126 126),Z146,Z146⟩,⟨(R Z1204 u32 32),Z5648,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u113 Z2572 113),(R Z6747 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3620,Z7394,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z426 1),Z4891,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1783,(R Z6023 u68 68),Z1783,Z1783⟩,⟨Z2855,Z6900,Z2855,Z2855⟩,⟨Z3868,(R Z7566 u88 88),Z3868,Z3868⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z5195 u86 86),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z2142,Z6219,Z2142,Z2142⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7041 u28 28),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z4194,(R Z7841 u116 116),Z4194,Z4194⟩⟩,⟨⟨Z977,(R (R Z5359 u86 86) u93 93),Z977,Z977⟩,⟨(R u38 Z2350 38),(R (R Z6559 u98 98) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3321,(R Z7185 u116 116),Z3321,Z3321⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4771,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1308 26),Z5824,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2665,(R (R Z6776 u68 68) u116 116),Z2665,Z2665⟩,⟨Z3686,Z7422,Z3686,Z3686⟩⟩,⟨⟨(R Z481 u14 14),Z4934,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1922 u102 102),(R Z6064 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6931,Z2912,Z2912⟩,⟨Z3959,(R (R (R Z7643 u28 28) u98 98) u99 99),Z3959,Z3959⟩⟩,⟨⟨(R u15 Z739 15),Z5220,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 Z2174 108),(R Z6312 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3137 63),Z7080,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4251 u126 126)⟩,⟨⟨Z1044,(R Z5409 u86 86),Z1044,Z1044⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6608,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3433,(R (R Z7206 u88 88) u99 99),Z3433,Z3433⟩,(R Z4496 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,Z5481,Z1130,Z1130⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7256 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4798 u86 86) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 Z1425 96),(R Z5867 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2755,(R (R (R Z6819 u28 28) u68 68) u98 98),Z2755,Z2755⟩,⟨Z3760,(R Z7499 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z556 79),Z4964,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6116 u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u26 Z2980 26),Z6970,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z4034,(R (R Z7740 u98 98) u99 99),Z4034,Z4034⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5304,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6400 u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3242 63),(R Z7110 u28 28),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4303 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1181 u95 95),Z5506,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u113 Z2540 113),(R Z6729 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R (R Z7310 u88 88) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z367,Z4836,Z367,Z367⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R (R Z5984 u28 28) u68 68),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u63 Z2814 63),(R Z6880 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3829,(R (R Z7538 u88 88) u99 99),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z630 15),Z5040,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2110,Z6168,Z2110,Z2110⟩,⟨(R u63 Z3031 63),Z7012,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z4095,(R Z7793 u99 99),Z4095,Z4095⟩⟩,⟨⟨Z960,(R Z5325 u86 86),Z960,Z960⟩,⟨Z2329,(R Z6480 u28 28),Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7160 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4348⟩⟩,⟨⟨⟨Z158,Z4738,Z158,Z158⟩,⟨(R Z1208 u32 32),(R Z5652 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2594,(R Z6751 u68 68),Z2594,Z2594⟩,⟨Z3639,(R Z7398 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z441 65),Z4896,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1789 u36 36),Z6031,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2870,(R Z6905 u28 28),Z2870,Z2870⟩,⟨Z3876,(R (R Z7594 u98 98) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5202 u86 86),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z2146,Z6232,Z2146,Z2146⟩,⟨(R u108 Z3100 108),Z7049,(R u108 Z3100 108),(R u108 Z3100 108)⟩,⟨Z4222,(R Z7852 u116 116),Z4222,Z4222⟩⟩,⟨⟨Z986,(R Z5390 u86 86),Z986,Z986⟩,⟨(R u38 Z2356 38),(R Z6567 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3335,Z7189,Z3335,Z3335⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4778,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z5835,Z1341,Z1341⟩,⟨(R Z2673 u36 36),(R Z6789 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3703,(R Z7433 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u78 Z498 78),(R Z4939 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u38 Z1931 38),Z6072,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),Z6938,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3982,(R (R (R Z7649 u28 28) u98 98) u116 116),Z3982,Z3982⟩⟩,⟨⟨(R u79 Z750 79),(R Z5246 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2189,Z6343,Z2189,Z2189⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7085 u88 88) u98 98),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4262 u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5413 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6623,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,(R Z7213 u88 88),Z3460,Z3460⟩,(R Z4504 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4624,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5431 u93 93),Z1079,Z1079⟩,⟨(R (R Z2476 u40 40) u44 44),Z6660,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3489,(R Z7224 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z259,(R Z4783 u126 126),Z259,Z259⟩,⟨Z1369,(R Z5849 u126 126),Z1369,Z1369⟩,⟨(R u49 Z2719 49),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3719,Z7467,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z517 15),(R Z4947 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u38 Z1942 38),(R Z6091 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2952 113),(R Z6946 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z3987 u86 86),(R Z7665 u28 28),(R Z3987 u86 86),(R Z3987 u86 86)⟩⟩,⟨⟨(R u15 Z763 15),Z5288,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2219 108),(R (R Z6363 u88 88) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3201 u30 30),(R Z7093 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4285 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4672 u126 126),Z35,Z35⟩,⟨Z1151,Z5491,Z1151,Z1151⟩,⟨(R u113 Z2529 113),Z6711,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,Z7270,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z331 79),Z4808,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 Z1438 96),Z5886,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u38 Z2769 38),(R (R Z6840 u68 68) u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3765,(R (R (R Z7509 u28 28) u88 88) u116 116),Z3765,Z3765⟩⟩,⟨⟨Z576,(R Z4990 u126 126),Z576,Z576⟩,⟨(R u104 Z2076 104),(R Z6132 u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3012 u126 126),(R (R Z6979 u28 28) u116 116),(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨Z4044,(R Z7747 u98 98),Z4044,Z4044⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5310,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u108 Z2291 108),Z6436,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3250 127),(R Z7117 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4718 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1189,Z5634,Z1189,Z1189⟩,⟨(R u49 Z2545 49),(R Z6735 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3589,(R Z7329 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z379 u40 40),(R Z4846 u93 93),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6887 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3858,(R Z7555 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z5051,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z2130,(R Z6188 u28 28),Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z7032,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4112,Z7813,Z4112,Z4112⟩⟩,⟨⟨Z967,(R Z5346 u86 86),Z967,Z967⟩,⟨Z2342,(R (R Z6536 u98 98) u99 99),Z2342,Z2342⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7170 u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4746,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1283 u90 90) u93 93),(R Z5700 u93 93),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R u49 Z2610 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,(R Z7409 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z452 65),Z4901,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1885,(R Z6047 u88 88),Z1885,Z1885⟩,⟨(R Z2882 u40 40),(R Z6914 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3882,Z7622,Z3882,Z3882⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5207 u86 86) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2159 u44 44),Z6264,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3113 108),Z7062,(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4238⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5400 u86 86),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2371 u14 14),(R Z6587 u99 99),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3359,Z7198,Z3359,Z3359⟩,(R Z4482 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1086,Z5440,Z1086,Z1086⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6671,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3498,(R Z7236 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z275 78),(R Z4791 u86 86),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1376,Z5857,Z1376,Z1376⟩,⟨(R u113 Z2733 113),(R (R Z6804 u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3735,(R Z7486 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4951 u86 86) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z2001 u40 40),Z6096,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6951 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3998,(R (R Z7685 u28 28) u116 116),Z3998,Z3998⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5295,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6372 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3233 63),(R Z7098 u99 99),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,Z5497,Z1168,Z1168⟩,⟨(R u113 Z2533 113),(R Z6715 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3550,Z7288,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z343 79),(R Z4812 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R Z5959 u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6846 u68 68) u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3793,(R (R Z7523 u88 88) u98 98),Z3793,Z3793⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5000 u93 93),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2086,Z6148,Z2086,Z2086⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6995 u98 98),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,⟨Z4056,(R (R Z7763 u98 98) u116 116),Z4056,Z4056⟩⟩,⟨⟨Z922,(R (R Z5315 u86 86) u93 93),Z922,Z922⟩,⟨Z2313,(R (R Z6455 u28 28) u98 98),Z2313,Z2313⟩,⟨(R u127 Z3257 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4725 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1198,(R Z5642 u126 126),Z1198,Z1198⟩,⟨(R u49 Z2549 49),(R Z6744 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,(R Z7360 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z411 1),Z4886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u38 Z1730 38),(R Z6016 u68 68),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u127 Z2849 127),Z6895,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3863,(R Z7563 u88 88),Z3863,Z3863⟩⟩,⟨⟨(R u79 Z659 79),(R Z5055 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2135,Z6204,Z2135,Z2135⟩,⟨Z3082,Z7036,Z3082,Z3082⟩,⟨(R Z4190 u86 86),(R Z7837 u116 116),(R Z4190 u86 86),(R Z4190 u86 86)⟩⟩,⟨⟨Z973,(R Z5350 u86 86),Z973,Z973⟩,⟨Z2347,(R Z6548 u98 98),Z2347,Z2347⟩,⟨Z3317,Z7175,Z3317,Z3317⟩,(R Z4368 u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4750 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1296 26),(R (R Z5706 u93 93) u126 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2654,(R Z6766 u68 68),Z2654,Z2654⟩,⟨Z3680,Z7417,Z3680,Z3680⟩⟩,⟨⟨(R u26 Z473 26),Z4922,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1918 u102 102),(R Z6055 u28 28),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2888 104),(R Z6918 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3886,(R Z7630 u116 116),Z3886,Z3886⟩⟩,⟨⟨(R u15 Z735 15),Z5217,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2168,Z6288,Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R Z7072 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4246⟩,⟨⟨Z1027,(R Z5406 u86 86),Z1027,Z1027⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6596 u99 99),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3399,(R Z7202 u88 88),Z3399,Z3399⟩,(R Z4490 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4648 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5450 u93 93),Z1095,Z1095⟩,⟨(R u49 Z2515 49),Z6695,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R Z7253 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z302 15),(R Z4795 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u95 95),Z5863,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2744 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3756,(R (R Z7491 u88 88) u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z550 79),Z4959,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z2029 u99 99),Z6104,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u26 Z2972 26),(R Z6958 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z4018,(R (R Z7735 u98 98) u99 99),Z4018,Z4018⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5300,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6388 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3238 63),Z7106,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4300 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5503,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,Z7292,Z3566,Z3566⟩⟩,⟨⟨Z356,Z4833,Z356,Z356⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5976 u68 68) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,(R Z6870 u68 68),Z2806,Z2806⟩,⟨Z3826,(R (R Z7529 u88 88) u98 98),Z3826,Z3826⟩⟩,⟨⟨(R u108 Z607 108),Z5037,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z2107,(R Z6160 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R Z7000 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4070,(R (R Z7767 u98 98) u116 116),Z4070,Z4070⟩⟩,⟨⟨Z948,(R Z5322 u86 86),Z948,Z948⟩,⟨Z2319,(R Z6464 u28 28),Z2319,Z2319⟩,⟨Z3264,Z7150,Z3264,Z3264⟩,Z4343⟩⟩,⟨⟨⟨Z147,Z4734,Z147,Z147⟩,⟨Z1205,(R Z5649 u126 126),Z1205,Z1205⟩,⟨(R u113 Z2574 113),(R Z6748 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3632,(R Z7395 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z434 65),Z4892,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1786 u36 36),(R Z6024 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2859,Z6902,Z2859,Z2859⟩,⟨Z3873,(R Z7576 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),(R (R Z5196 u86 86) u93 93),(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨Z2143,Z6220,Z2143,Z2143⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7043 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z4196,(R Z7849 u116 116),Z4196,Z4196⟩⟩,⟨⟨Z980,(R (R Z5360 u86 86) u93 93),Z980,Z980⟩,⟨Z2351,(R (R Z6560 u98 98) u116 116),Z2351,Z2351⟩,⟨Z3324,Z7186,Z3324,Z3324⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4772 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5828,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R Z2670 u36 36),(R Z6777 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3688,(R (R Z7424 u28 28) u98 98),Z3688,Z3688⟩⟩,⟨⟨(R u78 Z486 78),Z4935,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1923,(R Z6067 u99 99),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z6932 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3974,(R (R Z7644 u28 28) u98 98),Z3974,Z3974⟩⟩,⟨⟨(R u15 Z741 15),(R Z5221 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z2175 108),(R Z6316 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),Z7081,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4252 u126 126)⟩,⟨⟨Z1045,(R Z5410 u86 86),Z1045,Z1045⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R Z7207 u88 88),Z3434,Z3434⟩,(R Z4498 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,Z5484,Z1133,Z1133⟩,⟨(R u113 Z2525 113),(R Z6703 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R Z7263 u99 99),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z315 15),Z4800,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 Z1426 96),Z5869,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u38 Z2763 38),(R (R Z6825 u28 28) u68 68),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3761,(R Z7500 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z557 79),(R Z4965 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z2064 104),Z6119,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u26 Z2981 26),(R (R Z6972 u28 28) u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z4036,(R Z7742 u98 98),Z4036,Z4036⟩⟩,⟨⟨Z864,(R Z5306 u126 126),Z864,Z864⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6411 u98 98),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3244 63),(R Z7112 u28 28),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4711,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,(R Z5507 u126 126),Z1183,Z1183⟩,⟨Z2541,(R Z6730 u68 68),Z2541,Z2541⟩,⟨Z3574,(R (R Z7311 u88 88) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z370,(R Z4837 u126 126),Z370,Z370⟩,⟨Z1659,(R (R Z5991 u68 68) u98 98),Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R (R Z6881 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3830,(R Z7542 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z632 15),(R Z5041 u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2115,Z6172,Z2115,Z2115⟩,⟨(R u63 Z3036 63),(R Z7013 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z4096,(R Z7796 u99 99),Z4096,Z4096⟩⟩,⟨⟨Z961,(R (R Z5326 u86 86) u126 126),Z961,Z961⟩,⟨Z2330,(R (R Z6483 u28 28) u116 116),Z2330,Z2330⟩,⟨(R u63 Z3269 63),Z7162,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4352⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4739 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1235,(R Z5689 u93 93),Z1235,Z1235⟩,⟨(R u49 Z2595 49),(R (R Z6752 u28 28) u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3641,(R (R Z7399 u28 28) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z446 65),(R Z4897 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2872,(R Z6907 u98 98),Z2872,Z2872⟩,⟨Z3878,(R Z7595 u98 98),Z3878,Z3878⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z5203 u86 86),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z2153,Z6236,Z2153,Z2153⟩,⟨Z3101,(R Z7050 u116 116),Z3101,Z3101⟩,Z4226⟩,⟨⟨Z989,(R Z5393 u86 86),Z989,Z989⟩,⟨(R u38 Z2359 38),(R Z6568 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3341,(R Z7192 u98 98),Z3341,Z3341⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4779,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1362 u28 28),Z5840,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2700,(R (R Z6790 u68 68) u116 116),Z2700,Z2700⟩,⟨Z3704,(R Z7445 u98 98),Z3704,Z3704⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4940 u86 86) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u38 Z1932 38),Z6079,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z6942,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3983,(R (R Z7650 u28 28) u98 98),Z3983,Z3983⟩⟩,⟨⟨(R u79 Z751 79),(R Z5251 u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨Z3194,(R (R Z7086 u88 88) u99 99),Z3194,Z3194⟩,(R Z4264 u86 86)⟩,⟨⟨(R (R Z1071 u86 86) u93 93),(R (R Z5414 u86 86) u126 126),(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6624,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R Z7214 u88 88),Z3463,Z3463⟩,(R Z4506 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4628,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1080,Z5436,Z1080,Z1080⟩,⟨(R Z2477 u44 44),(R Z6663 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3491,Z7225,Z3491,Z3491⟩⟩,⟨⟨(R u38 Z263 38),(R Z4784 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1370,Z5850,Z1370,Z1370⟩,⟨(R u113 Z2727 113),(R (R Z6798 u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3722,Z7478,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z518 15),(R Z4948 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1943 38),(R Z6092 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2953 113),(R (R Z6947 u28 28) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3988 u86 86),(R Z7677 u28 28),(R Z3988 u86 86),(R Z3988 u86 86)⟩⟩,⟨⟨(R u15 Z765 15),Z5290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2225 108),(R (R Z6364 u88 88) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3202 u30 30),(R Z7094 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩,(R Z4287 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1153,Z5492,Z1153,Z1153⟩,⟨(R u113 Z2530 113),Z6712,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3545,Z7279,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z334 79),Z4809,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1439 96),(R Z5918 u99 99),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2773 38),(R (R Z6842 u68 68) u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3767,(R (R Z7510 u28 28) u88 88),Z3767,Z3767⟩⟩,⟨⟨(R Z586 u28 28),(R Z4995 u93 93),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6135 u99 99),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6980 u28 28),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨(R Z4046 u126 126),(R Z7755 u98 98),(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩,⟨⟨(R Z913 u86 86),(R Z5311 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2300,Z6444,Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4310 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4720 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5635,Z1192,Z1192⟩,⟨(R u49 Z2546 49),(R (R Z6736 u28 28) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,(R (R Z7340 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u104 Z383 104),(R Z4847 u93 93),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6007 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),Z6888,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3859,(R Z7556 u88 88),Z3859,Z3859⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z5052,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z2131,(R Z6195 u98 98),Z2131,Z2131⟩,⟨(R u127 Z3063 127),Z7033,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4116,Z7814,Z4116,Z4116⟩⟩,⟨⟨Z969,(R Z5347 u86 86),Z969,Z969⟩,⟨Z2343,(R Z6539 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3298 127),(R Z7171 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4747,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R Z5702 u93 93),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2633 113),(R Z6762 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3649,(R Z7410 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z455,(R Z4902 u126 126),Z455,Z455⟩,⟨Z1891,(R Z6048 u88 88),Z1891,Z1891⟩,⟨(R Z2883 u40 40),Z6915,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3883,(R Z7627 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u15 Z730 15),Z5209,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z2163 108),Z6272,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),(R Z7065 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4240⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5401 u86 86),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u78 Z2378 78),(R Z6588 u99 99),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3378,(R Z7199 u116 116),Z3378,Z3378⟩,(R Z4484 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4638,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6672,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3501,(R Z7237 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z284 78),(R Z4792 u86 86),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1377,Z5858,Z1377,Z1377⟩,⟨(R u113 Z2738 113),(R (R Z6805 u68 68) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3737,(R Z7487 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z543 79),Z4953,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2002 u40 40),Z6099,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R Z6955 u88 88),Z2961,Z2961⟩,⟨Z4000,(R (R Z7686 u28 28) u116 116),Z4000,Z4000⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5296,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2272 108),(R Z6379 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3234 63),Z7101,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4297 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4692 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,Z5499,Z1171,Z1171⟩,⟨(R u113 Z2534 113),(R Z6716 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3551,Z7289,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z346 79),(R Z4826 u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),(R Z5960 u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R Z6847 u68 68) u98 98),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3794,(R (R Z7525 u88 88) u98 98),Z3794,Z3794⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5029,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2087,Z6155,Z2087,Z2087⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6997 u98 98),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,⟨(R Z4058 u86 86),(R Z7764 u98 98),(R Z4058 u86 86),(R Z4058 u86 86)⟩⟩,⟨⟨Z935,(R Z5319 u86 86),Z935,Z935⟩,⟨Z2314,(R (R Z6456 u28 28) u98 98),Z2314,Z2314⟩,⟨(R u127 Z3258 127),(R Z7135 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4322 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4726 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,Z5643,Z1201,Z1201⟩,⟨(R u49 Z2550 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3596,(R Z7361 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z414 1),Z4887,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1736 u36 36),(R (R Z6019 u68 68) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6898 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3864,(R (R Z7564 u88 88) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u78 Z702 78),(R Z5056 u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2136,Z6211,Z2136,Z2136⟩,⟨(R Z3092 u44 44),Z7038,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4191 u86 86),Z7838,(R Z4191 u86 86),(R Z4191 u86 86)⟩⟩,⟨⟨Z974,(R (R Z5351 u86 86) u126 126),Z974,Z974⟩,⟨Z2348,(R Z6555 u98 98),Z2348,Z2348⟩,⟨Z3318,(R Z7176 u28 28),Z3318,Z3318⟩,(R Z4422 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4768 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1297 26),Z5819,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2658,(R (R Z6767 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3683,Z7419,Z3683,Z3683⟩⟩,⟨⟨Z474,Z4930,Z474,Z474⟩,⟨(R Z1919 u102 102),(R Z6056 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6929 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3907,(R Z7631 u116 116),Z3907,Z3907⟩⟩,⟨⟨(R u15 Z737 15),Z5218,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2169,Z6292,Z2169,Z2169⟩,⟨(R u63 Z3127 63),Z7074,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4249 u126 126)⟩,⟨⟨Z1031,(R (R Z5407 u86 86) u126 126),Z1031,Z1031⟩,⟨Z2401,(R Z6600 u99 99),Z2401,Z2401⟩,⟨Z3420,(R (R Z7203 u28 28) u88 88),Z3420,Z3420⟩,(R Z4492 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z5451 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u49 Z2516 49),Z6696,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3524,(R (R Z7254 u98 98) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z305 15),(R Z4796 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u95 95),Z5864,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2745 113),(R Z6816 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3758,(R Z7497 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z551 79),Z4962,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6112,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2977,(R Z6968 u116 116),Z2977,Z2977⟩,⟨Z4028,(R (R Z7737 u98 98) u99 99),Z4028,Z4028⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5302 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6396 u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3239 63),(R (R Z7108 u28 28) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4301 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4708 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5504,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6723 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3569,Z7305,Z3569,Z3569⟩⟩,⟨⟨Z359,Z4834,Z359,Z359⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2808 63),(R Z6873 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3827,(R (R Z7530 u88 88) u98 98),Z3827,Z3827⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5038,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z2108,Z6163,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z7003 u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4072,(R Z7768 u98 98),Z4072,Z4072⟩⟩,⟨⟨Z949,(R Z5323 u86 86),Z949,Z949⟩,⟨Z2326,(R Z6472 u28 28),Z2326,Z2326⟩,⟨(R u63 Z3265 63),Z7151,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4344⟩⟩,⟨⟨⟨Z149,(R Z4735 u86 86),Z149,Z149⟩,⟨(R Z1206 u32 32),Z5650,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u113 Z2576 113),(R Z6749 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3633,(R Z7396 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z437 65),(R Z4893 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1787 u36 36),(R Z6027 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2863,(R Z6903 u88 88),Z2863,Z2863⟩,⟨Z3874,(R Z7577 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z5200 u86 86),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z2144,(R Z6224 u116 116),Z2144,Z2144⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7044 u99 99),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z4204,(R Z7850 u116 116),Z4204,Z4204⟩⟩,⟨⟨Z982,(R (R Z5361 u86 86) u93 93),Z982,Z982⟩,⟨(R u38 Z2353 38),(R Z6563 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3325,Z7187,Z3325,Z3325⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4776,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5832,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R Z2671 u36 36),(R Z6778 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3697,(R (R Z7425 u28 28) u99 99),Z3697,Z3697⟩⟩,⟨⟨(R u78 Z492 78),(R Z4936 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u38 Z1929 38),(R Z6068 u99 99),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),Z6933,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3976,(R (R Z7646 u28 28) u98 98),Z3976,Z3976⟩⟩,⟨⟨(R u79 Z747 79),Z5241,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 Z2178 108),Z6320,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3162 127),(R Z7082 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4254 u86 86)⟩,⟨⟨Z1046,(R (R Z5411 u86 86) u126 126),Z1046,Z1046⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,(R Z7211 u88 88),Z3437,Z3437⟩,(R Z4500 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z5486,Z1135,Z1135⟩,⟨(R u113 Z2526 113),(R Z6704 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,(R Z7264 u99 99),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z318 15),(R Z4801 u93 93),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 Z1427 96),(R Z5870 u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2764,(R (R (R Z6826 u28 28) u68 68) u116 116),Z2764,Z2764⟩,⟨Z3762,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3762,Z3762⟩⟩,⟨⟨Z562,Z4984,Z562,Z562⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6120,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u26 Z2983 26),(R (R Z6973 u28 28) u99 99),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z4038,(R Z7744 u98 98),Z4038,Z4038⟩⟩,⟨⟨(R u26 Z875 26),Z5307,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6412 u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3247 63),(R Z7114 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4305 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1185,(R Z5508 u126 126),Z1185,Z1185⟩,⟨(R u49 Z2542 49),(R Z6731 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3575,(R (R Z7317 u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z375 u40 40),(R Z4842 u93 93),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5992 u68 68) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6882 u68 68) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3831,(R Z7544 u88 88),Z3831,Z3831⟩⟩,⟨⟨(R u15 Z633 15),Z5044,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z2116,(R Z6180 u88 88),Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z7014,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4106,Z7804,Z4106,Z4106⟩⟩,⟨⟨Z964,(R (R Z5340 u86 86) u93 93),Z964,Z964⟩,⟨Z2338,(R Z6488 u28 28),Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z7167 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4354⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4743,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1236 26),(R Z5690 u93 93),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2596 49),(R (R Z6754 u68 68) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3642,(R (R Z7401 u88 88) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z447 65),Z4898,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u38 Z1873 38),Z6035,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2874,(R Z6908 u99 99),Z2874,Z2874⟩,⟨Z3879,(R Z7596 u98 98),Z3879,Z3879⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z5204 u86 86),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z2154,Z6244,Z2154,Z2154⟩,⟨(R u108 Z3107 108),Z7051,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4228⟩,⟨⟨Z998,(R Z5394 u86 86),Z998,Z998⟩,⟨Z2360,(R Z6572 u99 99),Z2360,Z2360⟩,⟨Z3351,(R Z7193 u99 99),Z3351,Z3351⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4780,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),(R Z5842 u126 126),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2705 49),(R Z6791 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3710,(R Z7449 u98 98),Z3710,Z3710⟩⟩,⟨⟨(R Z509 u90 90),(R Z4944 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u38 Z1933 38),Z6080,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),(R Z6943 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3984,(R (R Z7651 u28 28) u98 98),Z3984,Z3984⟩⟩,⟨⟨(R u79 Z753 79),(R Z5255 u93 93),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2212 u44 44),Z6348,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z7089 u88 88),Z3198,Z3198⟩,(R (R Z4266 u86 86) u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5415 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6627,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R Z7215 u28 28),Z3465,Z3465⟩,(R Z4508 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨(R Z2478 u40 40),Z6667,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3495,Z7226,Z3495,Z3495⟩⟩,⟨⟨(R u38 Z266 38),(R Z4786 u86 86),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1371,(R Z5851 u126 126),Z1371,Z1371⟩,⟨(R u113 Z2731 113),(R (R Z6802 u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3724,Z7484,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z519 15),(R Z4949 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 Z1944 38),Z6093,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2955 113),(R (R Z6949 u88 88) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3990,(R Z7683 u28 28),Z3990,Z3990⟩⟩,⟨⟨(R u15 Z767 15),Z5292,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2241 u99 99),(R (R Z6368 u88 88) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3203 u30 30),(R Z7095 u28 28),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4678,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R Z5493 u126 126),Z1154,Z1154⟩,⟨(R u113 Z2531 113),(R Z6713 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3546,Z7282,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z335 79),Z4810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1444 u90 90),(R Z5955 u68 68),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6844 u68 68) u98 98),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3773,(R (R Z7511 u28 28) u88 88),Z3773,Z3773⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4998 u93 93),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2083,(R Z6136 u99 99),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6981 u28 28),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,⟨(R Z4048 u126 126),(R (R Z7756 u98 98) u116 116),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5312 u126 126),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2302,Z6447,Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z7131 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4312 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1194,Z5636,Z1194,Z1194⟩,⟨(R u49 Z2547 49),(R (R Z6738 u68 68) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,(R Z7356 u98 98),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4848 u93 93) u126 126),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6889 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,(R (R Z7561 u88 88) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5053 u126 126),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z2133,(R Z6196 u98 98),Z2133,Z2133⟩,⟨Z3068,(R Z7034 u116 116),Z3068,Z3068⟩,⟨(R Z4120 u126 126),(R Z7815 u116 116),(R Z4120 u126 126),(R Z4120 u126 126)⟩⟩,⟨⟨Z970,(R Z5348 u86 86),Z970,Z970⟩,⟨Z2344,(R Z6540 u98 98),Z2344,Z2344⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7172,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4748,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1286 u90 90) u93 93),(R Z5703 u93 93),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u113 Z2635 113),(R Z6763 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,(R Z7411 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z459,(R Z4903 u126 126),Z459,Z459⟩,⟨Z1897,Z6051,Z1897,Z1897⟩,⟨(R Z2884 u40 40),Z6916,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3884,Z7628,Z3884,Z3884⟩⟩,⟨⟨(R u15 Z731 15),(R Z5210 u93 93),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z2165 108),Z6280,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3119 u116 116),Z7067,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4242⟩,⟨⟨Z1023,(R (R Z5402 u86 86) u126 126),Z1023,Z1023⟩,⟨(R u78 Z2381 78),(R (R Z6591 u99 99) u116 116),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3392,Z7200,Z3392,Z3392⟩,(R Z4486 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4640,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1089,(R Z5442 u126 126),Z1089,Z1089⟩,⟨(R u49 Z2509 49),(R Z6691 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R Z7249 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4793 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1388 u95 95),(R Z5859 u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2739 113),(R (R Z6808 u68 68) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,Z7488,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z544 79),(R Z4954 u93 93),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 Z2006 104),Z6100,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R (R Z6956 u88 88) u116 116),Z2965,Z2965⟩,⟨(R Z4002 u93 93),(R Z7687 u28 28),(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5297 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6380 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3235 63),(R Z7104 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,Z5501,Z1174,Z1174⟩,⟨(R u113 Z2535 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3563,(R Z7290 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z349,Z4831,Z349,Z349⟩,⟨(R Z1471 u30 30),(R Z5963 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z6859 u68 68),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3799,(R (R Z7527 u88 88) u98 98),Z3799,Z3799⟩⟩,⟨⟨(R u108 Z595 108),Z5032,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z2104,Z6156,Z2104,Z2104⟩,⟨Z3018,(R (R Z6998 u98 98) u116 116),Z3018,Z3018⟩,⟨(R Z4060 u86 86),(R Z7765 u98 98),(R Z4060 u86 86),(R Z4060 u86 86)⟩⟩,⟨⟨Z940,(R Z5320 u86 86),Z940,Z940⟩,⟨Z2315,(R (R Z6459 u28 28) u99 99),Z2315,Z2315⟩,⟨(R u127 Z3260 127),(R Z7136 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4340⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4728 u126 126),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1203 u32 32),Z5647,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u49 Z2551 49),(R Z6746 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z415 1),(R Z4888 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1782,(R Z6021 u68 68),Z1782,Z1782⟩,⟨(R u127 Z2852 127),Z6899,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3866,(R (R Z7565 u88 88) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5193 u86 86),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z2141,Z6212,Z2141,Z2141⟩,⟨(R Z3093 u28 28),(R Z7039 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨(R Z4192 u86 86),Z7839,(R Z4192 u86 86),(R Z4192 u86 86)⟩⟩,⟨⟨Z976,(R (R Z5356 u86 86) u93 93),Z976,Z976⟩,⟨Z2349,(R Z6556 u98 98),Z2349,Z2349⟩,⟨Z3320,(R Z7178 u98 98),Z3320,Z3320⟩,(R Z4424 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4769,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1298 26),Z5820,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2660,(R (R Z6769 u68 68) u98 98),Z2660,Z2660⟩,⟨Z3684,Z7421,Z3684,Z3684⟩⟩,⟨⟨(R u26 Z475 26),Z4933,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1920 u102 102),(R Z6063 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6930,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3950,Z7632,Z3950,Z3950⟩⟩,⟨⟨(R u15 Z738 15),Z5219,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2172,(R Z6311 u98 98),Z2172,Z2172⟩,⟨(R u63 Z3128 63),Z7078,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4250 u126 126)⟩,⟨⟨Z1032,(R Z5408 u86 86),Z1032,Z1032⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6607,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,(R (R Z7205 u88 88) u98 98),Z3432,Z3432⟩,(R Z4494 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5452 u93 93),Z1129,Z1129⟩,⟨(R u49 Z2517 49),Z6699,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3525,(R Z7255 u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z308 15),(R Z4797 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u95 95),Z5866,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2753,(R Z6817 u68 68),Z2753,Z2753⟩,⟨Z3759,(R (R Z7498 u88 88) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z555 79),Z4963,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6115 u88 88),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u26 Z2978 26),Z6969,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z4032,(R (R Z7739 u98 98) u99 99),Z4032,Z4032⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5303,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2280 108),(R Z6399 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3241 63),(R (R Z7109 u28 28) u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4709,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5505 u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u113 Z2539 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3570,(R Z7307 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z365,Z4835,Z365,Z365⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5983 u28 28) u68 68),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u63 Z2811 63),(R (R Z6878 u68 68) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3828,(R (R Z7537 u88 88) u99 99),Z3828,Z3828⟩⟩,⟨⟨Z618,Z5039,Z618,Z618⟩,⟨Z2109,Z6164,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z7008 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4074 u93 93),(R Z7785 u99 99),(R Z4074 u93 93),(R Z4074 u93 93)⟩⟩,⟨⟨Z950,(R Z5324 u86 86),Z950,Z950⟩,⟨Z2327,(R Z6479 u28 28),Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4346⟩⟩,⟨⟨⟨Z152,Z4736,Z152,Z152⟩,⟨(R Z1207 u32 32),(R Z5651 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6750 u68 68) u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3637,Z7397,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z440 65),Z4894,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1788 u36 36),(R Z6028 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2866,Z6904,Z2866,Z2866⟩,⟨Z3875,(R (R Z7588 u98 98) u99 99),Z3875,Z3875⟩⟩,⟨⟨(R u78 Z715 78),(R Z5201 u86 86),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z2145,Z6228,Z2145,Z2145⟩,⟨(R (R Z3097 u28 28) u44 44),Z7047,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨(R Z4206 u93 93),Z7851,(R Z4206 u93 93),(R Z4206 u93 93)⟩⟩,⟨⟨Z983,(R (R (R Z5362 u86 86) u93 93) u126 126),Z983,Z983⟩,⟨Z2354,(R Z6564 u98 98),Z2354,Z2354⟩,⟨Z3328,(R Z7188 u88 88),Z3328,Z3328⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4777,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5833,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R Z2672 u36 36),(R (R Z6781 u28 28) u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3699,(R (R Z7431 u28 28) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u78 Z496 78),(R Z4937 u86 86),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u38 Z1930 38),Z6071,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2929 49),(R Z6936 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3981,(R (R Z7648 u28 28) u98 98),Z3981,Z3981⟩⟩,⟨⟨(R u79 Z748 79),Z5244,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2187 u98 98),Z6336,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3164 127),(R (R Z7083 u28 28) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4256 u86 86)⟩,⟨⟨Z1048,(R Z5412 u86 86),Z1048,Z1048⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3445,(R (R Z7212 u88 88) u116 116),Z3445,Z3445⟩,(R Z4502 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4664,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,Z5488,Z1142,Z1142⟩,⟨(R u113 Z2527 113),(R Z6707 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3539,Z7268,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z320 15),Z4805,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1429,(R Z5871 u126 126),Z1429,Z1429⟩,⟨(R u38 Z2767 38),(R (R Z6827 u28 28) u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3763,(R (R (R Z7503 u28 28) u88 88) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z565,Z4987,Z565,Z565⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6124 u28 28),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u26 Z2984 26),(R Z6974 u28 28),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z4040,(R (R Z7745 u98 98) u116 116),Z4040,Z4040⟩⟩,⟨⟨Z887,Z5308,Z887,Z887⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6416 u99 99),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3248 127),(R (R Z7115 u28 28) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4714,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1186,(R Z5596 u93 93),Z1186,Z1186⟩,⟨(R u49 Z2543 49),(R Z6732 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,(R Z7318 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z377 u40 40),(R Z4844 u93 93),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5995 u68 68) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6883 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3832,(R Z7545 u88 88),Z3832,Z3832⟩⟩,⟨⟨(R u15 Z634 15),Z5047,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2121,Z6184,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7015,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4108,Z7807,Z4108,Z4108⟩⟩,⟨⟨Z965,(R Z5344 u86 86),Z965,Z965⟩,⟨Z2339,(R Z6492 u28 28),Z2339,Z2339⟩,⟨(R u63 Z3272 63),Z7168,(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4356⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4744,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 Z1239 26),(R Z5691 u93 93),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2597 49),(R Z6756 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,(R Z7407 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z449 65),Z4899,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u38 Z1874 38),Z6036,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2877,Z6909,Z2877,Z2877⟩,⟨Z3880,(R Z7604 u99 99),Z3880,Z3880⟩⟩,⟨⟨(R u15 Z726 15),(R Z5205 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2155,(R Z6256 u98 98),Z2155,Z2155⟩,⟨(R u108 Z3109 108),Z7052,(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4230⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z5395 u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2362 38),(R Z6579 u99 99),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3352,Z7194,Z3352,Z3352⟩,Z4462⟩⟩,⟨⟨⟨Z247,Z4781,Z247,Z247⟩,⟨(R Z1364 u28 28),Z5843,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2706 49),(R (R Z6793 u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3716,(R Z7451 u98 98),Z3716,Z3716⟩⟩,⟨⟨Z512,(R Z4945 u86 86),Z512,Z512⟩,⟨(R u38 Z1934 38),Z6087,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),Z6944,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3985 u86 86),(R (R Z7658 u28 28) u99 99),(R Z3985 u86 86),(R Z3985 u86 86)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5256 u93 93),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2214 u44 44),(R Z6352 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3199 u30 30),(R Z7091 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R Z4268 u86 86) u93 93)⟩,⟨⟨(R Z1075 u93 93),(R (R Z5416 u86 86) u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,⟨Z3467,(R Z7217 u98 98),Z3467,Z3467⟩,(R (R Z4510 u93 93) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27578 ok27578)
