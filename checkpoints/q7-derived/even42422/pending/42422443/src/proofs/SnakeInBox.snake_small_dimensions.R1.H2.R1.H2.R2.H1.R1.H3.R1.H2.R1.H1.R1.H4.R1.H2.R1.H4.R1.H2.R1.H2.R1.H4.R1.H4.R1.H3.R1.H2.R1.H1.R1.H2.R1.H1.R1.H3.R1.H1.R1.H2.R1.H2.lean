import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 115461874925636) (lf 57349)) (node (lf 6936696433977169445004) (lf 123151745384464) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 9127583752) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 882782499758440460) (lf 1827023) (lf 1827023))) (node (node (lf 40133315338247) (lf 3293509) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144904496058220550) (lf 136349911810076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829174317131) (lf 14966784056) (lf 58829174317131) (lf 58829174317131)) (node (lf 135255433986214) (lf 909808496374530068) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 13892706443) (lf 3195235) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 109963645616186) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553310987325458780586000) (lf 630578721601978376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147507) (lf 90167738957860) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 927847081589702720) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 7453376393276635529224) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 11946229810) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1204363) (lf 3178789) (lf 115462009143366) (lf 1204363)) (node (lf 1319055) (lf 7084252369413516525592) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1004418175020449804) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 1062926485121990668) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3244363) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766631) (lf 1134992876326453276) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 990899676537126980) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 990873289667346452) (lf 8255266891) (lf 8255266891))) (node (node (lf 3422773267) (lf 3211631) (lf 3422773267) (lf 3422773267)) (node (lf 103366442385556) (lf 113263120072776) (lf 103366442385556) (lf 103366442385556)) (node (lf 102158438002440724053245970) (lf 6789140484234552836104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 756688302966505488) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 1135017065582264392) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 9127755784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 108863999754296) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 13959594064) (lf 4630814725)) (node (lf 6509830169) (lf 138548666662936) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 9932890132) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 93468420816916) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3195219) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625501773) (lf 122609103437898) (lf 59929625501773) (lf 59929625501773)) (node (lf 1639378441399468108) (lf 101166076067876) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 119860592590926) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327672045651) (lf 8707628889501600137224) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 1062940779310055462) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 981877083783626768) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 1008926169741606988) (lf 12953559227) (lf 12953559227)) (node (lf 53332555702301) (lf 8707529812508821061644) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018081) (lf 101162855235640) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 15838642284) (lf 2617368583)) (node (lf 1368227) (lf 9298167903037351002136) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1004423674189283364) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 7453367392674450538516) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1392806) (lf 8265069178910537269288) (lf 1392806) (lf 1392806)) (node (lf 999913480378728646) (lf 950367) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7718199347) (lf 111061680865316) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617518104) (lf 9150449851752004452406) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 120960574963860) (lf 7453331357280361742344) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926889558125) (lf 828760194950823986) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 900819985864507408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 9298276025712291807322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218653) (lf 7453313345080875483148) (lf 139103322218653) (lf 139103322218653)) (node (lf 3449251) (lf 12617318460) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 3408153) (lf 13154189380) (lf 90119)) (node (lf 8117414155484147122316) (lf 1008919572671741968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 122604674252808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 111060070252556) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 7379535384781250838556) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979607051) (lf 1004411581171810364) (lf 58829979607051) (lf 58829979607051)) (node (lf 66527500738633) (lf 8707800032884510294036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3178857) (lf 1140973581) (lf 1140973581)) (node (lf 12685041829) (lf 136351925076026) (lf 12685041829) (lf 12685041829)) (node (lf 14027448521) (lf 6567707497755597504520) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 801732000116785190) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 119859854393420) (lf 14429905047) (lf 14429905047)) (node (lf 136901614182553) (lf 8265069192104676802624) (lf 136901614182553) (lf 136901614182553)) (node (lf 104576584825607806998102042) (lf 8707754990291166740488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056891) (lf 97864320352306) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3309861) (lf 114362765934666) (lf 1597587)) (node (lf 1826971) (lf 6715371531134182948888) (lf 1826971) (lf 1826971)) (node (lf 56630687899719) (lf 1004423672578670604) (lf 56630687899719) (lf 56630687899719)) (node (lf 942187) (lf 738671710534139924) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3391821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541157) (lf 8265123215508996046876) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140427) (lf 945864779774967878) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906726059) (lf 7231871364596804927524) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 3195253) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605092925651) (lf 7674584199774221926408) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515496) (lf 108862791794726) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6789122479188201341064) (lf 963853888912556048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 981897974504865868) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 1062924286635638792) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 111063023042616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 114356994768976) (lf 13221568645)) (node (lf 10805813401) (lf 7084387477402337886232) (lf 10805813401) (lf 10805813401)) (node (lf 8486430125394151096454) (lf 1062930883168428052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 7305712375291212873748) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 101166412513416) (lf 8264961092519480180776) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 14093639762) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 7305757420083579682852) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107986125593821334) (lf 117661971955796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327135158293) (lf 7748434226463977652232) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 7453367404769078444074) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 12482723856) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 1135030259721961548) (lf 16980123837) (lf 16980123837)) (node (lf 68725718556701) (lf 7231862344203410636812) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248821441) (lf 882808888842813500) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79187223900077411688054791) (lf 3277117) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1315073083908046852) (lf 8264898035527627112476) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12101532530700077006856) (lf 1004423674323501094) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15369543845) (lf 8117450179329202356244) (lf 15369543845) (lf 15369543845))) (node (node (lf 85771370446980) (lf 3244381) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362412049) (lf 9298113868637915480104) (lf 4362412049) (lf 4362412049)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 8117504231320823922724) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9298167919530025418806) (lf 12416639129) (lf 12416639129)) (node (lf 12617996332616565440534) (lf 8117414143935113560072) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329235005) (lf 8117459203021131530290) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 105558217064464) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620096901280) (lf 630578720997998600) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9298167940976811344028) (lf 828739304229896204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3227913) (lf 1062952873401057340) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 8707854102468317904964) (lf 1106053)) (node (lf 221207) (lf 981902372551442448) (lf 221207) (lf 221207)) (node (lf 117111478853765) (lf 1004403881369075724) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890896033) (lf 8117504218126684389388) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79791760605864921497911300) (lf 3375433) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515783) (lf 7379562406379015110684) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233316286277107722) (lf 14966816828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282128667113555558440) (lf 945837292588253204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 3309929) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685090965) (lf 113262583201856) (lf 12685090965) (lf 12685090965)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 101166210285606) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 138551552344140) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487963) (lf 9150548936441364922432) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139083) (lf 114358336749576) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 7305793459875714990136) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 13556842570) (lf 1409359877)) (node (lf 999887088542466190) (lf 102264782405656) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821735768226848834) (lf 738671709124853780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 91269397528596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294652502148) (lf 3457359) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 57728185999397) (lf 102265856147496) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1004423676470984774) (lf 59928551710789) (lf 59928551710789)) (node (lf 1126029664986939562) (lf 747687705076613156) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 14227767372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410953375891) (lf 8707601867903835865096) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710125199416) (lf 936839988938145830) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 828750302635278472) (lf 864776894657298448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126003273486385306) (lf 963886874261880908) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51133398294557) (lf 6789068428839538032652) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 936849884542795832) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 14093811794) (lf 11074183301)) (node (lf 15100813465) (lf 9298023787849274884120) (lf 15100813465) (lf 15100813465)) (node (lf 44535120453701) (lf 1004410480049553444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 97866467393556) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3408215) (lf 13624369291) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 8043645199630836695080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 1062964968028889170) (lf 1695823) (lf 1695823)) (node (lf 17181802704) (lf 7453367401470543560740) (lf 17181802704) (lf 17181802704))) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 123159664394326) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135043605) (lf 801715508247674888) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 114360618450986) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 13825064976) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 8265105231896812109908) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 8707601870102859120652) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227907) (lf 8117459208518689669180) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 1315106069256880132) (lf 105563585773596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 1004410480989077554) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 7748524305053594992660) (lf 7986815079) (lf 7986815079))) (node (node (lf 85771370446980) (lf 3375457) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 6936606350433440595976) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415253) (lf 945846089486581796) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838675991) (lf 13423108168) (lf 5838675991) (lf 5838675991)) (node (lf 101717107875993) (lf 900822185156345914) (lf 101717107875993) (lf 101717107875993)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 909824989048946738) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 1008911876090232848) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 846751500964691976) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 891820485338775620) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1062957271984472132) (lf 1597573)) (node (lf 778263) (lf 1117015860944044048) (lf 778263) (lf 778263)) (node (lf 954873085387358340) (lf 891789698409218060) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9445746397716005126304) (lf 9396092940) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92919001325703) (lf 3490121) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 9298059818845317169180) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461643) (lf 1004417079266902084) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 103366442500260) (lf 123158187999296) (lf 103366442500260) (lf 103366442500260)) (node (lf 63228026200147) (lf 8707529810309797806088) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 846767996390572070) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 1135023667417153620) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 954873077803089992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 945830696323792904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 8117450199120411656248) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 115462680232016) (lf 2483134469)) (node (lf 4362346525) (lf 113259898847256) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1004410478975811604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 7305676346494193844244) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3260753) (lf 5033271307) (lf 5033271307)) (node (lf 7046766601) (lf 113260972589096) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710733) (lf 990902975072010314) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399517284) (lf 7674647265562168016932) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 16643981388) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 7231889363602151653384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712122552) (lf 129753513033766) (lf 16712122552) (lf 16712122552))) (node (node (lf 6107144219) (lf 819747494782369808) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1135023662652096588) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 7453151215494289850380) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105597) (lf 129754720993336) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1105927) (lf 3522871) (lf 129757136912476) (lf 1105927)) (node (lf 319523) (lf 8043708241229526974488) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1004418176631062564) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 8117396136133673811988) (lf 7852630117) (lf 7852630117))) (node (node (lf 42332338626571) (lf 3539287) (lf 42332338626571) (lf 42332338626571)) (node (lf 129205167022219) (lf 900812289551695912) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858300615) (lf 852063) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 882795693897973796) (lf 1990771) (lf 1990771))) (node (node (lf 117108525703317) (lf 3506559) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953443865) (lf 138553498501216) (lf 35737953443865) (lf 35737953443865)) (node (lf 117112149942421) (lf 101164197019656) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 129753781469226) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 15033171984) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 9298167936022699835476) (lf 4362575929) (lf 4362575929)) (node (lf 121510733455517) (lf 97865930522636) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 8117504244514963456060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 1026913085091496068) (lf 116558702215196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114362699792520) (lf 1004410481391730744) (lf 114362699792520) (lf 114362699792520)) (node (lf 6912794663) (lf 111060607123476) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301739535) (lf 3490145) (lf 5301739535) (lf 5301739535)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724918087124272316500) (lf 11006804004) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893331) (lf 1597516) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 9298140900131284402234) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951382) (lf 8117450172732132589576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 936846586007912498) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719763613) (lf 1117002666804314128) (lf 121508719763613) (lf 121508719763613)) (node (lf 1614019) (lf 909801897895477256) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7453367388276404027404) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 909834883848290372) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8117513256112264724548) (lf 90117)) (node (lf 8117288054694580748428) (lf 136347495530512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 14966390792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297))) (node (node (lf 40133852209159) (lf 3342661) (lf 40133852209159) (lf 40133852209159)) (node (lf 12282306727) (lf 138548935098396) (lf 12282306727) (lf 12282306727)) (node (lf 43435877294091) (lf 1004423675531460664) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500755017) (lf 114359142055956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171591) (lf 3260771) (lf 1171591) (lf 1171591)) (node (lf 12685090995) (lf 12482871354) (lf 12685090995) (lf 12685090995)) (node (lf 12396576851988690042896) (lf 8707493781512778776584) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 8707628905994274553894) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 106115288604825) (lf 954868679756578880) (lf 106115288604825) (lf 106115288604825)) (node (lf 50033349713947) (lf 7674737322161552801800) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910140) (lf 129754318340146) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335435) (lf 3195173) (lf 120959567364166) (lf 1335435)) (node (lf 1826977) (lf 9150287705672744402968) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 9396019212) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 90169885884436) (lf 876647) (lf 876647))) (node (node (lf 110512261111941) (lf 3260747) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174537) (lf 8043735265026314502172) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 1004423676336767044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1062930883168501780) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 102158438020455122562727954) (lf 7231862342004387381256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 882796793409601574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715631349909) (lf 10200743952) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393259) (lf 8265123239698251857992) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 8707854069482969071624) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 8117459206319666413624) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 990906274210873424) (lf 9463472261)) (node (lf 4362346513) (lf 7084369463003828371480) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 14966489108) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 8117333085738890510356) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3227987) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 136350717116456) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132727140365) (lf 13959422032) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484331) (lf 8117396144929766834212) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107986675685277862) (lf 123159127523406) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51132995624981) (lf 6936777487219280986120) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 97867943788586) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 1008898681950502928) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 1117012562409111628) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057693) (lf 666609718449569804) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 7674728343549600366652) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 120954064535644) (lf 4764852231)) (node (lf 1400995) (lf 92369446043676) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 90166933577764) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 7674728321559367811092) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461066) (lf 3539291) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1392782) (lf 8043735271623384268840) (lf 1392782) (lf 1392782)) (node (lf 999913480378728590) (lf 1826932) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577880275) (lf 909817291662245924) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 14295474325) (lf 14295474325)) (node (lf 11511308765289750265880) (lf 9150539923744552026166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 117112082825364) (lf 7674692286165279014920) (lf 117112082825364) (lf 117112082825364)) (node (lf 70926889558077) (lf 103366038880306) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280076) (lf 954863182198259728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 9298276029010826690656) (lf 141300197728441) (lf 141300197728441)) (node (lf 139103053717661) (lf 7674674273965792755724) (lf 139103053717661) (lf 139103053717661)) (node (lf 3383707) (lf 129754989428796) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 129755526299716) (lf 155655)) (node (lf 8117414157133615890572) (lf 1117005965339246608) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 738667311078342668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095471648) (lf 8117477196528920117260) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 40134926016521) (lf 3260743) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 8264979100320919928860) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918146) (lf 1004413780195098684) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500509225) (lf 936830094138802196) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973577) (lf 3211625) (lf 1140973577) (lf 1140973577)) (node (lf 12685041813) (lf 138550948364346) (lf 12685041813) (lf 12685041813)) (node (lf 15101206735) (lf 6789068426640514777096) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 801732000922091558) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 123158389325900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150449853405433495704) (lf 9150512907644345892928) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 121510733439179) (lf 111059801817096) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 103366441533496) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8117504252211544850506) (lf 7158066364012550996100)) (node (lf 1237135) (lf 7084306412609045069848) (lf 1237135) (lf 1237135)) (node (lf 47833655336967) (lf 76972794044428) (lf 47833655336967) (lf 47833655336967)) (node (lf 876579) (lf 6789149498030877360148) (lf 876579) (lf 876579))) (node (node (lf 900812293645844612) (lf 3359055) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751766537) (lf 9298167905236374257692) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162635) (lf 13288333382) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 7453232293481722200100) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 136352864600136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211795902611) (lf 90169080578056) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 909818391173873702) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720660063086346376) (lf 1008889885857349648) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846779546229620890) (lf 1008919572671742028) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555816989) (lf 6051198665889813790732) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 8117477220718175928376) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 120960372670546) (lf 10000375941)) (node (lf 12953329821) (lf 9297996766251510611992) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 765702102982148132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 7453286327881157722132) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 101166412497032) (lf 9150404808059149271080) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 14966997074) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 7453331372673524531236) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 97865662087176) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 107763548586026) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 12885426192) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 8043744299713359953998) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718491165) (lf 7453223273088327909388) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 7453376421863937851452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069458231330) (lf 9150341751067296202780) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912455614661) (lf 1004406082405629994) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757741613220) (lf 882786897804951572) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 85771370446980) (lf 3277149) (lf 85771370446980) (lf 85771370446980)) (node (lf 20401618984) (lf 9298167911833444024360) (lf 20401618984) (lf 20401618984)) (node (lf 44535523156041) (lf 6051162634893771505672) (lf 44535523156041) (lf 44535523156041)) (node (lf 16309182643) (lf 936838889426518052) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 12885426211) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 7379562422871689527354) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 8707709954294892953608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 891810590539431986) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 927847081589604368) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441906336) (lf 1004384089891045384) (lf 140750441906336) (lf 140750441906336)) (node (lf 1135030266232520860) (lf 8707691942095406694412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 103361878491196) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 990899677946413124) (lf 1138821)) (node (lf 221199) (lf 1008923970718318608) (lf 221199) (lf 221199)) (node (lf 125907571875973) (lf 846753702135431180) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 936825695286984716) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 8265006121918684200988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 122608163913788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 945837293393559572) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 12416491669) (lf 116561118134336) (lf 12416491669) (lf 12416491669)) (node (lf 50033618231379) (lf 7453151213295266594824) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 8707691956389057855526) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 1135020368882270286) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 9150593972437638709312) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733373595) (lf 936823496263729160) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 7453367412465659838520) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 129755928952906) (lf 2483101701)) (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 747678908379611156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 747678909788897300) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3178833) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 945866978798223434) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 93469494558756) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 14362001484) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056162730178) (lf 91268592222216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181909238) (lf 936839989743452198) (lf 17181909238) (lf 17181909238))) (node (node (lf 828750302635262088) (lf 954848888546885648) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1126002723126591642) (lf 981901273039798348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605901) (lf 6936642381429482881036) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 115461069619256) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 990907374527807570) (lf 13221666949)) (node (lf 15101075617) (lf 954846689524023320) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 909817291058266148) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 801722104512135188) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 12550758539) (lf 8265006128515753967656) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 14764728412) (lf 44535523139655) (lf 44535523139655)) (node (lf 2097388) (lf 7748515306650433257508) (lf 2097388) (lf 2097388))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 123159932829786) (lf 31339772715033) (lf 31339772715033)) (node (lf 12544308438262509879364) (lf 7231952413996934955016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315707) (lf 8117504234619358806058) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 14227767312) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 8265123246295321624660) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 91268860657676) (lf 139103322218715) (lf 139103322218715)) (node (lf 3252619) (lf 111063291478076) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 11342749829) (lf 109961632350236) (lf 11342749829) (lf 11342749829)) (node (lf 114362699792580) (lf 11946156082) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047274567) (lf 108861583835156) (lf 7047274567) (lf 7047274567))) (node (node (lf 10470137988) (lf 3408225) (lf 10470137988) (lf 10470137988)) (node (lf 11289920813158002606098) (lf 12214435894) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523123217) (lf 7231754255613330292744) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867109) (lf 120957285662756) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297257) (lf 9298059835337991585850) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 7748569357542543196210) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638229) (lf 1116998268757737488) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 846751503112175624) (lf 581699) (lf 581699)) (node (lf 794719) (lf 8117414146134136815628) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 7674755369545411149892) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 111063962566726) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 85772107743256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 909804096918732812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564843680) (lf 129751768203276) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 110511187370119) (lf 3539273) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 954848888547278876) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314768011) (lf 13153894463) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 9933062164) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3260781) (lf 3422724115) (lf 3422724115)) (node (lf 103366442500244) (lf 136352327729216) (lf 103366442500244) (lf 103366442500244)) (node (lf 50033483997203) (lf 666607519426314248) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781943) (lf 846767997195878438) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1008923975214694486) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124557991190806554) (lf 963880277192048712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191345281055680184474) (lf 120955406614536) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 882806689014251576) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 120960238452816) (lf 4630618117)) (node (lf 6509830173) (lf 116558433779736) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 891794096455729172) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876131) (lf 7453250299084138692628) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3293521) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140421) (lf 1004423676739420234) (lf 51132727140421) (lf 51132727140421)) (node (lf 1639370194860933196) (lf 97867541135396) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 16912449612) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929206034056095482002) (lf 7453250292487068925960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 11141021734) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6107389979) (lf 864783491727163408) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 981902372551442508) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 7674512144379207122956) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050849) (lf 12348981304) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 14764900444) (lf 1006706695)) (node (lf 352291) (lf 9150539907251877609496) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 11006631972) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 7674692292762348781588) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3359067) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 927833887450169384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 1826920) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 8707745998485074772004) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 117660831105040) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 138555109113976) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330671253) (lf 828737105206640648) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298289549712696230074) (lf 11409457194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 16643981328) (lf 51129237020685) (lf 51129237020685)) (node (lf 8657575997) (lf 8265123247394833252438) (lf 8657575997) (lf 8657575997)) (node (lf 139103053766813) (lf 6936804511016068513804) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 936852083566051388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 1004413779926663224) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781959) (lf 8117477200926966628372) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723147) (lf 3514795) (lf 5301723147) (lf 5301723147)) (node (lf 12550824083) (lf 136351656640566) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395921) (lf 7748263089678137262088) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936101522781798484) (lf 990882084955062308) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 9298167921729048674362) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553853078) (lf 882780300735184904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653533) (lf 115460666966066) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 113254932774928) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 936823495659749384) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 7674728317161321299980) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 945863681672626244) (lf 155653)) (node (lf 8117414157133615939732) (lf 954876376337989648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943860034904130) (lf 990866691188293640) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976450695248) (lf 108861046964236) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13745036271621) (lf 3162439) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342766215) (lf 7084369465202851627036) (lf 11342766215) (lf 11342766215)) (node (lf 58829979623499) (lf 122607895478328) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500754985) (lf 8117504222524730900500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892706439) (lf 3309923) (lf 13892706439) (lf 13892706439)) (node (lf 12416606373) (lf 116560715481146) (lf 12416606373) (lf 12416606373)) (node (lf 12396644407632502292496) (lf 6051198663690790535176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 765703203903062054) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 117658683621452) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 981890277923455040) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357961242) (lf 108860778528776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 11946328114) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597579) (lf 3227941) (lf 13288407110) (lf 1597579)) (node (lf 1269911) (lf 9297861658262689251352) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 14966423564) (lf 56630151028807) (lf 56630151028807)) (node (lf 942183) (lf 8117306064141126238228) (lf 942183) (lf 942183))) (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999399) (lf 8265096193911231774748) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 122608700784708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 81371645935636) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 117661166649416) (lf 31339772796967) (lf 31339772796967)) (node (lf 102158438020456222074355730) (lf 7305649318299359805448) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 8707745999584586399782) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 819738698689216528) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 954876376337989708) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 990866692597579784) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 891813888269008952) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 990906275016179792) (lf 10000343173)) (node (lf 6509830161) (lf 8264961083723387158552) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 990873288258060308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 765693307493105684) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 101166412513444) (lf 138549740404776) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928820162573) (lf 14966980688) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 828752498369429540) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986675685277846) (lf 136353267253326) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 64327135158341) (lf 7231925392399170682888) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332443) (lf 101166478721066) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 1116985074618007568) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1135026961187029068) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 6125057699778824273932) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105569) (lf 107764756545596) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 129750157590632) (lf 4764917767)) (node (lf 1466531) (lf 7822176177757792567324) (lf 1466531) (lf 1466531)) (node (lf 12101424440460528091144) (lf 122606553301028) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676933) (lf 7748515297854340235284) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1360014) (lf 8265096200508301541416) (lf 1360014) (lf 1360014)) (node (lf 999913480378695822) (lf 1062970465587028060) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577880243) (lf 8707773020082839044132) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 11274616867) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 120960574849172) (lf 7748479262460251439112) (lf 120960574849172) (lf 120960574849172)) (node (lf 68727329366109) (lf 107764085456946) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 1116992771199516688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115490054304) (lf 122606552866852) (lf 106115490054304) (lf 106115490054304)) (node (lf 1135030266232520916) (lf 101164465455116) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457287) (lf 12617416764) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 13154287684) (lf 155659)) (node (lf 270363) (lf 963886874261880848) (lf 270363) (lf 270363)) (node (lf 97926681115943859833552900) (lf 765688908842614796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450596896) (lf 8707773006888699510796) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282290311) (lf 9150422815860589019164) (lf 12282290311) (lf 12282290311)) (node (lf 99739700883462732043010058) (lf 1004418178241675324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757368004680) (lf 115458653700116) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898505) (lf 3228009) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013838485) (lf 109964048269376) (lf 12013838485) (lf 12013838485)) (node (lf 15101206729) (lf 6936642379230459625480) (lf 15101206729) (lf 15101206729)) (node (lf 16712130803) (lf 7231952430489609371686) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 136352529055820) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 909801898499457032) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 8117414170323392626744) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3162407) (lf 115462277578826) (lf 1089541)) (node (lf 1826967) (lf 9150341748868272947224) (lf 1826967) (lf 1826967)) (node (lf 56629748359175) (lf 1062926485121916940) (lf 56629748359175) (lf 56629748359175)) (node (lf 942147) (lf 7231871355800711905300) (lf 942147) (lf 942147))) (node (node (lf 7379454317793297612932) (lf 3408207) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046766629) (lf 9298275991627431346204) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 14966898758) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 7674593222366639472676) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 138551887888456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605361361107) (lf 8117306057544056471560) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872496543863466164280) (lf 909818391979180070) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302635278484) (lf 1116976278524854288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126003273486450858) (lf 1117005965339246668) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51133398294605) (lf 6272559594774731063308) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067553) (lf 8707773031077955321912) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 14093713490) (lf 11074117765)) (node (lf 15100813469) (lf 8265006119719660945432) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1004400584444756004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 7674647256766074994708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 7600923341861002149928) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 990907373118521426) (lf 59929625468941) (lf 59929625468941)) (node (lf 1648378493627318350) (lf 7674692301558441803812) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10268876947) (lf 3506557) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 136353669906516) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995510293) (lf 8117369107938839773192) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 882798992432857130) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 13422362640) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 8265105228598277226574) (lf 16980091037) (lf 16980091037)) (node (lf 105181121531399715726983244) (lf 90169349013516) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3187075) (lf 7748524327043827548220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 10773348921001831055364) (lf 100066027552796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 1004410480452206634) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455))) (node (node (lf 9463480452) (lf 3342685) (lf 9463480452) (lf 9463480452)) (node (lf 20401422352) (lf 102266795671606) (lf 20401422352) (lf 20401422352)) (node (lf 53331750412365) (lf 6272523563778688778248) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867123) (lf 115459727441956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 12885450816) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719529) (lf 8265006138411358617658) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104422856248573974) (lf 846751504521461768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 111062620389426) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 954868679756480528) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441873568) (lf 738665112055087112) (lf 140750441873568) (lf 140750441873568)) (node (lf 1135028616763703452) (lf 7231970430594467725324) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1062957271447568452) (lf 1204357)) (node (lf 778267) (lf 1117010363385823248) (lf 778267) (lf 778267)) (node (lf 125908377182341) (lf 1004406080392364044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714698912) (lf 115458116829196) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 9150449837458353291292) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 891820484734795844) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757233557544) (lf 120956211920916) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5435957257) (lf 3178861) (lf 5435957257) (lf 5435957257)) (node (lf 12684927125) (lf 117660629778496) (lf 12684927125) (lf 12684927125)) (node (lf 63227757764691) (lf 81372987424776) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 828753598686363686) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598996) (lf 981901280086278228) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665770) (lf 9298167925027583557696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 115457848393736) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 7674728341350577111096) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 13556940874) (lf 4630585349)) (node (lf 2214830105) (lf 109961363914776) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 765693306889125908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 6567806583544469602324) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3211601) (lf 1006739467) (lf 1006739467)) (node (lf 3825541129) (lf 109962437656616) (lf 3825541129) (lf 3825541129)) (node (lf 59929625469003) (lf 13556768842) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478797) (lf 7305712384087305895972) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 14630469708) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 747672311913824264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 945847188998209574) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 963856087935844368) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1008922871206674508) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 7231790286609372577804) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657838145) (lf 120958627840056) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 115456506396754) (lf 13221798021)) (node (lf 1008911880453062808) (lf 981868287690899480) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 40136939708425) (lf 1004413778584485924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 6936804515414115024916) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 9150449844055423057960) (lf 15772115115) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 14967079004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1933520) (lf 107763145932836) (lf 1933520) (lf 1933520))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136297) (lf 138553095848026) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330785989) (lf 7305739390291907379208) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 115460130095146) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477269) (lf 14362001424) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 9150566961834990714964) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 747674510937079820) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 909830486607085628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 15369314469) (lf 10469605404) (lf 15369314469) (lf 15369314469)) (node (lf 936859236700815496) (lf 14966734898) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274535) (lf 8707754996888236507156) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 116560447045686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412305) (lf 7305541231908302716936) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 11006705700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659591) (lf 622627) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297241) (lf 1135009369000869946) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553951430) (lf 7748515291257270468616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792886373586534460) (lf 114361155321906) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 954873077803057168) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 1004406080123928584) (lf 614467) (lf 614467)) (node (lf 778331) (lf 8707709956493916209164) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 111063828348996) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 114362497499206) (lf 1204359)) (node (lf 1319067) (lf 6715317487938654404632) (lf 1319067) (lf 1319067)) (node (lf 8412670170696942895236) (lf 1004417075508805644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 9396191244) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825541159) (lf 981870486714155036) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 13154115652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 990873288862040084) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3309933) (lf 5570207763) (lf 5570207763)) (node (lf 101167016476820) (lf 138551351017536) (lf 101167016476820) (lf 101167016476820)) (node (lf 63227623530515) (lf 6125057697579801018376) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577650871) (lf 7674728331454972461094) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 1135024766928781398) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399648939) (lf 981894675969966152) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 9127657480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 8707746009480191049784) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 13959495760) (lf 2483200005)) (node (lf 2214797329) (lf 123155503644696) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 909808494965243924) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 7674611227969055965204) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3342673) (lf 5033287691) (lf 5033287691)) (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 111057654505546) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399517260) (lf 7305739405685070168100) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 46730922074131) (lf 3506553) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968418983) (lf 116562057658446) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 93467615510536) (lf 1744981) (lf 1744981)) (node (lf 17181909176) (lf 1062940778773151782) (lf 17181909176) (lf 17181909176))) (node (node (lf 10537361555) (lf 92364077334544) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1008923970718318668) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 81373255860236) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050817) (lf 990893080071340088) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 15838576744) (lf 2617319431)) (node (lf 417827) (lf 8265123213309972791320) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 14966620196) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 103364025614356) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 11476983951) (lf 981877083783921704) (lf 11476983951) (lf 11476983951)) (node (lf 114912858267791) (lf 15838576735) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 882795694703280164) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295441557) (lf 10940022812) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 7822284278442500816950) (lf 66524816023577) (lf 66524816023577)) (node (lf 120960574963908) (lf 7231970428395444469768) (lf 120960574963908) (lf 120960574963908)) (node (lf 2072701) (lf 1062942977796407338) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 16912449552) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543137) (lf 9150593986731289870426) (lf 4362543137) (lf 4362543137)) (node (lf 139103322218709) (lf 7231952416195958210572) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326211) (lf 115461338054716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 56628540137479) (lf 119857237147676) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663051) (lf 12348547128) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 909808495569223700) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3539297) (lf 5301723143) (lf 5301723143)) (node (lf 16308986035) (lf 138550679928886) (lf 16308986035) (lf 16308986035)) (node (lf 53331750363153) (lf 76974940848136) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250566740) (lf 990882085760368676) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 8707745983091911983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 945853785262669874) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730837) (lf 117653516156944) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 945830694914506760) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 107761535320076) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 8117504248913009967172) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 120959433146436) (lf 286725)) (node (lf 8117414157133615939724) (lf 963883575726948368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 1062924286098661384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600452128) (lf 7674755338759085572108) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503532199) (lf 9150404801462079504412) (lf 15503532199) (lf 15503532199)) (node (lf 50032947060747) (lf 1004410481660166204) (lf 50032947060747) (lf 50032947060747)) (node (lf 57731273269289) (lf 936830093333495828) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695887) (lf 3342691) (lf 1695887) (lf 1695887)) (node (lf 12416606357) (lf 123157785346106) (lf 12416606357) (lf 12416606357)) (node (lf 12396644407632502259728) (lf 6272559592575707807752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 97867675353126) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 117660831105100) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184537) (lf 1008911876090331200) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 891787499989942280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060608667254972) (lf 1062947375842918450) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1335443) (lf 3260709) (lf 13288505414) (lf 1335443)) (node (lf 1269903) (lf 92369177608216) (lf 1269903) (lf 1269903)) (node (lf 43435608825863) (lf 990868890211549196) (lf 43435608825863) (lf 43435608825863)) (node (lf 843811) (lf 8707601874500905631764) (lf 843811) (lf 843811))) (node (node (lf 756688309476966532) (lf 3342667) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57727112241161) (lf 9298113862040845713436) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 909835982755938374) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 1062930883705405460) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3178869) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 119860189937736) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953392339) (lf 7453223270889304653832) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306077753) (lf 882796794214907942) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349897) (lf 864774695634010128) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 963883575726948428) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817037) (lf 1062924286098735112) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754267586782) (lf 7674755362948341383224) (lf 140754267586782) (lf 140754267586782)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 1062963868517335120) (lf 11074084997)) (node (lf 6510092321) (lf 9150404799263056248856) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 81370840555540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925283) (lf 7231925398996240449556) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3293523) (lf 11476770955) (lf 11476770955)) (node (lf 92919873962120) (lf 7084369471799921393704) (lf 92919873962120) (lf 92919873962120)) (node (lf 59929625468997) (lf 114356189388880) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371817700) (lf 7231970443788607258660) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 138552290541646) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 46734814781461) (lf 7453286321284087955464) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 103365502009386) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 12214255632) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 1117015860944044108) (lf 12953559197) (lf 12953559197)) (node (lf 51132995575837) (lf 6936714439023520940044) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105537) (lf 8707746011679214305340) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 8043537106642709839900) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 14966636582) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474236461060) (lf 3195229) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11409866894) (lf 9150539916047970631720) (lf 11409866894) (lf 11409866894)) (node (lf 999912930287337614) (lf 122610311397468) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 114360215797796) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822122132367603810436) (lf 11275624488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639145) (lf 9150593966940080570422) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 103363220307976) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 108863597101106) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 900825483422728208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441906360) (lf 1826879) (lf 140750441906360) (lf 140750441906360)) (node (lf 1008927827197329564) (lf 8117396131735627300876) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211529) (lf 8707854098070271393852) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 990899677141106756) (lf 77978150488493595035746308)) (node (lf 778273) (lf 981901273039798288) (lf 778273) (lf 778273)) (node (lf 125908377215173) (lf 801717705861644300) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474257) (lf 114358605185036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 9297996768450533867548) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 12617244732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 8117513229723985657876) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140957193) (lf 3260777) (lf 1140957193) (lf 1140957193)) (node (lf 12685090981) (lf 12885524544) (lf 12685090981) (lf 12685090981)) (node (lf 123159329751240) (lf 7231790284410349322248) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130791) (lf 7674674288259443916838) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 138546787221571) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 9150539929242110165056) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 8707773004689676255240) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 846777891995222072) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3227943) (lf 120959835799626) (lf 872488965)) (node (lf 1826959) (lf 100065759117336) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 122604942688268) (lf 56630687883271) (lf 56630687883271)) (node (lf 942115) (lf 7748380189865518874644) (lf 942115) (lf 942115))) (node (node (lf 900812294652502150) (lf 3440975) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688581) (lf 990900776048754758) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 91270471270436) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 13825065036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410819158163) (lf 738665112659066888) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259417144) (lf 114360350015526) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 828746454143238280) (lf 10469212176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126003273486450842) (lf 1135020364117164108) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605909) (lf 6567707499954620760076) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 114361557975096) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 129756465823826) (lf 13221601413)) (node (lf 12953329817) (lf 9150449835259330035736) (lf 12953329817) (lf 12953329817)) (node (lf 1646665) (lf 846766896274964516) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7748434233061047418900) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 1342130965958639626) (lf 7822284270745919422504) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114897932) (lf 115455701016658) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248919761) (lf 103365099356196) (lf 17248919761) (lf 17248919761))) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 138552693194836) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327672045589) (lf 8707664918298619166728) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 8707755008982864412714) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 622608) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 9150593980134220103758) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105180088500219139439820828) (lf 738667311682322444) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3219847) (lf 108864268189756) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 10773348921001831055364) (lf 102265050841116) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 14966669354) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 882786898610257940) (lf 7449944167) (lf 7449944167))) (node (node (lf 10470137994) (lf 3318163) (lf 10470137994) (lf 10470137994)) (node (lf 167130062716944) (lf 105565330604086) (lf 167130062716944) (lf 167130062716944)) (node (lf 44535523155985) (lf 6789032397843495747592) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 8117513238520078680100) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 9150449853951027707962) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 7305793433487435923464) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 8117477217419641045042) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 963875879145439248) (lf 121508719730843) (lf 121508719730843)) (node (lf 1597507) (lf 1004400582565707784) (lf 1597507) (lf 1597507)) (node (lf 1135030266232471708) (lf 7674692288364302270476) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293453) (lf 108864805060676) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 107759925002308) (lf 1335429)) (node (lf 188431) (lf 1135024762163740688) (lf 188431) (lf 188431)) (node (lf 1026937276696404162) (lf 1004410478438940684) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 900805692481929244) (lf 2751782949) (lf 2751782949)) (node (lf 120410416439435) (lf 936856481008582724) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 9932963860) (lf 1925227) (lf 1925227))) (node (node (lf 82209907356971112272592904) (lf 3195245) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 846777896962130068) (lf 119859653066816) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 47834460741651) (lf 8117233999950018412552) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 103365233573926) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 1008922877850550356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 9298276011418640646208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 8707809033486695284744) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 107764488110136) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1062960569982451786) (lf 1409392645)) (node (lf 2214830097) (lf 10201169944) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 828743701672427540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 7231889370199221420052) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3244369) (lf 2885787659) (lf 2885787659)) (node (lf 7046897705) (lf 11274911784) (lf 7046897705) (lf 7046897705)) (node (lf 51132458688525) (lf 14966931530) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590604) (lf 7453286336677250744356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 15033172044) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 6936741458422261956616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754200477880) (lf 11140923430) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3959660571) (lf 11274616848) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1117009263874179148) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 7305577262904345001996) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 12348883000) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 14764802140) (lf 7231862348606289805445)) (node (lf 303139) (lf 1008889885857775640) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 945846088077295652) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 15771984011) (lf 9298023796645367906344) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929432590) (lf 852031) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2097360) (lf 8117450188125295378468) (lf 2097360) (lf 2097360))) (node (node (lf 10537345173) (lf 3441023) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510330785941) (lf 7674674271766769500168) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 11409358890) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521677) (lf 14630469648) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 139103053766869) (lf 747674511742386188) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 114361826410556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 15369281669) (lf 113260167282716) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 1004423675128807474) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449927719) (lf 891794097865015316) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973575) (lf 3473761) (lf 1140973575) (lf 1140973575)) (node (lf 12550856883) (lf 117659958689846) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 7453115184498247565320) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936103172250681444) (lf 129753378816036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 622659) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 8265123232001670463546) (lf 12953526441) (lf 12953526441)) (node (lf 999917328870719638) (lf 107761266884616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180253) (lf 8117504239017405317170) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 1008916274136809488) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 778327) (lf 846753703544717324) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 936857581124190278) (lf 1597575)) (node (lf 1319063) (lf 6862891440528599253016) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 945832893937762316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 8707854071681992327180) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3195211) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782921) (lf 1008892084881031196) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 14966882372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960523) (lf 8707854076080038838292) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (node (lf 103366039732372) (lf 13422395464) (lf 103366039732372) (lf 103366039732372)) (node (lf 102158438020456222141603906) (lf 6272631650169745866760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 7748515307749944885286) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 702645106632753168) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393267) (lf 1008916274136842312) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 129751499767816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 7674737348549831868472) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 129756331606096) (lf 4630683653)) (node (lf 4362346521) (lf 136349643374616) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 945837291984273428) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 7748398204264028389396) (lf 1990887) (lf 1990887))) (node (node (lf 5033385995) (lf 3162451) (lf 5033385995) (lf 5033385995)) (node (lf 92919941079177) (lf 119858042454056) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1062960569982378058) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 7674674287159932289060) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46731190509587) (lf 3539321) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 117661569302606) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995625029) (lf 8117333079141820743688) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 91267250585638) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 927833887449874448) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656064114716) (lf 1135024762163740748) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057741) (lf 666609717644263436) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105593) (lf 1062950674377801784) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 950376) (lf 4764803079)) (node (lf 1351843) (lf 9150593950447406153752) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 990882084351082532) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11409866894) (lf 1008898681950797864) (lf 11409866894) (lf 11409866894)) (node (lf 113813078204559) (lf 15839518828) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 108862657576996) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312389) (lf 10469531676) (lf 10537312389) (lf 10537312389)) (node (lf 66524279021593) (lf 8265006136212335362102) (lf 66524279021593) (lf 66524279021593)) (node (lf 990909030104334484) (lf 7305757404690416893960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732084845) (lf 101167015591986) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 864791188308672528) (lf 51131384569869) (lf 51131384569869)) (node (lf 8657575993) (lf 9298167939321234718810) (lf 8657575993) (lf 8657575993)) (node (lf 123709890928797) (lf 7305739392490930634764) (lf 123709890928797) (lf 123709890928797)) (node (lf 3416479) (lf 120958896275516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912192706764834) (lf 123155772080156) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 50033081294923) (lf 12348809272) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 8707773011286746021908) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171595) (lf 3162467) (lf 1171595) (lf 1171595)) (node (lf 16308920467) (lf 105565599039546) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632502292552) (lf 8117197971152999383048) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 1062939679261524004) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 16644333688) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9298059838636526469184) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 882780301540491272) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 120958225186866) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730829) (lf 119852807847952) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 8117450174931155845132) (lf 1827031) (lf 1827031)) (node (lf 3227925) (lf 936856481612562500) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p31897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c31a887910fa1f343e98847123244bc1848f5f04ba1b7417a838d05b644ce7a291318d3a1aea897c6671f723eec7c5912d8ece1af2895c6390c66113c229912988963e82893c04701d9449612481aca22f21fc3eb8801028d445618a8e56a223199c3328ec100823e5a887c06f1e22096432791111d820a6c887826aa2234444036806b002232043348f97007600fc6f28e5701d303a40f481f1046144468888de5002203b2888d11100de3c4488b8f97222a3b043338fb900e23e84229867307e6016432784cb081221e43e68885086a13443338fb9099609647dd86390c6a447c34d84a11f51447e327840910f21f3447f86671f7218c488f86dd0ece3d7c891c3091f1544860768de4a23f102488ec6bf223721f488cc933123144560378f1104b2193c88a511784b2193c3348ec1222b0a6c137511180e23e8402c801d22223e5c88791138cd23b02888c8290fb6220441087cd110a19cc1f98fbb0c9e18e431b8453086e102c2b3853d0a8a14dc7d9510f80e23e84339806f1e2220843e6882d00b2096414d8280a21b1d9c37d510b8082193c8835109855a09ba41cc44f1071441e1569072a20b12c426591039f5203246f251019bca07ec87fc04b01d543f626884d91f4219cc02f8434a1f343e42a7854921f73ed42c58fb2a1f3231449690cd0df61d947da50f78fae24b437d50f59d8200e47dd82570c9e09c426583f10c9e18e431b882110521f343ed889d1102103486b853d0a96151472b8fb51f6604b429c857f0b163ea405c869b092143ce2688fbb21d31acc178825d0c9e18ec31c86330dba19ac31886730cea3e84788807b089a43a414990f18e3a06241a250e9857e356485fc10f01c120e641c90e91f5120e67db90f1107221e43e6889d07e218cc05980250036114c7d0844909a2123c3518f45018e379443e87d30fda193c05990bf01c143c6640803b007e00d46f28e571ab2031486e483990723eea877c89d0f9a245435d483987e2193c206853d0c6e00940108c8121ae152c2a28e571f6a3ecc29c81cb21de3e8422a88391ab243746f250ef804a18dc0108539039614dc319801b002632042248571020208c40fa8167034235642308fb69073115441c8d58a1d343a47d084531f6d43b67d990eb8b1614e2874c633004a006c22484d921cf3ebc22e8fb6a1cb22744a08878a17f22043ed882910fa1f4c48c90e51d82199c85f8fb8a1cb006c0099073052a02ac871c10f1ab143867d090df89b21122843c03904e12296012801b09a2134c2248fa084db19947dc86691d8202cc0128013114a395c1368de50972421c20c50cb8a723eca843c6651f721a6c1fa8fbb0c9e156c2ac8fb51f661d942c090a9210e1242136c6691d82229472b86651f721a6c1fa82571f6e193c05980250026320406290dd1ab2106401982b30ab615641368fb51f66208425a85810f9a227424848a58cca3ee434d83f51f76193c059801304ae0fe463e8c7f007a22946f280c71e8a106429e90d31042209441387cd0fa61f5c3e588331232200449682d1217e12d47da855521963ecc0db86db023a1bec3b387dea17f1a6c35d48a58cca3ee434d90be9073072c2bf801b002602ac14a80a9016632040d0819b046203340658fa91e8a0fd412d86a310723e5c452864f0cca19a47dc8ec1097200e4248826d113a250441048a5804a004c20d48398d46096c1fa84b3092222943ed8839059d437600d80130186436405450db87e2435c72b80210026320420284090a9600ec01a8fb51bca35640fd80c302ce43660d0819b0461435e32f803f0aa21032404c6490c6e107a3efc147028a003c11a816d03c6203c40887e30fbe2064404821b00b6065a86ac549023a051a869c66104e1434638e81890af1433e11d821b0c1220644a988f0a19b15fc2c58fb307ee1b6c08e8522a197095c29e85551f66047413890c9828e431e41390c592462002861c03904ae09c4860c8210f9a20cc16750bf8cba00e412b84b904e242f641290bb8fa6246435d50b9809e106a85bc1710e0a42d60cb90b38e5e42c640688fb127942be11082e4a15b0f540b78707065e1cbc4288953126942ae3a6859c8163031c07440af8162004405750a58bf6186a360c3fd21491af6360861f0d7942a634d84b50d7d429635780d30941001e00380052149049e09481270461429e4238941124d425e84b882c89cf180427350a58dba0bca851c17d06d206a2850c60109c52236477888ca10b4214419509f9282227284ec7cd1109426e00380010cea0a0284cc885212f250448447878f721e1a84ac9411065424e0bf82309e931a7434d8f48a1231f5c462508f8ce610d2846c69321171f3c485484b8fae212a443c7cf110d422635f9087913a42164a08914a1071f6c4525081928220b283fc849106b24cc41a507d91ee1fd649287f4830f060c0c3802aa0f706140c0802aa0f305ec0bc802aa0ef01ec1494faba0ee3e642598faaa0ef12dc2648f929f5b05f40d84f9d9f3a3eb42658f929f3b12e42598f9ca0eb114c2308d84a0e7095c13649899312144c4c350718f3628260e083ae89d713dc27c84eb141141be3cf807300ee08c2836c04f083d41ae835906d005e00cc6d5506da0d6341401c8ce8a0d700c401b803d19d541a68348e1b09924162834c4cb098e385a833c24707c1) (ReplayFast.packedGroup 6 0x3ed2419c26d1ab203246f2802f0c9e22043ed882910663ee43338ec110730acc839483390fa1f4c48c87ed10f21f3447f888504da35644168f9708c20fc40648de5005e034c7a280b31f76441487a869d0c5a43cc7d78f5f21fa43a2416c26d1ab203246f2802f01a63d1412d80b30042006c7dd864f0c7218cc33486651d823ee4159869d20e6208441287cd0fa623fc3f689190c5a3ebc3eb8fb5105a3ecc1fb86db0c6219cc7d0846b21bd20b631c86370aaa43aa3ebc765099a1afa316c02f098a0444070426d90663e5c33486651d823ee4861882d10663e5c3328fb91f761f5c36d8fb30c5a18a405980210c9e18e431b826d081e11c429c8faf0afe12ac877849090671f5c3168fbb10663ed42a5864f105a440c41c840510fa1f4c48c840121b64422419cfbb0fae1b6c7d9862d0c5220b4010864f0c7218dc4198fa9019243b42c58de50a7600ec2b390cb1f5e12fc22e90db080a3ee485dd0bb10f9432e7dd86db1f66162c31686250c9e18e431a849d09a213647d08453081610c444ed09d10f120ce7dd87d70dba3d7c36d8fb30c5e18b4314882d01660084009864f0c7618dc64090e11bca03140638f45113a12c42538fb91f5e199c8888ec1219609c441088290f9a1f6c419888105a20e3418091150642102c22790dca22b031401086390c6e320429e85510a6e395c0c4871d21ba11bc2bd50cb83fe03ca44ec82d08023eec3eb86db1f6618b431480b30042193c31c863710721f7c865887911021f343ed889d105212442bf85390aae395c01f91090cce441c76051099f761f5c36e8f5f0c523ee433590f38c9e43ca870c4011f761f5c317862d0c52189441684b31072436c870866aa1e71afc3b39122a1c300ec88f47d7905a1f5c7dc86651f2e43cc8818fb521c23d1406380d32269440e26484af2205438632787d71f7244443338ec1220e20a43ed888121e619947cb83f1105a008400d8fbb0c7218cc8848fa9019243b46f2840b097e113c22990e11f5d442632787d71f7244443338ec1220e20843e6883304ae20b405986a3059d43b631c86370a7a151487650f38fae3ee486dc64f1f7620b43328f9710721f7c44087db1052199c7608257222244223ebc82d1f76193c8938ec10cd23e5c88288390fbe21e443e87cd0fa61f5c48c8fa901a644ca3efc3f10812101401d853d1bca031486d47d78fae1a6c41691271d8219a47cb910507e202cc00d8fbb0c9e227447f848f09a220047d0867308a618c486587df1f1622963b386be900318e4319846f08911f7e12e83091ebd1f5e34d882d224e3b043348f97220a0fc40598fbb0c9e18cc7d7845d21961adc3b38f8b0fbe1f3444e87d7091e11cc45247df8cd23e5c1f88fbb10f2435c88a47d79f76193c34d882d224e3b043348f97220a117486586b70ece3e2c3b28fb507e202cc010801b0c7218dc3198c7d18fe1f2c423889d117e23fc248848f0afe1344226912b0a7214f42ab84051cae21f443f803f0fa61f5c3f6880106123d7c12e811b05ea43cc0dd87dea257159c3348f9707e23ecc2a28521024a04747af830d1cad432e1f880b30042193c31c8637122a24643e687d3113a21f424884050afe14f42a290caa24f1acc416864f04ae099c33590c307ea1a6c136847108da3ebc7d084ab0ce61aec318910f922a250447f50c3905a3ea40648de501a63d1434e80b30c9e430a885c3f50d3618c2416cfbb221e18ec31c91271d82442c7cb8049005644ac156882ca2571b6c36e8fb3026e3d7a87cc7650a9e1bea416d1271d8220b472b803d1f76095c327826f10421f3441988270fae442c7cb86651f7244ac7a2869d21f23ea489bc0c1059d43e632786390c6a43e4251512ba21e449c760910b1f2e20b472b803d04ae193c13788210f9a211c31d8639009200ac08c863b0c6a0b6c1c682f505f63d7a416d10f0c7618e48938ec122163e5c024802b0c9e320489b826b10461f3c41f913b1e8a20b478882dd227a049c6f281f101d520b67dd910f224e3b0431d863922163e5c024802b02563d7c08c82570dba193c3328fb9226e09ac41087cd025a3ecc895882d0a7a19d41408067227144f60248c8105ba049c0d082ed022602a42388faea277449c76082571f76443c31d863922163e5c024802b02563d7c36e81190c9e19947dc913704d620843e6812d1f6644ac47f853d07ee1a74318867322733e84236841884d7095c1355137a24e44be1568ec0a10f095c843512b87ee208441387cd0fae22fc49685230df644342bf875d0eca3e2c7da855b03fa17b2885d12f1f7618e431a910b10421f3445f912b008601146f28e57096613242a88fa91f6a4334251512ba21620a43ed8881104e1f5c40091271d8201041f8910f1f76193c31d8639005604648958e570aa2102c0a2844f031a02a289acde509663ea2895c11910521f6c44088210f9a22fc1f88fbb0c9e04ac0968f5f1f661b742a285210816159c895510ba24e442c760512fa24e3b0402083f104ae3eec3279135008a395c89790d6a26b449c760804104ae443c7dd864f0c7618e40159135225f22043ed8829221109c612b8270a24f443c31d8639008e00ac3338fb90cd23e5c7dd864f224e3794265803b225e44d61f890d7081a395c2a2812d1f6544be3348f970cce3ee4265863b0c72011c01581191f76)) (q (ReplayFast.packedGroup 6 0x200c49751818cca107a8bfc6c30d8a1932855c1cb215545f6037807b08ed45ee03d867f089945e6132874f0e920c028bbc10301fe00aa205c3f1081545d600c863901e545ce2f987b50c1145c62ee86169e3f14f429b8e8d9d1a15242a28e669d1b3a342a890008a6f0ffc29b4e319e4215447184e2fa2e238bc2a88f1ea2e315242a28e2ca2af05fc8ab516f84be011c8a3863301e545b611c83b7036e0782801c549200545ae3d885bd148608ec47e916983c2205e43b8816a2cf06ec3a385130b0945963a783aca2c70b541d6460d8be618328b0c0490839457e2f987b10c121ca4563c8f5126f24e449b4a438be608ec2de86089453290c5638a2b06a228a2563c35d06ae2b1a521c35f06aa0d6c521515da2ba457c0ee81df19d1457e68b81d919fd45766868cf103b635a28adc06f008a029a87ac66921e9414e179884710f1404e75090130a8e414a527c3f1007e051487d840a8a6f1bac29b4a2d949e28b28acd14f1501455e2ff8719088215ea8aac5ff131e451c38c857a9e6b38cc79a85471e4d454e12881ac8a6f04dc29b515187fa1abc326514f96360edc5844b61843a08940d44ad5808e01bc0534acb84a2185a41dc86b1075293e5278359069e2b2a527cad506a62d82523c055083d28b65238a2d069a293a8a6c12d0a71452e8a19146a2930c0401582d303920ec28a3c06f052545162fe85ff0a65450e33e87a685e709741795141849206a289fc3ff025a14da89ec74f075d44ee34e825b0fbd44e63dc87a6a2670ffc29b512b8cce03ca349c67300be1a4c049912992221fae47787eaa24f093c1e483e8a2471abc06982daa23f092c1f2440787e2101a88ac25b016e0b4230dc50d0f8a186a888d1112012116c7f7511188c2115481247c98f920fb2706ce0d222237fc2588e1ea223383488884af1c05444e23086550815444625a8e0d9c1a382c2638df89fef130c25f84ad1fed443e089811519dd442e0bf8578a02312dc2599010a21300ec8805105843a08940d5510384b6030416851018cb61032440c8ef110143f610e82250361231608e803d0a92434c8638144900723bc401426f8cc2095c46288bf12462504413892704de0d7c37c50fb910620164358804a1eb0154079498f8cfe263a879c7c904a60faa1e5c3cb0f7a0faa877c7af07c143b61f884bd0cb61022452c6591149430632e869d04b602dc8609086a1d7425441050e9908e1fea870c2790f6e1e9a86fc3fb0c0217fc22641b38f9206ca423c941108d06ce2fd82530c3506be0d7821f0365437609b853a865b0f5419650db84da21ea866c0350811432e1fd8075020e1132861c04d01e541de064849e98fb070c0df849e974323cc408c94910212b660bf81b084f31d2c3a4864c81e7097c13c40ef81de004c0794a97819212824c7c26120ed24663e1836f07d9242e0dc858689c7180408384e291f30324251488587f60b94271807b089920ce439882d91f623e23f3c74703760e5a3f1c5fb0bbe185a3f0c5fd0eb21e9a105c05308350826104821d04151f7e318910f0d7d1f6e2a8811b028d1f4e32b826e8f9b41cc39ec0910ad3208c136c9430fcd023e0478fb682e7073c2f6408f84da35642b48ec1056605cc327873d0cca3ee483988250fa6246441087cd11fe023c7d4869b04ae18147dd82cb15861ae437a86ed1576442c207868315691f3e0e7857f0eba17b239ec26d1ab215a476082b304ae05cc327826f04da35647cb846102e6023c7d483f51f76193c41487db1102102420584b3095e15446f28fb51cae1ce602581fb01e515a61368d59057215a234ac74f0f4d181639e879d0e7116560ff80f08ad3199c7dc8c7f18fa3eec1368d590cd23e5c2308173011e3ea4258869b07ea193c204887b0f9e242c43e87d3123215a47d7864f0d221a5435b86710cde1c943b2875f0f3225443f188f10c0a09d456c850d15bd15a633484e908f609d456c4173806a00cc8898f96811f1f7c7dd86390c6a023c1f883f307ee3e5c7d08fb30cca3ee425184a10b16165426c8fb51f5e1d94260898f0f721e02047c7df04da356432786390c6a023c7cb86690cca3b047dc84a102e6379402787df01d905ce26882b320e6208441187cd0f9e221445a81731f5e140e23184c50a0505ce87e84d908b63e82047c7df0c7218d404784a28247233c4a98806811f023c7da8fbb10661f7c1368d5908c220b443c87cd110a100431c86350c66128487e8faf08f612ec5cc855d0aca14442cb852702762e6c091805900be44a2091c40104da3eec3ef8d5908c220b443c87cd110a43f423d84d110f61f3c3f386390c66423c7d08123089605c403d8093054e3c42091c26d1ab218e43198c8118fe3e842b4844b09be233c03c807b0fc608c4788880704660a9c0ca8092811f3eec41987df04da3564230882d10f61f3c3f388790f9a22fc44284010c7218d463e8c7f218615fc2c590cd1f66395c36d85230a3e002c0b98123094243f47d7847b011e12fc880410d83f603aa047c5a3173217642eb85d1152e2e845cf823b0f5a182486788f5021a1f84047880b0329430e3ef86390c6a128a281c1110a0520ce2a8854b0a8a395c7da8fb3025a43b2416c64f0c7218d4205854b0a8a43ec25147df84da35647dd864f004203246f2802f105a3e5c1f8846110661f7c205910321da) (ReplayFast.packedGroup 6 0x17828f8c1b723e1485e0de81bf0055485613d82c8a42705fc2bd51f1877647c2908c16f032d483e3068199a32e066248fc7f1123d483638a87a6a4171d4c1d786e58dca1e9a904c24b240f1f1c1f55205a116208a901c873105a1832900c03b01c947fe3ab83b0a3fb09240d851fb8f9647e64108270a3ef08dc8fa90ad877642b28fac5c30f5a182a8f9c1b723e31d0c1cc50938bfe424a8f7c7c70dad47b6490886ea3d7225c47b51e982aa052c01551e785060d1c11582e4a3cb234c2b651e38a4e442a8f0c2450112477e3069197032d245e8458916a3bb013c20c51dba0e647664158882a3af08ac0d451d58ba6185a8d8c3e12362065a8e9c24f07060fb28e8c5a10b3e149c2f751cf8846473638581770ad942b63a181b70b861eb411d88f111e6217440889210732078c3b890ad016e1a7406e86bb122a472e84a82cea39305f41a2494f8ee2205e40b894ea38f06ec2c351c5844208ac0d55155a2aa182a8e1c665082d47060e1859ea37f19fc22551bd839a1d642cf47f78fee21ca2f0c5e1235d46ee419860aa37305f40d651b7808646d606480f0a367078c5d0860aa363203443951af849a185a8d6c6c70da546ae89b80aa8ff31fe447148138fea204a8d4d09110fd469e3a08584a2e3234c2b55167845606c28aac77122972484479483b907620728a4c171032944de035806d0461444e3ec881aa213093c1f6510784362412880c01b014d43e632f9188a1df10ec2bd490b8e82242a869c4df0899433e3d690cd8b864602856c76f0cb21dc2847c265229103a602580e8a0cf17cc867501184c24552349c45b0d2528b6130914a8c131ec43044a298cb243e24acc66122191f5e32c87d692af0d5c85649558bf645c24a9c5f522cd254625c90109293132c8844947806a444a4a1c74b2271107e1fe841e928328a4516493987a243ba462c257118924ce1f89100925b0fc486649258d4644da485c5f51215248e1f9908e91f700f486948ef8cc209c23e9c2570fa51f6e01f87da91c3195c883426984ae09a2168c25b05a10b3e12d82ce89270fd4249460b8be6182a218c3f3086110de1f98436865f0f54197427f84b209fa140c2590501123e1fa848e86630f54198432b87aa0caa194c3d506510e561e9839485eb097417a487787a2419a1f0c3d107c110261f88408880b0fc4202440d87e21032290c3f70a4110ce1f98432886b0fcc21a443987e610e228fc3f70a3d14961fb85248b0f17d42c3481990ee206243ac87710e9219643b886490b321dc42c47f990ee1fe210dc8fb0435205647d8814913323ec47047f791f61fda435c8fb1131203647d880c801f21ac007484590d62112415c86b10551fc643587f0909f21ac42747d991de1f6245dc8ef11751fbe47787ee918f23bc4634069924a01a2458c9251161225e4928896919b24e446648d39272234a44ac939112924864a4894691bb252446e48cb9292232a454c9491151217e4a4885e9203254c48047dd92a61f7246dc95311b5233e4a988ce9157254c455485d92a62172428c95310a1241e491892c91d7248c4754869924621a242dc92310b523a649988e8916f24cc45b48a192662282420c93310811fb649987ec8d9b250c36648b5928622d241fc943107d207e4a0881e8f9725043e548bf928222fa3ccc9550f3124164ac87989207255c3cc490192a21e62366c9210d9918c6481863091ff2404318481f91fe18c240ec9070c61206e48286308437207410d4819903e086a3f2c81b04351f7640c821a80d31f94034400f8fba003a3ecc7d9001d1f563ea800e8fa31f4400747cb8f96003a8d2c0530ab646821cdc3d307350e5e1e9839687330f4c1cc45898bea16222c2c5f50b0915ae2fb856a8adb17dc2b644d58bf2135226bc5f909ad12361fa848c89230fd4248448b87ea122a291c3f70a4546062f986088c0f17cc303517387f24602855c5fd215545be1239172a2c30afc8b74ad587f2458230dc5fb0c351f2615f8ad484a7094c3e44acb8bf62b2a8a3c261228d41b61fc906c948f0fe4523510b8bfe442a8a8c26322a145361ff914ca24f0de489351038d46440a63ec3fd18f941de1fe9076a1bb1bac86e48f987fa23e286bc3f121ad468e32e90868fc709343f1480180e220023f3c3d30fcd2a5e1fe8a969013013c404420b87f2082a85cc3f9217110761fc841c88370fe420d45998bfa166220cc3f9083146861fc841e882f0fe420b44a587fa129224fc3fd093d12761fe849c89c3180427044e58c021392299c3ff0a650a4e130829285b7098c16d453b87fe14ea29ac3ff0a69112e1fd844a8afb17fc2be457b8bfe15ea2bcc5ff0af10c061328300889b0fec226444987f61122222c3fb0889111e1fd844689430ff425044a387fa128a29cc3ff0a7115d62ff85748aef17fc2bb46178bf6185a2d0c5fd0b4116762fe859c8b3717f42cd459f8bfa167a30ac5fb0c29184e2fd86128c3317ec30c517b87f645ea8cfc667218545161ff9144a247098c89143cb84960f2a868c5ff21a1467608d82f3233743a40a35199832a465e47a880b9272202a8cac12d024e442c8655193807e102a8c8c147231f43ec205515582fe45540d548d791f6235a42ac93910a946360398230a317070410051898df2461e2059185910224ba79ac11b149d38be7178f34a307))) (q (q (ReplayFast.packedGroup 6 0x1bec3af92dd023a0fdc86a814503a607440c7937121223aec426825d05e60bd403f86850d1618c435a8b9880ff1eac418807f0cea0174140407f90860cbc429885110be21b41cc83e1016e1f5403f82eea5bb44340ec892f10064352764c5210ace112c76f4ebd8c66193c96e86db023a4dd4493892f117e200c29090d5028a159c0ec8b230326112c22d8ebd06063b229bac6330c9e4b7436d86350df21c9c9b988c9100a43540ec8ecf0606023a9b9c6db023a4dc629085230ace15fc22584a31dee3b8476f936f8972116c5cc52dd823a0fdc12b82b325ba41ca9b6c6db023a37341599073104220a441388bf1006241c29190d50df615fc0e7875d0b6e17b470b536b9c3a41846d0811d0c9e00b41fb93671df2095c1599073104220a43f7808126d64102040c0b909721f2c070808117314dae591845b206a4da69ab9026a6cf13142318b98a6cb12e4247536388b6248a96ec8291006051496e808316454b7696e8b30a6c33a5c82f811d0c9e00b436d905d1dea095c9af88fb0a4620a4413857f1006241c86a86fb1452073c3ae85ed20ad4d7e12b88c926bb20ac47d535b900a05129acc4cb081149e638e9278a6af18d431984d90892006c250508981721a6c25c9089091d4d5601c803319e54d2609282f5269209c29a9c62104e120be14082ed108220ba9a8c58b22994d3e483934d85ea1f6c1dd86faa6971ecc1f093390e554d264238820a6774cec8395347881a220c4158270a68704949a153458cc6010413853438dc2148a9a0c4b10d361afa99fc00d05e94cf635386c6a67720a4440840ca67321d449f5337920e246a99ac2f5109e2072433c84710cd2c2e1de8b0a80c3096405d8061001d4cce3e587faa6634204140532f80420054076532d80864c6c05452d380864b4a85dd0bb08194cae3bf86c6a21b152436d910ca6531a7435c53278e4e1be2992c015004203aa3ebc69d0fad4c8e04891290d214c861a789c6a63f41cc8ec8408a63b004498dc01b01d94c660e780eaa62f43dc445531581b61f2a989c35706ba2bba988c63d0d8d4c3e415826aa61b19cc348530b82560c02984d0b103294c1e3538a96a60b073c2f74f358aa23cd2049c05f012515a601e8193055e15a2981c2b300664b8a980c6b5103d4bfe90e9072a5fb114c33992e2a5c34b8413552dfa5be21ea97dc67325c14be631e866d152e134421a52f789a2248a97ad2db0a414bce25586baa5e31a7440f52ef802a4682976c63d09414bae15987d2a5d3424444552e780661f4a972c397220526964d28351134d4b8e83992e190464b7e8458690a5bb208441487cb1006036c0a352db918e20a296cc7d910514b5e35388f8a5ab11b456a52d38152006c07552d189b21b02967d21d04e110c63398430a59b162c47c52cb80e2112a964c0b901c94b1e42b880d03294b161e68a70a58704dc3758300a583012420d52bf96360d3c57d52bd8ca21aea95dc38f222b1a7488a52b98fda2092958d2b120e54ade22d867300be10da863c03d028a431c83952b58dc2049429052b384e24ac637c92af920e209a956c6dd0df1486e285921aa557214443652a984c6098417051d38f8e474a374c7bf0da51b9637486e4a54f1d0c3b842ff85fe0c72952c25102fe185c3ce857aa54705fc0d552a1a2164a7e3ce86d2a53b1c140b8856ca53748943b543e5849e0f9294cc033055e19842b4c0930ad241ca94bc1cd0eb2167294ac7b70e6d1dbe3d6876ea5271f0439b52918482022427e920ea51f1c6c1a4528d8b4e11fc276902aa5171ed4945506fa0de0b92945c24509fa1832944c70b02ee0cba943c1710e0a15aa77fc82b10393b16178831e9b4f369c1558efe83c70eec0f14d219a420ae41558ec49a43356c1568d20a50b1834706928390b223f2940d07b00560be41a2527f809a0b2a834c7c707d906f61ab81bc9c1b0d5c0b78707065d2546706895120d23fd293ec8f510aa0ca293dc1dd03be36f25aad27b16aa16ac541527b8b52170c53e5279831215f293bc74122a949d61208196a4e71c143954af782de05c457b41bd82de498209ac1bd040104c609a8131046149c629785eaa4df05c4930526da066386c259900aa4d7149c2ba526982c60802933d069200d49962389222a4c747240be830b03592a9e2df85c10b722a9a930c7b123bf09048ef525f83822f3e1e18200943309342ef861494172f3c50c84ed14152f3e27d84ef179d487e082921ea4bb07041d8525b8f361b5a92cc0892421495e0ac81aaa4ab041c272523d82ee48f20f9c1f3024d471e3a391c6851b040c14682e4a4a7149c2bc52518112065a927c6ad05b549360cb924b901a215a4a7c94f03c1492602280a8a48f16ec120876ea48b06242bd476fa302452c3b751558f5a4552921d17705c949061ff83fd0b3548fe08382e4a47b1c2c19651e589c6448c91848afa3ca22ba91dc79b0b3e089c850436d86da0fb491cc79d23cd253e40a886283c706dc3a1894f03c548de40587e491ff422c47f523584560d1a919c52721a148c608382e2a45f0384916c7f11105485603e9214a457013c8b95229808a44dc01552279fca39742a88fc4a44b452c8c05223809210620ccc23b02820664521420783861754103522191a623d290fc43f09c948768ec840aa4371f148525219919e23c430645e18f76) (ReplayFast.packedGroup 6 0x46021c3c24f070e0fb23f3c07b237d1f3e28484e48d2b17cc2dd86f50c122b1c3954631878a44f2316c7bf0e75161e3dc869483a743a417a417585721a4206dcb9901b618b436d87cf0a7a00b412b866102ea39dc68681d305e218c43f388fb104220a44139095117e200c483852321aa1bec37c81d103b61eac3a08771129a251444c885d25ca161a318c6db0a7a012400991a3104222fc291857f0946095c3188d8a8fcf074c01681750c5a19843e7853d1cee343406d8049002634f416d839d1acd074e0ba862d0f9e074c73b4677871a0b6a0e9c02d0cc214f412b86db009223ec46288211052209c8408847117e200c48385230a42435437d86f90bea05c40e987410f561c146a582f505e60f4c1ab90b7032e201c42888cf12024a242b686770536019c14040f781ee086a0bac053009205d206dc04900a6036c0bac11d1a29036e3e7862d1a0e1b6c208853d00920154029802d0022036c6828d1304ae198405c91f90c7a1a5c1fb88bf103e1f2c2908567085e344206dcb990c5a19843e780db04ba1a5c36d853d005a0fdc47d88c5104220a44138847117e207c401890705e6148486a86fb0df20d5c3f381d30f5619cc85b40db8092015406d817517324d745cc866100aa012406d81751a0e1a5c36d853d005a0fdc464881d0a421f9c339842f11f620843e580b91b191f9e20880110c7a159c22580491b0905d612b825b1a621aa468f40db8092015406d82571a55036e32c86970db60fdc6c4881f1a3200b432c92dd1a0e18f436d84110a7a012402a801107ee22fc29185210ace112c0ba80db0f9610bc6928d810c63196431888fa81b702e46938d471ac234ec6c08e89073a10a406d8b7082eb17d484f83d30fce1d1c0dd8863113205d43e580b91a4e161c0ed8e8882eb05d42178d251b023a240b981d301fa086a68cc6971a32096c6c4c82111f62e6268cc0b72395341e5cc805300921abc3538d89023a34648608d069b1314f43308011005a012420886db0d4e1abc13882570d2e0fdc410881f117e18f42908567089636248608d3c9b1335046c480b7085e1f2a745c2f520fe4452744d0c9234534462258d108f9f1f3c73b4e81a5d2147a443c5110b46221a73bc04900a6345273ac77f1b551f3e3e7862c9c4f076486a47cf8f9e2e626d9c74d0b31221e2cc8581096e2eca3e7c02d04ae221c3e7804903b6366a6d5c6a90d8d346e35483c505b51f3e12b802d11f619842a486db023a1f3a68bc7190c9934360ec90c904e1342635384a09733012402a8d2a8f9f20844148827117e200c483852321aa1f3c37d48bb84ae23ea443d0d5218a209c47d47d98d5e128a316c0491b41140e41591a285df013c024805500a600b400980110cca104c20a807f05de15246d08011002600b417785491c3a0044009802d05de152477c8011002600b417785030a924182281c011002600b4177854920be0acc3279073104220a484e87ef0a9218d428184a109a21c8c9b486d48a0740d408780b909720382177ce971a2a18d432786331b7a0bbc3ec862d1c523a0415984a120e613444108829213a22ec3918e7709b2140c745462d8c6a193c3198e230c5a39e2429c5e5038617ba421c5e50bde20c60e185a08c5b128c25082b320e6208484e84d10e4615fc45f86db0c5a14942b3844b1ce518b61599073104242742688723001a39cc159907310521fbc31684d91d051f667538e271cfe1b6c15986b50946128441088290afe134484e88bf0fd61c8c73a844b09b2159c744852508c60444005809085df0bbc74c46b585664b9a177c6b51c45020634d92f280ff18dc31a864f0c6600b400a801300220fdc288936100fe02041778dc11b56370c12b86db25d620844139095213a22fc48389591b6620c46dc869b103e19cc6db844b0ace1f646d788431b5a440c868838d0601210e31b8015073a43441804831894612842bf84d10a3e1c8c2b3844b1b6d0bbe1778e988fb30acc36d812525ea4b9a177c6350c9e18cc7119367056641cc410909d05de3a2c35a8e810942136426887231ced1ad615990730c63209488c863085df0acc839882522320bbc73c86318d3612e435d42ef8db60acc8398821117e427425184a10afe1344291851f0016159c22593631ce505ce05c869b26c9020631a864f1a32341468d8ce90db6468c4108829104e22fc3f789070df61be44ac875d0eca1c9c6868d171a160c0c68493430afe128c2f68d13039e02e425c80e480ff18d43278633005a004c008936b00fe34ac36d811d07ee095c0408d0326be148429185670afe112c2518cf519ee19cc34d85810c6233fc48390c50df643543ae81728103367c36d811d234620844148827117e200c483852321aa1bec514857f039e1d742f68d9a80ff1b6c08e86350c9e0fdc9b68ebd00fe095c1599073104220a441388bf10061fbc483852321aa1bec2bf81cf03b61d7425185ed20b20204817407f8db6047431a864f0c660fdc77b82ef04ba01fc40188c721aa3b2422d805f1732036c3ec42efa6ce18d43198eb905de2304461888711421ad425c8eb7094213642688eb50e4719cc22d805f08691ad69b38eb90c662e6422d8eb508924d5c2688eb701721a6c24742ef8a42148c2b3857f0896128c75a936f1d6d01fe03f87fb117e4dca03fc92f0db61be439187271dee)) (q (ReplayFast.packedGroup 6 0x116c1f98657056631e4049826d104620e263cc2b30cae095c09e907310421f2c65b80b918492236391888d105131de66a85431995291e29e8a4698db17fc2fe91f298d7151c8644677908e097440f82f50d2e19da343c657055a4b8a30ec61d0c4a1a1c8c4840b0d0a476a343c61d0c4a1a0c34392b098d34abc8394c61807a0512617c2c1228d30a632186370d8d308602092fe982b096c4924b998bfe18046824b858cca42e256ec657055a1a42487c6fd18851a3e37c890f0d1d1bf660a804d1732099c66d879f0bf6088c11487a50bfa221c0fd8b851a22437418a830d0626179c2f580f115ba1cd431883e90a7a1d7400d80c717ae45646498c8d18d6322c36d86fd07ee096c3518927103e19b433990df19112e165cc8c1503f61e8c3cf85fb0bfa2e142f54c178f0617aa60ac1d71849304612d865125e12e665cc933a97c3446435b4b9983ae310c3cf83150f461e146088be10bf617f45cc4c1197c2336c3cf87a50626339c39a8c830e4e2ce25f0c3150cce336c3d1879f18f20fd45f08c2918d231848cf830d06260a543c28ce718ee320c36386530dba1c9c34b88ff0d1d2f8618a87a30f3e1e1463c84af19b61e942fe83130e6a31b460b8c15185e304485d87690e4e30842c08be098db199c36386a918da48ac0b180ee98f3344418a8cdb0f461e7c2fd87a50bfa32ec64583130f0a330439a8c7b0ed21c9c5f185a717c131c63cf86d698db0c5411487a30762336c3cf87a518da328c643830d0626329439a878518e231e43b4838f0e4e2df23e9c6750ce6445a0ebc1d71a224cea0ebccdb03ae310c642865700724d3c84387d322921e8c3cf87831d7945262fd85fd22911f4e4148881110e156c3e9534f8072336c32b934f110620ac843534fa1ba221c3e94c8583ae310c642803b2676437464f533b8f3e1b4a97ac669148d321697a8c8519bd4c4609282f4a45b0eec17a4c8583ae1e7c6428c4319b6088c3d2922d267612cc62a831507d6322c1898c7b0e6a4c4299dc79f21ba088c628831507d60c546438cdb0f3e1e94189873518f24c461ec8727163548b60eb879f18864374111922d18a20c541f58c87161e0f641898c78a45b1e7c6218223245a315418a83eb062a322c58783d9062631ea916c1d70f3e1b5c2748cdb190a194c2d185fb044602e4988877f07d62cdc58782470f6a182c479881118ba088c3cf81d701724c443bf83eb161e310c86e88870b4608a4186863116061f4c8b6922c990b310c0eb879f04461b4c86e8cc118ca3294649831509660fac587831307b23212988c5fb0bfa17942f5853d039e1034916d22d01c9324e632831519254bd63cf86b30da545260fe85e6a1d32454692d09f02e5319e0e7875d0bd12f0e230892c850319d402e82a705012e1618a878293ff19544ff4add8caa194c6524a558d520b6a4ffc40908ba3312443c5571a491f4e64f8cb719c6332c2a290c8870748b420441d7988633543e98cb703ae42ec3cf87a50e6612dc2fe8ccb0b022f0a0ebccd50fa632dc25b90bb19b617fc2fe8bd7110e338c3928ccb0b02319c0eb89ff17760e0c30649ff8bfa18045d484d309e232b44ff8b9c870717f40eb834b11ea23f440588750706452452a43838bfa075c1a58159034a2a7460181df19220f845c28383062a2b741598c5c83af075c1208a9d02b229524ffc5fd21d211ac6018cc5022227fa633c5fb0bfa2f02443cce30f46332c2a0888697af338c3938c8097ab201c0cb47d3993e1e943cf873319aa336c32a803b17ae363443c8883213a20ac6718bd50e4e3204633831318ba0a6c3e94c6799b617fc3008c6722f64bd423b81a50582456a97ad11718ce32dc0568c030e46134c979ccc50bf6180428751178bfe1804633917b195902b602281a5058201bc0564bd78a96338a5eacce3007619542fd85fd0a96363443f8907222e15745ea8bd70b521bf288bc54b0caa17fc2fe812d0a761b6437c4cb180a645ca630c25704ba31841868c7698d317fc30086750ce631a48bd8cb0a10f195c8434407a22e101a975c5fd0c0241da394c729126e240a973c0670cf210d2972c6db1b1243528f9c535228a007431f90de90cb09043d891810dbf2b1c39740618dba201432f83f10fb6046c37d86f9046a06e436f82f505e616dc2c283bb02de237c471885510ca2064706806123e547e646987e4a3971e8c3cf85fb0bfa17942f381ff0f0546fe29a91450c6e4bba874c5ff0c0243a287bd0f710fd460e3199310a1d301c42368446a1bb19948d250c989661032860c471258142ee2ac8d249d934d6c4414ebd8bf617f42f244a58bfa180406986af094903f62fe8601093e12740098635234103ee07d80fd0f953ae649b872e8edb47b43b64ea78bfe17f46894e7780824cea6c6c4c9081936268c186fa9b031e8c3cf8d47879a1e12503c5fb0bfe18046a38a1313fa13b45034d478bfe18046a384f509f62e9a6a3c5fb0bfe18045e684ef17791fa63f687e88fa31fb43e84d3188c2116c64f8cad088e111400886330835243e483890e9a4b17fc2fe8d1f825a14d268cc6dd0236102c43c888310fe211c402934e9a270ffc86e4d118bfa1804683c6a709393416038844697332cec59b85a9166929263ac81cd076125161de83bb1491240634d865b21751b7e36f874305e923162df872b158e) (ReplayFast.packedGroup 6 0x4ff6393903c9f3f3ec47cf84531f294fee1de8a7ea7eb2ca459084ed163d3ab675693f4a7e74fcc55b53f986ca28ba234c68b08d14fde1558ef4a7eb3bac14b8f30a7e72b042768ab8a7e30ab477c4ead855a0a847564eb185720a7c1558eb0a76f1eac37a93b6a7df03741de9148a48b090434a86f50f2249122edc5db23814c26984872aa7db1ec430653eb81ba29ca8ccd1990c0d4fa617b90f0a7cf06241a45209878e482256dc60309f62b6a9f2c379221115ae0bb856aa7c705bc4058937032e0ae407353e1810e06f29efc07d058d4f7614182c4a7b71eb42dd9180a7b308742ce48af915e135a9ebc123032d4f562e183bd10654f4e1a880e6a7a3100c6fe4e739cce39cc2298e96a79f108487453cd85060d9c16253cb82e24f029e2d3c505720ab469453c982de42ea9e3c59f0b32071c89953c59dd60aac6c951bb8f6a46ec43b53c38f624a129e0c4230e0a15b2942c24125094e162e9859ea22344449c244f189e24d82894c05f22524c329dfc12703154ef61d28230a7771c1c1ab872ea77328ec9c38a40a76f17143ba53b5969e16fc598440f881e19aa9d9c7b523bd42c6383816f21693e7685881969bd73e746f58ddd096237829d8d3b11b1e12cc68153b18962362a9d7c67908714eb62588932a75707340e285388e7b00cc35a845b00be1cf29d4c7eb01214e9e0cb90b10e554e969258e0ca74706241a353a1a1d22752998d33110414e7e00e80a8a48f08f4923531f80824c7a9cec2450c1a41f683e8116907f20fc4119072a73708e41de893890df417470c84cb2011083646e886e83cf066458941e583ca08340f3539985e248f29cbc21103c14e5606e8ab69743170c8df8ba103cd4e4e8bd90cb05bd4e461ce831ca71f1ecc8d8538d80ee0a4a772c0c901d93b6e02480a89ba33b6c6e884b31dc94e2e3d893489a5f07341d94d1d9a3a0a84697537580ee4dd29c4c4f51dcd4d9e9ad91af01dd42ce38390b32431425e07680ff26cd0a0633a8281212e1a42955c7b3047e4aaa9c3c7070d294e166ce90751aed4e0e7358ce71d493ae61f08eb910e14e060898dcca20f1c1c0b791069d5f3bd41508eaea6ff01bc0368348a6fb1ec4120860ca6f745f4149537989da480a9bbc16f23bd4dd619b8292a6e7094485252f180264bc29b8d21316294aae70692ab07c14dbe1a88a2ea6db2ae49b68ab4a3d747ac30651b1847e46c29b6c42315794dae03e8196a40708fc901536984764d229b3c0c705bd4d968cc860ca6c7108c2b65361848e480a9aed095182920ce8b7883310ed480e3da920310ed44a68948090a6b707fc0775355826214ea9a7c15d06414d2636f860ca68f0a0c1a340e78e0e1cba071c0e70006038a9a0c3070401436e01a809121b624b2768cac70c19372e5598ac507722ac26e4cdcb1da212e46e44dcb899612c46e548ff91fe05d2999c0c701d94c9e59d8b0307722c3a97fd333028d4bc600d80a8a5df010c07652e582e2477a96fc0710891426e33a845d0d22242448890811102426c20452dd8dba046c17a52c5a1020a02958d2df08114abe08d8c78910b432c44252778a924b92931c6e126913a2601c8e88a41f090490752598ca64c9a30ec0410c3931ae01f8c6a9a1b00e468646958f561a5292bc65925b92406258890082eb19440ba52478b5249da922c7ad248d487e1b49262a43308f492c51e189fa4782646c663191947d601c9072a3e700f483950c98076432256ac65515a9389e01b8e269b1b00ec6c651db8cb64d028acc3c9258941be081906e8c1317cc3044d838cc645620c2c1851b05472e0209354840f093410351bf847647d28c6c25115b1458e3ab9162a3131eec4aa494987e225224a3c3f1128d21de3da88768dfb04ec37e51738a12487a893c7bd224d45660208408a29313bc07c824312721fdc08b4bc38caa2f0a8a2c04f23692b7e69082a9056e34ba56dcadb09ea2b7a875c58b094543a638e92449fe317647f850bb8e0e0cb2835c0c701860b8a7f8c5271fe1407e010801503ee03aa7f8c1c30b393fb612492569d3b01e42234d87844a087c1014a0180ea08c2275c4eb1b0e28042798baa9b0f13f427889fa9b070a241a34d6f9ade35ce08a811319f935be6c8810f1c1d339e2a585511d3933066b78cc11b06116c6734cc19ade33046b984571af535be6c38d6e9d7b0b0c0574d879b06361c6734d6f998235ba6c3cd8308c63fb2673cce71ffd360e22f846108aa407a673c46308b23fc2660ccc11b26114c6c14cc188ba11446c34cbba2860a4c0bd918c994b09841fd867f04f1267e11c8243047e267a651c8e91185324e06885930945323602093469917031c16d4c8981fe43fa643c7b70e650e1e3e18386990b0e040d64a5f86a20d3c52f4c838f6249ca63dc5ff0bfa33542aa91be98f31b741794c778f62090490c928695ab114c8c94a47a0ee32da492c8cf126923ee15f80aa907348ac8e540fd84ae23ec87589248103020464f855119c5020629e8a470c6e19a48a2808118ca152462c4081a22e291c334853d0c6e451463b8665239620e402480fd083211c432b8cb7184a331466f84d321d202021f4c34507d22502523ca470a7a2b54238879f009245cc3684a478a7a445c2ff85fd148e41b441c92ef0a6920e641c8bff0a92302241cc13b20d614f407e8c5d00be)))) (q (q (q (ReplayFast.packedGroup 6 0x14c20c486d8d5612721cbc87110da215442e8397065952f63cd86d2a5b31e6c3d087329e1b09443e090a482931efc36b4143829200140a1426984ae0a6402e92d904d12b8e02f8651057219cc22d932295270adc1508f0c94cf299c57485a915c52a2e5458a9294cf16f45334f9f8aa24872511cf9f14463e6c2288fa4a21b19648865257806e495aa4bc1fb292d518e3d89462a70b1d349c2497f8f7a25fa9e4c3572791505638a941492ab09444aa51f58cba47d217ec75305f9176e3a685da8f171c543c553a38e3a4e8a99ac25d266923163d588c4a9771adca5cd11b080940be8038e17096640baa5bc29d056e3cdaa5ac047225552ce5878b6714e952c67f082a11e2d52be7fd94ad8992383a14dcfc505364c7c76754ab833e08c2a54ce0f205212cc7fd429b9fc23c5c14d8ecea0ab19949604e07895e381a5e9c5b50b822f4a758d0550a8e3a926e3ceb11b8d4b3e02092ce86930c141a454a79f6e0a84788483b8d4620ec60a54a58aaa4bd240ac1411029528e5598ac306a22abaa50cab3144e0d74561549f9f5e35642318fb6a33309048cc5489a9122c62931ccef08c23772855c08d032d3b2e559936115813b1e1c792629d633b1c2598eca9a6b42ac6844a678b4a299a68eceb11a6a347290ed3450cc6010490e4f018cbe3c02a4ec35b06aa2bba8ecd34523b2360aa45c32129160c62a4dc32106660c7aa4cc6db0dba35223e6c2990f99525e025855728bd525636d86faa9273e546ab84611f614dae7888fb7054e35623e6c05d0f9943e601f855121f11bae375936aa91f523c5865491a57e28ca5d9c5ab1765523e53983b716014dbe95f936f147d288e7cf845d08ae3e4250eca1d14452d9e1db8b0294bf04c429a4a1d86ba2872522ca5f16ce0d745224e8f9d1e1514734531f8cc64c7a195c707065552363bf83110ac9522e0958166a91329fc1db8b06a90f3f943938fe0a90b0fec1fc8476951752141dc83bd151552165bd83b71555520e09b8562950f1d0c0db8817902e1dc2511ca87069e288aa40c301063d364692985ea96fb21d443b4b6794be2d9a556c1c71b212a3655683b9077a2a32556caad076e2df27d3c4b31f4d3b463d88ed1190551fe112822b01aa41e21cbc211072d46ce12291b2a8fb1bd42dd876ea36703742e091b2a8f7378c0878d569f3b05c47ce9272a8f30454926547782c60822866c7ab219951d62ee8784a8e717548e05471900a244aa31c7b328c551be286861293bf05bc4ab80e704f624f44ef82c6a8db3ebc9fed3fd208151ae1ae9378a89f091c30653af92421daa83ed07d0c15204e40981168dbf1ec436f536b826e14e275cc2f7289e0eba4f9c3bd13cb1c1c1a88eb893bf20349b5406780ce4eba4d6c043015126964d689a506ba0d5c4ef49ad93e626b41a789e4a69309143d884fd26914e763d8808909fa478410b939ca8d30ef475c5467825a1572a32c69d22254c4636e9310943b28841a88a1ca8c71eac5ca53419f423edc2298f96a44b170c91251eb83824d041d74467a3d6119aa30c041007a399a5b6c7b307c12a4e5498b6d07762e52a2fc12d02cd51766f88fd309663f12194c16f06512a261dc8a88a03b12cc7364d919b22168275cc7b31d7136462cf852f0bdd1f3601987cc9b0b364422cc45908c6115c6c244599b3a11648124d919b22407422d903ca8b73f847e284611acd51666c88ffb08c240f2794c6751e512e8611d8ba0a8ab172c2db8bc0818b0314061823095b72b6ca2a89bea8af014c2ac91a0a8ab13b44de545380ea1122a28c3090765513e1128344a89b4a142b1544b88c233f2a24c02102cd511e11383b2a6130d5c984544586ba4e5a833c5ab0372419a9f6c37724294c263d582350282282637a93088163013405842fd87860bf450446dfa7da1c1436f50bba176215c428882d101a24d430481950a9e1caaa21c0a52871510612284f50c194ce611c83bd12724ce4a134815846a20541f0543f96222c3c23f8b16a72f050411f83bd0b9224e440ac87110e6202c40a9396a61305bc38393088247048c943486790ce0efaa1ec3b524b950ee9ea89dca42b1ec490a543986fa507aa1bc157035d50d61208694a867174430b543183820f0c17b83aea85f09841328342958f2b1c3965397a72e0652a16c8dd0f3150ae40881e0a8530bf41d754278f561bd43955425839a0f3aa11cfb91f2e132c6f2542186fa4632a0fc15d035d5076944827b06fe0b22989c3ff07f615d295fd313257d506e17883aea50b09941ff86eb0c990db61b68283215d48569429215037925fe1bb83c907cd25f64bf89810c9925ee4bd897d0c9950661b491c8a7c709049f693e311e9505e2268079069144be8978fb68e8f05c463b92730a924d920ddc747037616129aed35d10f13abe75782ad052e3cda9f8d3f120bd1fe630688f510aa24dc94482a101cd1e2e294910a8e631fe408b472d8e621e2c39654158a5215d2690c64d0a52434256fcadf056a3482a09c2510c3550461c08734a81f16fc58749b1847626c29b4c7b126d150362dc85bb1675502e2668dfca81320cc5605407a07a3fec229901ca80b09040b79198915f05dc4574817902e07821cac7430729489691292a6a4070d749015403a7be06f2457c4230e1622baa00c16f06ca2bea69ac2ad052e34d29ffc7ad23bd) (ReplayFast.packedGroup 6 0x1a1c30a8cd30aaa205e65588c7199118562fc85f50be613a42d184c30ac21e4c5d4861517811e4e2fc85f70be6149c5de8ba70c2b53f430a46878c3a01248d0853d19c2469434341b3997e17c466e861d19c206cc8d28cb10a7a1a1e2ac8cd309865444a928cc8842b1a943538598836732fc2f88cdd0d0e33844c281b30a7a30046698c5b0aaa1ad44a18cc8836732fc2f88cdd0d0e261430e8ce12342470c00989fd095a06cc10a8111180108562fb8215087628320d9c4ad002613a46008111036608566848cb48367334c2fb85f30876284c2fa85f7036627bc50885f70baa174c4da8a170f260854107878f0bee1bd450a8f0d077a26a40a0881693fb33842fb8b9b022627f25cdc5f90bea17cc21d8bab174a2ea466985d3175e1bd43e08bac930b0fe430e8ce10bf217dc27485a3098610f48e186131762533c5d246138a9e310221ec5f90bea17dc2f9856117362e744c28bbd174e2eec309843d0a5a48ec353864c973b17e42fa843b0a4e2ea25cdc5f50bee2fb2343c61d19c217d42fb84e908f2106c20b820b002614f45cd86870b46130c5f685609737036ca9288c91892316a343c0d70bea17dc2f9868717362e7c5ce85270ba23332343c6871816315c62f84ad2a3a314a4a1d2db2a49231e21892e92a491dae08885008be332fc64e85f119b91b6601d951721ca10222f8cce10ca618742749521097e12ec25386d9196a194c2f883fd0d4e4b5c36387b91dca005c016804d009633444a18d17118e4b34a758c5f0c9a19ec3b548c78bee17cc6668c3f0ba6175c2a88bd08db317c460d8c270d4e1b1c3dc875d0efe1ddc6098bcd181e1e9c36c86e3183e1514a9286fb118e24ba5e6c7b90be217dc2f987a70cf61c645e684e5019a128c87585d30bae307c2a28bd0979b17e42fb85f3093a174c5e64c0f87fa45443268c0d0046097c13290eb1816303c60f80411d8d548667085f90be613fc32985f90bea22cc45a909f10f6102401680030076123465a8ee51845141e2fc85f30226141aa87c5f90bea03043518492a35317dc2f98b509a2f1b1c3dc874d0f4e1c5468b4cbf8c3a113c22e8463193a32be9608c0091cb122c4728ce4917b17e42f984ff117a312641586b4913f17e42f984ab091613fc45a889e8c3b312430e4ca38f7e53523e0c7c129a931263328c2d89d21b525f6cb9b0a4e2e72343c5f90be6421c089950e8c3b32746708ca30c9e18743438cd30976152c5f68404980f22fca924bed90f622d466e88e18bf217cca9646878d0e12ec669476b808232bc218888f10562382343cca30cce537462d461d9946193c2fc85f30c3a12fc01d876b0811187630e8ce11946193c61186870a8a3344a928035007e424443f8405097a129c5f686671892301c6168cbe97db2fb46188c53185b07ec8db46878c3a1a1c3338c5a8d0f33846518c230b4618d434384bd094e30b2343c5f90be646a432785f90be61a1c3b584048d0f17e42f984ff0c6e18d432785f90bea22cc45a909f10f61024001848d0d0d187666c8ce1194654bc30e4687aa4254aa30ed4dd094e193c0208cd10c6a308c07781fb2a5601042a8861d0d0d54be65184bf29b9545e2fc85f52a2d54b625e84feaa5730f49668c3eaa53152c66955278aae4532a90c53d0a96334c6649351196946a63b590d699cb17d42f9952099a3151420591a92a4930b66728c2d197e4b3466855258bea17dc36d851e9947327422e8cd88b9b17d42fb86db0a821734651851e8b9b17d42f987650a821732a91c0c90055547e2fa85f70a8a1b6ca8f8932aa431d942e6551fa352147aa8ec6a721d5546e334841aaa33030c06490a0891717e42fa869b091510c62fc85f70861545e05c848c91cb427c4725515825a00aaa89c7c50c2554462fc85f3118222d427f550f8a0e22dc41254dd8bf217cca6e550d8dc20bcaa85c7bd07cd02460178090aa13136423594f4aa0f242498655058ece196435c483b84b620ea8ddc247237523ee023806f11f5540e38987a6aa0309ec17247d981a61f62a7ac07b29e953fe1e68786a9fb088427254fb802e008c07654f9985e4bc452a82e0a9ef37f470284531c3153d633f8448a9e71f1c36990f304a60d941bb83c90782460ca778a5529e1537e38c857aa49f0ffc295917687470e8c92752b385ca537c1704e9f8cc24aca4a7c1b7129e47c2736ce9f1cda12bc73f54f185c20b8c0818292a9df006c07f829305c953b636094e5094153ae37386e30f4d15f638a87a70dce15f2769c5411da53bbe2a28eee9c4b152c2a88e24a133426498654e98cca106aa73cd090d82539607f82e2a9c715548e154e1a10e0ab4412884105d5537e07f82daa9bb360c3b5c76b09fd20fe41f82ea8ed722dc43e4741a3861b4a2d7c7410b5e1daaa6dc14f02be45da640cc8104615366387870d0c99535e3df917f0e1a1cd2a6ac7110e6543be21d90ef04561392a69c50b29a31f1436b5471a8e2051aa67c43b08f1494611e9250a99b10ec92a49438f72250c3d3874d11f1025e388857a812b025c0008094a997197c3ed86dd1b1153261e1925c888b1114a63c67b0f4d1076334841ca98b1f9c17254c382aa052c8bb8231037e47a24b9d2a9005645dc03782e48c97153474d42ff8c92192c17f802a8fef090c08b87f707c125c64b889730055530603880aaa97f)) (q (ReplayFast.packedGroup 6 0x3ad631a863d1ed611ac20d8011089213647b64cd18c6a18f423588e708363adc00884d9089124b62628f75117a18d449648bd917a01fc7c985551ef522f666884c5117a3dd4496d0c11a9522f62628f75125a113c03f811d0a7a12e475a805f1f0a3db47c084a3094219cc2bf84d1086a4ba445e4eb5925a3a262358f66925b13147ba807f0a7a239c668841b01b63a2425c8eb51e023dc44968f6a9e0301fc29e84b91b1a01747838f6d2a123d9a75aceb7125a3ad2744c05f1d123e12668cf8500fe13346688f7b1d8f15547bf4cd187f201fc20a863b19a200ac02c86690a7a3a2675d8d8d823a0fdc01b825711763a2498a882099a301fc334853d097213346688f6d0232128c2bf8ebb1f0a22ec41088bf117a3dea668c5550a5e128c7b7407f80fe00548d086350832008466892f51b19345e68b8f809bc713147ba407f898a3dd47868de300fe334497a846b1f0200dc75d8f7b1e023d9a03fccd100fa4bd409d86b301ae105c20c807f1ef5378e6f184b9099a3b1a7c9c4cd1efd3c366f184b9099a3b1c7bd85491f093c0612b86b507ee047402f873d104203643e54ec79eda32fc7bf4de399a24bd432186372342105c0098d8d898a12e47c08f751a2f1944227846b1ece3aec7b682b309424264268872299a3352c26292651ee932fe2c58538995f0a0c1724c798d7e42148814931869e484239ec2b30e7909f6987893084b3211c12c86dd0236207c3e5827d18f1329e98c87da992b17fc9064c7f8dca0c02639c22b0aed31a633382ca984f159487585628ae715cc2264c1f8a7e198c6c64c13808a5452607c3d502de2062603cef30a9e3be25f6c2a3054e1cba5e8c7c707cd1d4e3a99428979b13ec8d94bbb86f618125d7c1252a192eae5d584bf0996411a5d5d015098a3ffa5d3c6a709452e963d083ae973f4efc11846478c8e18ec3634b9d973a37746f184a71bc12e765ce8f95095a3e4a5cec4bf1f4d2e6e48694908707117425f838295cf196c32a865f20c92b8e32a8f0094272b8c25f90392082284c7734ae39c3a37345098e14943340f425f8e18942f195432f905e87070e0c0714a1594b62b9c1ac8b8e942715149674a11a1a2263a4fec7c50f4d1cee1b9873a93df0be41a049b5a42e08024d4c0a5035d266e01b81d901c9261632e90bd23e9252e5798b0f06a22ce24a1c6750d2124b626c84a0921b0f5c9b746f1847e090c4d546ef8d3a1afa376ca9b1772170c5da468d8c521894378868d0dda1bbca5d46f18c52244448688812232101437886b691cf0154a8d48e1821e2b8a46ed22f125923463308c692929231e3cf94e90da5230608e8549117b1b6c29148b9a66241ca45bc7c70da522ce08394f48edf170c11d876e913f070c12685d50409222638885748397237446841c78396071a427c0432a45205e0bf8797849206aa24ac5070c9a12542cf4793844241a221ec68b08791dae4a58937284d1d561a893388ea307343ac83ae8d0f1e7487741c7838e00aa30ec61319a5185664e85450a9633242c58cd28be31edca0845cf8a4e505493585770f421c6411281870c9a126c2d045cd86ae42ca0d9c1b319b1141e3a887550c9910f6046835f0879141632f8cd0887b1e5c10782190f1e42d220fc013289106ce67081b30b9e18742fc85f309d210f430a889f0b9a141c669841f0862222445b84ff098a141464e441f992a329c2aa841f082e012423c45078c2a17e42f984c109fe22cc84e85071955173621e861519c206cc2e78c9d0b9a17c4669461588ae32aa21ecce10366173c21e8c9d0c2a334c2e6c4c10b9a332230ac43d0c3a17c42278463195d17c60d9861d19c217e42f9889f199232d48d28c410a92549446088bf116a249c27f910d098a323c61181ff228910f667081b30b9e187464e843d0982131466985058c2a308a21ec5f119c206cc2e78c9d0c3a10f4611850519a618562aa906c8a0b33840d985cf193a013c30e85f90be6185447388b509fe113c20d443d8be233840d985cf193a18742fc85f3087a300496a853d0aaa334c67288e7116a044c282443d99c206cc2e78c9d0c3a118c45e843d113e316c45c8cb500aa23ac30a8cd30aaa107a30ac61319c917c667081b30b9e327430e94568b9f194c22e84bd11c2537444f88b3116a427443d850721ae1014876892d0a8a00b401d8c23196a0ff40648c5b195631046008cc904be04b4038802a8a0f115c218443d8bf217cc21e4501aa2e076c45188eb0b9d10f6231876a836732fc2f88cdd036610f49158c22887b338430e843d234a155429e88170ca6308c6208cc921721b6ca92811d08da232445f8c01100a213c415892700621ad492c8c5b18fe0c3c1828c8f18e643549169494887b14f430e8ce109d210f4960846d19a6308c655843111164244a928cc924aa13a428084a9260e32d2280c5f90bea1e4c5d4443d87f2187467085f70be613a46698c231802013c85c84790a02156421e84a9196a4b5c0648d090a5e149c21f802b1336286407545018a7a158466486db2a4a232445f882b124e140435a8c5a8a030c4c92c8c7e836732fc2f88cdd0c3a33842fc85f309d218540d9805525ea106c29e84790a0e334c60084c3130a04442ac85011992301c4594507a5ea14f467085551992549446088b50a0d185630e8ce100924b048d0846d0a7a) (ReplayFast.packedGroup 6 0x3cae2f785eb1e3f162c2b14f0fa4e217ba77ccaad0bd53aa677c8ea905423b6277cc2ad052e3c8a755ceab055a0a5c7954eab9dc60a847554b8989de2e226e7c65f1e6934861508dce909f0fec2208d208253411c0948943014202947db884f011e0a841568f111f4e3b0275ac03f0811213e047844f01e63b04427931e973b0f1c88f484f88de113c03883fb1f5e2e74253932f29f6213c7d44b9d9f5e3edc7608de5055a3dba4a1c46f0daa2e7433389431d6a03fc7c982e49d6b11bc36b879d0daa2e74333825f128601c41fd92811ee60b843548ac89d63197c32a8fc09c5f1b7417a4b9d928622144a18071014e11bc0949047052a2e724a1c46f23de1b54094846d0086028c4a1808f15912e762278b9d174b4c7c7604b9d9f5e12fc6f24ac98daa28663638a138f721b5a4a1c6a7173a211655b8b0f05d2273a179c2cf097a3ec41508f0e859f3efc1508f1282530b3c09482a9208e010433190731046422c2278f771efa11bc17980a30dae1f143dc88851efa14f47bb866304ce284c2f289430ae721142b94a13937640ec25f8e16937712eca5649439426162c50c872720b612ec9fe4885a0d603b2179c72108de47bc36a853d0cc60aa4133846d089e01c41fd82f31286098436b879d0f361ee4442843b21e24fa4868818929ce1bac56489bb008641ac9404ac985520c2c1e791c103f206b4a50488580e219fc86f826108de0fec8bd88852462034c940804523ca0bdc18e49bb9fae12fc6f84943a7461b5c3ce834313763f844a18f16937714f429b830b1e3e38bc4a18eb085e711bc4c7844f0e422504a0982f3070613ec4dd835113710e0e81e89431e5d0bce569835115910b3e1ec81290552411c0208663107d09fe3938ef8825304a43938ef902521c9c16790470caa11bc74d830d04fe1acc36a42cf82521c9c1678ef90e4e0bcc1848fe485e7411c01f8727056e1954237844f1f0a4ff408d82f321da09fe13f906085e7113c43c887b108e422c34886250cea0bcc79d83231ee509fe7c282b7089e199c7d38f3b0cea0c943488909210209fa167c129208e0ed41678383174a0fec038825f008e4cbc0154383a08e04a4237803f0e4e19549fe83831c392e9601f813b0caa11bc7738317174a37341c1c11303b20e0a5d2c265007e1954227807107f6010c0158119026e3bb42a3840b11062014527d319028d0b3e823803f02521c9c32a844f00e20fec059802100460b3c2048879110642543f8899b1c3a213c0639035182a3d6a167c3d902521c9c15b9047059e293c25f8e1c949f11bc9fe4845894e12cc7074573a05212fc70442cf8046008432a844f00e20fec42782cf0cea1a44489884505d50b3e2379035094e12c4797903f1dce0afc8cf4129a08e11bc236844f00e20fec0948265207a3bd40238309061a417c7f08e970cbe0f6401f8551081621e444190950fe215cc1ab8a4f00560b3c50c84a7109e40c2167c0b300e20fec4cd8e19109e0b3c8184a4f826e0be42b18bd116b90b3e05980c7059d15ce01f840b10f242545278eb5001a04640ec802b1c3203240639031059f3d5c35182ce82533e04823844f025215cc82f865f0dba3a5c01f855102363cd4205835720a515ce77a83151fc104a666d846f00e20fec1da83d92132011418c825f0ae641ec14e8f370cfe3dc44c790f122f622148f280d300564a040948ba4a0f70c6412f846f207a011466d807107f6029c1f2814d033606844dd802b018a3ffe0898e188ae70ed418c825f21320114237807107f60afc13a8fff06820d0c115907b0cf61c5c2b950b38f3a1b5a84cc3b506353ffe1ec83b51e6e0c947ff504788da402423690471f2d0b461c7933f05a1421652a80cb05c9411e236872720193ffe5e88aee8ae715cc3268499893242827d3c0471f270afc0794f7d855230863318c209eef0aa498f4f73857e263a7b8c98f246243c48bd4f6f897e4c7a7b6c2b705523bd27b5c365049e487c1f24f6982e24f5c94e4f0d8152011c1624f0788320bbc20b4f018d52322a763c7b90da53ade0be938c9d6b463c0a14e899d123ad44db808d13453ad60458089144d3a2655a89cd010e28d2740c71d27cd2846508917a9bc73a0495b4d8da7d627326a4c231068a069c05748e1805e238268bc4d929e930463ec9231093d24b606684db093d16462c8886c80ff132c7b284cd00fe24b472894bf0ab63dfa496c4c51eea12e47b6807f1ca213347bf91a50ab6193c31a86370cd24d447c08471089e24b41f984b90ce63dec7c28ebb1a96345c36d82b301a6541c6088f42925b01fc26284b9099a24b46a48d8d117a3ddc6688e4c9b1b39246688f689a933dbc7258cd18ab652fa45ed35709b2106c008801325da112203fc07f117a24b67448de2917b12e426288bd002601fc20d8f6d1ece4d5c7ba407f917a01fc01b84c509723e4c2aa8f85125a3aec4738f8119a23dcc23888e11a913346339865907e602cc08e86db1eea3db423880d31a963d0c02f825b28c924b67c2807f1f2615541f9853d04ae22ec4108827117e241c6688f7d023a1b6c6c6892d085e1482668c3f30ce63dec496c6590db64c04a4a48bd80fe13347638de31ef624b445e8697006e12e41fb811d19a2017c7c08f6d0ca219cc3578f851e861b6c12d80b7222533467b388bd09723ad44968f0119a1))) (q (q (ReplayFast.packedGroup 6 0x2ada566d3e923c902b607180ad1baa2e644c78a1507521e9c3df842100fa27f43d487c7159a1b544ed84e9139a272c69089d89ba30124a604acd85d22c3458d8b19048a2b321d4c98f142a2b6c35683a89b9337246e84dd5815a038c91f8dd38daa1b4c3e2850e9a9327341748b0c87532b6c5708b9907512b6e17088b305c50ea6459898f03122b6c16d83a707523522056c0e3173202b431e867b0cfe4acc2c391829b8b29c417489ae815b038c5708b9925be48fc0839231131e1aa450a818915b60b6c056839d074235226c8c043298102b607192df246248fc4c78ae115b652d46c880ad2935364635493e905b534861238466990b0ee4a3e4ae18fce48fc6824adb8026530256bc17f19092b4e3bd87770f4d2b466c885ee959b13f42334aa38f8e4f92534d4eb0a71299e90d92de942b19ec38e92ca93831de48c149bf87724a9a233c68b08cd26f62d385c10b722a8a4ddd1d10bd5191e2c6875a852f3aa475584b30c8e0a5c69046479baa0ab46e2438388061192167c6a50f4d079e4dd94af098637f2094c16f06ae49d2071c9c10252038c237846d089e079c02280470dae1f144db8ac1059e285432b8383022613ec6fe909b1ba50e0e16786570705079e03880a72826270409480e31bae11bc03e83fb296a1b5c8f787a90f3a1e6c3cf87b92306191c91f82e524860b8486594e701ea089c110822b01fe29548858531232a493c09b81ad0bca0ebc1a58203076a079c55b89bd14d22b4a4dec24515b6299c773907d2376538482141e7938626fc0f389bc9383010c094909692870de41f243eba15e0faa0f3d28d1381050691f93a3089a0b9433d9234825338ac23791ef00e2029c021915b0f9204a44c78dd708de38c44a18141076a526a0a0c43b0dae1f140a082e916222c6427a81e7207905064c790d10ae210ec36b87c50f3a1efc3dc86b329360f3c0a09253156e2b345138ac129424de455c4acd959a2b445158ad715a613d49234943931e11bc36b87b922b61f240948943079e526a4a1c46f0dae1f143df8071014e010c8ad87c902522b846eb814114aa0b8c1138221040649a42d183b513b6250c1a589cb1c6720cc4ec41418dae1f143df81409c6311bc09491e522f528569c08ee68253263c0948365067219fc9ba807105ee38ac8ad87c921be11bc92d89fd2862095450a944705c5285616e82310742526a094c071131e0bdc71580a70086456c3e48ae11bae11bc23693e9062e45ec1e184e3142a1b5c3df87c5025138ae570898f04c211bc03883fb01420da47184ae180e219fc86f898f04c2375c23783fb002603fc0538eb7296a0da44808aeb15c2309e16982e295d70da47b5824f0f3a0fb2570c0ff0dae1ee417183cf019e4364a4d4a6b8c9a1aa41714a158d4e309a0a0d1ef131e1b5c3cd814122f650c48f241418dae1ee421d814113b60b3c0f38ac28283050416781e715822b1455d8ab90dea13d482041e785d20ab45889389163105064db89d313ba1bd49f8412980e2456c33f90df08de2b848f2807d08de01c433f90df22b6029c0098ae12462138c08386d70f361ea48f782550f72263c7158aeb074208c49ba8129147e276c71981e71eda28540a08a6a9c570cec9de4aeb875e073460841e79c0238ac17481e695c31b5c508917b0ae2263c3cd91ef04aa1ee4a4d8e631d0e190c31b8ac894d329a457093ef15d53a1e1e793ab04620b741d94e6385ee0f3a719ce83022636f2718d0b32501301e6038e2283cf29c40f38a329c5729fc58c8a3d16b24e5c5a54e139fc20ab47674e0195822acc53193d51589375e23786d4975748fc5d54383a07a0e0c78e8e630cea00f49714383808241cc411908b07050f8e1d183e30f4d3466740813721a12eae36082e08933040424c427f84fe3bd2549c14d0359240612494c303591be611081ac8d1b14ac2b146779c2a151470e42f395ba4814843429d975638845d5829d1c250b3e7ff903c853b2eac25e8e0081c73abc79a846d089e38c4071867705e6405479e829d059e0c4c18783051d4641947f48f87007e3462179c46d1e6a038c33b8e3108de113c80482f30d1a1be482484bd080a21e4441887d108e201488c8fc106260c147528feb1f1200fc08d81470d761af41dd862905e91be614e8f368d1b0c3c79f829d1f810bce236846f1e6a38c407190090cee113c346812905e60a7479884bd080a21fc43e890722321be489686dd1e320c2478442f385e6101443f887d120e446437c912d0dba3e3c1848f608d1b0c4c18783050d1a12f4202887d223244b4a58468d9fb63a1c7bc8767007e1b748c386fa8cef19dc32d86591e4d19de573901481c73cd423682a101c6194432a8f2481c711bc79a82a10d1a0adc2368e31089e2a4c7938e3307e200fc2058879110621f43f891191e823c547998f1b060a12f40718f0b22624af44808dd702363c1431186291e5a032433b4a93854252c47908f2f1e721d9c25e94b90d791a3615082b71e6a11bc236844f061e0c540948a931c563ac478a8f1305e61a3487c40e3822607640714e319eee3c8c7b98e311e6e0c4c15b8f109e473ddc7be8f231c620c4c5494f7d854240227bbcf771e4f3c9c15090169eef3dcc79d4e339e7e0adc78a83131c653dce14e82a11edf3dbc7b8d05f0aa23a5a7b7c3131f6d3cd614a94b51d5d) (ReplayFast.packedGroup 6 0x3f3c2298fe083c300941fc801907f61654a7b411f8b2a0ffc33b4109801e16042d18d8307f60ffc25980b901ca0384248848f046e13cc08481b9084a1b2c26b9021115a31aca15410d9d46003a07bc34b0872160431c869b0d4603dc7678ef71cea3aca07bc581069610e434d86a301ee18e41ff8fdd209e39d47aa40f7831a0aa400780410c3e41cc413885b021a241c41088bf0d3e1a8434d862306c20d2c21c85810b46360c07b800b024a047c0f08403090a147c2fb81e512061e644698855124215b43b88453292a1ca41b188b906610796385870506c50786006818d001e0aa4020861f20e6209c42d810d1042427c1b0834b08721604646851b091a17e40f2848107bd03de00782a90082187c8398821117e360c4b8842b191a03dc0d08e2a81ef003c6c180410c3e0aa48398821117e10ac64685450b02209c42d81e103ca0f740c6810d06c20d2c21c83df0dfe4c4c21680f706c61c144c1921f1fc903de45f81e10d3618ac1f7870b064e14944ce8583091216bc3e5894d01ee256a240c6ff2626261c718870b06c510b637f8e310be226321efc69f0d421a6c2d18799120a2484416877122de0f7c4c58dd1159a2622215c403090a148a1efcd21132612044c841e5869607921b0c34b0f520f7c884896e83cb093c4b741e18bee17d4292410d87aa0f441b0402983ca08dc409400f8b02168c6c1802907de0fe400c83fb07fa0ffc64e8c9b1fde3fd48008ed5103a14f4451813b001e160c28c851b021a37f401c80b9085a2e644b1827108563e5c0328063105212143f780e501c2073c11b81670fba203c0f08439876a3c22216c3f9132910ae01c825712c609c42168efe821b228c7588580801f228c2c083f91daa207429e83ff20020ff47fa83fb1fde00a400c810d08563ac46fe8039001e187c311862904e22084414909d117e1fbc292800b0872120407281cf130e2b340b3400f87f23b542c0881d11463ac46fe8039021a095c1ff900107fa3fd41fd8fef1b060fbc007851d201a19841388821213e207c212849288571604451810d07f23b5440e825707fe40041fe8ff507f63fbc6c183ef0852108c21585170a2a24642499083132a206a086c3f907fa3fd401280190172043248cc3f907fa3fd401283ef0032187c4b1810d821a37f2451ce2b1039003e12b88a3084e108c00787cb1192208460f48a384ae124c48c88a7114610ac4159091183f4d4c2924919801e229c249481d87f240341ff83f92002246476a83fd1fea0fec7f78d8307de198440e8e6717323e5c60f82a904d5307e1ff83f920021b84413890724b240225ccc44f12e2007c00c8999834a02a24b1c25712c524661fc83ef1b060fec7f783fd1fea0ffc8008ed51eca403440e89191ccd258e01c80b923f524661fc830b060e246240ec6db0cc2095c01e88bb023a208441588bf0a42148c214842b103a12243e549199d523e5a2ccc2570cba1a6c77f82708b030fe41fe83ff173216647fa90010b02258c48c49958cae40224b1c3ff07f240042a0900c8b33360c5cc83fb07fe166429f902108a641322ccc0191b06113c00f897101560a545cc83fd07fe16648168eed095e25822ccc0191b06113c00f897101560a545cc802507fa16647708663008241cc4148881183e4bbc70445999b0616645cc49618cc639da2ccc44f003e00644b880a90b0216641ff83f91e2924662ae859987fa0ffc4ca8963248224642cc8999043a1e6c30b89609e2b05742af4b999732360a2b9c57329523fd42568dfc9e270fe41fe945c9d1b49b47468ff5097237f26d9d02f1b663fd425b8dfc9e171eb48334f0987b20f944b74eb1804a00640864d83804a3ac44b883fb07fa360c80d8edf204a0ab498f92ef09663812746c4b11d19360e7588ea30cc6360a751c3fd1dc225c4012897925de3a8a6c1c02512e20ff49a28829104622048458d8325de3c24156930c9e1340c4782c4b31c313ac61fc83fb1fde3b5480482ad0ce63aae32b92e09d530d2c1fc8e871f893a967708ea3896637326d9c4af099238224b8cdb3290a25c2746c4cb1c113a1e5e883d912dd25c60128029003e00644b84e318dfe1c1498989869c570fe41ff8dd79d1a403474d854720a137560fe85629ba3174c4b14db387f20fec888424f849e41a26c8c3390525265e1e4950a92c70ff41ff8db292c325842e485c3132d25864b085bb12c534861fd83fd07c52e661fc83fb15c3408c803845320ad2b5e82590070a8a416a566c3fb07fe28560bf8576924b1f14a374919838649021f1c10709cd0ea63dc878486df0dbc3898345043e2462125c70506ba4a1c492872a81c7092c1e38204815b01c40718b9915c20f8c05687bf0f4e0ea41728221015e02ac0228ad689e3528470043e38cf6285496f8395931e48fa0a0d391064102b605680e315b62e640388395247e0b942248227044203fc05586330c7a19ec02180452566161c56683e309e20d2c0a094a289e32acc55a8ac5157213c456043e38f8e481c1f183ec959b1f148d644f189e24f541da820114c50e5656680e31732263c50a83a90f4e1ee43e389fd015a2b6c1668ae1069643c41788ab515822acc56283d9136e4fa49458ab111e221741ca4acd81c6263c5668369015d2b360718b99131e28541d487a729ea36440568ae1159a1b3c68b8dd11bd6)) (q (ReplayFast.packedGroup 6 0x17f460b4bff8bfe17f45f78d1317fd30e6265931e97ef008416d4beb97ee00fc01a8bea97ef30e40188bf698b30f646484bc5845e08b411182291789101e01f8406989b1b6c36e8c591d4e313254cc0210a75287e50f8a989a43435c01f8ec8983b114c6104bc59902300c0c98c42953730742fd8b3715362f12071c16301c52a6e2d18c1d0bfa360454d4bc5978a307453a4cc78f3e17ec300850f0dad3266021931b0155314600d80aa978b30742d585fd16692ece0b883ee953b1e7c11183ec8b8716ac2e18bc495372cd42d48b3a8b4b16942de8bb28b4b2a742d28a9a983b307430085fd198e127465b4c1d98a212bc25b84a90f3e1b4c2fd8601183a143c64c4c1d8bf618045c2850f1839314699d84b7184a348466d87d3089e12bc66385a31aaa351c2388c510cae0ab49704d479a4212bc6a38d509aab088c11486fd0cce1b1c07783cd04093546656846b193d351e66385a30f461e7c21084770cca1b1c6a380ee9a4312a46624cc7a6761aa411782e286c308f41b04a918e8e05bc13d93df0ee92a263d691e0943f2a245484945928a287c1dc8a2099874f341418273120627ba2b5c70b0ad5326e009801b019e029c0d394aa992f16fc8dd4c8d9e1a02ba642c6dd0cb21d9c34e86fb124e425442382d098d7197c2a584c70eca43dc4994c1f8ab232c2609c30106062922608c5090dad2fee128921a8b6f112c660420d8b6e08325e9c5270aed2e661be80a88abf14bc0a8855e940301e45004ae98f7a0f243c24ae5937e080a571c3390e3d2b3e082802a959b0da48dc4a87848a51f2193c3c3064d08360dc91a7041a4e6a13ec661056209f492c4a6b8192299602780ec943b155c89f436181f205c4044862106c124062e88617043e494a1fcc7b10482023423341cb83960fe2007c00f120127f60078a6a93df003c92149df801e304a24ac00f0929141e00785068b9f003c2e741c7801e071a4dac00f136925ce0078972937f003c90b499d801e535a4c9c00f29b1264600794da931b003ca61498b801e51fa4c4c00f2501261e00791e89307003c9144981801e45fa4bec00f211d25e600790e084f3003c13c4971801e41e20c3c00f030d00ae007802a8c9b003c326496f877a4e6c8f6862a92c71b04a728c1092b705c49d949558dce163429d49538e2218b24a6c22b02ae06b2215c7af0855204e11d8812901f18dc40747f38f621fca00fc5b3003d248e3d789be86ab1c1c1aa46d989661b62275c4eb27e924663da944e9217198c57146f1848e1bc2482c5fb13f9240e0c089ee91c7031c1d148bd88d622f220ec055083906ce0d98c96918b06cc5fd48b98366331a456c1b31985228e00792a922ed01862fa806090b70d5c4ef481d87aa441a40dc3bb150d2056122907c90271eb4912480f8c7e51323f9c35727c51f0e12088c48f130f5c50e4781878647aa3bac35d271d1dce2e38bd28ee308d4866476b86ae48623a3c34f25551d163d993d28e5748c49c9472982c6080a35bc65b0d6d1b869be86a186ae187c47a461984a21862134c03304d11a7e3e293728c931f143f14645896a35e2320c7ad0c1918e63dd85d30e9a1e020e5c1cb12a518be3a687848c571dd43c487728c43108c45588cf09ae1e549b140e78f62039a30fc16f101621540ca93c902763b122f8c7a1190d16be311911c8b2b1c3c3404585a97e06aa2c1d4991aa21b846cc45819bde3f640ed8e5a8adb08ec2e084fb01ba41f2292c00f0456040408281b1182606b2291cae514ca2b3c9ea8ae88a3f197c205451d88b63e4228dc7bf0e6514666aa84531ab5145e22a84611f490dd638983750c590fe638583f88a2b16fc215436f8f860f9c184836e8a271c4c949448f8f5a4602244c2410f621c1c0b790ba884f1c1c21344858e0e0d4439544819f56379a21cc7a10f0910b63b593b6885726fc8a5916e884f0d5ca1a44258e86091c64243ff848e1ec41ae874687fb05bc1ab923724310fee3d9835d10290fe6289856a86ab1a2c1aa934887df09049b243df8f7625521eed1970c110d8e329931712450d863f98116864f0bdc18d41e18062194c93b413fa75e23ca086c6e1021904961248201044a06b208fc4b31fa9007e23f890a803308a43d3400f92e20fe40078019003e0b0c8048f97201a181439389808033003c8ba801907fa003c4b886490c72191432082c320623ea481a86050e4e25f200cc019096625e2086c125004b0e3c17a907f2205007e8ba800e8033003c8ba8639004a19141fc801907fa007c4bc80ed1b663a349958f12803f007c007897105860ed4743401f801e25c4161802500324482007cd83089e25c400f80190152360c2278971003e0064055837d1b06003c1fc83fb268104261be80aa801f360c2278971003e006400780a881ef501c228845d2049003e1a58439021203dc08686210212003c02082a920e6208441487ef1102003c6c183fb03ca188400785811b06047c86481e0823f427c3178629001e16042d18d83004a0fbc00c83fb07fe100c08f90210b2a385405c848f09220394070842703721d142c282370f96238c09f9168823f100c31480250032146424880b9023d04260078d8307f60ff480d8453206103de07b834b0872003c2c08d8307de0fec08682570cc601041549073104220a484f881f0fde220408481e103cb) (q (ReplayFast.packedGroup 6 0x8025f3c67d1b212f96192833d17af0b3c3264bc7a2f611da5e2c2d5175b4aa413a8bea973f00744b94b9182de0914a3c8e0c840b089c110820497170a440154add809e221256ac1f703da0202569c3450fc2179254ec45b22512a6e192831e94d3062c0404a5f8cca1b1a523c4611fc1075e4c981d68cc7010433182ad25f928b60279332945718cc31e8ac8941719549584a07834e067c0404a03868a460a500c05d0cea4c8a4ffc043266527ee06280ec93f326fc04049e185f60314015499d92e244924c6c9e113f20d444f349839396271c1a889da92f30344040490f81a2033420347298e520f3a457c69d18f11f360ae831a8e5f141c2cf46cb83921b260e2802a81d7012c0cd81a1018a1f3407581e904611a2613a86c6865b1c143d988af0f4a473c1a881770d961b2446c88cf10b221d449a832d16da49cc39786dd02420e44344933491df08848eb48c782fa020245aca490dd5221e3d882450116119a0d4c17f0492129484981a9013e26fa441c14d02b6228a41cc36923f91f4e33289fc8f9b4aa4062804b130e03aa3d3c7bb23a9161691185848f4b17e41ea817723f2473a315c6f50b9218aa3d1c2510f3f05fc0d6478380ee01cc040476f8aae347a1d2c3a50101060694781810a751cde32f91928dfb15443ed90fb0a3d1b9637286fd1d26152c73246fd8a7e150473746e59d1e3a82351c0cf01011a4e3a183bb0edd1a3e250849f0d561672330c46f0af5002e0058a008c03002ca6345ff8016326a167c00b059d17f60058a688bf7002c569400f8016003a2c3c00b173d15f60058c7e89ff002c52f44d3801615f2252c00b1319031600580c4891b002ca7544458016111223ac00b235511460059502880f002c86c43e9801632ea1a2c00b0b0d0c9600586e483e7002c0f94131801604c214cc00b130509a6005920a8463002c89b40e9801603a2117c00b227108b600591428447002c51641d7801625e2093c00b024d048e00587a68103002c1184065801653ac9aa40638f724a543d0870f133a1e0a030c00b14021122019c39d05c5002e0eb8cdb00163444252806109d2088c01f822d13fe21f488c865519be44c4637400ba67608bc14a8033053252d41348cdb045e0a845f2806109d2088c01f8cdb045a27fc43d88b510fe241c43c909f213a19543e98123222e02042698c65086a3134004800b00ca018c37d848d080e3c2c27f4299845e0a5414c826918a90a66a5a803284d3336c03084e9044600fc11689ff10f6422c3e9812315b908be1178223045a435c671422d8446018425f822c845f21ec84581230446336c3e986550d21048e1118061006617fc300844f08a23414656406180c2113c979406180664bcc662846f195a336c0308ccb03ae048c67141d79536335462181d70e723092091c2230a8a195456a888310fe2014483826880c34bcc0198cc519b611bc6568be7044601f454d8cd50bf617fc2fe8511110e3a9c6718c4318ea00fc2a88ad5045e1b7443c888310fe43e44238805120e1c9c03092af0fb606f40b7823517b6048c0cb42698446154401f813b08022a6c66a85fb0bfa144486a94950ac6319a117c2231d4e338c6e78c748453282c5d68a0309ea2f1a111cc9f18e200cc0248471118d038633c881e8067331c1178299193e33141148c030446317401985fd0c020c941348c2502220d1465b8d11093e337c05980e12572468a1a2c111064a18044fd8ce309a619843e6911684d3331c1178299193e3314601822318ba2a6c66a804f25d620e45038c7b196e156c6718ccb18861b6c08e866107ea00cc12b8268864b00cc12b8a9b19aa281c63d8ce3199619841fb86db064a309402792eb107232dc2ad8c43023a09a69998c6f0d460304477882104d2207c3e5842f222d0c962fe8601098a12b466f8d07196d0a6666282291806088c62e84010cc611d4210911705321f3498f8111045b08b4612422f998e08a4601822318ba08bc66d86630fa64c0a117cd5119b60acc35a865725f508b62fe8601094e291a114cc030bfe18042278d3119b5088e3d18229045e1a4c3d1879f0f4a1cdc11183251789088e3d287a30f3e1cdc601822f0d2608b43cf82230f4a0fb44a082b5068a28ac1848c58864b08b43cf82230f4a0c3418a83e8845f1e8c66d8bd7121e1e943d1879f0e6a1a4c1178193147d08be66d87d3052a08bc29e8c090ca60c945f786dd0d1d0c961928cdb222e302432987d30f4a1e8c3cf87350dfa0a54117853d0bfe1804178830917fe2fd436d83d924b22e2c5c8892908464232192ccdb1812194c3e9890f052a08bc29e832517fe1b6c34743258dba0c9495790a724b11bf63d18a9c8d271e8c1168223036108be3d1822d044608bc60b86fd0352310c5e28ce3180600c466d865317ae0aec3498a5b195a15246368cca982f1e8c3cf87a50e6d08be3d18229845e08b4111822919011e8e3d182bd045e0b925f5c7530c991e8e87a8c9f19b619543d1919f06260c3c87a8c250c0217f46838beb121e32446018cb708c212cc05c840911061fc44cd47a3861e1e8c11183130452080460b47a3861e1e8c3cf8783153633542fd85fd0bca17ac87a83130bfe17f46a38d130ac5351e0e7853d0bfa180483b90f5121e336c63a8c03193e337c65b811b08c212c42034c17953633543d1879f0bf6) (ReplayFast.packedGroup 6 0x1ec4233483b87ea20ea153c3bb129d0a061538280931350bc4c443b3a84a0eca4f4c3591d9238cca0449b393d226cc5c34fa58a2a2b12719c2e91c653e8e7d1804913ee029a7d1cf93015d3e665898abb05d2274a253cf971f52129c7d745cb8b9617145554f95954e172c55244ad9bca12b47d44f93815a11ca7c8c01322013c967928b1a9f1f3adc0078e929f17010c98d80a686b30d64a504f89a00e40342a78e668d634aa435845ff819617fa7c3c2e51efb220c37c4c518ac615942ec853a972b004c6284b8d972a2e1c2e28b8c9ef34aa44c38c4c9d874fdc6ce4d478f9621e42054c1d895240ac70884b31ff912a62548d46941b4cdc35c45438a8628348024be39d7e30847ca4a1d855a3ec22c7c5ef0bd6163c2b1472f8b422874397427da096415c82d8ef30db609f25afcec31f323e8c60e8fbc948b29145af413382660202417c05d0cea20ba5ecc08f21812da60bf84d28b97171c2e58bd892732f2454f939717691ebe5b48a9117c51db63d7876d1271079e0f38e17207612fc8034f778bde36ca77dc3a7063d3a9e0c385788e7b415c77990230e7a366a5b9c3b716e526ee53489bb0ac928168098a0520061b92553c603154e1bb42dd85bd15410aae15c82ab1df504fe3d6813f0c15351e7538ff71a8d32565958b0d06a22bc24c0c6c50f72260413c8c948253383492581289ee7289c5618ac127862aba7b6ca3d16ae0d7458c4e0195662b145618ab9156e2b041ae946b1c020ee4a188ab09cb71ee41308e5a93cf279c0914f6ba7862bf278acf150e8d3d867b08a3c9ed32d6c1dc8b089e373c6c51948138776204a7b0ca3314824f5450d4f21946628f478d8f209a6328cc51e8d311e41321e4c98c869eab03dc51a8af126ee2ca278ccf1916313d0613087a10e2e088a068c0d1093d3cfe59c8b37146e31dc5994f399d8a2d2a695c2b9055a34aa76fcf391d923b1476f4f3da81e2c7279ccec910663b7a79acd31146500660e180189e6716342f24f31861e3aba4dfcb4b137e2cc2797c3bd26c13c8678e8f2123753cb61dd8afe9e4f43d468e4f2595020ef45ad4b0b876e2c2a791c74d02453c8651b84ed14713c7652085bf146d3c6e52083b914613c669fd8b589e2b0ee45834f13829e057c0154f0d8f661ebc5ad4d3194820ef450d401980320704698419782e2065a310cb2d077a29ca0cbc1970c42201a785c15b029a00aa1a6d49d16360d3457d4f098e2e1a021accf0916360d6451f4f0986b60d7c51949bf89da2cf2365c9bf0d9514565608ab3156e2ac43d685149dff2c349b08b288b330fd42cc4af78f5a2bdc8ef4edf96b228f45ab8b4b288a29fa764cb19163628cc58e924516253b16a0693b49d6328dc5878b33167208fc7b44ea98ca62802753cffd1fee37fa63dc441088631ea751c9bf0b0d3a8618f8df98a6e375a261c0211a1112ee18f925f060112a626184a9097637e2534c5650ac607bc2c785ea846308c45344e93879e26f617b94188b6316945e08bb50b622a7a2d2c9bd0b49115e00d844c81ef501c07b8fef08ae4022269c4d329be19326c8c7190d01060e0c18d9093db1c644f64dd58bd637542f24e8f81aa26fc0e483ce9ab705c43ba407980f205fc2264349a926356c231845f1f350d1e1a483469ab7354c22e8d5a9d0f049c098856287670f3c17b83b294030a9c50046cb8d960f3a73fc443005539de1e783031a5d39be4b8802b024e06b224ec49d093e18d400980f29ccb3a04a7a90e8944b25145124e5b851638aa718c669217138ae36186c504f2336a70ac7790d4a1b1a705c6c51aa138260b792c71c191be611586f89bdf0df418e4de994aa37461e28daa9b8351441e74d218aa234826ccc56f02451ac6358864c9b2314ac2bb4d898ac6375c51d4d838192139a6c0c48d0ac535560a9802a9aa3264c3994d118f7234440914d47894e382a697c7591a5d34c6167875a81e303140784d1f80161132688c60108961c544c04d058016112a671c8e722211d56383875499bf088444190a299b71c5c091407385c20b8c0398b9293ef006c4fb4cd59df2254262ac71306d64a525cfc0f90ad92e4e11682929703048c11687170525283e9109286941b15343724a058dca154480949f780222e7a4f3cc950e321932109c2130ad926364f3898d26c227da4fac2870c9927b6220868093c7044c6f249b389ea2e023d2c9b313da27d44f18a0f140a283411c81b983721e92543c245150e1e4434a4b5f96be31545c94ccb88ee11ec284917a83af4aa436281d6998f19946d549a78482269a662c7c50a1a1b5a65dc3a3024532de30090ca812b043c04a4cad809a4cca64fc1312265326e18a85649923407473f4c819b6a37042588db898ff15442a790068e37180422447178e361c5c3264c7b8a0e167e0e3859e88a73bd476a84531dbd31e684282e098eb1aa4326403380660c72638ced51c4631be2a68ef298db048c1d983250e3d0e861d080cf14a9319e3bc877d0245319600e80aa98bb01344424c598572282a62ac357149931361248200988736240a34c259a7a3d5c2308f4a8e931b1c3a4864c8e6b264c39a4c179c32512c6fe4c09a14253d46604c03a4c637a25ffd4871f152eb616785fb0d8d1d5e1d8875717592fbe5f78dee97eb0fcc1fa8fca97df044c0878d6297d74aa411382211322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e245428a2106ae2a5209fc5bf027d14767cd851d1aa52a3688d840894af272c4ed835d13452946451808094970c9418d4a0b94e203744e544f5966e2cbc27a89ce8b5f10242d78a0a935708dc4d546b7a2361ada521c04d1dc928962b185711bf527ae18c930b064126ce4738f96928b27ac4d945298a52158a463cba51f2d20464a28a2514a20edc525445f951a295a0d8c665041503a630280e90f8a35cc52182531022463487e81af08be09440d888c717f6185c74e90dd1d7e2b7c5598ac3155e2ad41a893409d7f0144895481181d2094c4088d73998a03a21a6c34d2945290e07489678f8a1b4a408ce8906b23562134d15104d2448a186c7c50c2d0a8e3e2936685230b3c38e844c81d318141868ac315823eac35982a3035e04ec7d88a6301d20ed47ec8abb148645ac47981b712422ac431583c5158903a618689b715863afc5598ac112ce3eac151845f035e04ec87e8a6302ba2aec2de8a4311e620440ad814d22da2ac43a982e505c6309c074802b1ae60a445048fa29fb3507c15140e988be03a40d74fab9f563ec6a1b82a29f571b5427482a3049e0c340d78ec702763e8e56089b714c62acc55b8ac501ba0ef45d04f91a2222ad2074c2630096031c4b880e89d7f093c151445f8442459a186c605054606bc56f830d00a244ac22f929f2391117e1518adf035e0c541f2805101e60d34047430989d211e2151c60505460d646ac808f1f6e0ae45608a27136e2b0c5598115021e480c6f283b5218641ac07780ed02be0c82151cb9d17a2265c1e08e0715be0a8c87a830908be3a246ac82b71b39381e56089b714c62b145588d33a15a3efa63dd10f28f50a8e9b582a31c0e34ca22fcc7b19950a96a2c82a51b3a11746bb42a588c6117c80442a3854a0a8c6ce4e0785760a8c79b4dff88063e226fdc5630aca15bc5684de187822f426abd35b0ac9355609186010e3d0b9e11382e698f711dc878898e983b31ec8a64b9782ca3552159cfb11aae0acc75f4b89a1a2263c2ba85770cfa4e32364c3ad075e0b4c3644b6f8b2e158252bce0716de0eec5cb49399272295a3b6c6f50ed927ae5c484fb09da27aa5c4cb8913e112a62548c1d1bc237ea552cdff1db11dce3b98aa49f173d948008ff5021a3d2a14dd45d053539ae5a78b13077a29e26ffd0171ff23d3407e8e6a84e309c46ff81dd1b69381e5468a9484e3077c0ec8e68808301041384de18992381a6eec1f903de02025c1c5ef0dda2e0a648c1c70b41281601f9190826700ac097c12f02651b962b88472812f3e2c04b4543940a1b942a7854289033eac2408ddd095e3782640cc81192212e42658e609ee70ab46104cbfa1d6190c65f4ce79ee63b9a529d38319ce294a791c7bd1e453c7e78f85649bf737ec25b8ff285530adc1548eea943b287475f4f73a63e3fea095c12b290514d629a8dd69ee31c4c1674ddd9f563772697cd5b172501060208d2e99cf4e0c673854d20c518863108b0c9e0b136497692de9df71edc3c24ef79fb238440ec8e849dc71d443ec4395872a4952752ce1703b23a52731cf2b09cd3806918912307c537e61908e630639356e35683a31df60b6a698cf71201134be01c803d1b6932ee29e92f4976f14fc8284b6b877a2daa5d8cfc523b23b3a5c1d00723b23bca57bd4b7294d294e80b854f201d2556116864c92832e0c5db8a531ab62ec2395c5650ac6174429d46ab980e47647c445958cfe1caa199c53d1bf1025e0578fa30a120ccc3608471012e3a3404b88b71089127e8188f052011075e90e8ea4814f3bd490e9008812f0ccc7d180af0a1211c4286846f09d23e4403e94b514aa27dc0538045093e18141b586ab0b2a0b940eb82210456025c1a586c106f6497c42282971a622b0457b8ac4893f3e4419989f7014e011452a94b502823e8c7c8833313ee029c0228a55296a1b3c24f838b07820fac18f83a71725127e7d18f91066627dc0538045296a1b3c24f83391976526a437cff9243a3b8a199c3330c0a0ccc35582e08f93158c18f8137182614ea355c7bf00de2f9c399433386660b8224fc0af1f4611bc874850d09d201f41a5849f008e52d4053929f060a4dfa24fceaf1586289c560926f15790cce3e4806f015e3e8c28484710a1a3e444a084a1093e342431e86ab116e4a7c149822f06b221144379423066634bc7908e01055a373476a84cb1ded25063e4827b015e3e8c28684e912aa451c17182211fd241a44a0912f1ee53fa61c588b7240e0f248c1495592aa1f1c1b283ed1fb708841714955815e3e8c238895506b2211489a8f9692ab02bc7d1847112aa27a6746884492ab0ccc19c80af1f4611bc874806f014e00543e4915b08e214343678123063e0ed43bc88451b66168c4aa856313d11f4e95487d299870d9c661436189e60d82292c2210a4912261ab848894cf504c533494f8f56253a4fed2a913f926d695489b4894b092425244a989d212a27a0c79d1e81075e36181d6910f13f44434fd58cfe432a37ec03f0df9170e2e085c2890b1ecc242455f8bb2157a1b7c36506dd092e3d9824a9f974aa44f74fc18aa2532a407c643101d3efe11d90ce984f03fc613483982fa20e2521c7b114853ef623890549c67162c2aa86350946008431b8538970f028c04e92a90055282636286c32552193246ec03511b9253e1ab8a0888cf) (ReplayFast.packedGroup 6 0x4aca00ec37907d60f1c07783c9012e0c3c8c1801c87d7250c04b84770d9e0d944c783ea8edb28942b28be50ac512be589936116950fa61b483cd0786460c1498c7885570aac7648f2126c208fc5ac876d16ad0aae4228fa505562a9490e84af1a4e0ae443742ab855634b21d0c07318f20e841f4401d86220f041b2805718f20a4c00d801d14aa287a417cd1d0dc110fe008801d087d128606684a1004208c22e5c5ef0b962f7a39ecd230e791ebe9b087ae85530aa450e421384262f32408cfbd059518b666582c68a8f415c82590071d2a3bcc2a38f728b87371c6108d8c8b67170c5aa8a9f155616cc554428ba5860a2c942445f8d9e18b42be41a380fa113c274882f08be20445459463241d06767be82e281e3068c025819d02ae03c25bbcd6705723f8249cc707048e1a52376c5b316ee29745ee8b6507721d1a2e5c6ed154e2e342e589389a47366c0878e169a1b3f8433a8f1697cb17ac2c68d54932703745d0462d85162f9215dc9930c590ace6868fd6856333ac69384b31a450abe15982af1b260ac469442af85760abc7754db19b6215da5e4c2011db120be7598fc4853f0a7c41745c38b862f2272ac46f1e09330e9548cc294cf094453346478d4a191a715c3671fb131d61318c748e5f006c747461f86ae187a283c5070e5d316629e8ea09813113c6044bc58f7238aa4f0c26513c11d5e5e2875697cb09945f24063a552018a5e3c03518b126865e382c889cb1c548a6443f887e1392409cb5710262c22370caaf13422b045318ac3144e08dc3704db1844a08ac76941df9bb6077c0ee8db082c30b9463c8227227905460b08151005516062c08ef69bb739547c681db1bb50fee5878a7529662ce451b83fb1661169e2d38a7c8b6b16d453f4fd381ba274a7e4ca610ea2380225dc13509753f0e35681229a3f441423b92a31a3d18be5a58af527862d322e9c7bb0ba618ba7d8c19f014227ea33bc2832745075e0eb86770a8a12cc8164f9f8142026c01549b1848a26c26cccc270601155e2ab8d989ea703746f24ee99f7a0b1a5e4d455179104367ad9051206a04347c24ee78416105c2ef82089dbb139c11391fe9a1b34347414e0f802a014ca404d0da07204747738e0f1a1a40f276cc1bf01a922d619a82ce906317bc2f288b5106104e601081390a5e128a742c98f07c5388e6f88fd3096e3f7a6ddc7bb04f251d22c0cdbb0b0103f68158ee91ea6411407e8e8495af11ac874499989c653d20f2c1e51f89242e02289988ee700549cf45ff8ee6242c76e86531db100a606e802885bf4aa401585ff05bd285e7118ad728c2285c76a4f9586fe3fba272c10109c93b360e38f9a92c33f0c4b08ecc9a333f2c68c8eec9f1715bc1674535802a011429a4ce7a952339a686c6571a193de69d2876a9eef1574714853a9dfb53140818107088d3bc68a6854097bf401c7708ef297932f242da8bde9ddf3bbc17246ab9eee1aac5b94dbb83ba077c6dd4e29a8ce1592712ce251c510b7e45182de9a5b35e490e8d2c9d47057c7514e879d0e31426ccc48d1b313bbe44191c49ddb432c1724aa5954a0ae41568d229dc33a547cf905a933f267c5b64ed7860e1d4208fc11f1f912e0e767921d1f89285e50b803f17053ace6108ece9c472b5c5c18ed5201a3d2c07e8ff4970730842058ee126ba3aca56bce231842399a530d2310fb20f8a0c0c63f1a260602454c53715ae0c7a429c8531ef217ba2d8c9330cee12cc0878d8a8b4b169445485b08f5f1ebc5304201844e08841004b738bde1bb476b8b8296d73a5463f905a943f228c17140cd819a34221c6ca1f16e62dac1c683bb143d2e264c78a110aae526a571cb8915c52b3e4c7884f22f504060808ace901f0c1c4074ed79f62401a75dc12f0af910e63ce843897632ec475d91d91f1534d669a8d06898714cc89984c3278d354e6498d529bef1b9c0d5411f823e37da373c1f503d60202323c7770dce191a6ccd5270b1a366456b4ed381aa061a5dbc31f116a375a5bfcf8b053526567768fde8ee7242c4ca453f8ee614fc5bf4ad7891a44fa2a0c54115ad2dfe7698edc96e72dcc5bf47739dfa3bbc76b45418ee6152c2a04773976e40322d8c5a50ee616c2776cfe50a963f12524c79d1fd50eb652486eb075a0eac37393aa915316c42d685c715510b9e17383aa8ddb3e54376453f8a9614fc77844cf9152133a75dceed1d663b840868eba9fe7075c76a4fef8702025a7f5c7a113cd3fa66e68ed509663b827ecc369012d15062a090009f6348746e684c91de522d645a92c29f571bac18f4fa38966132c81b4bf79bba17ba546c0ef02be07c44fd46bb951a1aea356c6ad074e2fdc2be4f9b8a0e168274ec9d901ba29fa6fdd2c30eb21baa6f6c0dd14d936366ae810f1bd9360e005808100c204040154d7380160204065802a97df2fbc089811519e12e3e57a8b4d06a22c4a5b1c97122811a8e06586a289ef13dc27c89d8818b031487f451d9b1a2c7a28ccb0f146e29d459d8b31288a2ce224cd0e31bc9115e24c84568a2f147428b8518869f2d8c1a78b8e96bb0d5c1ae8b5c98b3118462c4d5389b602025d2ca1b069e29b24e2c9c513452a563d6929a938b4c844e549c394e60eec58049b98186360a499cd77021e37f235bc6b7126526864dc89c51342270c542c2410dc1288616480e88f13)) (q (ReplayFast.packedGroup 6 0x35f46b884b919e50276010852b1d4d007600e836702d233140c18149014a0f6c36b87b9013a028c16083eb0d0e3f2ca73932f0ae50f6e00e8169013a028c160829b02a63f2a14dc68d1f95060e2cd801d02d20b0404e846f1b2243a4284850d09d20b0c05180a500fa0d2c22792a906fe060c4c08c2905362c6c5ab8afb147e3c349bb429b86960a6c1ed813b06220c1c20287510bca3bc2202d4631e420e84907823d15f2253c5ac43db8696172c1728fcb05c231e41698221265e356c3c0429b895e2d2c57a8a3b16260f6c9bb4183803a05a4160809d08de028c0c18fca83af2e0c7b0920f1e31027604e8a13003a05a404e84730582460c77641a381de07dc4fd410d8d8a1b0c7848bc4813b043400e8377013a05a423784e905860b04052807d06961434367850903460a6c2468dd70622075a14dca090d021e840eb83110efe130c6eb41d798b20c1c0b041a394762d245a5895b162504360b4809d291a11bc00e82c305820a542278509021a28244078160821b19b434085ff0a7a10e42f185d701de341c05386911222244c440882b04d63b547f98404813b00741bf91830d9e1434614816909d2007416182c1052a0d2c227837706ce1c7c04e83b50622043416781a3095e3e24603853f0b8a3b820d1cad3256504362b285630246191c2c683c30bd502766149183003a0d9c38f85090d9e14340b482c30582029422792a9013a22a40d18307021a0b941f594e7132232246d9410d82462b4c2c88739210a2ec414d810d03ae2dfa0d1c31f1f860b8204ec53d1852460c00e83670e3e0ddc28486cf0a1a05a427482c301460274052829506964aa43e4830702c609540d180ef1eee15740e385111e7e36cc16784a0834704ec28685eb0ea2068a3e4c31f1f861f2229fd31f18de14fc89f8e24942346f48a649bf9e3a28f24d3c245134d238e54c84a282d300741bf801d255205a436186c511c60b1c182830f02c1238e23b87b9194a279c66545c38d5628da0a6c2e5020605320b4c01d08f61424367850d09d211dc1b3837d02d2170c47182c70c5a539c091856f10862842471c5c3003a0d9c23d86cf08ee26fc22188e28b8705a400e837d06ce11ec28486cf0a1a13a43528689058e18b4a7385c3142309ec1f5862f1b6617143658b6a8b870b1c13d87a106fa0d9c5698f330af208ac1718c8b07d61a3c2d8862e82d3007423b847b0d9e1424508862d058e05a4091856f0aba539c954847708f61b3c091856f00f614342b1833782ca058c64885ea82d3007423b847b0d9e2844163807b0c5a30a495487a10d4a05a42b2855d0ae20cda0b4c5a3003a11dc227859b08f61434367850914220b1c35287a106ce539c03d827b0c5a14f41be84e918520a541a592a90d1e285c09d816306220c1c36583370bd61d440b48f210d56170c8cc8a8a942f17fc3d084770a7a11ec286844f0ac6289432383c3063e3f0c50b468f938e276c34789a294230d9c18986890ac61a947c589bf985235524a1c9bf0c5d238e954830f04e60af4182814c90df3a745058c9713b91b2e546804b04564ccc17145c59d8a17145ac462f8c5e28ea355cb3915e64f0c59b468fa78627622cdc3770039155e347859a803b00741c085568bcf2acc5628c971581155e00e87bf2552155c3618e0a8aaf00741b5809719461efc8c1847726f64b642a3ccb705c905363648c78803b053400e8f9287d728dc59b8b3b15e62ce42138b3087d32a6c38f8bd6874327244ec89cb13ba10944ed42918ca60a020adcab3155e298c56287551585053600e847a819b274c4d789c713ba276c98489a2803b007414886c50d9e143422792a9019a05340d381a5013602842ab8ae5034a52d40d3836902b60f1470a83a082b715943c2831f0e9a37ec2d28546829b00741f4847706d2056c0a6898f1f950fa600e91c508ee0da4155c98f05c9033600e82910d8a1b0c36785090a1a4aa43bf877719b60aac0d381a50136028423794b50aae088c5b4831f136a0fa429b85e71922033417243e98ac6175c407812b0a750aae95486cf05221b0c362877719b6007423b898f1ddd007614886c50d8600749548097071611dc5e287170cfe0d1463c4291a3060a4415581a506d24dec77742ab85220da415585650522460c284850d003a113c95483eb061e0fa40d3819f013602842ab86cb15ca020406686aa87d7460c9bd83eb014252d418f8fcb05f631e21f5d18307d34dec16fd1c505c90aae14883690a1a142414882ab1852460c367937b07d6026c05082df10de0fa42f7486f8ac60fa47878fca90a739dc2f542df8aae069c18f84bb05be17ba2abc1a71f610b7e050809b02560b7a1f5c4771a3e09243b685ee8557460ca5a912b233e0c3c23b8d1f0022004c124844d144a214a148d1830d9e142400e8097071611dc14882ab0aae539c146844d03122a346d98844866f2e5c9298c270eb50aae8688a111dd90a4628486cf003a0e2c04b847723060fac18182911d023bb2148c4e9003a143422785090d9e025c23b83eb076a0cdc422838b05220d2c359833929ce048c39f8db301de238c1e18565012e0aaa19bc01d0a1a1424367809708ee0fac1c5829123064d6c02b8d1908ee0cdc19c8ccb1422048c56883c30c8d0fae1c583eb0523460c895866700220a4436343eba9360c7c1e3c8b505ee) (ReplayFast.packedGroup 6 0x1994a7488e723863b9c18f84d31d120cd48ae84459b8a298a19ac665175a17743d08335088a297a269c0131a12239c54d831f238619941b3837f058e383ca7a83fb0c2e15848de821d043e344c26986a923fd0fee33294e3175a19f438f8c7313f9085628586cf042a0fec33383052256004400988451a1212ec5d68db289771e845f382e518f2089c1d743fb842a1b3c0328057063e2a6c158838b19464b6462c80730d021cac17cc33715750ac618f949b05f23f2a10accc500ca08542b282090d1a29cc53a8dff14f108561bf83670d9e01949548611042a199c18282bd04e62eb43d0814c842b331428586cf2552015c18f8a9b058e12eca7a8287050a28242c6812b0c5901963658313060e0c441a58065056208540ae815706d20e041bc83fb196200721fdc3370d92148a10ac6cf25520fec00e8665042a0dac96c8d51088b1aa4039421587f600746588163183e4374189831109d208541b283370dc1085600e846b0a12085442243fb86260c1c188813b06960fec6518efd0d610fee74483371b3a36845608a27156a2b0c4db872525210ac6032831306220df41b3837f06ee1b3c163827b0562007460890dd1962307c0b1846b09d2170c10ac6cf0e7a0fec52f82150b650fee21c87851a6a0d143a68e2329120a6c2d342b18362081e13d84e90d1e047c5948a3516562a14578411f926609ec2748c172222043c68b8d8b0966170a032c31121e6081c189850d036201941b48eef131e0cdc7c840658a1a06c428582070d9e0c4c18383111d120e343908ca306d64b6439984450e1e1c3442294f1141253bca738a5505621d441d791cb043a089c0e0861700ca17b42c1853d22223a7c310811e871b0e2c7328e891aee0cdc6ce8ab51dfa41d2103c313060e0c441be836706fe0ddc367850d0a160b1ca7a81b1071a081c2e985e122ca341c2d885a30bba0fea2d8cfdb0c2d081e28681b10a160b1ca7a827b1852539c103438d8a161b0428682c729ea1b3c954838d0d8a0a1c5048dbb091a16c21c6c50b0a1a0b1ca7a86c104f630a4103c28525520e340b18207229a16c688889cd163e16c4591438d8b1a2e5c6139111071a1912364c50f0d8a4aa4358923f00f6329468846b19f92143a2c6d1110b191aae3c18be68bcf179c55b427784ee4172346c68d24f63a92346ce5d1be2076c7ef46878aaa4682340c02105f62952322cb2b15e22c343a38a348c5b3664015429b8b820a6a0c3c56515aa061c743460180623aa22f1cf2d1639172e78f87d88b8b19cc33c8f3687f70fec888948f28b916f62b7867b0dc61c7a298c531005516d60bc8a928b370ccc18e45938b8a3ce22c7c601089505a69d881688a5714ac2de85bb150516365918af1161a2cac5398755165914fe130807b005514ae5ac85c914fd14a679c8aa70b8a2cda291c15b0a45072e5808b2315e22c940e58b26899f3bf453044a195ce128480b8659202912863288653203112764e18b2c81a3164c06844438bd63dda207c65f21ed0cde6958ec285372d4c2da8b3684ef3d5c82f8c851f01075e26788f283471bc44d340cb8de2032c11e89f0831708d44d54181925a034484941438222273a065c6f1134e2932020c041003a1b52020c0cb02ba0604295879d008205fc33088168083032c0ae856503021764284853d0492073c1bc837d031a0074422818b12c63ec404d80a1190226d40a1830f218a17fc6e4882700810606065815d0aca158c286852b0f7217ac293818b034e067c05081808317332c77741818b1e3c3c52840cb8a7e142428684e9003a0d2c95480cb02c615942b185d903160dac1b38e2b08ee14ac3ce879b286206043468529031211040d181d726b6377402b924e83af058c2b285e31712347425041a386ce12740d18cad13d1068e50f82770d61060623b8d1319960604a0b418b8196058c2b185110aca17642f1853f0a121434274801d03160c3c534935b03f214ac3df838b03460b04051829b1e7e258c74641a38ac64aa423b862d00ae1a342b88d73143d062e06581630ac614fc00e852b0f3a1e6c3df838b081e062c23782c105861a0418f812b25864a145c382d92991062e00e853f0a561efc1c5840f0f36032c0b185650ac64aa423b818b0d1a14a4220864d03460b54a6441a387164b0c18f82bd04e63f2a0c5c7bf071618b4665827303ae4cbc98e818b0345075e10082e481970074763853f0a1a095400e81d7061e0c44534856510a6032c1b383368197158c28685650bd6149c787929f0a360e2c065862c83af14fc286801d2552075c1b583671c560cdc189866b02ca054c23b85090a1a13c468e917d159e2e5c16b8a1e866f03bc2b28f2b13d1075e00e858d062604ec29f850d04aa03bc274853d0696113c954929f0a360cdc03e86d30f52075a19bc38b062652f40b28153060e142428684e9069618b423b82c7088609ec5cb86c9143e033c79086c11ae61aac4a88571066d16362b1850d0aca17ac2938f0f0a7e0074954929f0a360e2c2c682c1014627ba2c6c38b255218b4665827313dd103e13a840e8ae736043b6453f8f8e14ae00e86d289874d8479e44a195663c845608ac31b96480a118ca2714c62b0456189b7158a2ac4856877081972e1c0658230880b36a42638da487d7353c2638d4c87b735f43228d708307131c2588e7a82d3))) (q (q (ReplayFast.packedGroup 6 0x4f0a135ccc1116630220d5c14d035609aa140c3111dad09ae00c837f06ce0df41a586d70f7209ac5948b1f15e227345958a35165a1c1c0b784fb0f8616fc379886527fe0a049e1426b80320a920d5c0190356085636186c5159106ae1609183035648fc96f41ab829a0b0491f837d09d6006403e836706961b5c3d48f54829b0064a68410d89d6339a016c01518c900660308fbd005a007400c850f1c5604341be814d0ef21df4111923e829b01847de8019003a143c086837d296a2e540cf81a5034e0c7c9188107074a2952086c01d021900b6030802d1c56460c617923e821b02bc160923e805b00640308fbd003a143a00cc0611f7a007400c8043263a2e6464c401980c23ef400e8e2b06961b3c285801906f20df412881a5172a00b42f0925f230629548a382e0805b2e5468482510c2e52d4954802d0d8a0f7c361877f0eee17ec5248c590446211414b8aba805b2e5468494b500fa460c8a38845088a0a5c4db8ab915664fbc562401980c21b3c7de801d255202bc3b992f1058200b412691af0bc2175461480190f421e0463c4019859e048c00c875b05322f3a016c50b00c23ef4274801d25e23424057837705823e5471592a9005a1b1436182e518f227dc07a822704420f141a2874f075e242c9c2918914920bc419987a515ea2d3451d815b164500b600e8ebd0bfe4bc468480af06ee0b043b98f951c5601f41a5918325be53e417282e113ee25cc07a8227121600b46ad8295029a06ac086821516722cac540823181ba53da10ac10d052a08545878af3152228da10acfe9093e09ac41f88231e1a267c84587f710e21a4406e880b1436486453641ab876a188479a8f25075e114ca7b82f104d6209442082ed02b637b4579415b8ed6492c9e4414d8b8a3ca481240739b96179a032c40312650186030801d15ba01ca030c07301de018415183c30a1e3c04918406180e60194030850f029a0d9c8cf949b247d0536039806500c2143c0a68cad24610536039806501de018428786cf170a4c7418f8a9b05e205341be837f058e48c43568fc3050e1c7c0ad8a611fe244445918b2b146a2bc42448b2882b709ec27485bd0ac6375c317414d863e48fc5f38fc3246101863678b85265e03bc285889f0fc609348d785e10bfa07b48c18dd700c24444591410d9396271c4ed8a91134501ce032807306d20df48e282150d9e043400e866521ea053470a82e3045a331ca778d1a829b0c7c54d814c821b0194039836906fa471410a83790d9e0d2c0ad810d076a0b8c0d58779078a08b4a778a54835713a48c18eb70356094419b85e682b744ac008801305c62f9c1498a0314a904360328073220a31341b4837d238a08541bc82310d9e263c1c0831f15360b8c7e183c70d561b14128850f021a0cdc0ad911116e508c636794e911ce00440098d2f05c5085603282df00e5081e88282510016142c12892a3088d047e2b286470ac504362b285731cc501ce367810d023e199470a8123040e085419c8b93003637a40394215842a04341878207076a13a41a58d1d04620dec765423185f248241e483c104610be61da84e906963b2a103c6cf023e04343328e15024608541038367061e0b1c36786651c2a08b428494e708d609ec1bb837f052a1bfc1da84e906961acc17c83cd078630a4663871f058e09ec2e192a9066a10442e78db10aaa1cf42618b190dda2d6219acec912864d843d7842d16ad0be62e1868f089e0e3406e8e1919fa38746e68e050d6a194c97d42078cca53a428780131bd248c208fc10d061e0ed410a801d023e081c1bd920907920f0419b8230840f0c3c1da84e906960cdc765411f86ce0dfc1bb82c704f613a4347811f0c89043610a86cf00ca081c086837706ca0dec904920721ea088418f8a9b21ea1994274882f029b0f1c171410d840e4aa4086830521ea015415e82e10d52421452f874f0299043610382f908d6199410a86cf00ca4aa454d8335021a0e2c28d870f18ea53c2086c31f0d9e526c45a810d14bd0cd6367831f08d6142427492a906ce0dfc774827b066a0824346838c878f31d433e8fc2871b286c53f8a6d27862a0219aca9b0cca2eb43d0867d07d2282463a94e7106210442aa8db085f3081c10a86cf00ca4aa4a7488e70a1e0c7c54d82f9066a0e2ca4d83c6866b239c54d850f09d20d9c163827b0d1e0cd41fd868d041229cc1b0ca1b14fe29b4540808903790cd626e867f0fa50be6008866519460dac399870f1aa2112c7078c750d4e3b72103c21500ca13a400e820706ee0d941bd92091d1233f468a8d6703b2286c53f8a6d037a2a02103c01d042a1b3c0328207060a0be48958011005a3a2425d873307160c8c6a58d7719fa368468a8d6702364abc2a881d923350be60328215040e007415e82b1a47e143a103c01d066a015c2879231247e0ac41038e851946172c62c82f8866b0d9c1bf8207058d0856a798cc50a161b3c0328215066a1994a748e150022048c38d836117ce0b846e88c7886c3199470a812323860c3c1b3837f058e08b41b086170ac2088437187d286c31dfc61483fa866b0854181830f198a142c3678335108a0e34651836b25b21ccc387807329de29541e1833714c6289c4db8ab9156a2af406e8360866b0c3c1da836706fe0b1c13d94f52222191210accc50a161b3c03292a9042a) (ReplayFast.packedGroup 6 0xa1c533429780c6286c117829682c3058453f422f861253cc53f410b845e29fa046c06314360c2453f89af282629cc0458a6306de02340318a1b135e0c2453f941314e6022c531807d06ca042c536807d061229fc0318a1b282626bc539808b14c609441b78fac821729ec0318a1b135e0c2453f941314e6022c53191d314e2090c1a9895f02160cb477e8a770a1649521b7c06306fa286a1b2c06314360c24a108a7e86c30c2453f806317f6286a1a9c30914fe018c50d89af2826122453943098c0608be216816180c6286c0b08aa314e1058611789af048a0584541864111fa21d447a885507ae29b45418063143626bc122844506122a041a887070d2a2db453c83b507720df43e6934f14de0bc417d827306560ce613d8fca8613018c50d83d7052f1114148c3890c0908be1178a7100c6286c4d782e914c60dc41418caf1206337c04f88a2845f018c5758a1a82c305845318063143626bc89382e914e108461a586051502018c50d91d3032e29c20b0c0631436474c538891911fa21d447a88550f7226bc122895d093e2a0436986c30d8a065c5b683b503c2292438b8a7b14da48f494482f104f605820f0c7b902460d1413c82872565065e1a88cc314d905c61b280e8810b00643694063810a2a040318ca314f5018e0428a81032e10b44d78a7f00c62a0c0c6817103c2298c04382e927fe29c41a5835314da298c04b836f15bd07860cb8a7f00c62a0c3d6842d010a2a044d781e125ca01f40778499070a0dcc538851314d907861a58085011b18145404085832e10b44d78a7f00c62a0c0468a7b02e20784531808506ba0fec538408582e207843d682410c1a23d4469929d126e202c63b870509a64b9436f8bb319061a540428653261a0474a3841e1810e0d7c9ff408d832e10b4046871d14da0d5c4d7819714fe018c541816f151229cc0f093e127da298a046c19714fe1c844d7818d011a0784539844706c211140c48367268d07860cb842d089e29c40cb8a7f0e4226bc0318a830f5a09040c6860d05d223d45318937198629b41c68745037a0a44242408d832e10b43e381230e7e065c53f89af011a0fec531408d832e29fc0318a830f5a090430688f111b6021c1af93e127fe29b410881e121a2149c288808c83c3018c541819714fe090453c947d06ca0ed41f3408d94fa2d548d34063832e29fc120818d0eba0784531822f14e6111c04689af05d229c40318a8106c21ec41af88870d160a5c9c5937d23be483c2108a7b0dfe1e44381870111ea23c410892791e460d1444a893710ba236c2888a7d14de11a439685891f82197c41d839a80c7078453189af05d229c41bd915900c508be27c819714fe0c2454083ff052e29ec117874b0f360784531895d135e4f8453690e9109e1b14369429783c2298c1af819714fe1ec427c92e5010e26ba117c1e1031a025c14b830903c203a427c827b032e06341c68339045d0a5e1848a8103c2298c1ff819714fe06341f480e91a3a0c4c87a856308ee11ec28884e918ee29ec2b7857102461ef414b43e983c2063404b430983c2298c1ff819714fe1edc2f8845114da048c0b783530dfe1c4453d830910ae0cbc13d87b702461c4453d81e114c61144536835302de0ffc0cb8a7f09e6168c1f78a7511ea0fa440588d3280a49d42b5813b00fa1444793856289e718147988efa87df065c53f824109f2181a184c16f048220b446b880d0ad647340ca92750a22108409d807d0ac2168c184860683c307844bf8a7083c313e428d8a8109e6065c53f87b507fe14f43ae891911ea215449b81e114f6148c536816f0e8a06f424293c907de00c432985738dba046c621452386ce4e8c72d8ec683c31ed41208c771da21b7c4ad81e11765146e27987b729aa29ec27c851314da1c4c39d4513832e29fc48c895b11ea01f442a941c89e706341ae851287ff26bc2798a7105d20ffc5314513974a315454043ff92ba0ffc540849f8dd21b0c3628c8687ff13e40cb8a7f14f213cc538891911ea24dc4ae83ff14f63b1c36186c513022924143849e87f70fec53a44f389e625fc53144f389f213cc5dd8a8089f3065c21644f3935e065c53f87bd07ae4f84536915906ca0f9a269c17124a112ee1a58604832f3314a798a71031a065c1a5835d174a144c5404197897629ec53989af02e2494440388cf1dfa065c0a4925515024f2c53b4197a9e629c44d784bb14f6022411f84e90a1629dc07c8196898705c485544bb8976328c54044bb8976331453944bb889e1f14a798a71088a12ec1108103020e429407784c314da1c7473290e90506048c56d83a70993421436944c386ba26bc227818d0ed6201c42886d31c1a006413d8c8d093112ee4d78caf05ca29b413d8f78893f0d14959448989f229d2229c4f3135d111e53984fd135d10b653f83e914e90fee1bb897f15062f443d885bf135e09141f4860b11e624841fd86b3116d0fee1da92a7078229ba1f4c4fb135d0f7e3d887ad16b50f7612083dd03290f263508608868f0d1c93343c78cb22f844244347868e502c80543a5869603a2127c24f0703025c07443478992131c70d43358ba2149c48086170f424f6217cc6f5158e4f6a176c6a904c6279c16fc4e307c6142477e42a38d52199c14cc01914310a5e1a3838a84d709ec1358b2915e22cac51a84e309d6)) (q (ReplayFast.packedGroup 6 0x1b0c4088ac8842b006410a428b8d8a1b0c14c86c50d861ee495482151f7a0b2414585610efe1ddc525895485171234326822d0ef21d3c145831a871b3ba436b438982b226a21a9c58100c50d0e1138221040505469548352820b4fa43f38342818b4aa4110822b018604140a880c481cb00d4072438583ba15341c1c03f028e43ec2064373935a0dc6037821c826b09249548c4d026a3e7c882433b89ea0cec4ec84ed13a10cee27784fb16850a6e5cd85c3071a0a6c7da42658cca00a423d41238cbe1bea053c3d507a22bba040c0810762029c091413384ca034c099412f84c204bc19d8979005509a60b1831c805b14e4299914d005a4a8a0e6c6c30d8a4aa40f08a491dfa1b3c918923f099e0b7c7008287039a0f14134436f8aba082c2b043658fce49521b0c6a70416106c8e186c7002615842eb84a286a70d4c3c286c6845308a44a2835b27e50d4e352874886a3154439b433f8582025a19ece2b185d0cce038846d01510cb632b92fb23e502de20480b710f90c2e2c587d881cb11843288bc70c461aea05bc0b7106a1fb488c911501ca0eec3774309a01a118482f42e78c7a1aa4a7842a3880635da14bd2bb071e20dc43483be84ff00fc01d8dc284fb1ee43684233958e4df2118c09d1cfd060e73681831cd212d4730422f9c9612c4723421d858a025a0cecfd3166106264f5831905f60e9c4be411f808a06b2085c53d22661502053c33f1d7500a633380190c0a047c014920902ae084404b808f279a2e6a014c11f0276199c00c821100fa181436286650c7618dc31986b30312029c0858063005206744e789dd1396171c37a83bd288a25bc5ff89a313060d6c185819b06820a0c4db419d8c0a018c077819d0bde14ac7da85411c2e44fc06e88450cee252a0cec60500fa04ec014806301de143428592df033a2cec1188b2c833b018c11b80ef008a04ec30287ab0dea172440d8e1d01ba146458189f71efa094420381c91cdd00a603184e91e4a276c59c8b5b0b8e03740148ba101f22d5c2858b44821703bc302806313a62cc406e82a3171e3792053c211008a04ec302863b0c6e13a429e815d02a6025c162806f01522e5c2278cc5043a0c646cc82f70216029c8a7819c843b05741088045012e0b1403780a9089e04ec1da819d8a7a181408580a713b62ce45ad899316ad029e047822f014d062633380190422047c02286050d8a1b3c33286b304a60f9c1f693e50782087404b8295058a01bc054844f0a1211bc0c4853d0216023c053819d045f09fc3938f73201906764098b5a8313199433385ef083e517c2ab85410b4a09f45af412b8336129208fc6650312199c00c82110c0a1b1436786370c660c8418e812b033a08bc17b811f02461c7419e8c51058a0f3c9f28096845f0c84534831d0aca158c961814107860e7c79589bb18d9067618e812b0aca181431b82530fc61cac3088df90f3e0b9a0c4c6670032084430286c50cca0c74117832116722d346eb8333033a43a40c4846f10021374595850b17ee37fa0cecb3913b60c849618dfb02820f04a648b1b01de018c0ce890d1ea508be00c86670cca1b3c362831d06420844302822f1bae0ccc3758233258637ec0a083c129921f842de82970f460b9e5cd808e852f17bc2958c711f122b847704233a1d2062440084dd0a162fdc5298f89011e1c9c325905a845f006433386cf0d8a13a418e8321076a1acc4e98b4f166208bc14b82f7160a1d0c151825307da164c5a5823322a90a8e4e98b13279a0ba455d429796921c1429b866706420ed417886050c6e18cc38f8af502461cfc1cf8b05052e2e3c589839704862db214bc667042201f433282e6845f006433386650d9e13a418e821100fa08bc57a829705460b9e12993e51b1206f45a542a38c0a2e3c04742979662274c1908605026e15f46fd8141078253245c780ef1ea6018a117d0e90e3a479c0564211859603a20e2c68d00c5065e27187d905c5060623787e682c30584a5a80e882c3023462e866706260c1400c82bd054652d407990f52462004400e8be729ea0584171822704020eac660849d057a43d4a7a8cc117de27320b0d231296a317417185fb0402018c8ae85811d1213ac3dd8618811b31e4046804702c20c3c5104161811a011c510830505460b9a046c2e10d5244ac7e581c50d0218c4344406380c6286c4d7830914fe023454094f314e20ba41488a62811b29d40318a1b06c229dc0858a79061229fca098a7308a61f14128808d080605840cb8181070611a42118a6314f6474c0bf90e914e216145368351010a4d020c0c19702c2018c50d80ef021629e41848a7f282629cc201836114ee09444ae8893119608442118a7b02fe285495294df0b0a14442d185530dea2a0c3d3898103023a32108c8911156018c50d89af06c229dc07c830914fe504c539845309aa135c23f878d0f2a29f4a798a7105d2298c10889af0486225c49d889b10ea042c53c830914fe0f84a1383b50ba62a0a0cbc10b14f20c2453f80631436504c5398403135e0d8453b80f908a61f14046842129ea119444888ab09aa11f423f8a7d05ca089ca29938523061b4a0b0c30914fe018c34f8a1a8217018c50d822f088a0df41a9810b0f8a0582085c6d70da6018c50d822f088a29c414b8a81032e50e4a218f7d1f7a29cc17293410216) (q (ReplayFast.packedGroup 6 0xd8c33984d122761b0471a40e186263a6c18280e080070c4c74d83050006038636e8e5080070c4c35980050262320474d80bd0ece196400186fb125e24ac44091190d7e1a6c6dc89491cc1000e189830f1d361acc05e8767000a04c464080030b46152c104878704e22a82001c3131cf20c4c35980050262320474d80bd0ece196418283f50d361afc48a891d0fde000c6da8e470172097400387df1a1e19b416180ad067a397c0708e2c80070c4c74d8659017a1d9c35980050262320434d86bf122a427c2458305069639440018f6e82cf0c4c0028dbc82630c4c74d80bd0ece04c436e81670d363a6c97a853d0231059e1898e7880b332ec6424007805e42fa002c3131d3602f43b3830500b2059c0028669294a41b4656853d031e392c727869b0db60462002c05906263a6c05e8305000a08bc65681831c6e3d240034183896238ec34e800783062454a82400582ce168c02c83131d3602f43b38659060a32b40c880050dde064c48a9095182a392a002cc351c6a38ec71b800387e21b7412e87670cb21a6c8ed83c70fbe245448d866f0ce2427c48386fb0dee151439286850d06111c0018005000e124471783d5072650b40dd41938ece196434e86ef122a060e84a8847030506467298e7d1c8a0e3c45741838dba0b420b3c30f00b20c4c74d80bd060a059c97a853d195a060a0c7c7670dba321408c869b1c75060e7288c851c81059e35987871d361d9c0c18b3a80b31acc02c86d4827b01348da405986263a6c09886dd04ba0c1418780f100b24bd423e80bd0ece19641a5813d0b46059c64286fb1c6e249c1f88847117e0f0c71f9311175e4d0c95a857f238e41dc47c88df09b21a5c42a8e39103e19e4944416786260c3c05e8059060a03c4098813d25ea0f1209ed2f51d361d9c3598787027a150c1d681671cd238dc1c78b750b72171c2d68b7b151e227c5bc41678a963a5209ec767190a2ee472184c71c6d04c618983051ca10166182830f01e20c4c74d80bd1ca214f4064804d0ece196412f86dd190a1bec08c892712561a5c84e88bf223223e454b86bd0afe4d0c71f858b0b2e14b42978e430056131c26080591c6e38f433490b908d6125422792f91c71046632c8a0d0df503c63578ee3191503861f980e0817b0c4c1878e5c81271bec8c28946807b352455a40159c6615548d08013002a32fa006d0310972386481884b1201240c4255903d093a013c0c9905f001a3a5c2ad8cd103f61234227846b264a3674812816700be063494c80f11f6d00360c9849d20be095c81883f5007a22ec4108829104e427440187eb120e0ccc826855523ba4994404844f08d63674812805f001a024c3e580c109063d5c97384331e6e159c899901f05ba04c2049cd9d204a00f4133813d066e024a006c1930cba409402f85691f6e413484e803d19ae336412b903107ea00343e58119023644cc29c8f810ace43a4180843718260e7431289591fc1003602f800d017a120c05f8c61086610d40c8818f0e1245c43f24333832640c41998549090e1b6c08e803d04ae0fd445d8599104219b445f87cb0a4201642b3842f204a11ac225449da06212d482b448da4ca03ac246447fa18e0a5464c4193a06212d482b90310962064c804402582361b740124193a06212ac81e81931dea0e6c6ce43a788e20e9c15941938326156c97a8ef4832740c474b81930cd23bd20c9c4b91c323bd485c846b204a013c34390b9089e468429e904d00be00c41fa811d20be064c84e88bf1182121c23f87cb0c4e10d20c9c11d00621fec4938145221a064c7f0830f1f6d1236238816325a50cce9af88c0813b005404e423b80920cca0d1c3771bc1032e06586030345062e11d818a8913091c4d8445382ae3a8a228c53d176d1126009872e888f19442d744458a7a14d2216c67d15c5107e1ab8e08810b021436b425184a250ca173c02905ce1b1a206ca5f00390ffe0319395136d077e0ef8ddb1bce076472c43fb8af215dc33d844887df199499e43e986423c2c92443e786ee0b221f0d23f0cfe49520a0c31d02824b0a1e2c53d1bae0f0e966858b0c8624b429c901f02610efe2308655077d039626580e4877f436c00488dc876f12c407243ab91de27f21d3c555254109fe06492a9008646dc159897115a902de13f84cb016d0e7e023809701e618cc17082e3067a3df21cdc66921810e5e0218ee486df40846ca845b20990d868c18c2918ea48c20f0c1e103550ace4d692d300d601b456a41e18cca4b042ad94e311ce2e141bf837706ce006429e94d1058e42cc0f08efd06ca13ac6b78d8505660ed44c641e18cca15d41b0899882a305440f088e70d8a4b0410a82ca83c3054436286c303c217745648299839a143a145ca0b01ba0edc4e441e183c205440d541e185164aa436286c30f420782145c28b0f72326c3c2428b82a21b143dc82c5045a2824246836e82a305443bb877f051600743dc8299058a0c64116832514110a66145829905370afc04642998f72304400e92a908ee28844d0867f13010546145856502c625fc145855d0aca00743dc81510ef20c54162822d091a28220a8c28b0aba38a449287b90d864aa4362801d0e6a05443c2863f0dae1d3429d84e913da1104874915705350a2e36286c325520a2c86e8299062a10e40f0429b84f60a6a14cc2150d8a) (ReplayFast.packedGroup 6 0x8d40e88847120e4abc96e92ad02de47c4383886110c6217c42a821b0f320cbc05a869904b104e6055800111ce0c3c0918d5d017635b40018005031e34dc09c90d710fa4464898413981760c3c09180ab1a6e1a7400088e71aba35b4001803f00fe1b746358d69000a063c18284bd099612c46b18cf11ac201340c38d65236a35b46ae855107e21b7412e81cf03ee07b409c87db0ff622fc40f92b50cda159c2148d051abd061e02680ab02460c3c00088e71aba02ec6b68003007e01fc36e8c6b1ad20c4c12f80c92369048e055800300fe000405d81871b42239c36e86590ece064401f85511f8232140498123039e33b4497804d11024eb48da8d3a83231d9c36e811b1a720e3c0128e8b066635c467981cf0279061e05d800111ce000c03f811b015600141878313030e06443b383851f8208bc1048062870b073c058915c832335fc6d284050cb60e120c3c0ab1b4202ec00088e700fe02ac00186dd0cb21d9c0c389270df615446bb418781760004473807f0156001400188bf195a061c6799257073235d20c3c7670dba15440918059125644648ed8cf70fb20c2c2bf88c119f502ee00088e700fe02ac0028003061e36a46b58d7d030e350405d8fc10fb61da43fd90c51b4622fc43f90d7195a05a43ec830b0afe23046cb4187800a02ac6d480030002239c6be855100fe0c3c6b5838f02ce4b74681884d009a200c3ed81cf004a46d46c740bb839e07640588d02800300140558d9f01560c3c6b3844f00fe02ac0028003061e0c4c05d81870dba19643b3839d0322000467981d901260a5c2a78d391af20e661858169058635c2000c7670cb21b7422792f5294a14f43c3915d0412321437d80930ae62a844938ced19fe000426084b5213a33e467b846b0d82340497b8cf48323000c227818700fe1b743b3839d017602ac0c881cf03ba02c41cc92f5294a14f46428d3e873b00fc2a88130873302c469c8025027a35c20c8c1870ece113c03f80ab00061bf40c88cad1a720e4e1c78332845f1d9c32c807f01560014001830f060a35e42a78c851a7203c41ed822e8323061c3b3865900fe1b7405d80ab25ea5294656853d190a1bec69f892b223242a45358d3a830f02ac6d040bb80fe02ac0018da11b2a152492b8c8519fa32b469e4093806e07642b9407f860a00147c183050156352c049866900aa106c07d846b01761a1c18281911f023dec1828f850ece196400183f70db6495c7b3807f1bb219cc89d8cad1e85024e1828f81060a02ac0498d4a819307dc064858b259a0f0c4968643030d024e1828f6508c20c147c280030aa200c432c840b10f6422c0c8876701260d8e312817481770c1418780bb1ec50646182830f1ec502ee07d8305000600140558f851f02064405d80550cd2106c2358d4b00ff19a402a841b089e0c147c280051f063d9c03f86731bb232b47a181750d3a245ca8240bb86c63d9432984611f0602ec7bf436387d635120c8c3051efe0c147c28653061e00143c380ab00060c4c2a7876903ba2ee45508209009a1594334841b08d632b42278f831a963d9c7a186732262245c0ba40fb800a1b5205dc4c70ece00fc2a88eb510fe241c09186290d6d016e37e8dcf046a211c96e81b7255e1b7408d825d007e0fc407d83990d3a207c02d81910cde207202dc05b01761f2a07dc70707aa05bc08d825d007e0fc4430886310be24dc10d8799277603ec33786990d990cce43392dc85a3211c96e42c38d3602e4452891f133509de15e898e84e30af487a41618aa205820edc1db03ba076470f41db9bea076c7f3422f9f8215cc36e80310df635f46b88d7b12561a6c88c92bc83a709dc7f041bba0823d447ba903f190a3f5a0c9ceef071502de32d80b68323303c49f93ba831f196432f8fc683073e2463f854d20b5059e0ec803702361b741c781d3028d058632f811b0dba4d320a1cf65201a3fd40128f4a81570b0c04b82c3008e38ac8b080ab06f20b0c02390f51c564584002830f073e2114172933317563314a5e8ec71f962fac66a40ab815601ac17241399ada357437e8d428263103c28f40e1803a06aa05ec6530179000e1898003000a3a6205ec7690a96024a002c005057a0232002c30f02c1000e1898e9b0cb200140b384cb007602f43b386bd123a2204204844f01c2016420080031a6239cc22e8bc31d0634541618b951ca9016632c86fb230a2522002c0e1000600141898e9b017a1d9c18281311b6a36bc02c8dad027222f41cd86c111ce4bd46db8ce909a2113c29e805f06c636fa09cc131062600146da8e9b017a0c146d78059028636b2098c3130262399c1cd80e100060c4c74d80bd0ece196497a853d0df624ac88c81390d721af434e84c51c7904c618981311a29050e09c800282630c4c0988e6700060c4c74d80bd00b2050c45e8e4106263a6c32c80e1017a1d9c97a853d0df6249c45f866900aa000c12f80d30fb22eac2bf9343030614b42978b8b22a1060e73888e11d21050e1898e9b017a01640018143098a38f409cc6af0271050e1898e9b017a03843b3865925ea14f437d892b22321af209cd2f511ce0154182831304be034c36087d917560f8421f9255038e0af429f9375027104c6070800306263a6c05e830500fe391c09881431c9904c63b38659117a239c97a8e49089e14f41f9805f1ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x264954810d02fe15ec88592df032e138c24b8530821b03c414a8efd06ca03dca73810c828b03c48e9813101f64f74302894b014a415414a84e9028a3bf49a088c6828b4aa407882e30c0a03ec9ee809f0132474c0bf8143034204e20a1c6a31cdd04c6078809f014a02648e992a90dd23e1c14186d30daa374c4b387b909d248c40988f0b027104f612489f882732c3c999894b166e2cec9b08f2f076a0254031413185a62c3c4a58b37264e4d82091cf0b05fd03ee07880fb0233029415f923f011a374a07dc0f123a64aa4164827b05060a1c07d84e9023233141488b0f12962bcc59c8b3702462cec763898116664a2494189188247273c07891d3161e090c6628b37270e3cbc598838900c5046630288e701f613a407882c905060a148e992a9139e2c3c4a58b1f0a2e2b6ca7a84dd1dfa32b4a6981a918062cdc031810f26c22d9c0ec8c271e16342a07dc0f105920a0c62e80f10292474c4e7894b18f503c6422824f108a037e3e38084817b482403140bb8f8a094205bc23d07f902d60248471218249945ca84750c6a128c6498b6e8163057420e40ab95ee00047574095849226d2049c44f0b6d024618f80010635020e692882080ff152c74d405b8bc2143a02cc0dd0b82075c30340258efe542a004c19d00c5001e0038b5d1475001e1a78a5a800b02543f4800680070fdc08e92fe80030014001800100b601fc36e8059004a1d9c04180b500120c1404881cf195a0e4c7a54091816204f40a14083800a016402d80250ece002403f86dd0156000c0418551073a3f0464281cf01623092041c00500b2016c012800900fe000c04192dd109244643b386590666073c05893291e99020e002800900b201fc1c78cad1e99001602c805b004a0024026807f0dba0004002830f060a19a420d92f5195a14f40e987670cb24bd429e86fb1252422c22781750c460462012c00900b201fc0028cad004a0e3c7ac402581064bd429e8009195a01fc02d805900060004018811b000a4b744268803028e073c7ac8025228a40ca041c009009a016c03f80050006128404880830166024c96e884d1006329a049c00900fe016c36e805900020014001838f195a3d7423080b507761bf2041c05b0006154402c8001006201fc08d825d000a024c05b805d0106211c95792dd06460e3c6568f4f04ee3c0a041c55100621fec43c814501060d4205bc3f1023609743e587d50ff6249c425816081270fc402f84551a8d0246002900a801300140488003015601fc000805900b60024250900b0126076408d8551140a0e0c0b3911108c20a747d192d11eb9024e36e803102363884701855108c202f4502840b016a075443c876303c60b42048c0050012128403f805b0dba0164055800306261d9c0488c17073a37f2048c76703b2024c14b80911f82060c6eb8ff506163d2a05ac4610739024625c82c28013000c03f805b0012196497a853d000201643b386dd0df624ac88c89292116024c33480550836113c70c81750c465412004c66900aa106c227805b00b2000c0008031000a02d4a5280b71c36413c0ec8e270ffe1ff43f6826d021e0ae406f8009012102de002905c816b4bd429e805b00b2000c000803100fe001418781db20b21da42b9865320b9016e00180010062016c05a900d00aa19a420d844f01760af479d905f016e194470e810f140102ee02d90f5201902de02d900d0cd232b497a853d00aa106c22780b50002000c03f811b04ba0014187830520be02dc813846b0376045414f82711e7502de339805f07e600c447081751c3a242448887cb100602cc52740b5800a418202dc00520c21004000830906960c4c1878003015601fc00080590802016c7b78183016a0edc81a40b58802375c29e830b1eb60eb41c780b5078a02dc70e40b5880211ec82084bd16e1016e32d80310236281420581cf03b221e443d905f1c3a211c84580b11eb60e3c1b182f480b30c3c7f280b5061e016402d40b5800a0c3c7f14059800a0c3c7f1866900aa106c02c8001061e03ec2358fe111c23f3a02cc30f000a3f8c05d80b525ea14f402c81cf000a0c3c1828df10162074c18780011fae0454138829f1e2d02ee05a8059039e0c3c6f880b11e8e19a402a841b08d6113c32c807f0dba000c00080ab000a0c3c18280bb145224a48458fe11f9e2ddc98640bb8d3a0b343348055083611ac97a853d089e061c0e986590dba097409c88fe816b0c3c02dc313244e01fc001800101560c3c078945b191e196436e803102620d4487c87610ebe21e402d887a80b30c3c05d805911ce3f1202cc0bb0cb201fc001800100620c3c05a80590ae502d605580b50d3a048c23c86590eca11ec03f86dd00060004018811b04ba0c3c97a853d233a051c19187fb04ee343440f83f71fbe52947ee418787e60fdc5fa8fd1002a3f32091c0b500060004018807f02360c3c09180550cd2106c97a846b0a7a051c3fd818707e63f3a0c3c69d0cb21b7412e881f02733f3c3398fe0824702ec078c30f1f8902ee03f800300020c3c52386fc816b0c3c7a38cad1be1016629e92f51f890006001807f023602ac002830f060a0d2c00088e70176048c6b68bf317e2063c6ae855102720b3402c8cf101e202c46b081cf09620e0a02cc551007e0fc436e811b099601644a48d2107061d843af887910fe) (ReplayFast.packedGroup 6 0x17d42f98bc10c2a32d40b988a70fe24224964875d2609061e0c38c9d00763324265951e830f14f47838cc880cf17e42fb806682f74adc654417999c2031c2a5853d0c2652fc64e40c78172031c66e40db81723372063c0c708d611c406d414d899a339206dccab029a3362063ccd9089e327401d80c701b505866298c5f002a315a0a6c8e11801036e65581790299031e063844f19c2197c36c80db017233842fc85f52a52337465a858b099613645d440db99c2197c36c803b017217e42fa851f10fe337465a88eb0996339426c8cd30b162ea2063c44f19c200ec2828cc8817302e40b088ac817302e464e80c701b6308c259805a81b7061c65a40b981b622e467080c701b6061c0c78c2b11ce318c45d86650bf217d4410909f197a05ec05c86970925063e332820b188d036e0d88c41018e061c45691c30a7a53a400b80130022239c33290c10bea17cc06d818f033a0644629819718bd06762fa85f317f230140cbc4b70a01064635a8cb51042427ca8b84b719a5063e2fc8c1b18162fa435a8821213a427c391950f1832303435482db0d8e1d3c68840db818e061c45688e729d2199486094e31846199467085f501b63324460818f11923124629418f8bea230446488c3100a20ac4508e270d6a543c6278e751895061e45686a7005205ee2fc85f70be61b1c36792a902f61d344f38b3f0a162d420bdc5f90bea17cc5a0850b16a5036e06d8bfc82f322742184167905623b2063c167018e05840bc92310a1d05e60b3850b260e1b3c67085f90bea17dc0778b41167e176c3f187c1168e2cf437a8b4482cf534406385f90be648c45a140c7818e331406385f90bee17cc5a18b5102c25332063c6a91e02098c2fc85f5018e03bc36781790a164c1c0b38b4082f317d42fb85f316a22d4c3ac802913cd031e0bc80c714ca17e42f981b329a22d0c2718397118a118445c41798bf217cc59094d31651059e3ac947282c317e42f9850d0a122d0a0aac4b100b5053632d9358829717e42fb805f08aa10ca09ec4b1091504d6050809b130e267204ac0970749006ea09801a80eb09243cb809b014227ec04a402d989a06fc09a401b849201d40a5801b06fa0de40d285d50bbe053409e81ef08ea3e64056802d088904f60008fab1bae3e6200dc249129a052c00d807502aa092409e81ad02f24aa40158161018e0b8a0b0cbfb029617544b1824900ea006c09e81ad255205542f0898b0d3e183c0b086d282ab052c03a8249003604f40d6817d044a004c04f8043189a1a7c30782e505c60e8c111401ba552004400d817b0dce267209ed2a902aa066c09e415ba552027c04c813c829b01d40a6922280eb01d40a5c249061901d62ef85d5029605fc03a857b142a139440b414b82ae1e5c0be815b0492177c2ea814b0b462c8c6eb91dd24be072a0adc1570492177c2ea814b220a056c20b8f070c6634141b7415b854a081c888414b8ede471427f407582fe4aa412487971bee052c0aa81eb00ea04046c183fb0c7e549a016c17f0aee15ec38a802c829b09242ef830c823f05fc124813d023e2b620a2c90f13bd04e6244915e8263018c11c8237139504ae0f48f1303e2002a03fc54d00fd048e3338665003a0b2a090c2e913b9043611f893081e3055c09240b780c62c2c2f140a7855e0d245f1405b80b603c41bf805b014e05344b340a7821a03c405b827b014e016c1be85c2821b03c405b8287139e016c2748a130daa53446148b37067613f40838b1f0fa6007205bc05b01e20ddc02d80f1016e04343dc86d302a2007497a838c821b48fc05b8cc506762cdc170805b021a2ce437486a90819043602d80a715e603c41be8001280628da05bc9cf161e090c170923f00b603c405b8dd30d521b1c33281aa816f2c7c91f82e10d820b9411380f5165e029c57992a90f72284c04486d30a1e1e8435486c50bc24e144f38063166a06e459940a7814e016a044c2e10f720d14264405b8c0a03c402d8cc315e5016e59c805b146e0434587835d0f66273c078816f01122cdc90a91e109d20cec08a8b1f24aa53342108eb08113016c51b816f1672043458783d1139e03c4a698cc512ce2cbc58f85f901f202240ad80b70eea0bc40da83b507222c0c89e91630d120c62086c05b146e03c41b6825323de2bcc59b84e9242903ee9e480bf85e20242053c36701e101a6208805680b703c407d82cb01e20294098810d00d2284c0e6805a80d303c404c92a9021a04ac0e780fb058a09ec9ee80a500fa474c4ba8977139e2c3c58f80a715e6090c09194d129a61e8c2748b2f166617e407c870b0846473c0bb88d511b21fd444b88b100d2216440c811708ca135419880bf024200ec3e89200824703c40528b1f139e0264954810d025603ec9ee809f23a62cdc27e81230c0a04e2091c0f1014a2c7c07d813127ba41548e9923115b6143c0a4894b14450436086813101e2027c07d82c501fe0a1c04c92a9028a048c5044145a55203c408680ff0262027c07d82c5050e029408394531146415404c91d3161e2c7c59d8063077a07941e782fb1e1637ba086c0f101f60b14143810d14ce05120b0c6a9028f00a43634145826203ec07893dd014a41548e98605163e252c9a0410d81e204c4052810d0532284a086c0f102620b8c04f933301f60b140a290b301e20a1c0529055013e)) (q (ReplayFast.packedGroup 6 0xfc237846b0a1a03b409e814324120074a5e8077071650c419b834b09d201ca0a5d209003a52f4665844d058e18f41c594312565050e237812b01da0da41be91c5055504f600080eda0d611bc076927f01d104ae954906b025643fa01fc7bf007e1b4a097c1511851047645b91ef005227f2086c0df0715042e1888d5680d701ac27340fb80ba271a078c1a1028503ae03b80ee81c728d45958af127862ca206dcb0123ee2cb2064c04313f5005600a87dc810709241018d87044e056c5b0407780ee020c95483cd29fe032413a808d050e09e41d440c980ce020c03b83cd0872479c1908319029e45e41d44077879a019c041807718ba2fac172828701921ee47638a4b1411032604183cd00ee09d49548c5d17d60b94143827905060a1417181f51e26114c16b87b913cd01de1e6806701064aa43dc8321063226440af86e7064a0b94171807705060622063d17b0a8d01b60369248817327641748ac08107019c04183cd01e2019c1c04083910a0f34025804d00ce0c8203fc29b296901e67c4818300fe3a52003c0c707de11cc05680c7000e544c8f794e7014a0fbc3538473003a18141cb807d0d8e460c61483b509be10ec0418ba7017201e471483cf04aa327c94b40838042125c0858f77010501e603e8667076a2e9c05c81f30abe079c2cd8940800f1a9c06383ef003a1b1c8c192a908e6032406d81fd03f2186c2f2858b000e025c050899d035a125c03c400783fa375c0fc847300e20074302866723de0294051821d063a023c00390d121a604ba06dc0c9198a17ba064ccc518520fbc23980c9018e17ac79594e700e24aa424b8b9681931a9c2ef85d91baa341c21d88e2818f0fbc23d40b9970e4b2a041c1e7128101764d1824106ae017404188f50c12168c05c89dd0796018c2d589d70e9a2ba205cc6090b461c1c34a8fbf0b52274c03189d70386038a041c05d0e0e0d5c0b787b11016215449b9275065e2fb403e827b07ce26da02ec70706ae05bc3d882411396020c4ee80b90192202c42a8937018e04340ca93c9065e12149dd8bed00c6017401886dd0a9e194c0ee86fb240624bc23193a88193272c04189dd11ea24642748a12818f0d5c0b7880b10aa065409d83cd01f502e61ab816f106645bc1ee83b511ea04ec05c40838e0e0d5c120869527aa274c03181630106275c2d4883322de0ed447a80b990aa03ea041c35727aa018c12087070d2a274c0e185d9017216747f880830a222754507916e81731c1c1ab816f0f6209043ac89c90772480c43b91b113ca4d2c3a3887108c6202c300819481074f5403185d9038616747f8851113aa092c943876916fa2362033c7b9010900fe0a480190c0900ee23590b8806b133402d4015802a308c01a88ad009e00fc29e803a807f22b401a804f007e00ee932841925ea11ac2fc8cd91802316c01d8caa807f00d405c8ce100ce155466c8cdd19a600fc65a8083072e3002041c8ad006a22f46558673017233742fc872308b64274484817480cf019c66c8035115a33842fa85f719921b6ca928de3119232ac415846b0d6a38c462d40678d96158466486cb115a00d4600847107364304159864f031a310462d811d08fd00fe25a88e4806b00d464e80db19a6131c02d4035993a019c4568ce10106300401a8739188200fc063850506a2332443c858b213a41dc0a584d91955031e2308cd88107019c45680c7089e0acc07580c9007f02e46708cdd188232d401f85510105032615991b704fe006c26d850e818f019c67080c70a8a15446648c4101d6525a063c0b919ba22b403392a90086338439c8c41007e14140418cc9196a03248db4083827a43949d64067802a308a01dc88d0d69005645680db002a132c02d401580ce327401d80db018e3384473801502c2020c6188c45029a140c476408399c2036c01d8173193a031c4738067002a05840b38cd30076036c05c8ce10bee17cc3b284cd029a23b4475882b123622ec3eb8c4b0fb205e431c808282cf314c65c8c3d029a059c45d41618ab252fa00ac5550029019e64e81730076036c0638ce100ce32cca9288c9118620ac474814d197233444738c3d1176314a033cc9d02e600ec06d80c719c222f40b0806702f6061c8d488e7199215dc2ba818f044a1e842ce8cd11881061e45e8191030d05ee2fb92231e0e333c0bd8bfc832349ac3ce8334830f17e42fb850b167d019e2fc85f50bee17cc0338bdb0a162f2a033c8bd0bf217d40c380670322285452c4191917a142c0c340679992239c36d9525119220ac2bb8575043e1e7438c861719a2063c6188c3b007209bc8fa8067186e0a549ba8c32831f5494464882b1176316a0b0c8e7111e222c415909111d654940a68161199a22ec6688c3e830f49e447385f50be62e8c5b2888917ba285452e843d1956061c447888b105642448fa952518ad061e1ab820f04321e3c2fb806712ae383495b924c82f32ee42938bbe8107020c5da417381b612e402d40838bea17dc2f98bbd0a4e2f0201dc0c719c214f40bc803b2a521874a5f8ca0807714f406d80c719c2061c01d80158bf2327420e8cd1002a316c6208cb5010622ea01dc53d0aa2310409684cb0076100432c85f902e6183c0c79089196a162c2fe418f8a7a17e43ae8767191e07f418a85ed18b618548d18083196905ce29e86590bf2) (ReplayFast.packedGroup 6 0x24c03e8041144e024405c850d0f8a006c02d80ef0e82019401e409195861bd44db824327b623d449b8485155e0da4074408b8d664a7a020c01f1586003456286f5136e090c04984e9031a0d7401b8e890a1a02e4039805b270e1a545578791286204fc35994bc803f00340498041014e0ba41ad801f134608fc04582b91d120be428680b881170ba4020800d014e007c048870513aa3c3437a89a301165114031809701b20e84a1893e90f36021206cc53d012602ee28687c500b61d04151803c81230ba44d1823f06b6024c27494270d2a24f405c886b0a1a016c01e8e89080611a2045c2e9134608fc04b804106b60e2c09e8a2102de1c1c13d93a70572255a00fc04106b6029c006801f027a022c49c80b88117006c3aa8062803f01041ad82e9014e003429e8093003e02e428687c5003602ec02d8741007a018c4ea8403077a1c747498fc4803f01041ad82e9014e0034301824707421a54007c6ff13790036045801f001a0d6c020400d81163e64006809102fa007c1a5815d22a602e41ec828d1e1a4aa406c800f00c503664db815d035e01f4109805a803f0244045800d1f32024c27480d9158a043400f8062821b024c274801b02b201cc1b4832681b30034048817d01163e6402080a705d203644ea923321a243a44eb8511015a08347f6806281b30ba404984e9017602e4797806326c2058c08640bb8e0a024c286801b007a018c098868b28d102460458f0d001a024c274834d027a02ec0488041014e0ba44ea80d90172143400d803d00c604c434589f281b3091c3fc40918176022c09e834d1e1a00347cc809309d226dc5618ac5157a090c0bb80d900c6006c0ac80b90c1a4d8447a83b510aa4e6404840d9812613a4797939b017221c4286850b11a600f49e08ab881770d34045800d1f32024c274812100c60364562801f9e5e4e6c05c88730a1602ec44c805b1572007c55f40d98126029c17480d9273602e4439850b0176226402d89d1003e275a09ecaaf05d2271a090c09302b2092440b879f015a484c00c929e81b3024c27480a71e5e018c0ac82490279022e0068f99012613a458d8b1d1566272c3d5808b003605641248b19048a3cf430588f510aa03641a68aef02422c5409ed0110155048636f82a12511036612481591599022e4e58ab3163a00347cc809309d2018c09880d91632143428580bb00b600f45888b1701ba022c07c8731003d0366098806313962acc58e8b1b001a3e6404984e9237e23c446d80d900fa0ae415a808b0dbe00f458a85090f16016c58880e9003e2c5c91991e30a4e10b40c940d9812613a40318b1d02622c6c3d589cb156600347cc80d9007a1a2c233835508422bbc090817d069605746998aff05ee03a41a088fb1bf104869b486df0dfe4dc206cc509027900367cc8093012e0d6400680630262036458d8b1d1566272c51987ab010e04842868509163204f602d8b9f1621048655989cb010e2c6c3d5809309d200f434585cd216e2bbc58a812116324f3c1fc41218e3a142c9198905287e21b46c540d98262018c1ac809309d200dc4db89dd13463cbc9cd80b910e221cc286850b0f8a202c44c805b007a2744261801f13aa0cd44eb403780c60d6404982e9158a13c41de850d0a16016c1ff8e8922922ae2006c3591f32024c274800d007a3a240908ab3136e25a44b28ac3144e3c3401b8649017100de0e793b3241e4e740b5816d006e4bfc06c805a82430034744803d039e0d647cc809309d2010434580a70f5604844b6896b139628cc09e8649163218348ef920f04664e7447a816b02da1bcc01b889525fe11a406c838282431eac345809309d20ba44d1823f2162271c0b1864901724d84086c3b50772024417b89c8814f048458e404193b60ba458d400d8126143404b84e9029a1e6c0068ac1014e03a2006c093029a1b3c3cd8f9902c6016c284809701d2043400094311a56369c00686c129da31f44b182e30936176411082050e522994020414d812e021407440938daa284c8c18093029a00f4a6884f700b5053604992a902ce2f140a683ef29a205ce271833a829b00740a64167812653441ca833a829b1b5c3e287b90f361e74049805b145630a419d84f7072a4794271803d029a3ae2053c34b158a2acc79780631586289c053838a8127496ca6881491426024c04b80e9012e00041c593c515662b0c51384f11582029e90194311b95024e36a8a13012653440b340939852460c02d809300023afc33383aa8127534436b87a9029242cc35993c5156626dc5608ac51586090c2df860b11e624844918ab1137a53c41a68aaf18ea3cbc9c3866500c62aec053824902b2070402092a320de024c01e41678dae1ea455180ad24aa52d403e918300b61acc0b989b715722b040b380f90ada055c03141739d5a0cf41544167936e2ae45608ac501f215b42df881500c6145406b824924bd0586014836082b70a541c3809706f603a20a6ca09000d052e0ef8062828702dc0e487530c9a0b648ff412b99c60b2a04ac095198604aa09ec243047a28ca095c34b173a12ec5cd410b82a209f2076c0ef08d603b41a5812b0a1a13a4904813d076a4d6c0858079095d04f6274803f08d6143409580ed027a11bc2848143263a052c0a682c706ce024413d8303008218bc22880791bae0b742b88ad4829b))) (q (q (ReplayFast.packedGroup 6 0x19cc2278e1305e60cec1968df10f9e031472e40899f7a3f5c662846d00d643d419d810b07de1382035d22308da113c0248fe11f9e19cc8d086691d9e3f847098eaa80bf01c40354053803a19946588dab00a601360a98a1e805f037403140258006009401780438c0a2e6a017d2a90ef61ddc36286c319b5000e04780031ab201348608f97011e000c6ac805f1f4e3b04130804d005e3edc3318fa108de19fc0c094f513020582017c08f0006356402f8fa7005e0a54007402f9f723e5c760808900063564021802e81133ee47cb805f009a37940448c39130a113c34d8fa91a2e4d0202fc05f01170b14007405f811a3ee4026805f1f2e022c044805a8117000c6ac8047005f3b94017404d8daa000c6ac808f009a3794021808b1d820a6c079408b84ce003c0488f970116439c14a88c6809b01340898fae81230244532804d13c63eba048c0031ab2024c97880911f5e02ae662833a8127000c6ac8093014f029400740939f5e1a7c2758091809a3ebc0898de52a322992026c6d50d6602447cb808f23de1b5c92d89cb0f8a1ee44ec83ef009a277403180930b4610ac4198dab287a2722049cfb5238216a44eb409180b6022e2008faf0006356425384bf072e3792044cfb91bca000c6ac808f098a508c8608fae80bf000c5ec8d58805f05547d440039f6e017c2748003005e022403e8211011611844d9408b842203a478882610dd222dc7638967139a3bfc310849919860a1483582731e262d8c071400380be022c7d4802f1f7201f41088003117a3e5c0728a431bc9022e0178fb900fa017c108800308d60edc7cb4003805e3ee403e8fa108ee23840018de480bf1b54017c07d005e3ebc02f808b08f60244256805a812303a41f7815125ea0842045c02f1f5e017c6f2811100fa527c4e6405f80fa00bca4f8faf022a273423d8cc514ca00eea8c833a805f022c03e80e9052a00bc7cb846118ba379424c89cd077e142425994e71f5100c60768476805f022c0448f1100fa023c47392f5198a11ac29e86cf01d23e843028295287205441f9805f00b61a246d583ef0d4a0b3c7a28fa90dfe096c060802f1bca1b2c99780ef1cae073ca64803125fe117c01d402f805e043c4ec89a3153a276c4ee86530f85022e03e8210811309ec03e8a208077046c7af40038d66023c01d906d1f4214f43658cad00be395c7a2803104b629ac53280ef1f5202cc0e780031f6615547da94ff1f7612d43b28b3a810f04dc18e407380862782033d2c10c664b2a032c0a521f90136a1d89ca80831b5427486e912ce330c020805b121a00f2020c9a304860f5c1ec83b50da61ea436a84e90dd228fc763896719863cd478d8a2f147a309c83882f105f601045c389bf0c1623d442a832b04f60b947e582c7009a2faa020c4e90c8223d442a832b04f60ac201ecc97147900de85084ea80671554932401f80660f3a00ad0c10c66499423892cb074e1582007c00d29e6003c00a8ac5001a1f1c0428996802b003c00687c70eba482400a8e06801f003c00687c7002b0f040428bd0801f003405e81cf01de00340ad8aa3002a003c51f89a3146228f40db87b1003e28e407c944111ea24dc02d8bcd0ada0ed415c82b517a2039c9fc401fa3ca38042848421110e28d2007c015001a1f1c0078c11001a2a8c0c58097039e056c74491ef015613a413d805b003e037474e851d13b61a3c3d883f906be1a2c85b84212741007e68082b7055a33bc0008cea801f00540068aa3012e003c00f89d900ba05c44e3401f802a003c1af8087003e037c006401f801a2a8c04b8cef01ba016a007c00d1546062c04b815b13b62c245a2808701f203a40db83d3069650040074015a9e60032007c01517a9003600687b925521b4c36186c5001e2f1414787170111003e00687b90da61b1402d86c3012603ac00792a9069a019c00f850929da03a404b89f708e212043bb8b811f0d007e007800d00ce0d343dc86d300b603ac03b92a9007a007c4c08efd006e451c1498517002253a201bcefd247e02ac01b401f8f721b4c36180eb00ee018c00f923f011202ac38c867b006f4db41ff8dde803f263c11687790e9e1ddc70081df29da06c4240400f801a4aa424f400d801e00343df809305ce1b4a007c00d06ea025c1b580e8801b024c006853d003e00dc519800f163214343e2801b00b603bc3a0803d0806282c6fe400f803e00dc5198b1b001a2c7437a89cb156609142dd804100c61a4c57f800f069a0adc4de86ff0271003e9c38695001e2bba020c01f163a003401b8a3304922c6c0ab8041159a0d32020c9cb048a1bd4559809309d24e1c34a82f91da22bbc37f868b162a05f441c8661007900de00f8b1b001a2c7437a87ab13962acc04984e9031a08f41af80871f3a025c06c8b1516321fcc93085bb248a08cc34a920f03322bbc10b83b50d161e4409d8063102a00f454a80d715ae1acc5f5820900b643440b4830b05c5007e006853d01263c3400f89b715862b1412186f50082019404b8359144e00dc7ce8abd00e602ec05c4073958a024c2748603084e01cc55793e928620184a5e40658dea26dc1218065017210949ed8ab111ea23cc49b8921090a2abc4de86ff0f421a54a1883d900c6022c31540658a7a024c28687c50036016c07783ff0e824f4401e4041803e2b144db800d0a7a) (ReplayFast.packedGroup 6 0xb202bc63d08ad013e05381af06fa003a025c0ef00930254001404380021812020c46d00cd009e013809c807b073c14540238046112201bc2f70209005e01789da802705441f7400b89b2143c06885910c22183c005871a8023003c00892a90026005c4518103110626440a980372492522c04287b900a500de1658cb101c1005e009800f25520b8c1728285002e00f4165808506fe006407087b90f8a0fbc00a8053006d00f6954800f00260b8c1728285002e4924662803d170e3c4c12a8126807b0b9400782c10026330c613803d0c6e27aa01ec2e30022003c00982e525520a1400b82c11b5601dc0a8948a802f0df478582cb019e101a009c00f198604ec95480010cce01fc0468287050a00f432182bb002e0b8c166804102ba055c78580630262034c613804302862ffc5ad8b4d00262c22021c00f0f72260413c8cb105da031c4d0800322223252020d2a90c860aec034403d801e0234143866713fa005e44180170002000a00bcebf1986000402140138b920a9a008c165007a0d2c020800f008a012c00b8013002201241b38f0b1e2602143dc87c5019a14a476f8d23016e0a042f4404980ba00f2020c0df007b011402882108073066c03640358d4e1b1c3be86d6806713a427084ea802b00e410a8039006a005451f8b5713b6003c1a592a916b600cc1bb8b1b1e4a3da461381c106ce0004042875315f61e6c838816f24ba0bec54486a9165600745c3866513ea0b1a01cc035002a28fc5ab834b116e3b1c58d8b5b0072325c02d40398696003c7638b5b116e2c6c797806307be1b4c4ed82451ed2309c83882f105f60d9c0008afb02de2a245958b8700b60b1c2df827b24fa182a01ac015076a00ce5ab800f06960ddc9b08b1a802b003c1a5837706ce000404280cb0f5200541da8035006628f49b08a32806b2be49b08aee8067003c14a8a9110b62c64175806b27864b1441e4015801e02143dc800106ce0ddc00a82e505c609ec143868f00662be451e8b191c1a00e4039874710ae28b416a8f19101a0bf43b5897b165200743354033801e0d9c00a82e504f61a3c17180850f721e6c1bb80cb069600f401980d7145a00d400c801d09c6038c1b292d7273a03bc5178ff1277100d600786d500be1424517939d15e100ce007801505ca0b04143828504f60b8c04287b90f3600041b3837706964aa401c8a2f15de2bf40398f2f05aa309c0318f1305fa41c4104864d05f625f42d180570fa6105401a8032807b003c1b3801505ca09ec34782c1050e0a1417180850f721e6c000837706964aa4020803d00e64f0c16a8aef1e5e018c17e90710c9a0bec4be8049009e309c7898056809f0b9414387d30826374a024c00f01ae013c9ce866b02462bc2020c00f058209ec04287b906ce0ddc5198a2f1482010401c801915ba4c1c00e826a802b003c04287b90f360ddc1b3834b020e0224024801501f50226113827b05ba0ec47908073807a01cc57c8f15163101ce9e18aef15da0ee4901403d9ed62d6200ac00f010a1ee40008367058e01f4024801515fa06f452040158092003c00082c700fa040c115822101ea02143dc879b06ee032c1b38015007a4df40de88f715de1fd41de83b9022e018c57680d70f0100f63cd8f351e361e040399070802b01240078001058e01f41b3837706960a5400a8a8700d628cc01e804100322582035c1bd24062bba024c00f06ce2be40248a3c80d32e6c0014061a57e000a02ec37f001d0126007837700020b1c04287c50f720b94110822b009203245f540499632003c78c8a9080731c1c04287b90f8a1e6c1b3837d00020ddc1a58039163228f45ac89d90e8e38341dc8f1910ae21445838beb101a24d417e907105ca1daca13830705f60cfc1428b29169601a44be4039810a1ee43e2837d00020ddc1a5805d00723d845c88a8480730ddc1be80850f72017c02e87c501960d2c01c804900fa04a49dc405f8daa13a49e18a41008228ca024c0611add00e61be805d06ee02143e280cb0f720d2ca3b816300b6168c27d93c31482123c47a8855017e0caa01ac36706fe01dc01a8b1d16322bbc2138b1a806b0d9c1bf837d00ee0d2c954803500722be457e916f084a1bd447a8aed119a070417e94bd07620ebc3c0830705f60884172828505aa0a1c19f897d0c9a015c20082ef0aa500e611f80770e0e187c47a916f16b2253ca13813b126a080442895011c1900d611f807715f62d5c0b7883322de3da447a81c1101621540ca813b04020b9413d94bd28360ca2019c5a314762c4c57a8b4d047e00cc1e48b4a80672d345898a3b047e093454883b9160a462c09d814f02be0ce420f4015811200cc00a808912cd005600a8089185a143c7eb401581120054019c4710da90056035801502ba0054473832100660df45ca4033802a4b0447383210c6a024402492a900be069c02484db016a128c5038099038d0056996801501123f7c7f180351be100567f092c10c9e239c048808900d614f42ad80331cba0c8400a8093015e0a541608fe31be23b3c78b8fe51fba00e445d82570cea016c1fb86db11a24c044104093a582239c035855b00920c840488635034e067c6a9805f80be042200ac06b0ab602440198089002a26e497740918daa02260449054811f08241a9408980d611b46628fbd1fae02247678fe11f9e)) (q (ReplayFast.packedGroup 6 0x2eb400880130032006c361808b1e82029405e401ba5520044551801b00521b3c5d687a10026051c61491831b561a9c05e800725520064050809b198a262c2f78ef90bd62f4c01581c70a0e1be406a401b8052006403b8157003604940a38dab0df2143c35380230269007600780111f7a007401094e70131008605280190095007605e80138026113c008800720aa03da009c44f0022001c00c86cf1f7a4d0401480130a1e094c036861129ee0084003805b001e00649a0802f14160f640f28e750efe1b1c013809f0b6a287a009c05b089e029c7de850f00da36ca008c00700320044227812b0175004600c80e9005a199400c82cb11ce4bd40a886c71b56460c0099443025e010c02a8c5d0592001c954801108f21a1c3678db1059e1c7c0018289012a3b3400e40118032000c00c82cb25ea05448c1812f11ce3314a21804318ba016c20086b30022018c018906904420472018c18b14ae01647b6402d800e11dc05e402794ae3dc44e2402180360252008c0830129002600380f70179001e0088009003200b48c1800722f6009c2264007804200b461491830012331400392a9003214248b98bd124b642cc01880410066199c0458321008a00d405282552916110c01b90a1155a040201bd2a9038e137c6578586806b011404b859509c6451c0d091c91faa04ca019c021001200b40188509216645cc0a4800700322f443638057001e006405280a3131201a2018c0210a12014c23d402d80421ee460887b90012008400c917b0dae11bc510402780e22882004c021255211044c08021087600646628007004e004407785ef0a5200b41908c29003232c45e880091cd602dc01885410d820eb2004c995001237ca018ce6b016e28442a0402d8042331429485ef01de30a400392a90cce4bd436386a7005a01e42a08051017100b600c80091be62f447354011804200440038c5d005a00640244011800e006488f80110641009e0138163004e008421d801912a63314003815d00622f4419d8fd728da3c92018c021003200a423783811b560b2c028804c804f008421d801912a633140038033004e0f940d7817f135211bc03a80ef0bd6017c114808e804f00840198cc5000e009c07785eb0389009e00c8007004e199c1904027804e025c0108dab004e08ec237853d198a113c00c8295014600c462e92ef012a00ec5f1403180424aa4003802708de10ec0198d07179242cc11840278042099404e8035006211ac0138411143d00c60108007006208041714035800e008421d8033198a17ac01a846b144900d607780728067008422080192552149c019803504ca027436386a71f36089c17140358476158a019c1af23c611bc8594021800e006401080e929820114a5a83208043001c954808d0cfe01ec3f394f515b6041c3548981028e428406986a925520064363866707d231a2003c007003203a4a5a8021010a4aa485983811546022c07480710cfe3e3c8a34021810a284a003c0851426021401b802123de006400393a312a600d40528b9b0065009e8598026800f00dc8c18085000e00d40388066804300dc8c18085000e00d4038802100cf0b7c2264021803200d415f8085216600dc61480a3255200840138231050647bc50f82d3060209a41e74021806e006401a82bf010a30a400380a308da331403890b324b64aa403386e5004200ac4ef80868043008407f853917ee167a033cea7108641ac2a08090806f021400c91ef0112019c3f3803712a64344859910b00d1019e033808980fe00d601a808500320b2c47382a5017900d6042801908f6099401a90b305964bd402a809d004e287a01ac265010a0064510803509c645ea042c019011202b404282c90fce11ac66540858d9e11bc96589c10109022605686cf0182319c04440c180321b3c95487a10e3215bc4c081470d4e1aa406082cb062a317456d82e308d6331411382210b420fb46e08dd50685030638c92a91302051c354846f15b502b605680ba811b0234033c019058900de2b792a9003201eca7a8c67018247bc01b85252142047c1658145003d00de2b78c670032019c01b80c18d9e0222033c07b24920b2a01bd1ef0ade319c00c80670ade006401b8049079d02fe1b88eda817b003c05e801906fa0dfc36a896709d2005205ec0bd1986181464a8002817b22dc00c8b9d0346018c45b801904a61f1c36b84e912fe273406d8b288177006407440b9825a307489940b58cd23e9c04686d48107055c04140a79a12143c97886cf1595027600c8dab02a203a204ccdb300b5024e0ff81fb062d01ce19d808e80670064001401d998a17aa00cc019003a06ac0074019807e003c019807700a60df400c94d106760052029c66506c100ce0078053006605448e181aa80670064007803300a606aa019d0b300661f141678a5e8067003c1bb83ef00a62e14332805b238636ac10581e115b600cc0394053801e0ddc00c94d1003a0854029925b07de03bc332805b1b56024c04c817300e70d2c04780731cee16ca04cc4111df2287a039c08f1c220ed40394093842a00743328dab29a2014c1f780010bde14a4271833b01f902462548b3081130b3c0a3408580e2163a039c02f10dd00c6018847a80db03bc98e801b135901ae4d2878904262912033c14115b5017e104814a80bb141c190402d82ae) (q (ReplayFast.packedGroup 4 0x44274803f002b003c1be801480434aa4785401da55200e4010400d803a00347c3800a801b2e7402480a50019007602480270492055c012925f003606b40bf87e71c020072013c157009d00960ab89ff0df20b8a011d23f0039002e005804711f61dcc7e5400b80b60dcc05f8007068e001c94f94bd007e1b4c3dc87c70016025401283b517363ae405b400b800e0acc00880231bd6002c9a080bc804b006c05780070da61f1c3dc87a9007e4a7c03e809500d606140549249008e37e2011c8e7017d008602280f0803b143c008401b8f8a004e00386d28023001c36a400980223b1a003c007002202ac004400780220024274800709c21b5c3dc83ef08e5004605e800909d2001c07b905508b1002600780130012004428481cc8027004c008800707c5004e00486a7028d0026008800709c21b5c3dc83ef0011004600c8605003651b400e80130022022c05e800f23de029451f828300c1007600d8011000e02d4004c4730011006e008807f00521b3c0088019003a2eb43d0801b13fe03bc97781f726b607b406180810125006e00e80110026006ca7380bd005200641c0821d007e00846d58c290d9e2eb43d0822d00de001c95480a3198a000c04a8ef90bd62e1c0e380d50f264aa45cd90e907660172010c0190049006e00e80290d9e) (ReplayFast.packedGroup 3 0x3c0048001007e009400380050005002600480190595002600480a5002213a401f801b002a009401f800700d1002600d80090582008a002c00517350026002800a800f48e40094005801e0df400791d30012003c7c38285000a3df41718007003a0464190800d003d00260028008800f001405e800f1f0e0a1c16581af21fa055c18a86cb0162018c1f28757182e516c01e805a800b003c7c38285050e00fc0c6844f014a001c4d480650596055c18a86cb00420f943ab80b3000a3b1c05b4005801e0a546f88d6717fe005c0024025800e22da00cc01912ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31897 : (runProg 6 (evenMask 217) (s31897,get4 s31897 0) p31897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h72 h86 h87 h88 h90 h102 h108 h116 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u119 := (R u127 (R u120 (R u87 Z2841 87) 120) 127)
  have good : Claims4 f s31897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R Z7754 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z718,(R (R Z4872 u72 72) u102 102),Z718,Z718⟩,⟨Z1712,(R (R Z6011 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6998 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z148,Z3639,Z148,Z148⟩,⟨(R Z940 u23 23),(R (R Z5086 u22 22) u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1874,(R (R Z6476 u44 44) u108 108),Z1874,Z1874⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7151 u122 122),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u79 Z341 79),Z3767,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R (R Z5353 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2052,(R Z6728 u116 116),Z2052,Z2052⟩,⟨(R u63 Z3019 63),(R (R Z7291 u116 116) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4308 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1436 90),(R Z5717 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2300,Z6848,Z2300,Z2300⟩,⟨(R Z3224 u122 122),(R (R (R Z7624 u44 44) u108 108) u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7782 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4910,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u49 Z2511 49),(R Z7034 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z182,Z3665,Z182,Z182⟩,⟨(R u24 Z977 24),(R Z5164 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1920 u102 102),Z6555,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),(R Z7169 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3820,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5374 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2107,Z6752,Z2107,Z2107⟩,⟨Z3071,(R (R Z7357 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z602,(R Z4734 u72 72),Z602,Z602⟩,⟨Z1481,(R Z5760 u102 102),Z1481,Z1481⟩,⟨Z2347,(R (R (R Z6877 u44 44) u108 108) u122 122),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R (R (R Z7826 u44 44) u108 108) u122 122),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R (R Z4951 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R (R Z6151 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2532 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1004,(R (R Z5204 u22 22) u86 86),Z1004,Z1004⟩,⟨Z1938,(R Z6628 u122 122),Z1938,Z1938⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R Z7233 u44 44) u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,⟨(R Z1388 u95 95),(R (R Z5392 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2142,Z6791,Z2142,Z2142⟩,⟨(R u63 Z3127 63),(R Z7397 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4779 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),(R Z5807 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2363,Z6899,Z2363,Z2363⟩,⟨(R u127 Z3296 127),(R (R Z7686 u116 116) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R (R (R Z7848 u44 44) u108 108) u122 122),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5053,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,Z6220,Z1834,Z1834⟩,⟨(R u49 Z2550 49),Z7129,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3739,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z5288,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨(R Z2024 u119 119),(R (R (R Z6687 u44 44) u108 108) u122 122),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 Z2932 49),(R (R Z7267 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,⟨(R Z1415 u26 26),Z5606,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6831,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3188,(R Z7575 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z694,(R Z4828 u72 72),Z694,Z694⟩,⟨Z1629,Z5868,Z1629,Z1629⟩,⟨Z2390,Z6974,Z2390,Z2390⟩,⟨Z3333,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u1 Z8 1)⟩,⟨Z722,(R Z4879 u72 72),Z722,Z722⟩,⟨Z1735,(R Z6028 u122 122),Z1735,Z1735⟩,⟨(R Z2477 u44 44),(R (R Z7011 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z159,Z3645,Z159,Z159⟩,⟨Z951,Z5128,Z951,Z951⟩,⟨Z1891,Z6500,Z1891,Z1891⟩,⟨Z2661,Z7156,Z2661,Z2661⟩⟩,⟨⟨(R u24 Z356 24),Z3793,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1319 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u120 Z2062 120),Z6735,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 Z3035 63),(R Z7329 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4604 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1440,Z5728,Z1440,Z1440⟩,⟨Z2321,Z6854,Z2321,Z2321⟩,⟨(R u63 Z3232 63),(R (R Z7631 u116 116) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7798 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),Z4924,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1773,Z6088,Z1773,Z1773⟩,⟨(R u49 Z2518 49),(R Z7052 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3672,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z981 24),Z5183,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1926,Z6579,Z1926,Z1926⟩,⟨(R u113 Z2733 113),Z7178,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3843,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,(R (R Z5378 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2112,Z6757,Z2112,Z2112⟩,⟨(R Z3092 u44 44),(R (R Z7365 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z612,(R Z4745 u72 72),Z612,Z612⟩,⟨Z1493,(R Z5791 u102 102),Z1493,Z1493⟩,⟨Z2351,(R Z6883 u122 122),Z2351,Z2351⟩,⟨Z3264,(R (R Z7662 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R (R Z7831 u116 116) u122 122),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),Z4991,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1814,Z6163,Z1814,Z1814⟩,⟨(R u113 Z2537 113),Z7098,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5243,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1942,(R (R Z6655 u44 44) u108 108),Z1942,Z1942⟩,⟨(R u63 Z2820 63),Z7239,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3875,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1393 u95 95),(R (R Z5397 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2146,Z6812,Z2146,Z2146⟩,⟨(R u127 Z3151 127),Z7445,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),(R Z5813 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2367,Z6907,Z2367,Z2367⟩,⟨(R u127 Z3300 127),(R Z7696 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z113,Z3602,Z113,Z113⟩,⟨(R (R Z885 u22 22) u26 26),Z5069,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1844 u44 44),Z6280,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2577 113),Z7133,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3745,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1199 24),Z5297,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨(R u113 Z2956 113),Z7274,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4191 u22 22) u86 86),Z512,Z512⟩,⟨(R u90 Z1423 90),Z5649,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2211 u44 44),Z6835,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3196,Z7601,Z3196,Z3196⟩⟩,⟨⟨Z702,(R (R Z4850 u72 72) u102 102),Z702,Z702⟩,⟨(R Z1655 u95 95),Z5955,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2397,(R Z6979 u116 116),Z2397,Z2397⟩,⟨Z3353,(R Z7730 u116 116),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7764,(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R Z4889 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1753,Z6056,Z1753,Z1753⟩,⟨Z2495,Z7018,Z2495,Z2495⟩⟩,⟨⟨Z164,Z3652,Z164,Z164⟩,⟨(R u87 Z962 87),Z5138,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1896,(R (R Z6516 u44 44) u108 108),Z1896,Z1896⟩,⟨(R Z2670 u56 56),(R Z7160 u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z366,Z3799,Z366,Z366⟩,⟨(R u90 Z1326 90),(R (R Z5365 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z576,(R Z4620 u102 102),Z576,Z576⟩,⟨Z1453,Z5741,Z1453,Z1453⟩,⟨Z2329,(R (R Z6864 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z7643,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R (R (R Z7809 u44 44) u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4940 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1786,Z6103,Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3684,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z985,(R (R Z5196 u22 22) u86 86),Z985,Z985⟩,⟨Z1930,Z6588,Z1930,Z1930⟩,⟨(R Z2750 u119 119),(R Z7185 u116 116),(R Z2750 u119 119),(R Z2750 u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1367,Z1367⟩,⟨Z2122,Z6762,Z2122,Z2122⟩,⟨(R Z3097 u44 44),(R Z7380 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4757 u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1497 u95 95),(R Z5796 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2355,Z6889,Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R Z7670 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R (R Z7836 u44 44) u108 108) u122 122),(R u65 Z69 65)⟩,⟨(R u79 Z791 79),Z5011,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1819,Z6196,Z1819,Z1819⟩,⟨(R u49 Z2542 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3718,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),Z5263,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,Z6667,Z1977,Z1977⟩,⟨(R u120 (R (R Z2906 u116 116) u119 119) 120),Z7249,(R u120 (R (R Z2906 u116 116) u119 119) 120),(R u120 (R (R Z2906 u116 116) u119 119) 120)⟩⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨Z1401,(R (R Z5404 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2156,(R Z6817 u122 122),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R (R (R Z4791 u22 22) u72 72) u86 86),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5839,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,Z6915,Z2375,Z2375⟩,⟨Z3321,Z7701,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5077 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1857,Z6412,Z1857,Z1857⟩,⟨(R u49 Z2596 49),Z7139,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3758,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5342 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2035,Z6720,Z2035,Z2035⟩,⟨Z2971,(R Z7282 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4274 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1428,(R Z5663 u102 102),Z1428,Z1428⟩,⟨Z2230,Z6840,Z2230,Z2230⟩,⟨Z3201,(R Z7611 u122 122),Z3201,Z3201⟩⟩,⟨⟨Z708,(R Z4855 u72 72),Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5985,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R (R Z6987 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3380,(R Z7738 u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z7768 u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z737 15),(R Z4899 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1760 u102 102),Z6067,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2504,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2504,Z2504⟩⟩,⟨⟨Z175,Z3658,Z175,Z175⟩,⟨Z973,Z5156,Z973,Z973⟩,⟨Z1913,Z6544,Z1913,Z1913⟩,⟨(R u49 Z2701 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5369 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2089,Z6746,Z2089,Z2089⟩,⟨(R u127 Z3061 127),(R Z7350 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4672,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R Z5754 u102 102),Z1471,Z1471⟩,⟨Z2342,(R Z6873 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3247 63),Z7648,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R (R Z7818 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R (R Z4944 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,Z6132,Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z7073,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3692,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z989 24),(R (R Z5200 u22 22) u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1934,Z6615,Z1934,Z1934⟩,⟨(R (R Z2775 u22 22) u56 56),Z7220,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1376,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1376,Z1376⟩,⟨Z2134,Z6783,Z2134,Z2134⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7390 u44 44) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4771 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z5801 u102 102),Z1504,Z1504⟩,⟨Z2359,Z6893,Z2359,Z2359⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7680 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R (R Z7844 u44 44) u108 108),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),Z5031,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1825,Z6212,Z1825,Z1825⟩,⟨(R u49 Z2546 49),Z7114,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z251,Z3724,Z251,Z251⟩,⟨Z1069,(R Z5268 u102 102),Z1069,Z1069⟩,⟨Z2004,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2004,Z2004⟩,⟨Z2912,(R Z7254 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z498,Z3885,Z498,Z498⟩,⟨Z1411,(R (R Z5414 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2171,(R (R Z6824 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3166 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R (R (R Z4795 u22 22) u72 72) u86 86),Z688,Z688⟩,⟨(R u24 Z1617 24),Z5849,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2381,(R (R Z6966 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3325,Z7714,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z913 u86 86),(R (R Z5081 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6456,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2610 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2043,Z6724,Z2043,Z2043⟩,⟨(R Z2989 u26 26),(R (R (R Z7286 u44 44) u108 108) u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1432 90),Z5701,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2238 u108 108),Z6844,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3212,(R Z7615 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z713,(R Z4866 u72 72),Z713,Z713⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5999,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6993,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z7745 u116 116),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7755,(R u1 Z4 1)⟩,⟨Z719,(R (R Z4874 u72 72) u102 102),Z719,Z719⟩,⟨Z1723,(R (R Z6012 u44 44) u108 108),Z1723,Z1723⟩,⟨Z2454,Z6999,Z2454,Z2454⟩⟩,⟨⟨Z150,Z3641,Z150,Z150⟩,⟨(R u87 Z948 87),(R (R Z5087 u22 22) u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1875,Z6480,Z1875,Z1875⟩,⟨Z2655,(R (R Z7153 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3771,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u90 Z1315 90),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2053 u56 56),Z6729,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z3023 63),Z7305,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1437,(R Z5718 u102 102),Z1437,Z1437⟩,⟨Z2313,Z6849,Z2313,Z2313⟩,⟨(R Z3225 u122 122),(R (R Z7625 u44 44) u108 108),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7787 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4919,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,(R (R Z6083 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u49 Z2514 49),(R (R Z7048 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z183,Z3666,Z183,Z183⟩,⟨Z978,Z5173,Z978,Z978⟩,⟨(R Z1922 u102 102),Z6556,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z7170 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3823,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5375 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2108,Z6754,Z2108,Z2108⟩,⟨Z3073,(R Z7359 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z603,(R (R (R Z4735 u22 22) u72 72) u86 86),Z603,Z603⟩,⟨Z1482,Z5779,Z1482,Z1482⟩,⟨Z2348,Z6879,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7656,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7827 u116 116),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4980,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R (R Z6152 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u113 Z2534 113),Z7078,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1010,(R (R Z5206 u22 22) u86 86),Z1010,Z1010⟩,⟨Z1939,(R (R Z6635 u44 44) u108 108),Z1939,Z1939⟩,⟨(R u120 Z2781 120),Z7234,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z482 u26 26),Z3868,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1389 u95 95),(R (R Z5393 u22 22) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2143,Z6807,Z2143,Z2143⟩,⟨(R u63 Z3128 63),(R (R Z7418 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4780 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5809 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2364,(R Z6900 u122 122),Z2364,Z2364⟩,⟨(R u127 Z3297 127),Z7690,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R (R Z7850 u116 116) u122 122),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5057 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1837,(R Z6223 u116 116),Z1837,Z1837⟩,⟨(R u49 Z2551 49),Z7130,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3741,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z5293,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨(R Z2027 u119 119),(R (R (R Z6688 u44 44) u108 108) u122 122),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2952 113),(R Z7269 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4176,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1418 u26 26),Z5636,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6832,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3190,(R (R Z7583 u44 44) u108 108),Z3190,Z3190⟩⟩,⟨⟨Z695,(R Z4831 u72 72),Z695,Z695⟩,⟨Z1645,Z5871,Z1645,Z1645⟩,⟨Z2393,Z6975,Z2393,Z2393⟩,⟨Z3341,(R (R Z7725 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R (R Z7761 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z723,(R Z4881 u72 72),Z723,Z723⟩,⟨Z1736,Z6035,Z1736,Z1736⟩,⟨Z2478,Z7012,Z2478,Z2478⟩⟩,⟨⟨Z160,Z3647,Z160,Z160⟩,⟨Z952,Z5134,Z952,Z952⟩,⟨Z1892,Z6504,Z1892,Z1892⟩,⟨Z2667,(R Z7157 u122 122),Z2667,Z2667⟩⟩,⟨⟨(R u24 Z359 24),Z3794,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1320 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u120 Z2064 120),Z6736,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u63 Z3037 63),(R Z7331 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,(R Z4608 u102 102),Z562,Z562⟩,⟨Z1445,Z5730,Z1445,Z1445⟩,⟨Z2326,(R (R Z6858 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7799,(R u65 Z34 65)⟩,⟨(R u79 Z751 79),Z4926,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1774,(R Z6091 u116 116),Z1774,Z1774⟩,⟨(R u49 Z2520 49),Z7056,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3680,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z982 24),Z5189,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1927,(R (R Z6583 u44 44) u108 108),Z1927,Z1927⟩,⟨(R u113 Z2743 113),Z7180,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,(R (R Z5380 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2113,(R (R Z6759 u44 44) u108 108),Z2113,Z2113⟩,⟨(R Z3094 u44 44),(R Z7374 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4747 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1494 u95 95),(R Z5792 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2352,Z6884,Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z7663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R (R Z7833 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),Z5001,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,Z6175,Z1815,Z1815⟩,⟨(R u113 Z2538 113),Z7099,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5245,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1943,(R (R Z6656 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u63 Z2823 63),Z7240,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z486,Z3876,Z486,Z486⟩,⟨Z1394,(R (R Z5399 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2153,(R (R Z6813 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,Z5823,Z1542,Z1542⟩,⟨Z2368,Z6909,Z2368,Z2368⟩,⟨Z3317,Z7697,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z5071,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1845,Z6308,Z1845,Z1845⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z7134 u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3746,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R u24 (R (R Z1204 u22 22) u23 23) 24) u56 56),Z5309,(R (R u24 (R (R Z1204 u22 22) u23 23) 24) u56 56),(R (R u24 (R (R Z1204 u22 22) u23 23) 24) u56 56)⟩,⟨Z2031,Z6714,Z2031,Z2031⟩,⟨(R u113 Z2958 113),(R Z7275 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4269 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1424 90),Z5653,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2212 u44 44),Z6837,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z7604 u122 122),Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4851 u72 72),Z704,Z704⟩,⟨(R (R Z1656 u88 88) u95 95),Z5960,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R Z2398 u102 102),Z6980,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,(R (R Z7731 u116 116) u122 122),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R Z7765 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R Z4890 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1754,Z6059,Z1754,Z1754⟩,⟨(R Z2501 u108 108),(R Z7019 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z165,Z3653,Z165,Z165⟩,⟨Z967,Z5144,Z967,Z967⟩,⟨Z1897,(R Z6532 u122 122),Z1897,Z1897⟩,⟨Z2671,(R Z7162 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R u24 Z369 24),Z3800,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1328 90),(R (R Z5366 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2084,Z6740,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z7341,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨Z1454,Z5748,Z1454,Z1454⟩,⟨Z2330,(R Z6866 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3239 63),Z7644,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R (R Z7810 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z758,(R (R Z4941 u22 22) u86 86),Z758,Z758⟩,⟨Z1787,Z6107,Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R Z7067 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z194,Z3689,Z194,Z194⟩,⟨Z986,(R (R Z5197 u22 22) u86 86),Z986,Z986⟩,⟨Z1931,Z6607,Z1931,Z1931⟩,⟨Z2753,(R (R Z7197 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1369,Z1369⟩,⟨Z2130,(R (R Z6774 u44 44) u108 108),Z2130,Z2130⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7382 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4761 u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1499 u95 95),(R Z5797 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2356,Z6890,Z2356,Z2356⟩,⟨(R u63 Z3271 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R Z7839 u122 122),(R u65 Z70 65)⟩,⟨(R u79 Z794 79),(R Z5022 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1821,Z6203,Z1821,Z1821⟩,⟨(R u49 Z2543 49),(R Z7104 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1063 87),Z5264,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1978,(R (R Z6675 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u120 (R (R (R Z2907 u88 88) u116 116) u119 119) 120),Z7251,(R u120 (R (R (R Z2907 u88 88) u116 116) u119 119) 120),(R u120 (R (R (R Z2907 u88 88) u116 116) u119 119) 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3881,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1402,(R (R Z5408 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2157 u44 44),Z6819,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3163 127),Z7470,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,(R (R (R Z4792 u22 22) u72 72) u86 86),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5843,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,(R (R Z6927 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3322,(R (R Z7707 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z904 90),(R (R Z5078 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6431 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2597 49),(R (R Z7140 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3759,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2037,Z6721,Z2037,Z2037⟩,⟨Z2976,(R (R Z7283 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4276 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1429,Z5671,Z1429,Z1429⟩,⟨Z2235,Z6841,Z2235,Z2235⟩,⟨Z3202,Z7612,Z3202,Z3202⟩⟩,⟨⟨Z709,(R Z4857 u72 72),Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5987,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6988,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3392,Z7741,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7771 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R (R Z4905 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z6071,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2505 u108 108),(R (R Z7029 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z176,Z3660,Z176,Z176⟩,⟨Z974,(R Z5158 u102 102),Z974,Z974⟩,⟨Z1917,(R (R Z6549 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u49 Z2706 49),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5371 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2090,(R Z6747 u122 122),Z2090,Z2090⟩,⟨(R u127 Z3062 127),(R Z7352 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,Z4678,Z593,Z593⟩,⟨Z1473,(R Z5755 u102 102),Z1473,Z1473⟩,⟨Z2343,(R (R Z6874 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7649 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R (R Z7823 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R (R Z4945 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z6135,Z1796,Z1796⟩,⟨(R u113 Z2529 113),Z7074,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3694,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z990,(R (R Z5201 u22 22) u86 86),Z990,Z990⟩,⟨Z1935,Z6616,Z1935,Z1935⟩,⟨(R (R Z2776 u22 22) u56 56),(R (R Z7222 u44 44) u108 108),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1381,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2135,Z6785,Z2135,Z2135⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7391 u44 44) u108 108) u122 122),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4773 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5802 u102 102),Z1510,Z1510⟩,⟨Z2360,Z6894,Z2360,Z2360⟩,⟨(R u127 Z3293 127),(R (R (R Z7681 u44 44) u108 108) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R (R (R Z7845 u44 44) u108 108) u122 122),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5040,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R (R Z6215 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u49 Z2547 49),Z7121,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z256,Z3733,Z256,Z256⟩,⟨(R Z1074 u86 86),(R Z5277 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2007,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2007,Z2007⟩,⟨(R u49 Z2920 49),Z7255,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4028 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1412,(R (R Z5417 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2180,(R Z6826 u116 116),Z2180,Z2180⟩,⟨Z3175,(R (R (R Z7482 u44 44) u108 108) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z689,(R (R (R Z4797 u22 22) u72 72) u86 86),Z689,Z689⟩,⟨(R u24 Z1621 24),Z5853,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2384,Z6971,Z2384,Z2384⟩,⟨Z3326,(R Z7715 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z917,(R (R Z5082 u22 22) u86 86),Z917,Z917⟩,⟨(R (R Z1870 u108 108) u116 116),Z6464,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2634 113),Z7148,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1267 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2045,Z6725,Z2045,Z2045⟩,⟨(R Z2990 u26 26),(R Z7287 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4298 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1433 90),Z5704,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2240 u108 108),(R Z6845 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3217,(R (R Z7618 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z715,(R (R Z4868 u72 72) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6003,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6994,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3412,(R (R Z7749 u44 44) u108 108),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7758 u122 122),(R u1 Z5 1)⟩,⟨Z720,(R Z4876 u72 72),Z720,Z720⟩,⟨Z1733,Z6015,Z1733,Z1733⟩,⟨(R Z2475 u44 44),(R (R Z7004 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z152,Z3642,Z152,Z152⟩,⟨(R u87 Z949 87),Z5116,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1879,(R Z6492 u122 122),Z1879,Z1879⟩,⟨Z2656,Z7154,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1316 90),(R (R Z5356 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2054 u56 56),Z6731,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 Z3024 63),(R Z7306 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4598 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,(R Z5720 u102 102),Z1438,Z1438⟩,⟨Z2318,(R (R Z6851 u44 44) u108 108),Z2318,Z2318⟩,⟨(R Z3226 u122 122),(R (R (R Z7626 u44 44) u108 108) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4920,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1771,(R (R Z6084 u44 44) u108 108),Z1771,Z1771⟩,⟨(R u49 Z2515 49),Z7049,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z187,Z3668,Z187,Z187⟩,⟨Z979,Z5174,Z979,Z979⟩,⟨Z1923,(R Z6568 u122 122),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R (R Z7171 u116 116) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5376 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2109,Z6755,Z2109,Z2109⟩,⟨Z3082,Z7360,Z3082,Z3082⟩⟩,⟨⟨Z605,(R Z4738 u72 72),Z605,Z605⟩,⟨Z1490,(R Z5789 u102 102),Z1490,Z1490⟩,⟨Z2349,(R Z6880 u122 122),Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z7657 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R Z7829 u122 122),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4987,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,Z6155,Z1812,Z1812⟩,⟨(R u113 Z2535 113),(R Z7079 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5207 u22 22) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1940,(R (R Z6636 u44 44) u108 108),Z1940,Z1940⟩,⟨(R u120 Z2790 120),(R Z7235 u116 116),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3873,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1390 u95 95),(R (R Z5395 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,⟨(R u63 Z3136 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4782 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R Z5810 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2365,Z6901,Z2365,Z2365⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7692 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R (R Z7852 u116 116) u122 122),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5066,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1840 u44 44),(R Z6232 u122 122),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2573 113),Z7131,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3742,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z5294,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨(R Z2028 u119 119),Z6695,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2953 113),Z7270,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4189 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1421 90),Z5643,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6833,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3194,(R (R Z7592 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z696,(R Z4836 u72 72),Z696,Z696⟩,⟨(R (R Z1653 u88 88) u95 95),Z5886,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R Z2395 u102 102),(R (R Z6977 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3345,(R (R (R Z7726 u44 44) u108 108) u122 122),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R (R (R Z7762 u44 44) u108 108) u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R Z4883 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1737,Z6043,Z1737,Z1737⟩,⟨(R Z2479 u44 44),Z7014,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z161,Z3649,Z161,Z161⟩,⟨(R u87 Z960 87),Z5136,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1893,Z6512,Z1893,Z1893⟩,⟨(R Z2668 u56 56),(R (R Z7158 u44 44) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z360,Z3795,Z360,Z360⟩,⟨(R u90 Z1322 90),(R (R Z5363 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u120 Z2073 120),Z6737,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3045 127),Z7333,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,(R Z4616 u102 102),Z565,Z565⟩,⟨Z1447,Z5734,Z1447,Z1447⟩,⟨Z2327,(R Z6860 u116 116),Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z7639,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7803 u44 44) u108 108),Z35⟩,⟨(R u79 Z753 79),Z4935,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1775,Z6095,Z1775,Z1775⟩,⟨(R u49 Z2521 49),Z7058,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z191,Z3682,Z191,Z191⟩,⟨(R u24 Z983 24),Z5192,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1928,(R (R Z6584 u44 44) u108 108),Z1928,Z1928⟩,⟨(R u113 Z2744 113),Z7181,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R Z5381 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2115,Z6760,Z2115,Z2115⟩,⟨(R Z3095 u44 44),(R Z7376 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4749 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1495 u95 95),(R Z5794 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2353,Z6886,Z2353,Z2353⟩,⟨(R u63 Z3267 63),Z7665,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R u79 Z788 79),Z5008,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z6184,Z1817,Z1817⟩,⟨(R u113 Z2540 113),Z7100,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,Z5260,Z1023,Z1023⟩,⟨Z1944,Z6659,Z1944,Z1944⟩,⟨(R (R Z2829 u23 23) u56 56),Z7241,(R (R Z2829 u23 23) u56 56),(R (R Z2829 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z488 90),Z3878,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1399,(R (R Z5401 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2154,Z6814,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z7450 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1545 90),Z5824,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2369,(R (R Z6912 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3318,Z7699,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z887 u22 22),(R (R Z5075 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1848,Z6312,Z1848,Z1848⟩,⟨Z2594,Z7135,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3749,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R u24 (R (R Z1205 u22 22) u23 23) 24) u56 56),(R (R Z5340 u22 22) u86 86),(R (R u24 (R (R Z1205 u22 22) u23 23) 24) u56 56),(R (R u24 (R (R Z1205 u22 22) u23 23) 24) u56 56)⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,⟨Z2966,(R (R Z7278 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4271 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1425,Z5659,Z1425,Z1425⟩,⟨(R Z2214 u44 44),(R Z6838 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,(R (R Z7607 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4852 u72 72),Z706,Z706⟩,⟨(R (R Z1657 u88 88) u95 95),Z5963,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R Z2399 u102 102),Z6982,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3375,Z7734,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7766 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z734 15),(R Z4892 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1758,Z6060,Z1758,Z1758⟩,⟨(R Z2502 u108 108),(R (R Z7022 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z166,Z3654,Z166,Z166⟩,⟨Z970,Z5146,Z970,Z970⟩,⟨Z1911,Z6535,Z1911,Z1911⟩,⟨(R Z2673 u56 56),(R (R Z7163 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u24 Z372 24),Z3810,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1331 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2086,(R (R Z6743 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u127 Z3056 127),(R Z7342 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4656,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1469,Z5749,Z1469,Z1469⟩,⟨Z2338,(R (R Z6869 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z7645,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R (R Z7811 u44 44) u108 108) u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R Z4942 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,Z6111,Z1788,Z1788⟩,⟨(R u113 Z2526 113),Z7069,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z987 24),(R (R Z5198 u22 22) u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1932,(R (R Z6611 u44 44) u108 108),Z1932,Z1932⟩,⟨Z2761,Z7218,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1371,Z1371⟩,⟨Z2131,(R Z6776 u116 116),Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7387 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z618,(R Z4762 u72 72),Z618,Z618⟩,⟨Z1500,(R Z5798 u102 102),Z1500,Z1500⟩,⟨Z2357,Z6891,Z2357,Z2357⟩,⟨(R u63 Z3274 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7841 u116 116) u122 122),(R u65 Z71 65)⟩,⟨(R Z810 u72 72),(R Z5024 u102 102),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1822,Z6204,Z1822,Z1822⟩,⟨(R u49 Z2544 49),Z7107,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,Z3721,Z244,Z244⟩,⟨(R u87 Z1064 87),Z5266,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1999,(R (R Z6676 u44 44) u108 108),Z1999,Z1999⟩,⟨(R u120 (R (R (R Z2908 u88 88) u116 116) u119 119) 120),(R (R Z7252 u44 44) u108 108),(R u120 (R (R (R Z2908 u88 88) u116 116) u119 119) 120),(R u120 (R (R (R Z2908 u88 88) u116 116) u119 119) 120)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1403,(R (R Z5411 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2167,Z6820,Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R (R Z7474 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z683,(R (R (R Z4793 u22 22) u72 72) u86 86),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5845,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,(R Z6929 u116 116),Z2378,Z2378⟩,⟨Z3323,(R Z7711 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z905 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1866 u108 108),(R (R Z6432 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2598 49),Z7143,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R Z1260 u26 26),(R (R Z5345 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2039,Z6722,Z2039,Z2039⟩,⟨Z2977,(R (R (R Z7284 u44 44) u108 108) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1430,(R Z5679 u102 102),Z1430,Z1430⟩,⟨(R Z2236 u108 108),Z6842,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3203,(R (R Z7613 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z710,(R Z4861 u72 72),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z7743 u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z7777 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4908,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1762,Z6076,Z1762,Z1762⟩,⟨(R u49 Z2509 49),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z177,Z3661,Z177,Z177⟩,⟨(R u24 Z975 24),(R Z5160 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),(R (R Z6551 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7167 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5372 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2093,Z6748,Z2093,Z2093⟩,⟨(R u127 Z3063 127),Z7355,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z594,Z4692,Z594,Z594⟩,⟨Z1478,(R Z5756 u102 102),Z1478,Z1478⟩,⟨Z2344,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3249 127),Z7650,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R (R (R Z7824 u44 44) u108 108) u116 116),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R (R Z4948 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z6139,Z1797,Z1797⟩,⟨(R u113 Z2530 113),Z7075,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3696,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z998,(R (R Z5202 u22 22) u86 86),Z998,Z998⟩,⟨Z1936,(R Z6619 u116 116),Z1936,Z1936⟩,⟨(R (R Z2777 u22 22) u56 56),Z7229,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,⟨Z1382,(R (R Z5390 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2136,(R (R Z6788 u44 44) u108 108),Z2136,Z2136⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7395 u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4775 u72 72) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R Z5803 u102 102),Z1516,Z1516⟩,⟨Z2361,(R (R Z6896 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3294 127),(R Z7682 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5047,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,(R (R Z6216 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u49 Z2548 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z262,Z3735,Z262,Z262⟩,⟨(R u87 Z1167 87),(R Z5280 u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2010,(R (R Z6683 u44 44) u108 108),Z2010,Z2010⟩,⟨(R u49 Z2921 49),(R Z7256 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4126 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R (R Z2183 u108 108) u122 122),Z6829,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3177,(R Z7486 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z690,(R (R (R Z4798 u22 22) u72 72) u86 86),Z690,Z690⟩,⟨(R u24 Z1623 24),Z5864,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2386,Z6972,Z2386,Z2386⟩,⟨Z3327,(R (R Z7718 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z937,(R (R Z5083 u22 22) u86 86),Z937,Z937⟩,⟨Z1871,(R (R Z6473 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z7149 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1268 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2048,(R (R Z6726 u44 44) u108 108),Z2048,Z2048⟩,⟨(R Z2991 u26 26),(R Z7289 u122 122),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4300 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1434 90),Z5707,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2241,Z6846,Z2241,Z2241⟩,⟨Z3218,(R Z7620 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z716,(R (R Z4870 u72 72) u102 102),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6007,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,Z7750,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,(R (R Z7759 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z721,(R Z4877 u72 72),Z721,Z721⟩,⟨Z1734,Z6023,Z1734,Z1734⟩,⟨(R Z2476 u44 44),Z7009,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z158,Z3644,Z158,Z158⟩,⟨(R u87 Z950 87),Z5125,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1880,Z6496,Z1880,Z1880⟩,⟨Z2657,(R Z7155 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3774,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u90 Z1317 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2055 u56 56),Z6733,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 Z3025 63),(R (R Z7327 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4600 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1439,(R Z5721 u102 102),Z1439,Z1439⟩,⟨Z2319,(R Z6853 u116 116),Z2319,Z2319⟩,⟨(R Z3229 u122 122),(R Z7630 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R (R (R Z7790 u44 44) u108 108) u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R (R Z4921 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1772,Z6087,Z1772,Z1772⟩,⟨(R u49 Z2517 49),Z7051,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3670,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z980,Z5177,Z980,Z980⟩,⟨Z1925,Z6571,Z1925,Z1925⟩,⟨(R u113 Z2732 113),(R Z7172 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5377 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2110,Z6756,Z2110,Z2110⟩,⟨Z3086,(R Z7361 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z608,(R Z4740 u72 72),Z608,Z608⟩,⟨Z1491,(R Z5790 u102 102),Z1491,Z1491⟩,⟨Z2350,(R Z6881 u116 116),Z2350,Z2350⟩,⟨(R u127 (R (R Z3263 u95 95) u119 119) 127),Z7660,(R u127 (R (R Z3263 u95 95) u119 119) 127),(R u127 (R (R Z3263 u95 95) u119 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R Z7830 u116 116),(R u65 Z64 65)⟩,⟨(R u15 Z768 15),Z4989,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1813,(R Z6159 u116 116),Z1813,Z1813⟩,⟨(R u113 Z2536 113),Z7097,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5236,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1941,(R Z6643 u116 116),Z1941,Z1941⟩,⟨(R (R Z2804 u86 86) u102 102),Z7238,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3874,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1392 u95 95),(R (R Z5396 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2145,Z6810,Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),(R Z5812 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2366,Z6906,Z2366,Z2366⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7695,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z864,Z5068,Z864,Z864⟩,⟨(R Z1843 u44 44),(R (R Z6276 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2574 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3743,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z5296,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z2029 u119 119),(R Z6700 u122 122),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2955 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z507,(R (R Z4190 u22 22) u86 86),Z507,Z507⟩,⟨(R u90 Z1422 90),Z5648,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2189,(R (R Z6834 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3195,(R (R Z7600 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4849 u72 72),Z697,Z697⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z5934 u44 44) u108 108),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R Z2396 u102 102),Z6978,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3352,Z7728,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7763 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z730 15),(R Z4884 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1752,Z6051,Z1752,Z1752⟩,⟨Z2494,(R (R Z7017 u44 44) u108 108),Z2494,Z2494⟩⟩,⟨⟨Z163,Z3651,Z163,Z163⟩,⟨(R u87 Z961 87),Z5137,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1894,(R (R Z6515 u44 44) u108 108),Z1894,Z1894⟩,⟨(R Z2669 u56 56),Z7159,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u24 Z365 24),Z3797,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1325 90),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6738,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3049 127),Z7336,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,(R Z4619 u102 102),Z567,Z567⟩,⟨Z1452,Z5736,Z1452,Z1452⟩,⟨Z2328,Z6861,Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R Z7640 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R (R Z7808 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R (R Z4939 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,(R Z6100 u122 122),Z1785,Z1785⟩,⟨(R u49 Z2522 49),Z7062,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3683,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z984,(R (R Z5195 u22 22) u86 86),Z984,Z984⟩,⟨Z1929,Z6587,Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R (R Z7183 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1366,Z1366⟩,⟨Z2116,(R Z6761 u116 116),Z2116,Z2116⟩,⟨(R Z3096 u44 44),(R (R Z7378 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1496 u95 95),(R Z5795 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2354,Z6888,Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R (R Z7668 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,(R (R Z7835 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u79 Z790 79),Z5010,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1818,Z6191,Z1818,Z1818⟩,⟨Z2541,Z7101,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z5261,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z1950,(R Z6663 u116 116),Z1950,Z1950⟩,⟨(R u120 Z2899 120),(R (R Z7243 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u90 Z491 90),Z3879,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,(R (R Z5402 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2155,Z6816,Z2155,Z2155⟩,⟨(R u127 Z3154 127),Z7459,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z671,Z671⟩,⟨(R Z1550 u86 86),Z5833,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2370,(R Z6914 u116 116),Z2370,Z2370⟩,⟨Z3320,(R (R Z7700 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z888 u26 26),(R (R Z5076 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1851,(R (R Z6332 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u49 Z2595 49),(R Z7136 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3756,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R Z5341 u22 22) u86 86),(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56)⟩,⟨Z2034,Z6719,Z2034,Z2034⟩,⟨Z2968,Z7279,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4272 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨Z2229,Z6839,Z2229,Z2229⟩,⟨Z3200,Z7608,Z3200,Z3200⟩⟩,⟨⟨Z707,(R Z4853 u72 72),Z707,Z707⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R Z2400 u102 102),Z6985,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3378,(R (R Z7736 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R Z7767 u116 116) u122 122),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R Z4893 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1759 u102 102),Z6064,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2503 u108 108),(R (R Z7027 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z167,Z3656,Z167,Z167⟩,⟨(R u24 Z971 24),(R Z5148 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1912,Z6543,Z1912,Z1912⟩,⟨Z2700,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z375,Z3811,Z375,Z375⟩,⟨(R u90 Z1335 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2087,Z6744,Z2087,Z2087⟩,⟨(R u127 Z3057 127),(R (R Z7348 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4660,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨Z2339,Z6872,Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7815 u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,Z6123,Z1789,Z1789⟩,⟨(R u113 Z2527 113),Z7072,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z988 24),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1933,(R (R Z6612 u44 44) u108 108),Z1933,Z1933⟩,⟨(R Z2774 u56 56),Z7219,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1375,Z1375⟩,⟨Z2133,Z6782,Z2133,Z2133⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z7389 u44 44) u108 108) u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4768 u22 22) u72 72) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5800 u102 102),Z1503,Z1503⟩,⟨Z2358,Z6892,Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R (R (R Z7843 u44 44) u108 108) u116 116),Z87⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5025 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,Z6211,Z1824,Z1824⟩,⟨(R u49 Z2545 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u87 Z1065 87),Z5267,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2002,(R (R (R Z6677 u44 44) u108 108) u116 116),Z2002,Z2002⟩,⟨(R u120 (R (R (R Z2910 u88 88) u116 116) u119 119) 120),Z7253,(R u120 (R (R (R Z2910 u88 88) u116 116) u119 119) 120),(R u120 (R (R (R Z2910 u88 88) u116 116) u119 119) 120)⟩⟩,⟨⟨(R u90 Z497 90),Z3883,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1404,(R (R Z5413 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2169,Z6822,Z2169,Z2169⟩,⟨(R u127 Z3165 127),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z686,(R (R (R Z4794 u22 22) u72 72) u86 86),Z686,Z686⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨Z2380,(R Z6931 u122 122),Z2380,Z2380⟩,⟨Z3324,(R (R Z7713 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z910 90),(R (R Z5080 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6436,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2607 49),(R Z7144 u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),(R (R Z5346 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2041,Z6723,Z2041,Z2041⟩,⟨(R Z2987 u26 26),(R (R Z7285 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1431 90),Z5698,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2237 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,Z7614,Z3211,Z3211⟩⟩,⟨⟨Z712,(R Z4864 u72 72),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6991 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7779 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4909,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),Z6079,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2510 49),Z7032,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z181,Z3663,Z181,Z181⟩,⟨(R u24 Z976 24),(R Z5161 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R (R Z6552 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2712 49),Z7168,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R (R Z5373 u22 22) u86 86) u102 102),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2104,Z6749,Z2104,Z2104⟩,⟨Z3068,Z7356,Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4733 u72 72),Z599,Z599⟩,⟨Z1480,(R Z5757 u102 102),Z1480,Z1480⟩,⟨Z2345,(R (R Z6876 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7653,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R (R Z7825 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R (R Z4950 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z6147,Z1798,Z1798⟩,⟨(R u113 Z2531 113),Z7076,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z999,(R (R Z5203 u22 22) u86 86),Z999,Z999⟩,⟨Z1937,Z6623,Z1937,Z1937⟩,⟨(R Z2778 u22 22),Z7231,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,⟨Z1383,(R (R Z5391 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2141,Z6789,Z2141,Z2141⟩,⟨Z3124,(R (R Z7396 u116 116) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4776 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5806 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2362,(R Z6898 u116 116),Z2362,Z2362⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7685 u116 116),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R (R (R Z7847 u44 44) u108 108) u116 116) u122 122),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5052,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1831,Z6219,Z1831,Z1831⟩,⟨(R u49 Z2549 49),Z7128,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3737,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5281 u102 102),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2016,(R (R Z6684 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R (R Z7260 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4127 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1414,Z5604,Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z6830,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3182,(R (R Z7573 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z691,(R Z4827 u72 72),Z691,Z691⟩,⟨(R u24 Z1624 24),Z5865,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2387,Z6973,Z2387,Z2387⟩,⟨Z3331,(R (R Z7723 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,⟨(R Z939 u23 23),(R (R Z5084 u22 22) u86 86),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1873,(R (R Z6475 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u113 Z2636 113),Z7150,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3765,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u90 Z1271 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2051 u56 56),Z6727,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3018,(R Z7290 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4306 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1435 90),Z5716,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2295,(R Z6847 u122 122),Z2295,Z2295⟩,⟨Z3223,(R (R Z7623 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z717,(R (R Z4871 u72 72) u102 102),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6997,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3415,(R Z7751 u116 116),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31897 ok31897)
