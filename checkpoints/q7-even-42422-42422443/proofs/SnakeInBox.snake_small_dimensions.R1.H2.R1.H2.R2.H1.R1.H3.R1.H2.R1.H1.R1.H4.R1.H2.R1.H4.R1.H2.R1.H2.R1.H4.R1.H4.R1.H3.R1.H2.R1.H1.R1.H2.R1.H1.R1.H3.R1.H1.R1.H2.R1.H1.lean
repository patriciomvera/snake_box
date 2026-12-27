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
private def s37181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658288700) (lf 882782499758440460) (lf 57349)) (node (lf 121506572230805) (lf 1335312) (lf 14764802140) (lf 121506572230805)) (node (lf 68723570860061) (lf 113262583201856) (lf 68723570860061) (lf 68723570860061)) (node (lf 120410684874907) (lf 909832139498405930) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 40133315338247) (lf 3457287) (lf 114359142055956) (lf 40133315338247)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 56629748359175) (lf 9298059835337991585850) (lf 56629748359175) (lf 56629748359175)) (node (lf 1153045214564941984) (lf 1062957277017636932) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5301985295) (lf 3522871) (lf 909818391173873702) (lf 5301985295)) (node (lf 10994736881380318601250) (lf 7084306412609045069848) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535388921925) (lf 1826879) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 7748263089678137262088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14429642899) (lf 3440987) (lf 7453367414664683094076) (lf 14429642899)) (node (lf 135802102669491) (lf 9298059818845317169180) (lf 135802102669491) (lf 135802102669491)) (node (lf 102158438020456222141603906) (lf 1004423672578670604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 8707754990291166740488) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1597575) (lf 974943) (lf 8707854071681992327180) (lf 1597575)) (node (lf 8117414157133615939732) (lf 13087604776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 14227767372) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 11946156082) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 110512261111941) (lf 3293461) (lf 6789149506826970382372) (lf 110512261111941)) (node (lf 30239724199943) (lf 1008898681950502928) (lf 30239724199943) (lf 30239724199943)) (node (lf 7896134315035445444742) (lf 8265096213702441074752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 13557555274) (lf 1990885) (lf 1990885))) (node (node (lf 5570207763) (lf 3178821) (lf 115460130095146) (lf 5570207763)) (node (lf 4362461225) (lf 7084369463003828371480) (lf 4362461225) (lf 4362461225)) (node (lf 59929625468997) (lf 846751500964691976) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 666607519426314248) (lf 16846250187) (lf 16846250187))) (node (node (lf 84122774184073) (lf 3162467) (lf 8707854098070271393852) (lf 84122774184073)) (node (lf 66524279136297) (lf 109962437656616) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995625029) (lf 882810540257738772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 1062924286635638792) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 9445859000902036996286) (lf 765693307493105684) (lf 4630814725)) (node (lf 1826977) (lf 13422362691) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 123159664394326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053766869) (lf 1004423675531460664) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 5033385995) (lf 3440927) (lf 103365099356196) (lf 5033385995)) (node (lf 2751782949) (lf 100060658843664) (lf 2751782949) (lf 2751782949)) (node (lf 12101532530700077023240) (lf 1008919572671742028) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047258181) (lf 14966997074) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190509587) (lf 3244363) (lf 114361155321906) (lf 46731190509587)) (node (lf 16308953267) (lf 9150539907251877609496) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297862) (lf 990866691188293640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 93467615510536) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959660571) (lf 3211631) (lf 8707854102468317904964) (lf 3959660571)) (node (lf 12953526441) (lf 12214255662) (lf 12953526441) (lf 12953526441)) (node (lf 120960574963908) (lf 1062930883168428052) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200477880) (lf 7231862344203410636812) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 4764852231) (lf 2105537) (lf 7305793440084505690132) (lf 4764852231)) (node (lf 2214797329) (lf 16644595832) (lf 2214797329) (lf 2214797329)) (node (lf 97926681115943859833552900) (lf 837769591349788726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778327) (lf 105015977869372) (lf 778327) (lf 778327))) (node (node (lf 42333143932933) (lf 3260715) (lf 115459727441956) (lf 42333143932933)) (node (lf 3825541129) (lf 1008919572671741968) (lf 3825541129) (lf 3825541129)) (node (lf 50032947060747) (lf 8043744299713359953998) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274535) (lf 1564788) (lf 7047274535) (lf 7047274535))) (node (node (lf 14295474325) (lf 3162451) (lf 8707746009480191049784) (lf 14295474325)) (node (lf 103366442500260) (lf 136349911810076) (lf 103366442500260) (lf 103366442500260)) (node (lf 101553310987325458780586000) (lf 846753702135431180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8255348851) (lf 7453331357280361742344) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944730714125) (lf 3219847) (lf 13556842570) (lf 15944730714125)) (node (lf 67623924949035) (lf 113261912113206) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553951382) (lf 990882084351082532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 6936804511016068513804) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 90119) (lf 139105067180221) (lf 8117477196528920117260) (lf 90119)) (node (lf 88521223348365) (lf 138551552344080) (lf 950376) (lf 88521223348365)) (node (lf 1423205656064114716) (lf 123158187999296) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224371956933029609626) (lf 14966669354) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 40133852274697) (lf 3326217) (lf 115458653700116) (lf 40133852274697)) (node (lf 1466531) (lf 819738698689216528) (lf 1466531) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 9298140900131284402234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3440955) (lf 1062940778773151782) (lf 9346855575561)) (node (lf 102266058326154) (lf 102264782405656) (lf 102266058326154) (lf 102266058326154)) (node (lf 51132458688581) (lf 860264503768612872) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 8707493781512778776584) (lf 7315742795) (lf 7315742795))) (node (node (lf 7896026202252887867526) (lf 3195229) (lf 7748524327043827548220) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 1134992876326453276) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410953392339) (lf 1062926485121916940) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 8707773004689676255240) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597587) (lf 2105583) (lf 8707601874500905631764) (lf 1597587)) (node (lf 270363) (lf 1597486) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 16643981388) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 882810542673657912) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 900812293645844612) (lf 3424537) (lf 747687705076613156) (lf 900812293645844612)) (node (lf 88859811120685952419553314) (lf 12482723856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 9298167925027583557696) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887))) (node (node (lf 5570453523) (lf 3293509) (lf 11409457194) (lf 5570453523)) (node (lf 167130062766120) (lf 9297978751853001097240) (lf 167130062766120) (lf 167130062766120)) (node (lf 100344827939109294114897932) (lf 882810539452432392) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 6936714436824497684488) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 101715631349909) (lf 3342691) (lf 909834883848290372) (lf 101715631349909)) (node (lf 66524816023577) (lf 117659019165736) (lf 66524816023577) (lf 66524816023577)) (node (lf 46734814781461) (lf 909832138022010900) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 6789068428839538032652) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221568645) (lf 8658067521) (lf 7674647256766074994708) (lf 13221568645)) (node (lf 1826971) (lf 1597516) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 123709890928797) (lf 882810542942093372) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 11476770955) (lf 3195173) (lf 107763145932836) (lf 11476770955)) (node (lf 3825541159) (lf 963875879145439248) (lf 3825541159) (lf 3825541159)) (node (lf 114912455598217) (lf 981901273039798348) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 1062964968028889170) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657363) (lf 3391821) (lf 120958225186866) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 92369446043676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 1062924286098661384) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 7231925392399170682888) (lf 1958119) (lf 1958119))) (node (node (lf 85232590957988797898440714) (lf 3195253) (lf 1062957271984472132) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 622638) (lf 16711622825) (lf 16711622825)) (node (lf 990909030104334484) (lf 1004400584444756004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181909176) (lf 90169349013516) (lf 17181909176) (lf 17181909176)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 8117450179329202356244) (lf 9597689991)) (node (lf 6509830161) (lf 963877534855512118) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 9150449851752004452406) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827031) (lf 1004411581708681284) (lf 1827031) (lf 1827031))) (node (node (lf 85771370446980) (lf 3211569) (lf 11006705700) (lf 85771370446980)) (node (lf 101716168335525) (lf 1008923970718318608) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291179273090748661770) (lf 8265123246295321624660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 122610311397468) (lf 16040911047) (lf 16040911047))) (node (node (lf 1677910035) (lf 3293523) (lf 111063023042616) (lf 1677910035)) (node (lf 103366442385556) (lf 6863008536317934354460) (lf 103366442385556) (lf 103366442385556)) (node (lf 14027448521) (lf 891817738975625228) (lf 14027448521) (lf 14027448521)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537319477261) (lf 3441021) (lf 1062960569982451786) (lf 33537319477261)) (node (lf 103916399648939) (lf 136351656640566) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278219) (lf 105014367256612) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8117396131735627300876) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1106053) (lf 1153060609606910172) (lf 8117504218126684389388) (lf 1106053)) (node (lf 121506840682637) (lf 13087473688) (lf 129750157590632) (lf 121506840682637)) (node (lf 139100906021021) (lf 113263120072776) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555817037) (lf 122606955954218) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 9932963860) (lf 79791760605864921497911300)) (node (lf 10773348921001831055364) (lf 1008889885857349648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 9298059838636526469184) (lf 118211393167559) (lf 118211393167559)) (node (lf 843811) (lf 13288333382) (lf 843811) (lf 843811))) (node (node (lf 18143082815497) (lf 3277117) (lf 103365502009386) (lf 18143082815497)) (node (lf 1053944578863022218) (lf 113259898847256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 666607518017028104) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266891) (lf 6789068426640514777096) (lf 8255266891) (lf 8255266891))) (node (node (lf 18143619751945) (lf 3318163) (lf 114361826410556) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410819158163) (lf 738671709124853780) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986798679) (lf 8117513223126915891208) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 2056431) (lf 6567806583544469602324) (lf 1409359877)) (node (lf 221199) (lf 12483584058) (lf 221199) (lf 221199)) (node (lf 8657575997) (lf 119860592590926) (lf 8657575997) (lf 8657575997)) (node (lf 51132995575837) (lf 1004413779926663224) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1138699) (lf 3375389) (lf 7674647265562168016932) (lf 1138699)) (node (lf 127005875314855) (lf 13825064976) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 981894675969966152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 111063493148746) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3227975) (lf 107764085456946) (lf 14161191059)) (node (lf 32439284424723) (lf 8265006119719660945432) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929432590) (lf 909832137216704520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517260) (lf 90169080578056) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 720660063086346376) (lf 3309929) (lf 115461874925636) (lf 720660063086346376)) (node (lf 12953526455) (lf 138549740404776) (lf 12953526455) (lf 12953526455)) (node (lf 64327672045589) (lf 945837291984273428) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 7453151215494289850380) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11074183301) (lf 17249050873) (lf 6936804515414115024916) (lf 11074183301)) (node (lf 1564815) (lf 14228414548) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 864791188308672558) (lf 1663171) (lf 1663171)) (node (lf 1008927827197329564) (lf 1004413780195098684) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 11476885643) (lf 3326245) (lf 108862657576996) (lf 11476885643)) (node (lf 57728185999399) (lf 927851479636181008) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514207752328) (lf 981902372551442508) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676933) (lf 14967079004) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295408787) (lf 3457359) (lf 103366441533496) (lf 14295408787)) (node (lf 12685041829) (lf 105563585773596) (lf 12685041829) (lf 12685041829)) (node (lf 53331750412361) (lf 860277698176778252) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960209) (lf 8117369107938839773192) (lf 16040960209) (lf 16040960209))) (node (node (lf 14698127515) (lf 3342709) (lf 120959567364166) (lf 14698127515)) (node (lf 136902151184537) (lf 14630469678) (lf 136902151184537) (lf 136902151184537)) (node (lf 12618104422856248672278) (lf 909832139095752740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 7674593209172499939340) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 108861583835156) (lf 11208351879)) (node (lf 15100813469) (lf 119859854393420) (lf 15100813469) (lf 15100813469)) (node (lf 8412670170696942895236) (lf 8265123229802647207990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600452128) (lf 1004418178778546244) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 85771370446980) (lf 3227955) (lf 90167738957860) (lf 85771370446980)) (node (lf 101166412513444) (lf 85772107743256) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410416439435) (lf 9298167936022699835476) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838659603) (lf 3359063) (lf 114361557975096) (lf 5838659603)) (node (lf 65424767508503) (lf 7379535384781250838556) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1004417075508805644) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699))) (node (node (lf 51131384569877) (lf 3383707) (lf 129756331606096) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 12482871354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 103363488743436) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1597573) (lf 1153060608667254972) (lf 9396092940) (lf 1597573)) (node (lf 121508719730837) (lf 1008913529384468508) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 123158724870216) (lf 16980091037) (lf 16980091037)) (node (lf 68725718605909) (lf 891817741525762098) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 110511187370119) (lf 3178773) (lf 8707854076080038838292) (lf 110511187370119)) (node (lf 15369314469) (lf 963856087935844368) (lf 15369314469) (lf 15369314469)) (node (lf 118210990497927) (lf 1008911876090331200) (lf 118210990497927) (lf 118210990497927)) (node (lf 942115) (lf 1004423676470984774) (lf 942115) (lf 942115))) (node (node (lf 5435957257) (lf 3440961) (lf 8707755008982864412714) (lf 5435957257)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 860280996443275272) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 7453151213295266594824) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 12617318460) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 11274666024) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929188018558074372242) (lf 860285395295158292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 129751499767816) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 2023647) (lf 7674611227969055965204) (lf 2483134469)) (node (lf 1319067) (lf 12885450816) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 117661971955796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 105180088500219139439820828) (lf 12819300408) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 5033271307) (lf 3490077) (lf 101166076067876) (lf 5033271307)) (node (lf 1035920284480454790) (lf 15033171984) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 8265123239698251857992) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 14966980688) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161240211) (lf 3424585) (lf 111062620389426) (lf 14161240211)) (node (lf 11289920813158002606098) (lf 981868287690899480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967751) (lf 1004418174752014344) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 747672311913824264) (lf 16980484325) (lf 16980484325))) (node (node (lf 828750302635262088) (lf 3244397) (lf 13154189380) (lf 828750302635262088)) (node (lf 106115288719529) (lf 9150449844055423057960) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510330785989) (lf 990873288258060308) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515448) (lf 8707529812508821061644) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1006706695) (lf 2105593) (lf 7453331363877431509012) (lf 1006706695)) (node (lf 2214830105) (lf 15033983072) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943860034904130) (lf 109956263641134) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135030266232471708) (lf 12617244732) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1155085) (lf 3309863) (lf 909817291662245924) (lf 1155085)) (node (lf 7046766629) (lf 119852807847952) (lf 7046766629) (lf 7046766629)) (node (lf 50033081294923) (lf 1117012562409111628) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892455) (lf 1826920) (lf 1892455) (lf 1892455))) (node (node (lf 10268876933) (lf 3244369) (lf 7674728341350577111096) (lf 10268876933)) (node (lf 12685090965) (lf 116558702215196) (lf 12685090965) (lf 12685090965)) (node (lf 44535388905489) (lf 860285394758287372) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843152) (lf 101164197019656) (lf 15973843152) (lf 15973843152))) (node (node (lf 14698111115) (lf 3449251) (lf 1062958370959196230) (lf 14698111115)) (node (lf 33539064487979) (lf 102266795671606) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164759) (lf 1004418176631062564) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 7674611223571009454092) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 8117477200926966628372) (lf 13356032135)) (node (lf 1008911880453062808) (lf 981901280086278228) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345474257) (lf 14966882372) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5301739535) (lf 3359031) (lf 828753597881057318) (lf 5301739535)) (node (lf 1400875) (lf 9150287705672744402968) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 9298276025712291807322) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 57731273269289) (lf 7231754255613330292744) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10268893319) (lf 3490135) (lf 129754720993336) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 63228026200147) (lf 12818939916) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 8707745983091911983112) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85837127663781805736280076) (lf 3506559) (lf 14093713490) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 1004406082405629994) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 7453367388276404027404) (lf 68727329235005) (lf 68727329235005)))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 90117)) (node (lf 103914386186381) (lf 548880) (lf 129757136912476) (lf 103914386186381)) (node (lf 68723839311901) (lf 116561118134336) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675210) (lf 945860936517435434) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 40133852209159) (lf 3178761) (lf 8117504222524730900500) (lf 40133852209159)) (node (lf 1351843) (lf 702645106632753168) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 1135009369000869946) (lf 47834057990151) (lf 47834057990151)) (node (lf 9445746397716005126304) (lf 107764958265412) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13892706443) (lf 3277113) (lf 120957419880486) (lf 13892706443)) (node (lf 10994736874783047434250) (lf 9150341748868272947224) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132727140427) (lf 1564767) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196222757233557544) (lf 76974940848136) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12282159239) (lf 3490139) (lf 107764756545596) (lf 12282159239)) (node (lf 101717107859607) (lf 954848888547278876) (lf 101717107859607) (lf 101717107859607)) (node (lf 102158438002440724053245970) (lf 105012756545548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 111059801817096) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1204363) (lf 115457138689183988937637950) (lf 1062926485121990668) (lf 1204363)) (node (lf 8117414157133615939724) (lf 376867) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 14362001484) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 14966734898) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 110512261243017) (lf 3326229) (lf 7231871364596804927524) (lf 110512261243017)) (node (lf 56628540203047) (lf 1116985074618007568) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9150539929242110165056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 13556768842) (lf 1876163) (lf 1876163))) (node (node (lf 5570224147) (lf 3195205) (lf 120957688315946) (lf 5570224147)) (node (lf 3154452497) (lf 819738700165857304) (lf 3154452497) (lf 3154452497)) (node (lf 51132458639373) (lf 860290892048072712) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 6125057697579801018376) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094462613) (lf 3195235) (lf 108864805060676) (lf 101715094462613)) (node (lf 66524279136281) (lf 11274911784) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327672045651) (lf 1004410478975811604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 2105473) (lf 7231925398996240449556) (lf 9463472261)) (node (lf 1269911) (lf 13423370312) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 121510733455517) (lf 1062954527768805432) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 5033517067) (lf 3490079) (lf 8117414159328276348964) (lf 5033517067)) (node (lf 31338833174565) (lf 1116992771199516688) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 1117005965339246668) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 990907373118521426) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190542357) (lf 3260747) (lf 8117504239017405317170) (lf 46731190542357)) (node (lf 12550824083) (lf 8265123213309972791320) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 105012488110088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8117333079141820743688) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107144219) (lf 3285391) (lf 990899677946413124) (lf 6107144219)) (node (lf 12953526425) (lf 12482723886) (lf 12953526425) (lf 12953526425)) (node (lf 990909030104334484) (lf 105013293514772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477880) (lf 7453223273088327909388) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 4764917767) (lf 17248821441) (lf 7453367392674450538516) (lf 4764917767)) (node (lf 4362346521) (lf 16912769148) (lf 4362346521) (lf 4362346521)) (node (lf 125908377215173) (lf 9297996782744185028662) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 122608163913788) (lf 778319) (lf 778319))) (node (node (lf 9887580933094851559428) (lf 3309867) (lf 8117513238520078680100) (lf 9887580933094851559428)) (node (lf 7046897705) (lf 1117005965339246608) (lf 7046897705) (lf 7046897705)) (node (lf 58829979607051) (lf 8265105228598277226574) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449927719) (lf 950367) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295408773) (lf 3195219) (lf 108863999754296) (lf 14295408773)) (node (lf 103366442500244) (lf 138548935098396) (lf 103366442500244) (lf 103366442500244)) (node (lf 12396576851988690042896) (lf 1004406080392364044) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679251) (lf 7674692286165279014920) (lf 7852679251) (lf 7852679251))) (node (node (lf 33537051025429) (lf 3375485) (lf 129755928952906) (lf 33537051025429)) (node (lf 67623924949019) (lf 116560447045686) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568553853078) (lf 1004423674189283364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 7231952416195958210572) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 155655) (lf 141304224653533) (lf 909804097522712588) (lf 155655)) (node (lf 103914654638229) (lf 10200834072) (lf 15838642284) (lf 103914654638229)) (node (lf 12953559227) (lf 136352327729216) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 105014769811498) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 40134926016521) (lf 3178765) (lf 8117513229723985657876) (lf 40134926016521)) (node (lf 1351717) (lf 864774695634010128) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9298167921729048674362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 945864786217418822) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3506491) (lf 97867943788586) (lf 1140973581)) (node (lf 128655344099490) (lf 105563317338136) (lf 128655344099490) (lf 128655344099490)) (node (lf 59928551710789) (lf 630578720997998600) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 6051198663690790535176) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3244381) (lf 108864268189756) (lf 1253401)) (node (lf 135801968418967) (lf 8043735265026314502172) (lf 135801968418967) (lf 135801968418967)) (node (lf 133605092925651) (lf 105012756643852) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 114358336749576) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 2105567) (lf 738671710534139924) (lf 7158066364012550996100)) (node (lf 270359) (lf 12214255651) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 16912449612) (lf 1564855) (lf 1564855)) (node (lf 53332555702301) (lf 1004410481391730744) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 7379454317793297612932) (lf 3490073) (lf 93469494558756) (lf 7379454317793297612932)) (node (lf 88859811084653856798556166) (lf 12885426192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 9298276011418640646208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 111057654505546) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3342661) (lf 1062942977796407338) (lf 10134659219)) (node (lf 167128854757392) (lf 7084387477402337886232) (lf 167128854757392) (lf 167128854757392)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 7305649318299359805448) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 101715094446217) (lf 3178857) (lf 114362363281476) (lf 101715094446217)) (node (lf 66524279021593) (lf 119858042454056) (lf 66524279021593) (lf 66524279021593)) (node (lf 64327135158293) (lf 909808494965243924) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 8658034785) (lf 7748434233061047418900) (lf 10000375941)) (node (lf 1237135) (lf 13825761358) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 136354475212896) (lf 680003) (lf 680003)) (node (lf 139103322218653) (lf 1004410481660166204) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 13624254603) (lf 3227941) (lf 8117450188125295378468) (lf 13624254603)) (node (lf 2751782921) (lf 1008911876090232848) (lf 2751782921) (lf 2751782921)) (node (lf 114362699792580) (lf 1008922871206674508) (lf 114362699792580) (lf 114362699792580)) (node (lf 7852564549) (lf 122609640308818) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876947) (lf 3359055) (lf 11946229810) (lf 10268876947)) (node (lf 12685090995) (lf 10469359644) (lf 12685090995) (lf 12685090995)) (node (lf 44535523156041) (lf 105012488208392) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958095) (lf 7453286321284087955464) (lf 1958095) (lf 1958095))) (node (node (lf 10537361555) (lf 3228021) (lf 111063962566726) (lf 10537361555)) (node (lf 16711622809) (lf 13825065006) (lf 16711622809) (lf 16711622809)) (node (lf 120960574849172) (lf 846766896274964516) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056315) (lf 8117306059743079727116) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 882786897804951572) (lf 10134560903)) (node (lf 6510092321) (lf 117658683621452) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276696404162) (lf 9298023804341949300790) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1827023) (lf 1004413780731969604) (lf 1827023) (lf 1827023))) (node (node (lf 85771370446980) (lf 3244337) (lf 129753378816036) (lf 85771370446980)) (node (lf 92919941079177) (lf 1117010363385823248) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233316286277107722) (lf 9150566961834990714964) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 12818743400) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677910023) (lf 3342675) (lf 8117477220718175928376) (lf 1677910023)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 15101206735) (lf 891789698409218060) (lf 15101206735) (lf 15101206735)) (node (lf 16577880275) (lf 8707709954294892953608) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129505521677) (lf 3506557) (lf 115462680232016) (lf 51129505521677)) (node (lf 138001394393267) (lf 138550679928886) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 122606553301028) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 1153060609606910140) (lf 936825695286984716) (lf 1138821)) (node (lf 121508719763613) (lf 10940022812) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559197) (lf 116561655005256) (lf 12953559197) (lf 12953559197)) (node (lf 68725987057755) (lf 860288695843356722) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 79791760605869319544422404) (lf 3440913) (lf 129752305074196) (lf 79791760605869319544422404)) (node (lf 10773348921001831055364) (lf 1116976278524854288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007486189767) (lf 927847081589702720) (lf 127007486189767) (lf 127007486189767)) (node (lf 942187) (lf 14966898758) (lf 942187) (lf 942187))) (node (node (lf 1140957193) (lf 3350935) (lf 7453367404769078444074) (lf 1140957193)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (node (lf 59928551710733) (lf 1004384089891045384) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 6936642379230459625480) (lf 8255266859) (lf 8255266859))) (node (node (lf 31338296188949) (lf 3375457) (lf 8117504244514963456060) (lf 31338296188949)) (node (lf 9076653869361651826838) (lf 8265123215508996046876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133605361377491) (lf 747678908379611156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 8707809033486695284744) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 2056415) (lf 7231889370199221420052) (lf 2483101701)) (node (lf 778267) (lf 13087752250) (lf 778267) (lf 778267)) (node (lf 4362543137) (lf 123159127523406) (lf 4362543137) (lf 4362543137)) (node (lf 68725718556701) (lf 936853738202202168) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1006739467) (lf 3391773) (lf 97867541135396) (lf 1006739467)) (node (lf 127004935774343) (lf 14227767312) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 1008916274136842312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 122609103437898) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 3260743) (lf 108863597101106) (lf 12013723795)) (node (lf 63225610002451) (lf 9150449835259330035736) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858300615) (lf 909801897895477256) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 738665112659066888) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 828750302635278484) (lf 3342697) (lf 8117513256112264724548) (lf 828750302635278484)) (node (lf 12416639145) (lf 7084369471799921393704) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 12819005460) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122617) (lf 7674512144379207122956) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13221666949) (lf 2105597) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 1826959) (lf 14227767363) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 1135009369000722478) (lf 1728707) (lf 1728707)) (node (lf 9298167940976811344028) (lf 945860937725395004) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 13624369291) (lf 3162407) (lf 7748542328248197529636) (lf 13624369291)) (node (lf 57727112241161) (lf 1008916274136809488) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362699792520) (lf 1008923970718318668) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906676901) (lf 852031) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3490127) (lf 8117414170323392626744) (lf 86321931657349)) (node (lf 12685041813) (lf 109961632350236) (lf 12685041813) (lf 12685041813)) (node (lf 44535523123217) (lf 738667311078342668) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248919761) (lf 8707664918298619166728) (lf 17248919761) (lf 17248919761))) (node (node (lf 12550627475) (lf 3252619) (lf 13288407110) (lf 12550627475)) (node (lf 136901614182553) (lf 15033172014) (lf 136901614182553) (lf 136901614182553)) (node (lf 12618104422856248573974) (lf 909817291058266148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 91268860657676) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 8707754996888236507156) (lf 13355835527)) (node (lf 12953329817) (lf 123158389325900) (lf 12953329817) (lf 12953329817)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12987084341976450695200) (lf 13153894463) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 10470137988) (lf 3277107) (lf 8707628905994274553894) (lf 10470137988)) (node (lf 92919873962120) (lf 6715317487938654404632) (lf 92919873962120) (lf 92919873962120)) (node (lf 129206509461643) (lf 8265123247394833252438) (lf 129206509461643) (lf 129206509461643)) (node (lf 1108016365720617126) (lf 6272523563778688778248) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5838659591) (lf 3408215) (lf 115461069619256) (lf 5838659591)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033618231379) (lf 945860934504169484) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 107761266884616) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569869) (lf 3408255) (lf 13959594064) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 113262180548666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 860285396771553322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558077) (lf 8117414146134136815628) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1138823) (lf 1056863) (lf 129751768203276) (lf 1138823)) (node (lf 121508719730829) (lf 11274616867) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 136352864600136) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398294557) (lf 909832140035276850) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 110512261111943) (lf 3195157) (lf 990873289667346452) (lf 110512261111943)) (node (lf 1026913085091496068) (lf 1008892084880637968) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007083520135) (lf 1116998268757835840) (lf 127007083520135) (lf 127007083520135)) (node (lf 106994141370981130044981282) (lf 108858631249990) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82209907356971112272592904) (lf 3506497) (lf 111062083518506) (lf 82209907356971112272592904)) (node (lf 25841409253391) (lf 136349643374616) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625501773) (lf 860285394489851912) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 129754989428796) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929206032956583854226) (lf 860288693830090772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 9127755784) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 2023615) (lf 7748398204264028389396) (lf 4630618117)) (node (lf 1319063) (lf 13087801408) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 123159530176596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890978005) (lf 12348809272) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 2885804043) (lf 3522845) (lf 8117396144929766834212) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 16643981328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 954876376337989708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 114356189388880) (lf 1876069) (lf 1876069))) (node (node (lf 14161436819) (lf 3457353) (lf 8117477217419641045042) (lf 14161436819)) (node (lf 11289920815357025861650) (lf 1008889885857775640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858267791) (lf 12818907144) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371817700) (lf 6936741458422261956616) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1269787) (lf 3260781) (lf 129755526299716) (lf 1269787)) (node (lf 136902151184567) (lf 900812289551695912) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510330785941) (lf 105013293416468) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 666609718449569804) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 2617319431) (lf 17249018081) (lf 7674692292762348781588) (lf 2617319431)) (node (lf 2214830097) (lf 16643981347) (lf 2214830097) (lf 2214830097)) (node (lf 97926090784102505085681668) (lf 123151745384494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 14966816828) (lf 1826911) (lf 1826911))) (node (node (lf 42332338626571) (lf 3162411) (lf 909817292467552292) (lf 42332338626571)) (node (lf 31338833158153) (lf 123151745384464) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829174317131) (lf 1135026961187029068) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449944167) (lf 15839256684) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295441557) (lf 3260753) (lf 107764488110136) (lf 14295441557)) (node (lf 12416491669) (lf 117658213859356) (lf 12416491669) (lf 12416491669)) (node (lf 53331750395921) (lf 801717705861644300) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181819088) (lf 828737105206640648) (lf 17181819088) (lf 17181819088))) (node (node (lf 14698373275) (lf 3506553) (lf 114362765934666) (lf 14698373275)) (node (lf 67624059232307) (lf 105565330604086) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116066455) (lf 12819136548) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 93467883945996) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 909808495569223700) (lf 7305658333200028598407)) (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 43435608825863) (lf 8265006138411358617658) (lf 43435608825863) (lf 43435608825863)) (node (lf 123709890896033) (lf 990899676537126980) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5301723147) (lf 3408183) (lf 103365233573926) (lf 5301723147)) (node (lf 32438747488267) (lf 9297861658262689251352) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053955576127045770) (lf 9298276029010826690656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500509225) (lf 7305541231908302716936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282175639) (lf 3539287) (lf 12348981304) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 8265006121918684200988) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033483997203) (lf 9396019212) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867093) (lf 882780301540491272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 129756465823826) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 882810541734133802) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 7674728317161321299980) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 155653) (lf 114852675792886373586534460) (lf 108861046964236) (lf 155653)) (node (lf 121506572230797) (lf 1597456) (lf 14764900444) (lf 121506572230797)) (node (lf 1423172670715281436) (lf 117660629778496) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 13745036271621) (lf 3211529) (lf 8707800032884510294036) (lf 13745036271621)) (node (lf 1368227) (lf 756688302966505488) (lf 1368227) (lf 1368227)) (node (lf 56630687883271) (lf 9150539925943575281722) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153045214564843680) (lf 122608700784708) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13892706439) (lf 3359035) (lf 11140923430) (lf 13892706439)) (node (lf 10994736881380117200906) (lf 10200924184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162635) (lf 12818645087) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 8117197971152999383048) (lf 1925227) (lf 1925227))) (node (node (lf 14429642887) (lf 3539291) (lf 8707746011679214305340) (lf 14429642887)) (node (lf 135802102669479) (lf 981870486714155036) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438020455122562727954) (lf 76972794044428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 8117477194329896861704) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1335435) (lf 2105595) (lf 90169885884436) (lf 1335435)) (node (lf 8117414155484147122316) (lf 1335342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 14630469708) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 1004423675128807474) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 756688309476966532) (lf 3375385) (lf 7453232293481722200100) (lf 756688309476966532)) (node (lf 56628003266567) (lf 376848) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466154191170060422) (lf 9150548936441364922432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 14966931530) (lf 1876131) (lf 1876131))) (node (node (lf 3422773267) (lf 3227973) (lf 11409358890) (lf 3422773267)) (node (lf 4362461201) (lf 8264961083723387158552) (lf 4362461201) (lf 4362461201)) (node (lf 59928551661581) (lf 846751503112175624) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 6272631650169745866760) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 3260771) (lf 891820485338775620) (lf 101715094462601)) (node (lf 35737953443865) (lf 113260972589096) (lf 35737953443865) (lf 35737953443865)) (node (lf 51132995624981) (lf 891817739512496148) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 8658067577) (lf 7305712375291212873748) (lf 10000343173)) (node (lf 1269903) (lf 622627) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 138552827412566) (lf 565315) (lf 565315)) (node (lf 139103053766813) (lf 105015709433912) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 9597722763) (lf 3522847) (lf 7453367401470543560740) (lf 9597722763)) (node (lf 22542605918217) (lf 105558217064464) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1135020364117164108) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 115461539561554) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182981044251920580612) (lf 3293515) (lf 115460666966066) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 9150593950447406153752) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125265038) (lf 74773770788872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503516619794991923246) (lf 8707628889501600137224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3959644179) (lf 3482023) (lf 1062957271447568452) (lf 3959644179)) (node (lf 16711688377) (lf 12885426222) (lf 16711688377) (lf 16711688377)) (node (lf 120960574963860) (lf 122605479559188) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712122552) (lf 7674584201973245181964) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 7748515297854340235284) (lf 4765048839)) (node (lf 6509830169) (lf 16913031292) (lf 6509830169) (lf 6509830169)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 891820491177246788) (lf 1843423) (lf 1843423))) (node (node (lf 9887797105876965343236) (lf 3359023) (lf 945846089486581796) (lf 9887797105876965343236)) (node (lf 7046766601) (lf 963886874261880848) (lf 7046766601) (lf 7046766601)) (node (lf 99740291233317385855918146) (lf 9150593980134220103758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986798631) (lf 1826932) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 3227987) (lf 8117459206319666413624) (lf 7822122132367603810436)) (node (lf 101167016476820) (lf 837755296490569756) (lf 101167016476820) (lf 101167016476820)) (node (lf 12396644407632502292496) (lf 882810539720867852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679219) (lf 7748479262460251439112) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143888187405) (lf 3391869) (lf 13556940874) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 117659958689846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 105014367158308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 155659) (lf 141304224653501) (lf 8707773006888699510796) (lf 155659)) (node (lf 121506840682645) (lf 10939990040) (lf 1062970465587101788) (lf 121506840682645)) (node (lf 12685107357) (lf 138551351017536) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1062954526829281322) (lf 1810525) (lf 1810525))) (node (node (lf 40134926082057) (lf 3244301) (lf 945837293393559572) (lf 40134926082057)) (node (lf 1315073083908046852) (lf 83567984181264) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821732469624815622) (lf 9298276008120105762874) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647))) (node (node (lf 1140973577) (lf 3522875) (lf 101166478721066) (lf 1140973577)) (node (lf 128654337392778) (lf 109961363914776) (lf 128654337392778) (lf 128654337392778)) (node (lf 42336231399437) (lf 666607515869544456) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 6272559592575707807752) (lf 7449960523) (lf 7449960523))) (node (node (lf 13745439023113) (lf 3277149) (lf 8117459208518689669180) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8265096193911231774748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211795902611) (lf 122604942688268) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 936823496263729160) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 2105535) (lf 7231871355800711905300) (lf 1089541)) (node (lf 778273) (lf 12215148598) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 116562057658446) (lf 1581121) (lf 1581121)) (node (lf 68725987057693) (lf 891817741928415288) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 900812294652502150) (lf 3522841) (lf 7305712384087305895972) (lf 900812294652502150)) (node (lf 88859811120682653817520134) (lf 13422362640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 954873077803089992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1062960575552520266) (lf 1892515) (lf 1892515))) (node (node (lf 10403094675) (lf 3162439) (lf 101167015591986) (lf 10403094675)) (node (lf 167130062716944) (lf 9297996766251510611992) (lf 167130062716944) (lf 167130062716944)) (node (lf 44535523139655) (lf 891817738707189768) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441399517284) (lf 7453223270889304653832) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 101715631349897) (lf 3211625) (lf 936856481612562500) (lf 101715631349897)) (node (lf 11511056563710617518104) (lf 123156577386536) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 64327672045637) (lf 936853735786283028) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 7231790286609372577804) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074117765) (lf 8658034753) (lf 97866467393556) (lf 11074117765)) (node (lf 1564823) (lf 13826023502) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 139103053717661) (lf 891817742196850748) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11476787339) (lf 3260709) (lf 882795693897973796) (lf 11476787339)) (node (lf 7046766631) (lf 1116998268757737488) (lf 7046766631) (lf 7046766631)) (node (lf 936859236700815496) (lf 1117009263874179148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7852564517) (lf 14765514844) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537312403) (lf 3408207) (lf 129754318340146) (lf 10537312403)) (node (lf 12416606373) (lf 100066027552796) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412365) (lf 122604674252808) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 7748434226463977652232) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537361547) (lf 3277173) (lf 114362497499206) (lf 10537361547)) (node (lf 106115288604825) (lf 14227767342) (lf 106115288604825) (lf 106115288604825)) (node (lf 1761367) (lf 882810541331480612) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 738667311682322444) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8707745989688981749780) (lf 11208302727)) (node (lf 10805813401) (lf 117660831105100) (lf 10805813401) (lf 10805813401)) (node (lf 954873085387358340) (lf 1116992771199696950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1843297) (lf 1004417079266902084) (lf 1843297) (lf 1843297))) (node (node (lf 9463480452) (lf 3309873) (lf 11006804004) (lf 9463480452)) (node (lf 101716168335497) (lf 1135024762163740688) (lf 101716168335497) (lf 101716168335497)) (node (lf 99740291233317385788735498) (lf 9298140914424935563348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 129755190820972) (lf 16577781959) (lf 16577781959))) (node (node (lf 3691192343) (lf 3391829) (lf 8707773031077955321912) (lf 3691192343)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 909832137485139980) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 846751504521461768) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 3539325) (lf 120960238452816) (lf 33537050976269)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 12819152934) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 7231970430594467725324) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1204357) (lf 1153060609606779068) (lf 115458116829196) (lf 1204357)) (node (lf 103914386137229) (lf 13087506460) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 117661166649416) (lf 16980123837) (lf 16980123837)) (node (lf 53332555816989) (lf 882810542271004722) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 79791760605869320014209028) (lf 3457297) (lf 9933062164) (lf 79791760605869320014209028)) (node (lf 1315106069256880132) (lf 10469212176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113812943986823) (lf 954868679756578880) (lf 113812943986823) (lf 113812943986823)) (node (lf 876579) (lf 990900782491205702) (lf 876579) (lf 876579))) (node (node (lf 44531361882121) (lf 3375425) (lf 107763548586026) (lf 44531361882121)) (node (lf 7449468971) (lf 117657945423896) (lf 7449468971) (lf 7449468971)) (node (lf 51132727140421) (lf 860277697908342792) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 7231790284410349322248) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759285257) (lf 3408225) (lf 115461338054716) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929206034056162730178) (lf 860280997248581652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 2056383) (lf 7305676346494193844244) (lf 4630585349)) (node (lf 778263) (lf 12885426211) (lf 778263) (lf 778263)) (node (lf 8657575993) (lf 136353267253326) (lf 8657575993) (lf 8657575993)) (node (lf 68725718491165) (lf 945860937456959544) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1812045835) (lf 3440925) (lf 7305739405685070168100) (lf 1812045835)) (node (lf 819747502366670982) (lf 14362001424) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259986953) (lf 1135017065582264392) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 13960208464) (lf 1990851) (lf 1990851))) (node (node (lf 14161207443) (lf 3293511) (lf 8117459203021131530290) (lf 14161207443)) (node (lf 63225878437907) (lf 9298023787849274884120) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405666967755) (lf 945860934235734024) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399468108) (lf 8707601867903835865096) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 828746454143238280) (lf 3178861) (lf 945863681672626244) (lf 828746454143238280)) (node (lf 12416639129) (lf 9150404808059149271080) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262509879364) (lf 9932890132) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528306077753) (lf 81373255860236) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 17249050849) (lf 101165002326036) (lf 13221798021)) (node (lf 8191210140627507527822) (lf 14228676692) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 954868679756480558) (lf 1613893) (lf 1613893)) (node (lf 1135030266232520860) (lf 1004418178241675324) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 13624500363) (lf 3211559) (lf 111061680865316) (lf 13624500363)) (node (lf 3825541157) (lf 113254932774928) (lf 3825541157) (lf 3825541157)) (node (lf 114362699776136) (lf 1135024762163740748) (lf 114362699776136) (lf 114362699776136)) (node (lf 15369543845) (lf 1564776) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537345173) (lf 3178833) (lf 7305793459875714990136) (lf 10537345173)) (node (lf 12013838485) (lf 10469605404) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412305) (lf 860280996711710732) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753462198480) (lf 7231952413996934955016) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14698111123) (lf 3375481) (lf 129755660517446) (lf 14698111123)) (node (lf 9150449853405433495704) (lf 16643981358) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 135804116164807) (lf 1004413778584485924) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 8117315066942334484492) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 891794097865015316) (lf 11208417415)) (node (lf 15100813465) (lf 136352529055820) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095471648) (lf 13154902084) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1140973575) (lf 3309875) (lf 97867675353126) (lf 1140973575)) (node (lf 101166412513416) (lf 6862891440528599253016) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314768011) (lf 9150593986731289870426) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500755017) (lf 6789032397843495747592) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5838921751) (lf 3424599) (lf 120958627840056) (lf 5838921751)) (node (lf 65424633258023) (lf 9150422815860589019164) (lf 65424633258023) (lf 65424633258023)) (node (lf 63227757764691) (lf 945832893937762316) (lf 63227757764691) (lf 63227757764691)) (node (lf 1126035163082014898) (lf 8117450172732132589576) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 85837127537679366701088780) (lf 3441023) (lf 1062963868517335120) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 116560715481146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 860288695306485802) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 846753702739410956) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1204359) (lf 1007735) (lf 9396191244) (lf 1204359)) (node (lf 6936696433977169445004) (lf 11275624488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 945860937054306354) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 92919001325701) (lf 3227925) (lf 81371645935636) (lf 92919001325701)) (node (lf 1368103) (lf 11274616848) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8265069192104676802624) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 108864469893190) (lf 1892581) (lf 1892581))) (node (node (lf 1204243) (lf 3522881) (lf 114360618450986) (lf 1204243)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140365) (lf 1004400582565707784) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 8117233999950018412552) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 12617416764) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929206034056095482002) (lf 828743701672427540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 8707854069482969071624) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 1958111) (lf 93468420816916) (lf 2483200005)) (node (lf 1319055) (lf 13422362659) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 136353669906516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139103322218715) (lf 14966784056) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 5033287691) (lf 3359007) (lf 828752498369429540) (lf 5033287691)) (node (lf 1035927981061849222) (lf 16912449552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 963883575726948428) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 14094426194) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3162443) (lf 909824989048946738) (lf 1220629)) (node (lf 12550856883) (lf 1116976278525280280) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 9127583752) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999))) (node (node (lf 1946378259) (lf 3309933) (lf 13154287684) (lf 1946378259)) (node (lf 101717107875993) (lf 981877083783921704) (lf 101717107875993) (lf 101717107875993)) (node (lf 117112149942421) (lf 81370840555540) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 6125057699778824273932) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 4764803079) (lf 17249018049) (lf 103364025614356) (lf 4764803079)) (node (lf 4362346525) (lf 16644333688) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 1008919572671741998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 105015977771068) (lf 794719) (lf 794719))) (node (node (lf 42333143932939) (lf 3195179) (lf 114360215797796) (lf 42333143932939)) (node (lf 57728185999397) (lf 136347495530512) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435877294091) (lf 1117015860944044108) (lf 43435877294091) (lf 43435877294091)) (node (lf 7986815079) (lf 15838576735) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537312389) (lf 3293521) (lf 8117450199120411656248) (lf 10537312389)) (node (lf 12684927125) (lf 119857237147676) (lf 12684927125) (lf 12684927125)) (node (lf 53331750363153) (lf 860288693293219852) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181802704) (lf 7231970428395444469768) (lf 17181802704) (lf 17181802704))) (node (node (lf 8043618171440365453450) (lf 3539321) (lf 115462277578826) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 109963377180726) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568553951430) (lf 11006631972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 765688909446594572) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8707773011286746021908) (lf 1122313)) (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 56630687899719) (lf 9150449853951027707962) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564942032) (lf 1004423676336767044) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3154239495) (lf 3424567) (lf 107763280150566) (lf 3154239495)) (node (lf 58827831894059) (lf 92369177608216) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 105012756471820) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196222757368004648) (lf 7453115184498247565320) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14429659287) (lf 3359067) (lf 990893080071340088) (lf 14429659287)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 63227623530515) (lf 14966423564) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676557187077582389332) (lf 7453376393276635529224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663781805736230924) (lf 1597475) (lf 14093811794) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 109964048269376) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 1004410480452206634) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 107761535320076) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 286725) (lf 139105067180253) (lf 111060070252556) (lf 286725)) (node (lf 121508719730843) (lf 117660831105040) (lf 15838576744) (lf 121508719730843)) (node (lf 1423205656265465914) (lf 119859653066816) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9224371956933029675162) (lf 11409285162) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 22541666230281) (lf 3293449) (lf 936830094138802196) (lf 22541666230281)) (node (lf 1400995) (lf 10200743952) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 8265123232001670463546) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 909835989198389318) (lf 843877) (lf 843877))) (node (node (lf 113259295359110) (lf 3391803) (lf 11141021734) (lf 113259295359110)) (node (lf 129205167022219) (lf 100065759117336) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388921869) (lf 12818743391) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 630578721601978376) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429905047) (lf 3178845) (lf 7453376421863937851452) (lf 14429905047)) (node (lf 100617327796375) (lf 1008892084881031196) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438020456222074355730) (lf 1062954524816015372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 909801898499457032) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 2105591) (lf 8117306064141126238228) (lf 1597579)) (node (lf 8117414157133615890572) (lf 548910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 15033172044) (lf 1581247) (lf 1581247)) (node (lf 53332555767837) (lf 860290895269298232) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 900803497552822404) (lf 3408153) (lf 91270471270436) (lf 900803497552822404)) (node (lf 56628540137479) (lf 12214255632) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486466157489704943750) (lf 9150593972437638709312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351))) (node (node (lf 5570256915) (lf 3260741) (lf 129753781469226) (lf 5570256915)) (node (lf 4362412049) (lf 9150404799263056248856) (lf 4362412049) (lf 4362412049)) (node (lf 59929625468941) (lf 1004406080123928584) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 6789140484234552836104) (lf 1941613) (lf 1941613))) (node (node (lf 88520954912905) (lf 3309923) (lf 111063828348996) (lf 88520954912905)) (node (lf 66524816023593) (lf 116559507521576) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327135158341) (lf 891794096455729172) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 6567707499954620760076) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 8658067553) (lf 7453286327881157722132) (lf 11074084997)) (node (lf 1564827) (lf 622659) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 123159932829786) (lf 581699) (lf 581699)) (node (lf 139103322218709) (lf 122607895478328) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 10403029131) (lf 3178789) (lf 7748515306650433257508) (lf 10403029131)) (node (lf 57727112241189) (lf 927847081589604368) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 963886874261880908) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 115455701016658) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981046450943836164) (lf 3342667) (lf 945853785262669874) (lf 10182981046450943836164)) (node (lf 133603213631667) (lf 9298167903037351002136) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1062954524547579912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 6936777487219280986120) (lf 1958123) (lf 1958123))) (node (node (lf 6107389979) (lf 3178869) (lf 107759925002308) (lf 6107389979)) (node (lf 12416524441) (lf 13422362670) (lf 12416524441) (lf 12416524441)) (node (lf 117112082825364) (lf 765702102982148132) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 7748371178268217606156) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 107762072190996) (lf 79187223900077411688054791)) (node (lf 4362346513) (lf 138551552344110) (lf 4362346513) (lf 4362346513)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827035) (lf 891820484734795844) (lf 1827035) (lf 1827035))) (node (node (lf 9887797112474035109892) (lf 3522863) (lf 120957285662756) (lf 9887797112474035109892)) (node (lf 57728185999369) (lf 981902372551442448) (lf 57728185999369) (lf 57728185999369)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6912794663) (lf 1062970465587028060) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3277139) (lf 891813888269008952) (lf 1237015)) (node (lf 103366039732372) (lf 1134992876326207516) (lf 103366039732372) (lf 103366039732372)) (node (lf 12396644407632502259728) (lf 1004410478438940684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255332403) (lf 103363220307976) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537319477269) (lf 3416479) (lf 990902975675990090) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 90166933577764) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 101164465455116) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104127525053) (lf 114358605185036) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 10201096216) (lf 120954064535644) (lf 103914654638221)) (node (lf 16980091067) (lf 13422395464) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817045) (lf 105014769909802) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 120956211920916) (lf 79791760533807327459983364)) (node (lf 1315106069458231330) (lf 963853888912556048) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 98531217821735768159698950) (lf 900825483691229248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 13289119814) (lf 942183) (lf 942183))) (node (node (lf 44531361898505) (lf 3178813) (lf 7674692304856976687146) (lf 44531361898505)) (node (lf 1053944578863022218) (lf 10201169944) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625469003) (lf 860268901815189512) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960491) (lf 6567707497755597504520) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759301653) (lf 3342685) (lf 111063291478076) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 9150539909450900865052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 133605361361107) (lf 860277698713649172) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 115457848393736) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 2056439) (lf 747678909788897300) (lf 872488965)) (node (lf 221207) (lf 12214362166) (lf 221207) (lf 221207)) (node (lf 4362575929) (lf 117661569302606) (lf 4362575929) (lf 4362575929)) (node (lf 68725718556749) (lf 909832140437930040) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 900812294652502148) (lf 3195163) (lf 7453286336677250744356) (lf 900812294652502148)) (node (lf 100616656707719) (lf 622608) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 963880277192048712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1062960569982378058) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3211591) (lf 103366038880306) (lf 12013707411)) (node (lf 1466419) (lf 864774696439644184) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 891787499385962504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639370194860933196) (lf 7674584199774221926408) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 6789122479188201341064) (lf 3260777) (lf 936856482417868868) (lf 6789122479188201341064)) (node (lf 11511308765289750265880) (lf 136350717116456) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51132995510293) (lf 945860935041040404) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393785) (lf 7305577262904345001996) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221601413) (lf 8657838145) (lf 801722104512135188) (lf 13221601413)) (node (lf 1826967) (lf 14227767331) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 138555109113976) (lf 1630403) (lf 1630403)) (node (lf 1135030266232520916) (lf 1004411581171810364) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 13624270987) (lf 3309861) (lf 882795694703280164) (lf 13624270987)) (node (lf 31338833174537) (lf 109956263641104) (lf 31338833174537) (lf 31338833174537)) (node (lf 936859236700815496) (lf 1135023662652096588) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6778560549) (lf 14764728412) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3440975) (lf 11946328114) (lf 117108525670547)) (node (lf 12416606357) (lf 102265050841116) (lf 12416606357) (lf 12416606357)) (node (lf 44535523155985) (lf 860268902083624972) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 97865662087176) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550643867) (lf 3309941) (lf 115462009143366) (lf 12550643867)) (node (lf 136902151184553) (lf 14362001454) (lf 136902151184553) (lf 136902151184553)) (node (lf 12617996332616565440534) (lf 1004410480049553444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 738667312487628812) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355786375) (lf 3260675) (lf 882786898610257940) (lf 13355786375)) (node (lf 12953329821) (lf 119857706909772) (lf 12953329821) (lf 12953329821)) (node (lf 1026930679425286276) (lf 9150539923744552026166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450695248) (lf 945863686705791044) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10470137994) (lf 3162419) (lf 990882085760368676) (lf 10470137994)) (node (lf 101716168319113) (lf 1117015860944044048) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314800843) (lf 9150593983432754987092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 5838675991) (lf 3424597) (lf 7748569360841078079544) (lf 5838675991)) (node (lf 31339772698647) (lf 9297978754052024352796) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329751240) (lf 909804096918732812) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315731) (lf 7453367386077380771848) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237020685) (lf 3359103) (lf 13959495760) (lf 51129237020685)) (node (lf 138001260109995) (lf 109963645616186) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072629275) (lf 14966636582) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084797) (lf 7674692288364302270476) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1335429) (lf 9445872513899808129212) (lf 120955675049996) (lf 1335429)) (node (lf 121506572181645) (lf 954870333855924252) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 119860189937736) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294605) (lf 1004410480989077554) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 92919001325703) (lf 3490065) (lf 990873288862040084) (lf 92919001325703)) (node (lf 11342749829) (lf 864776894657298448) (lf 11342749829) (lf 11342749829)) (node (lf 127008023060679) (lf 981890277923455040) (lf 127008023060679) (lf 127008023060679)) (node (lf 942147) (lf 990900776048754758) (lf 942147) (lf 942147))) (node (node (lf 5435957261) (lf 3408193) (lf 882798992432857130) (lf 5435957261)) (node (lf 3154436111) (lf 119856968712216) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 738665112055087112) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7305577260705321746440) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 120958896275516) (lf 10330320810210796666888)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 765693306889125908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 9127657480) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409392645) (lf 2023663) (lf 7453250299084138692628) (lf 1409392645)) (node (lf 86441664369572614215221262) (lf 12886237248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 138552290541646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121531399715726983244) (lf 12348547128) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 2885787659) (lf 3473693) (lf 7674674287159932289060) (lf 2885787659)) (node (lf 1035927981128999074) (lf 14630469648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874309) (lf 8265069196502723313736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 13959422032) (lf 1990819) (lf 1990819))) (node (node (lf 12013756563) (lf 3342663) (lf 891810590539431986) (lf 12013756563)) (node (lf 11289920815357227327522) (lf 954846689524023320) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 945830694914506760) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484331) (lf 91268592222216) (lf 16980484331) (lf 16980484331))) (node (node (lf 828750302635278472) (lf 3195245) (lf 120959433146436) (lf 828750302635278472)) (node (lf 16711622839) (lf 9297978760649094119464) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262509879316) (lf 14966489108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 666609717644263436) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 8117396136133673811988) (lf 1105927)) (node (lf 1318945) (lf 15033720928) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1116998268757737518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135028616763703452) (lf 12819333180) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 8117477209723059650596) (lf 7453250302387237781643)) (node (lf 2751766537) (lf 117653516156944) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 1008926169741606988) (lf 1663051) (lf 1663051)) (node (lf 129757741613220) (lf 852063) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 117108525703317) (lf 3211601) (lf 7453367412465659838520) (lf 117108525703317)) (node (lf 12685090981) (lf 113260167282716) (lf 12685090981) (lf 12685090981)) (node (lf 53331750395977) (lf 765688908842614796) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181819116) (lf 7305739390291907379208) (lf 17181819116) (lf 17181819116))) (node (node (lf 12550627467) (lf 3424633) (lf 13288505414) (lf 12550627467)) (node (lf 1531963) (lf 16912449582) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 945846088077295652) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 747674510937079820) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 111060607123476) (lf 13355901063)) (node (lf 15101075617) (lf 138546787221571) (lf 15101075617) (lf 15101075617)) (node (lf 47834058006599) (lf 9298276005921082507318) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450596896) (lf 13154115652) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 3154255887) (lf 3326259) (lf 101166210285606) (lf 3154255887)) (node (lf 101166412497032) (lf 7084252369413516525592) (lf 101166412497032) (lf 101166412497032)) (node (lf 1053962173398212802) (lf 9298167939321234718810) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500754985) (lf 6936606350433440595976) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10268893331) (lf 3473751) (lf 12348883000) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834460741651) (lf 1004418175020449804) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867123) (lf 882780300735184904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 120960372670546) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 123157785346106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 860290894329774122) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 8707709956493916209164) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335431) (lf 1007711) (lf 990868890815528972) (lf 1335431)) (node (lf 8117288054694580748428) (lf 11274838056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 13825065036) (lf 532543) (lf 532543)) (node (lf 51133398229021) (lf 12819251250) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 110511187370117) (lf 3277077) (lf 1062930883705405460) (lf 110511187370117)) (node (lf 30239724216359) (lf 819747494782369808) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 9150512907644345892928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349))) (node (node (lf 3422724115) (lf 3547567) (lf 936842187961401386) (lf 3422724115)) (node (lf 91277957943849737030778894) (lf 864774695634190360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162573) (lf 860288693024784392) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330428900450345582600) (lf 3539297) (lf 990895279094595644) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 105564391079976) (lf 31339772715033) (lf 31339772715033)) (node (lf 1744981) (lf 860290892853379092) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 990866692597579784) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 1958079) (lf 8117333085738890510356) (lf 4630683653)) (node (lf 1564833) (lf 13423108168) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 138552693194836) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890977949) (lf 990896933730746424) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 2885902347) (lf 3408159) (lf 7305757420083579682852) (lf 2885902347)) (node (lf 1384489) (lf 864791188308672528) (lf 1384489) (lf 1384489)) (node (lf 12101424440460528091144) (lf 981897974504865868) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852597349) (lf 14093639762) (lf 7852597349) (lf 7852597349))) (node (node (lf 46730922074131) (lf 3195211) (lf 7748569357542543196210) (lf 46730922074131)) (node (lf 12282388627) (lf 8043708241229526974488) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 14966390792) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 7453250292487068925960) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946378251) (lf 3342701) (lf 990899677141106756) (lf 1946378251)) (node (lf 136901614297257) (lf 1008898681950797864) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510330671253) (lf 1062954525352886292) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181909238) (lf 6936714439023520940044) (lf 17181909238) (lf 17181909238)))) (node (node (node (lf 2617368583) (lf 2105569) (lf 846758100785922068) (lf 2617368583)) (node (lf 6509830173) (lf 16643981379) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 7084387493895012302902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778331) (lf 1062954528037240892) (lf 778331) (lf 778331))) (node (node (lf 42333143965709) (lf 3244331) (lf 936838889426518052) (lf 42333143965709)) (node (lf 57727112224777) (lf 963883575726948368) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979623499) (lf 1135030259721961548) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274567) (lf 15839518828) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670533) (lf 3342673) (lf 882806689014251576) (lf 117108525670533)) (node (lf 846777896962130068) (lf 123155772080156) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12396644407632502292552) (lf 1004403881369075724) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 7305757404690416893960) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 3187075) (lf 120959835799626) (lf 1286173)) (node (lf 32439015923739) (lf 12214435894) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917328870719638) (lf 14966620196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 97865930522636) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13745036271623) (lf 3408135) (lf 909808496374530068) (lf 13745036271623)) (node (lf 352291) (lf 1008923975214694486) (lf 352291) (lf 352291)) (node (lf 47833655336967) (lf 900822185156345914) (lf 47833655336967) (lf 47833655336967)) (node (lf 1013431976714698912) (lf 107764958167108) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5301723143) (lf 3506487) (lf 882796793409601574) (lf 5301723143)) (node (lf 10994520702000933650442) (lf 6715371531134182948888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478159274122) (lf 122606552866852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282128667113555558440) (lf 7674476113383164837896) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282159251) (lf 3391835) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 101717107957911) (lf 900805692481929244) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033618214931) (lf 990868890211549196) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 108860778528776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86322065875085) (lf 286736) (lf 990907374527807570) (lf 86322065875085)) (node (lf 68723839311931) (lf 12885524544) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407855819) (lf 891817740988891178) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 8117450174931155845132) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))))
set_option maxRecDepth 524288 in
private def p37181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e4369917900de458c25686df088e015c35d852508ba2484433892d091614ac36991790a4a09f48bd86a30d3e4b8438484fb22d14b8635d845d1242219c4d086d322f21a6c96d87650fee44b496fc35122a14b760768fe6a5b7117496cc73325af249496ac9d3137103a610780e8a59f01b487b827d0d764b3a969c27d0d761b5485c92cf858e0a4a965c06f22c6015c00e92cb22b64b3c968c6d521714b3e02b806f22c6231c43388d300da43dc13e86df058e0aac96492cd86264432965c8cf10ea24a44638867125a1b7c223917b0d761a8c35084ad091a117c2e6859f0b4e16648b952c98d3e1a9418652c78fee1e0a962c0410d764b02961c2d90525238e25488e2a5830b6490f52bf8a16149495ed16901963f9a95dcfe7042e4ae602580eaa56f14ac29991630dbe017424552b3a56616c42d592b5a2ea17d48b952b392ce273494187830fea45d2958c871139a1e0a957d0b9007245ec13d86bb052a149422286bb0d461a8446388cf10ce21d449e892908c24a3c2cf85ad0b4e41548ba91730262166c2f385f522d202e438484eaa55b14ac8bd92a38e4e0cbc14086bb0d4a1a8c34e8e390eca1b5c34d86df0dc2458c87b8079094e4a8c15d92ab8f4e061c1c852a385d63d6493bc11301c9238e47192a322d1238e8bb92ab11c62484433893d088a1a740588027003612b48b184a30a5613a438a910d01923f9c492886d111a1aec058927701c94aae71c8e3d007600fc01a8fe720aa3d64063929491c7238c8bd52a9927a219c4da872e91c7111435d84610b3e1a8401380231c7238f494785ad0b4e41548ba91730b3607649549163095e238c7ac92951fcd4aa601386a10046166c0ec85990d3a006c0098e391c7a128c2eb810304aa08340b281a71eb212ec8bb48e3895e238c7ac52a3a546458c2569176a54f45cc952c5f50b354a8e34e80270036128c29992a1a2e212dc8bb529f927a277c4905277925221d4467892510da26e494f90b90da649dc8bc529f8036004c90f82bf01524a760898f58a537458c94cc53309454a5e36a90b9248300e414a4945804e006c295852d0946458a148c6d122f21b5485c80b1004e004c4a2905505223f9c289924108d94a062cd9172a4831b448bc8709089245ec35d85bf0b7a45d48b987f50bd2499c92084ea85231b5485c894520aa1b448bc8709089209ec8bb86bb0162009c0098e391c7a031c94a8f5908da00cc16f85bf0b7a0a448ba9173118e143c2f48867127a13aa4a2c6d122f21c24224917b0d7602c4009827b089a38dc71d803d128a3f9c064910d08da167c94488c711962334433886d10e2219446d89b9113e273418292770a1e45d42dc928122e607043b181210f061fdc43c52778e121cba4a2c6d122f21c2493b48e383b2179c00d801301520afc05380b11c7238f40d381a104aa033c0669169221a112413f871511c6456c4a286bb0da21b548bc90b90a2600e42758291127a277c4634945804e004c23748e38e2a09fc22482bf0a1a13ac49e894510ce21d446388e3252e42e417590f706260c0a94bc03b04fe1b3c14852958036004c0629291014d4a4e222928f20aa008c0098e391c7a116422e85ad007600d48ba8fe71eb2085c06281652523069c0d08254a51f1b2c01f85b308c14a3635a86a108e521e60a38145001e09640b581f9116222cc43e8879117a229c11b805903394a2e2d58121028d4a263668294a50f1e9c0c385e0a50b097c11b8673117a27c44c952838bce17d48b9844b0ec604842c2528184f6167c2dc917302420a5493fc14724fb233493dc9c3113d49e601c827b0b3e38dc71d81ef03ca07848ba85b922f645cc225876302420a5446388cd10ce21c443288db12c2227c4e6800f060616140a2878302d603f43e785f3046e25fc4f388bea4ef1b2401c827b0a260a5493ac8cb24e721b44dc872ea4e3013c237526f82de1e34936c19d0f7649ae455899d13b549a6211816d0f1e0de43dd88f913e22752930c7db0c0d02be06480e8815b02bc00880ac8ebb1994342473588a24982398c7350d121cc23acc75910521d72933c7090a1e1cca930c72501aa13ea096c7e507e5001e003800524c104ae096812b04a949962ed87a8a4c723bc4ef89c6a4af495c46952618eca0ce22a1c66b0a8524d64c88934a47f48fc46d525f93be24f292ec8671259496e00380010dc20aaa922c007000a491292cc92d24af277c4d5481990a6206292ac50f21a9494e4ef88daa4a3001c001870b0605493e0be8254a2271c2c3849112a49b21c44b3524b8dbe122a924c701248f21ac4d6524587b21d9419d48f390e223ca497c86b125d490e3999241927a48fe4ef89b4a47b48e415548d593c2235291dc875128948e646a89e111b948de4ef88d2a46b23c446fc9d311bd48ce4cc8895938a2252918c181030a00aa917c18302fe00aa916c17902ee00aa21fc427087d48ae03c82baa45324144f889e2844708ec1218222a44f489c8b6852522ad489e289850d22c14896100820d04a9488e11e82450445488625684bb1efd487e13d829094e329c42b98a6ca43b20b441281cf07e92b862ab85590a962b8290dc07100ea095290cc04f08e5485e90b9219005e00cc7d15219a42e3c2c01c8eeea42f00c401b803d1de1485690a901b0a46480a90ac5250a42405a909c26b086d) (ReplayFast.packedGroup 6 0x21d446d8929060a0f5c1a492bd06d2117c2549294a57b031c01186a30d4238e471e859f0b66166482a81870f4e4a5426385e2a503086c079493d861e11548bd88710ec645cc34b86930162008c35d86a30d42238c43c9281124224a44338875127a233c27585e70b3616ec82a803f255a1b4c96090b8a55b45ec4388765225a1a4c8bc86d725371aec94d529388aa45ec43886990d2e1a4c347830f0a1a238c93c92930dad4a6e39987f725bd4a4e01d92e090e30c3c43891790da2456c94992a722ea4a6c88680c901aa4bd2953c5230a124af294dc6bb10e245e496486d321724b04467887512524a4c368915b088a0c3c011801b22f61a8c34e92a722d2032c94b8fe708be146425484ad253645c2953c6bb10e245e496486d321724b044638867134224f494986d122b6111413d830f0162006c00986a50d461a7471c8e3d0a1a140438a8fe722e21a6c06380c50dbe1b848b190f7057a131c25284a3030e029c295825509da19ec13685e70e72195294bc6a30d42167c2d392a6a52721c48bc92798d7645ec18786d122b6238c43c892910ea233c36990b904f64b249614871861e45ec35d927921721b548ad92bf11c621e4490892510ce21b443889b922d203549774879888a117422c803b0b3e3f9c063929290e321c4384830f24f242e436a915b257e1114058801b22f61aec49e89a109d214ac44f91630dbe12b434d928110f245444a2c7f70e65227e351869d098e128a43cc28106a244b2438c709061e49e485c86d522b64afc22280b122f61aec34e9171096e4a0439587f722a221e4433893d10e213a4265894490f31b548ad844522f6248494792ce90e345ec35d8709061e49e485c86d522b64afc25b92810e561fdc8a887f522ea1114058802300361a8c350869d1c6e38ec43288ef127a25844d084eb09d2179c29584a7252e166c2cf85bb08b241544928927007e21b4438888d113e0d448968281023e0cec95681c710f14a5e2e686d522b611148b985a70b0604a4090912d06aa4152940c4450162008c35d86a30d4226d44dc886710da24f449284eb08b2179c2cf85a7250149e6393830f0d7609ec14586d7068611243848291099213148b891630a0a1b7c397869b11a726d44ef89a086870c3c8b480cb1fce00e406a910d0e161c9c14586d704f602c400986bb0d464a5c46588cd10da21c44dc889f0e5e147c293917122ea1324236859f0b7216fc8b99055024249e40a3430fa2f61aec35286a30d3e234c97290b904f64b148ad86d1009245e401592e920aa00f4978830f21ee1b8496988c7119a219c43889a106864bde22487090d350c3e8bd88d30d4a1a8c97290b9258a456c024802b25e20b641874343868645a2978c7630eca45cc09d912ca5671fd42d88782861f4b9485c92e920aa00f48bd88d304f61aec14988c710ce268446688710d4a1a8c962915b009200ac36891790d3a38f4187910d0e164acc8b484490d361b7c8b182bd098a1294236858d250d4ace35d86a30d3e0d0e95984fc861f234c97290b9258a456c9749055007a09ec35d8293118e219c47786a50d460124015811d0d4a1a7c18783d706760d0c89652e991a61a94351917b25ca42e4962915b009200ac08e827b0d761a7c097912d0eca4bc414788c710ce23bc19d83d725d20c4488652e9a5ca42e413d917b11a61a9435192c522b60124015812f225a1d9408e86bb0da245e4978828f118e219c098917325d226842cf844b0e161a6c36f9163098a11b2147c27b051d4bc697282d92171490613d9240a5d3112c46388cd10ce21c44b089cd0b0a1e0c96385e70fd61fd48a891750b7e086432b52c5a5e245ec351869f258a231c433896125d2010c0228fe720aa143429185b322d245d494184fca5d34b14467887512522334438889f25ca42e4020844511a645ec35d86a50d4600ac08e92e920aa16cc22f81450952062c05352f59fce4bce2869168a5d3047446788751252231c4338961088a45ec35d812f026244b48b987650b4e160c22f85cd25d14b1697292c521714bc697290b90082111413d917b0d764bc4022905525e64a3a978d2e52172010413d88d322f61aec35286a300564bc4979c92910ea233c96152eb84f60a52972c8d30d4a1a8c023802b0da645e436a915b22f61aec9728fe70a4a00ec97592f1888a4a3c23090550b4e04c48b952eb8daa456c36991790a4a1a943518047005604748bd86bb0d3e2484492886710da23bc4dc92eb06a244b4140876506760f5c18792efa21a4bb6385872ea5d71b4c8bc917b22a21fdc39852e98d461a7425484ad25cf12948b152e5808e03b2965c26d036548f64938871113e051a469d2cb259245e44699151247a1b548ad803f259f0d7482a523da5964b248bc88d322a21a9434f8e391c7a42e401c8fe7247a4434967830ea47b4b2c85c806d21ee0b1c964917904fa01bc8b186df00ae0c4c91e9250a5931b4c36890b90082456a469c06d21ee0b3435d917b00ae01b487b806f22c61b7c00e92cb2592443497290b90daa456c25688d310ce26ac37f48d38e16000c13e86a50d42234a972c70b000609f48bd86bb0d4a1a84163828f118e219c469c8d311b623bc1568305248a0dac1eb834922594b2e9658fe725c7004407652cf80d601a400880e907da0952965d2cb00da43dc969915b259e)) (q (ReplayFast.packedGroup 6 0x6ba5c7cb8f190a0ff4651530188a604c42cc52ff8fba0fd297ec70b04fe2212496c85312594bee2298598a5f31b4c07952f78dbe0174380809325e326c4443c991110d489641d883924490fde21483f6a5df10a43ee83f6a5d3109c1378438a5cf1b0438052e584fe02dc17f445b888a116a970c27f016e0c12342c56d10be1a1296fd2df237212d48d152df897612bc8e950099fce06547da444190c611027fccff920123ffc2859020a0133fe4804850920054b4e25d86c108bd403614182e907220af2804c50f1ff3403480485211ff14b4641788250f8d4b3e0be85e0a383144428691c0a59300ec95f52c58472090c0d852c384fe030c18252bf8d8e1182494c99112514af611c8243036d259e090803d0b564a2493e81449143264445042938d9a09ec4b389611386277c46689c705260eac3c052bb9256228e48988a2a56f01540794e378de238da95ac86304ee10fa20bc41710ae10fa957c849086d4ab622285170d8e1172954c6c500664baa4a2c6c512894a9e364870b04fe02dc920830324a6231a952c8ef11314a8e227866b0cd2129a0dcc86303714a6e061830291df277c47741b98cca09dc34241b5836a08ec0dc529982b6172a94bc13b0b390dde2118376a52b1a5c4915293806a1172941c04d01e54a0606584f891cb27c44725279932a22ce4f388b2a4e705f40db429b8fb21f5c35c40f385060a6a077c0ef002603ca15cc285057148ae06584fa9c6f0a149154cb5884e21741dd8440977f109c2204bbb838617ca5bfc0cb09f929de3ef858f0c0d26e648d899b933a266a4d6c7d5038e0f92496c7471081238e33286490d01234e33384290fce2102113c05308dd08961128239044d221634d88d30e6521f62d9811f028d21ee361829290eb1b9c032848c90db487c433c0910eef232434bc9e11109023e04791768bff010c075429183be195a047c2911eb21a5c85c82df0bfe1aec43a86d122f2487c465886d1372231c43389a1011e45a4384827b0f9245ec17b8baf0e5a1dec3bb8ba725ee118c37a8ba090f3077c2f387eb0cad21d61488f590d2e42e416f827b0bfe1aec14982911eb2456c25d85ff011e45a4224917b0d76233c43a892908ba117c28685090b663f9c8ba905510e3012c10b80f28d2f0a447ac82e50d2d21ae3ee88408f931f243e2c8270f891c0e10d80f08d2f1b4c8bc8e3b1c6e45ec1488f590daa456c25d85ff011e45a4285870908921aec22e892310d626b4492886d13721a5c8b886bb0dfe1c0c39586dd0db61ec43fa87ed104627bc43e89930cde0a645dd856d177d1a5e36a854909aa0a645dd45ff806a00cc968915a811f1a5c8bd86a30d3e023c22284470896456c8b191730da245e427e84fb0bea17fc299917522e21fd428d8a7710a62042047c69705223d6435d86a30d3e023c8ad86d50da242e48bc84fb10e23f9c027869701d921c629582df243e231c464886710d624b44ab887122e2158e25e851f0ac521c695b8533096a458a2e7d2d51195023e34b86a30d3e023c27e417192e227c4452408f811e45d48bd88790d2e0a447ac84bb10e22484433892d08aa1a8c34f869d09f64adc8b884d50a2a32b42e085cb0ae218042c4813d195e05c402b805d25cd05c622a829122f61a5c7ac84bb10e22484433892d256e1354295892310d62214351869d2496458c0b884a502de01e404982d321ed05c61488f590d461a7471c8e3d1c76458c2e784a50a7e25c403b807910fa095487b88a504ae0b4c0cc8092811f45ec43c869705223d6425d8871124621ac442892110ce258449684550d461a7c71b8e3b11c6179c2fa928322e641543b185850b02002c0b8812709f64adc8b884d5011e146495d410f842e03aa047c60d195a190c320863b16fe32d4659825f108e19cc9428997021e21ec04788a90331238e34b86a30d3e13f22b1c1150ac521e62d985ad0b4e41548ba917302624a5a438c6bb0d461a7c22f85ad0b4e4ad427e469785223d648bd86bb0046032c7f3802f0d2e456c22284bb10e221e422f92a7252e45d2438c2911eb2032c7f3802f0d7624a443a88cf10e245e436990b911b70b7c90f4871924a21b44dc888d1242219c4d0892d05223d6434b915b097611140658fe7005e035488680b122f64afc957870b061e4a6c8b8912d256e4a8a34bc2911eb2032c7f3802f01aa443413f80b10046006c8bd86bb0d461a7436a86d1217245e416f870b243e231c465886710da268444689b9061e45c41a191750d2e45cc22587630d361b7c8b184c325311a5e35186a10b724a921a1c7f50a4e1cca187c02f0a3e0454072429191b6456c36a86d1217245e41a1830f11b6456c368917922f621c43b191730d2e1a4c05880230d761a8c350829108c613242cd91710bce141495484ea91b721c434b917b11b645d42d686bb061e4a9c4718459124a21b44dc845524f24ab246dd17b10e21d8c8b986970d260c3c01186bb0d461a8446d916901964a5c2fa8fe70b3a00ec2e6928122e2146425b927908b245e49398924a50345ec3b191730bea1a5c34786bb0d461a7c27b852b0a66458c256845f090e24f692e892091b745ec4388765225a1d8c8b986990d2e1a4c18780b10046004c35d86a50d4238e471e92931fce031c064910d127a142c280917922e21b4c96490b925024bac46388cf10ce) (q (ReplayFast.packedGroup 6 0x212c33949f98d8a4aca4fbc6cd258d0d0e362834293eb0e8c93449f38cca4cc24f8c65f263d27be28991c093cf1494964492d806a4b4a3ecc7d9125911ce228847293cb2bfc58149e1883e4aba4b3c27b12cd277e22292be93b3111494949d38e2a4a6a4e6c65f17752716223924a933b00f494449918d9a4baa43dc27b10f503a602180e890fb00fc43e49838d864b02146c27b05190c0613f8300860b09fc182430384fe0c0a276c44909d919d632e8674890f111c243448d888e12321bcc42306f10ab613e82ac855309f415442ab84fa0aaa274c44909d10dee211837a863f109418f42ff84fe0bfa19dc28106750cde1408336923f107c9094437883e10da22ec44508b91166222845888c3111423045838896160a244c4470911122e223848a891f111c2474581889616022c3c44b0b0d17ce32f85f28a5f198c29748af923e22ba48ec91f1239243648f890c9203247c48048e7923e239a456c91f115908de4ce82369173267445c4953933a254a489c99d1305225e4ce889691572674455400f9226003a468c91311a1224648988909113244c44448f7922623da439c99110e525764c8895c911f26444474969932225a243bc9c510ed25464e289509277271449d496f93b225ba4bac9d912e924e64ec89389387279c4f2497f93ce25fa4b6c9e712d925264f38948920f279c48349a193e2268243fc9f110fd25f64f8897c92e327c44b8494b93e2252a482c9f1120923e64f888f89383270c4e6498d93862632488c9c31221240e4e189029317274c4c5495993a625624a0c9d3128123ae4e988ea911b274c446474593c21d124abc9e112ad23a64f088e89187277c461486593be21924b0c9df12c1208e4fb8822935327ec41149a793e6208a4d2c9f91045268e4fa8822934327bc411474593821d1234dc9a50d3523164d1869a9187268434d48c193521a6a45ec9a70d3508de4618236915f231411b4881918208da43fc8bd046d072645781c880cf21fc03348779102019a007c877001d21ce439800e90df21bc007486990d2003a432c865001d0a5613d86c505294d7602985bf26ad0f9621083e487cf10841f345f18cbe17c22e8c6610ba1174e33085d28a63198c29844e78892139a275c44909d5139622484e48b0b112c2c2535b8cba19ca337c65d0cdd19c632e8670a67f113499f52618cce4982999c26b26654c76214931ca637113498d46858cca1a125dcc2eb1771110613b8440976b19945da5307850a4c1a90cc44d24312c9e2268b26a59f19a4967530f850e4c3a97fc42925fd4c2e229930aa5871c54961528188a24a0294bc773252d2dfe2288b7ea51f111494753598d924902471c27111c5227e037889e935b10844d6522b88a248aa43ac44710e94a36027928c844f11341135271889a49c253bc66714ed04b6214812c8a8f19ac2a34309850e0c22186c28706190c2e143830a88e31134238446f889a11ba301c6670c0511b6226846ca6af1134239446b889a11aa27fc45109fd13e622884f889ef114427b45418cd615022a2c66b0a890e3e215838e872710ac1c9439588560e522cac4530b290fe621483f887e710a41f943f188520fc215dc28505750ade14282b6857b0a1415e459d88a616722cbc4530b2d0ad614282b4894b113c25245e58cd217922f1c6690bc5178633485e0871b10ac1c6439188560e421a4c28906910c461438310894f113c25344a3889e128a24fc44f093d128622784a089f7114427d44fd88a213f22cdc4530b35177633485dc8bbf19a42ef443b884e10ea21ec427087910e621384388d031994340460b8cce182a303c6670c0d181633386048c13199c304467f8cca19fa33ec6650cf91a0e3328682a673113c99c52838da64a0a982c4532609105e1378416a50f19a494352ab88564aaa9aac11f06724a940a3535383324d464cb88a993b222a245fc8bf046d4d3e01f845ea69b051c95d845e92f326744bc48fd93b223f29a5c7812693117c9a3c929139d4d1608f8b32a68709bc21f53419142273a99fc6d108e54cf639b87390d7149860ec9260a67701b403c84d0a67301e437884a6a66f0a243ee87d70691117e222845ea66b006435180f2a66719744278672a663191c340532fa65e16ac2d39066a65f42242d991b0a65b1f6c32288148b33114c2cc532b82fa4c4a994c69d01e54c9e12e83fd038207da8d9c5ab23654c9642586271642097c991c99f264307dc45dc91f11754c7e0e387d50ae617c298ec7dd07e519de32e8676a637012423853198e921d1c35c4bb3932e275e4ec89d69643197412f86270ce52bfe5908bb316020e7457f4bb387520e8c5d94b2187560e841d38b20a62f4c5c98c81f103e63bba98ccf1d03da3c1298bcf131dee07bc7b452b780da011405251ff8daa4ada8e1d09b238616a48ff4b33888a00fc0a292bb08bd16663b9859896072ccc5815315a61a2d82989c6690f46125c2f14dc59b8a3b2c2d48e848b3304ec2cc531190a624b498186b8a61f114439286b8a61b302c1fe8bf887eb10a41fa4c698472090c0d74bb9808e01b40524bb584ea1a02599cb33074a0e6c5da4b3397720e7c6344b2780aa11ca581cb2716060e645994c85990a09b41218220a61704c42cd5309a6064c1e03682baa60b199c3348594a6071bbc375884086730a0419c4c8584da) (ReplayFast.packedGroup 6 0x8fca6c84650eba2b445708cb70a9e2b4aa6cd4e329b211baa71c42b29c31bc403c82bca9b31524416823f0eba536441d87bf09a652341768ae329bf38e477087b51da9537635394db80360af2a6cc83f04a210ac2a28493092a0af2a6bc71b16fd535641a882d0fd620443c186d10b3e4d5aa69c4c52635534605394cf803603aaa66c5330e69532e36f8486a99317d45bf54c780de1292a62c0b901cd530e407821b083553060ef841aa97f077c3f5841a963f10ac2138c5107462c7aa5ec41916a152ee214842b297304ec3b98348a96f012423754b597aa0c9455d549f8852527aa59c429084e4c54a588155163552c62158427295f302c1cd8be8a95b044c54a54ab88524ec2a54c39d073605149a08780a94f1af439743d387a61f1aa52c3d929471c2c97054a1911a232aa4ad495243d527e0648308a93b12d436f805d091949f601e814524fa487aa4dc4ad0dbe4b9aa4cc7690252160aa4bd2eb292b1e04a49c9c1119952463b28780a91f056c0d9548d885601b415a53eb8ad64faaa45c4210fa22682a44c8f912294e5e4309396a90f21643ab53cb8ee24f2aa42c7d11005520e01e828ca79f04049e7548182fa06c2a3fd2cf28fb209c41b8756a8f71e340b785d2a84309a407c94210ced10e61398438a8f300cc16d86cd0eef024c3bb921ea8ef076c3f38606a8eb21443e15419908e5062a39c265011215749eb41bf81ba06fc0fc547183821f441f2546f8f4a0e52a36c84f28d709a42ae8676a8d31e540ba8378a8cf05bc3c685d0a8cb23444605463865e0d9a9c8c40127213c9e79382e505ae42f2793cf5b05b23c9a480c6771ff224044cf5461a45e00ac19f8390a8bf48c42f1545d809a0bdaa28c861177d48561d194509ff30e8c0b6878f06f127be7fc89ef242a469aa2dc1f103e63ed2624d45b189218545b1545b8c2618b45ae5459830e1792a2bc7cf26215156132819ca8a71e343dc4be582da05bc5f2545182da50f2a27c1cb043904d609c813504a951362c88654a89705bca1e5449a3c6406c28691baa88f16242ee5445a42a46daa21c4c927ed51069c9817b06a606caa1fc6290c56188c5c8543d90964e9613293a4a877073c672c40d04392bbe13886490cfd110621583b908812b8e6728aef0a9a2b8a672c55b0a9e33929f7c1050e964fbaa1cc1cf07ed50de412875aa86b02249ee5433898a0bcaa09c1752825082e105812aa8630324a17c71d06194f6620893d8a85b1f549c74ad18a9a156c2ab8ad0a85716242f054298cba05bc9698676a84f02240ce486390c61a02a12c7cf100523fe0ce88ab11fd508e02280a6a84314bca0fc9511331507631282652831506e0c385e2a8334d6c9848800a82f24044d45311908e4c42a0ac45308a21812a09c79506ed4ea69d4894ea82320944148609048a150a9c8c1c10fa24e440fc540f91522202a06c421120a21fc1f28167065e0e42462d2471189502e0729409912224aa9f0c07d27c1501e138867ea80b09c43425403809e4cfa9e6c4292799500602292c900554ffe8ce905d0b66460a9fec1ab008a4fee96480a4a7f34c249ad53f7809211b29fac6ed09494f5612f814327aa2c829f9c1db07e94fc64ba8996a7df12542a253eda73e117a9c2c85527094fae42f875ca7d31d1c18653e792e2264c33b476d8eda1ea29bcc85526f14f960b58169067223cc43753b383824eca9f1c1cb039a00aa9f0c29d05e94f7e0be85e2a76710049d953dd82da06729edc97f12994f660e792eea7af19dc9ead351033d26fe44889bea7a71e7c42053d189b24f3e3a1852ea79b1f841fa93cb8eda21029e4c26f278f218421f53c5a48e23229e1c91b133619da3f2c7e507ed4f0643293bf918e4baa9dec93909814eee12d93b7277310043c953b78c5a211c33a53b583824ece3e883e6a7631c74185524f8cd2493a9d7c8610eb54eb640189179386245a49dc93b13314eae0a981490055254e4a989a4a75325d42e953a78b124b3a9d2c67726a206724dbd247136d4e8e027846c912722a444953a1a43e4e7e468892aa73b1f5426c85f2a6d710dc9b5819ca73748bc1c95399820214c29cbc273079a2efa9cac60b0c12162432c521382ea174a3c9c7d103821084316884704be19744c98995120a22cc4e183e707ca07dc0fc88031002484c05b870b0eca047c06f872f136a494c47788c306060ce43c9874113414e4e0bd8390917f22cc45f5391900622ee45d89eca71f071c2f9538d847a092c0d8538b82f60e4a9c4c06d05714c469888674a70f1b44235538584e2192c341538383a218229c0c6f10949173e9ac85cf0e654dfe0ed87e70c114df641b85e2915b22b44c2537b912e246a9bcc64b26d14dde4dc8674a6eb05ec0d9537380864dc606580f0a6df07e493c8674a6db1f6c304536b9156246a9b4c2710d014d9e96480a8a6cb070c3e785730be122de44a88b6a6c7493449353618f9e17c29afc9750ba14cc64e189a6a63f092c0db531190064c264e18994a5ef109c22052db82de0662969c87f13254b26034806b04a94b0643988bca57f09cc5df52b3846e2692957c74b0a894a6e00d80a4a5271b2c9a552898922178a942c53f094d49a6423924b8c5a4d6a909c8010d8a200a8e0c2852621403680682b8977719749424b03888a4b6a57fc4b525ed27ee14293088ce7)))) (q (q (ReplayFast.packedGroup 6 0x34b415f92e7135623bc1aa835d1a3649146914d2d88564ca415b4889895a12ec69642fd911226cc6a882fd006a00fc6308d0f06b6347ca7e82e325cd0bf673f8d5129c6537474582bf05d22224495845f085220b441d84270f820bf46c7949b1d3a1ed42d685b31d2a36941ae8217262a3932a4dc8891366543a6c7c9b31b1d0bf64d984450852544c7228d1f1c5a37d46ae86df293609fc089877915522a9417e88c0aa27544ca878e9d1a5a1ed40898abaa9bb10aca6e55139ad2362c3da949a9b1f38b436f8d8ea9bb1a7414c82b69d5b1a9c39d4e8b88560ad400880f29cff10a4215830b29ba0c226f2cde51cfe1b2c7754de58d821afc7414d5185d652324bbc70112ee354436186c11b99354673f86cf1bc925de4bb8ed49a632e641928b9e92ef37b46ed8ead2a2611140208d31243e233c46488871252491c6a884bb125a167c2d985ad0b4e3a2ca8a86fe92a325444bb5515a9c610ac36c86df056e0af46d28e95078e004402b801d02ca024408982171ad13a2e25d94e30856545436c86df057a38b46d28e951d16004402b801d28f252ec0c5836104320592a8ac4bb29f3537c9734d519bb60104698921f1192491ca718c611a7653e437e86ff0f6a12b47164d318082111413d842908560afc16f82b5056e52346a88c6100361a9c68d83110eca346497588c724ba230c38a8d30aa230da4a8683609d5b37b438095111cea538c75655119bda376ca8a95111366545e468828eaa2b0afc16f948d1a95544e3808e74aa2337b4a718e9d2a1f1b7c37f550d885210aca85c12f069154260b7945324d749ac0cc55078ff21e0aa82c71b2455540e0ef8658aa0317d42ca53458b664d12a7fc05d012553f66a587b51a3d0b6e01e819505b61ddaa7dc113012153e6176948ca9ef0b7c0198e00a9eb1ca446154f3a7da487a6a8c42908560ad415b801d1aa153c625686df1c0153be6d7828e9b07360c49154ed8dbe36baa74c0c90621539e35386d9245614ac2454ead895a3a3a6c7ce2d095a1bfa698d4e308560ad415b948d00ae006c3538d2d1a6213ec2568d478a562712630d4e308561b6436f82bd00da34b219ac83f105a1d5a199c70b088a0a04214842b0a16030c22e89211186219419a833318c1345636f84b51b5d32de2148c9b8e4a03541884c6d92f2269259ecd6d0b052cbe282872e8e0337b4a7187010d761b54368842b0d3a0adc15f82bd00da10a434f801b06221a8400e8349165e015c76a8e8f08520c447028ddb096a00cc770827f0dbe111c59e887b118e497446189c50e2a1c2c29584fb1d592cf63b28e1e965f352c6a38d2d1a86345468c8d1b0e16111c36f827b0eca230c463828e8efb1c2c46147018e021df2591c01108dd2b4638a84e88efb20fc4168d3b009211bc264875a8e031c046f6882d085620ec213807d196e2b443be8db318da1f1c71c8195165e2c8c1ce8b3c98db01f45688d8f05d2376c76a877d1b6612a416f86c329c63a3c02e86df29ce53a23beced500fa2b44029935d26ae3b84766859f0b7a1afc75e876318da0d6c6c78ddb057e0d643be4c6d905a20ec3df842b084e38e4a6f8b3d193631b2a75c01526ad32de03e94e3085210ac113927108de00440098015005a015415a82bd057e1a9c3548311069232dc76a8e8f1bb636cc7028e1f088e017413d86c3016e047c6e854d98d4e13ea64dc39b0746326a70ec83f105a1d6a6aac2df10f53546354834895a3093411f81b100a638749ab47019bda20b4215883b084e35545688e1d0e02363c3e389e51c711c066f68ad129b234ec6aa8d5108de1c046d9805d057e12a476a8ee10dbe539c35f94e993661bfaa73c031057e22244688093032a38e4174887b1bb553969268932a9b337b4a718e8e8e0335546a8846f15a212a42cf94e326ba16f469d8e8f047e20b43408247106a181c41d87bf057e3b547708ecd1d7a1b7c35f87630e02537c17483591bb61df672b803310f61fe495888cc8e031afc38089af13821df4314861d19e9520e019887a9c3b093411f815b03612b465688d551aa238742374d8f905a10ac41d84271b1d38762648eb49c370f949614dbb8cc6040411b4a8995120e745454d8f8f7e0f526a8d4e3085210ac0088013002a00b4029804900aa013c15a82bd057e1a9c35486d9069232dc7478d511b76343c6c786c3096a380690f8daf9192360e92386fe9aa334ec223842908560d2402e859f1c3e376c13d811f1a1221ec90f86cd1dd5342646388cf10ca228406e8146996f10a41888d831ad234246a88cb7096a017427d887b0a56231c92e89c49aab538c214842b164e4d5c23580110026005401680530092013c15a82bd057e1a9c35486d9062235e441d824d0bc64bec214842b06923a3c2238d551b76343c6c78d951b3236bc361805d04f602dc0948dd195a6487a6aace05088e02dc6aa8d3a9adb25a44674d558952376c02e842908560d2413d8d5524ba21942468121023e173497d8e1c9aab231ca414ad1a9c610a441f8251085615242a28ad1164e4d5c0088013002a00b40298049009e0ad415e82bf0d4e1aa418884fb069232dc2838da91d0e38046988dd11c36111c13f80b700ba047c5699482996f360c6a78d691ab235b46848d511aaa111c140811f00ba030c43d8ad390e6233a568c54904a220fca718545105a) (q (ReplayFast.packedGroup 6 0x387c02086cf25d6232c96a88c711de494c6c382ff1b2a32dc6b48d351b5236fc382850b0e5d0bfe1ec8dcd06020bfc3498de9801a0cea6e6c3130125367e38d873a9b0f010436792eb118e23bc9298093023e361c1ec833b0d26366e18983009b0f527c7024d73919e24a42304d65923a27726aec9c11375341619d88f71181243e477890e98bf024c20e831706324aca5b4c40317f5017e13e80bb00be003a456c4290856109c62f8c6308062da2194c5e90b090aa615483291bb51d86432889886530ca41aa87612976024c13e8351069a22b46828e291b3638d46ae8e27088a00fc2d987630242527c6d08df5138e273c3858961118624a42c186d90dce4a3c22f85cd1c5a145c28584a9093e38cc2998e2e9a0b22b41a8832906aa1d84a5d8d051aca3924a4f8b1f1bf534166828d4f1b3e527c58f8d949a0b20b43938835102634146bc8427293e35cc6fb87f7085e30326b9c1210ec616cc01f8093084e0c4c6b994a9178935ce2158bc09a0b35cc729949f163e380a456c34d06a2362c7308e45293e2c7c707432985520ca44568d051b0e0d3472183511cbe527c58f8e0c9a0b1d846824d43a46e0aaa682d4ab297610a4416883b084e0d541a8834d1a0a36547018df51bee00fc6a1928b0f82382c3da930c9a871d8c2d988a1139e1e043da8e0a9a0b024c21484271a0a366c71385b306262f345e28bc30b920ffc1fe8bd70c9a2d2a682cb1f01260c4c416883b084e1f0472e87b5296a315a456ce81295637ec1a8834d1c922c7c71447618552024c21387610d961b146e68e8106a20d34a558e491c5222b46fd476185523a0c36383298126109c6f48eed06a20d34a558e611c8a22b470742a985521b3c73a42a985520ca473a8d051b1639d419482a91a0a353ca5d8d730b52048467e8041085210ac21387631c26487c6f688cf119a22844e08145028e1e043c182590ec13416a5d80931b663b1477582c10b5204846828041243e37b446788a1125205140a3845f031606540ef84a91c2a350a726c0411c26487a71fc023002a03b270cc0431112029a70ac04329a1384e16080928ec30e8c1d487610802317a6ffc80f0e751d86a5d832f085210ac21383a30752317c63281c10b9218340fc88b1120a0f94a3887610f0537b690f8de58ec616ac090844b012609f420e88c7119e23344b088a11382160c2c2928b028a1e043c1878d02de1f3c31081c304b221143dd926f13b6016c489823710ca02f42f94da18b561d8c9634329aa1a1abc1a78353065235947148d351bf62c7c7244d8f8e161cb258fc093084e22b6189842f17890ca604980410652274446883358582487a194cd7906a60d3ca8686af29760cd44568d350652381472b875f0f06012c020809304fa26443fc88c724a60c4c58f89d31c7e38bc6a8c21726e12c7e0498427085e0c4c58f815b18a90ca602080931c8a398470782c3243e232c475842f06260ca269ac42929d122b6a5d83352a1a1d7c3c08ee0866b3b842d38ebc85530a2ca5d8093058e1b841548041066a54343af834f10f6233446489c1248e22b469a84bb0dfd22b604986e1115a53e269acd351a9653f42d38780915b12b42548093053a0bc445649cd8f6a1e02456c045015201bc74743359b660aa4020844501261b8416394bb04fa21ec46388cf119a228449489c1066a16cc947892d1d7a258409087632516051446185830b0a1e043c1825902de137c3e7861f139a1ed4456819c866b362c19a949f1c1d0cd60208093058e21eca5d8ebd119e228404986e1085210ac09085a9028e077c19a83491a53005401180ea866b1d7c222809304fa231c4b088c30b0a1c2c38a85e71dda535c75842a981260b1c1478d65118e232c464923711d6491c6a88d29066a010c04986e1058e35a46fd86ff0dfa12a404986e1058e0c4c15583290552015c1ce80a9014e0f1c7144d51918e48dc6b280930dc20b1c02d82ab1aa23a046b483131bf535a6214871d29d1354604982c70dc2232492388cd13821bf474194bb1cde1ed43b18e2906960d3c7248da10b5627da1a1c70b0685347e2f484ea9a37024497886fe9a332f6c0ba837a9a1f0e6c5534c61a43e4e7c22e49778022222600d80ec8e03077c07540938e0237b40498976866724d445e42fda56224ca04ac0dd10c9024e76a8de51aa2538c73f8d0f057e0ba40498e651a5202544d589b111de221c25a8dfb1c52363c0188da11d060d541ae8e15248a392204ad4e31cca354469484b50dbe0afc6f286fe8127343c17482bf1cfe3544a7184290856222417e8c61006a346c0498e2d1bea346436f805d01da03bc058801b0046032c15e8e2f0d3a1a9c35487150692384c1998e430e76106471386ff07b226ac92983048127538c6a8888905fa343c1748c611a3600d422282bf1cfe10a42158d8f1bfe09fc68f8093012a015c08982bd1ad21aa436c80ed0046032c74e83491d0e1ed470c871525ce1d944624d1f905a20ec3e08d1f1d39363e416883b29fe1f042158427296234b61d183a917b5347e3da94b09a370a5c6874d199c5a357402e94fa9a1f10ac15a80111a5931866a88d1f105a10ac41d87c11a9653f46308011052e0ad2630cd191aa23184a7188891a5a0afc97389b11252117c2d98d0f06ba52cc6914d199cfe354468c8c6129c62224016803f1a1e) (ReplayFast.packedGroup 6 0x13ec29588ed1bf61d622b1d1e5022602e428980e4861f424478d869f0d761a747da8729195a0c3c815907f05be13ec90f852b118e233c92e895d11da41d42998563210d0c3e34f86bb0d3a409418790769aab193c32c8d0983a2182a187c4fd09f60b7c90f88c724ba14ac47685e712c21d8c18785870b9a1294838430f85be487c463925d0a5623b4006907105be487c467888f061e14cc8404cada13e40a483e876305be2cbc27e84fb118e233c2f3852b24ba258444388ed20e6129429985cd210a161c25e811500160242394c72921252cf642692b2965f0b7ca414729995a4092040c709165d01fe350869f0d761a7401680150026004422585711ba201fc04087291f723e8c7dd827b0ec6355446388cd24a649744b089c113ee3eac6848fb10e12230c36f8faf094a173459e8fa71be63e94961928707ae0d226f9c6a1002a0fa494383489a1313f427d85e70a56160447685cd094a3eba394c72921252cf616f876302522cf4a4147298d3e1aec34e90251bee0b7c90f88c724ba1ca48438cad20fe13ec299852b11da41d2656c2df243e23ee46592d511f51ca616f921f11964b54394907711f71c24289872e8e531d8c16f921f118e258492e84fd09f6179c29585850b02002c2e684a51be641c2196c0b90e1237d2040c69f0d763c7c7858f211dde1d8c9ac88c7119e23344b0888f13821e0c3c089f70fd61fd43da8f131e3a3c441a58f0f1b0e179c27e86571e32077c05c851301cd01fe34f86bb0d3a00b400980111c0601fc79887630242112c13d80811e12370c2c185850b9a179c25284fd1df63bf436f87090bd21a6c78289c124f61e0c94587eb052102067cc876302424d6446388cf119a258445089c10b0a4a2c3c189f90bce077c3f586571f2901fe3b181210d3e1aec2258e0b1a1201fc13d82df243e231c46788cd12c2228444789c10b0a4a2c3c185e703be07bc3f584fd0cae480c04091de80ff1d8c090869f0d761a7422590eb065a0a0403f88a112d24a2c71384b500ba32b406e8872865b37dc34f869d21620cb44b18965125e25043948513215e13ec299852b215a23b636f84b500ba122a394cdf721621a7465684b5215a128c6ac852b215e02e438484e8865b160c2c285cd0bce129427e90ad1c1a42ba03fc07f11322584709407f939e1d8c3c087ad0f6a43ac3c187ed1c520484225928b028a07940f0818d1c1e493485988f505020ce419d807f0dee1bec34d8729195901fe1eb884500fe1b8434d870b062242aa03fc8ed06f223ec47c8907122a0f9c21b80b710de01fc1964e299b4207b44e788a12515389e2c185cd094a4342684c69d0d7634243b181211c4e271c4e789611142160c94581450b9a07b46098195094a12d485a834b217d389e34e86bb1a121d8c34f87810f6a384c4b588a3251607b4860834b011d384e3b181211c1f160c2c285cd0bce129427e90eb21aa4344706c513096a32b2684c121089609ec16f8d09243d382e3b181211f920b7c90f88c7119e23344b088a11382161494587830bce077c3f586210cae405a701d01d1c06482a46ac8d510d1380e7cd81210d7600b42258df721da09ec16f921f118e233c44780811c0647ca040c0b90a26219407280811959380e60984b523ca37ee6ac91d69bef147c25e8cac9beb144c2744df3896a2712684c8cf114205146848083182534266848c209ba3424490481210d7600b43b1920721d209ec6e1899d0b0a233c46685e711422704945878313f2077c3f586572401370e13d896b1b7f23444ce4dad914605126d4c52508b9362e3d394589ab31a7c34e85330946006c27d4d4f893e129c03784d49a0f02e43848513248613a2475c03900663be219ac12906760cd497548d78d164baa45fc2ab065623ac46b43df8bea4c2a0dfc2a9037e0d9a17fc33b10fa10043c142fb8d9e39320dfcddb05f6167c15481bf1ab2353c6c58765023e024c16082fe837f376c73a82fb055206fc0fc85ca8663213421b8d650f7107e62148427298506fea4f86cf008211142cf809304fa093441d81bf1b3236546df8dc30e161d9497588c7119e230c49486d90dce118422f8da50a2e142c2548dad1b52032c29984f92856127a0dfd49f07f61b3c02084450b3e024c13e841d1c3e047c0fc8e0f1a0e3bb497588c7119e22844948147028a118422f81df0316096429084a90662016c0c68865017602fc45f81be83f33b6c1fd86cf0082024c9758765023e111413e88c7119e233447788a11252270443e84610f061ca446186e103f20f7a17dc2fb1ce9352e3668765243e0ce419ac8ef118d0bfe01e86cd1a96487a17dc2ff1bb60aa46bc82fb1b6616cc77042fba93e0bec6ca949f1be6047c36780410126383c3b283351a9710a421388cf119a22844e08147297e1e0a45ac42b06da2f8a1efc76506720cec3c1878106da0dd49da87f10f76275c48442fb85f6387a198ce151a9507e63b2811f118e233c46688ef114224a44e08339067621f40a284610f061e041b6837507be096431a884503f21eec4eb88b485f737d4049842917ea2f3419882fb0d9e0104222827d053e0a846e84df588562f8a6f6cd73243d3736230892b11a24baa6c3c1291b0d36ee367804125d5361e3b4858485ff0bfc72b4d359b76269217fc2ff1af10c0628587090e650bfe6ed82a91cea))) (q (ReplayFast.packedGroup 6 0x33bc7328921125649744688ee519d61ed471e80ab06b6377c163887a81573b64334866b1bde4ce405584d103560bb495b40ab9e3a37bc75280ab1a7e23b42968f219d723c7e332866b0add3c76334866b1bde4ce474940ab808a06ac176806d015533be2d68ee499d73b9401d86c10cca199c2d68e65124e270478e85c119d633bc30987849e3b16b436086690cce04c42ce875f0f013a66029933e9bc709ec1408de306aa38926f8c6690cd61b8436f8df126723a6278cc6c32481116e91e845a9e2f199c33592808f6f1edc4eb89a29e2722640a34f1180ca1b9c2454f0d8ec639849454bb38b2e4c1400e86a9254524365d987ba8ecf1d9445186cb088a21f408f87830f0209640e1876706760ce431085f1080205b44c0898511fa24344578ff900be4ed2785c83310561994333864f0ca2086c4094eef8b2e4c1435094ea9dd719a43358eea9ddb4ac44934ead8d3a3ab2775c06f098a1282762c6d126b93ac628684609d3b1324a5b4e958b7a3912745c6690cce19ac27c84f700461abc2ce4dad9b5a24aa743c6650cce193a27fc6670cd6035439284fe9d07106440940ff8cce19ac27c84f700261a7c9ab40fb81f603fc4324e8193ae1eea737c6690cce384a6f6c0411bd9399629184609cc34d043c14e5f87220e4c1a08e5d85621ae2729c8331056393620c881495bf1994334866b1c9a2ba456b854d15bd3936334866b1c9a15542ad8cbc9c9b1994334866b19c6153c6694e49897612d473c8e930942127c008869d08dd26be4e089ae9c8b19a43338e1a9c5b16cc6c64e1b8262165a709c453252d374649192472a1d36fe333866b1a3f1c6c27b4d1180de1282686cc2b184e184c6124b2b8ba612d43dd49ad8fce076c1fb499d8806100459547678ece1f4419d49678c521ee45d9935a87a309cc1e88bbe92270a1414182f091f701e49c048798ad2151243bc65d0c4a1dec3398bb30f7121ae20792fe904721643e345f390a621aa2b1d2a5067503f617286fe80cf374403385630ec621e42cf802d04f61b3407e8e131bea208c197887711f6267446388cf119a494c4b088a11382161494587830f0207840f788450f9e200c4f589e31226241470d85f290ef1d8c2cf804900264d6446389610b0a179c27e827b10ee3e0a47dc823005a03f42b186cd10f2167c7098df500ce01240098f4106220fa47b3482381fa158c43c8e13005a1b342cf8df504f61d8c024899d12ce231c46788cd246e23bc4b088a1138216142c1928b0f061e0432f816f03ca07843e788450f1a3d3c19d833908420e8c937819d114a23e4482897110fe2684a3493b50ba60c6c37182c702e7019415540f581ea08da07ec053009203f2033c04900a6019c07ec1211e35019e43c856301fa1d8c232859f00920154029802d0022019c7858f1904f61b3405c93bf0d4e1c142258961118621942c185cd090a38b2033cdd10ac61b3443c806705021c143b1859f005a112c4ce8967118e233c46688ef12c2230c45089c10672160c94587830f020e8c41181e5108a1b7c93740678092015403381731ba236fc6e886cd00aa0124033817301fa1c143b1859f005a112c4b588c10b06208c36f8485133a231c43280b91f0d208e23280110d4e173425280491efd1d0605c85111a3d05ce13d827f1e6a1c74792406780920154033827b1e61019e36287050ec6112c3a088c300ce00b43628e2901fa1a9c3b184650b3e012402a8011089625842c285830b9a12940b9882310ca12147958f7d10ef1b1447d899c904702e47968f4b1ec23cfc7be8e2f07d211f406e8c7e82e7197c92f8421135a1f540e3890b122605cc43280b91e5a17cc0f78e2e82e705cc2428f2b1efa38bc19681e501fe08da033c02d0d8a38a438287630b3e112c13f882300ce230a411c27f0e83231c4ce8dd080cf02dc13f925325c2019c18140fd8e823742033c44b12c221942c2858302e603f41528485135a241c033474190ee0cbc01680530092167c392871b0e0a1d8c225827b0d9a208c9758121024e231c4668d111a1a3c7c7869253118627044fb92a725c21e0c3c087410fa221143c589a7120e0f9243bc04900a63744411812902423c3a411c59f0d9a0044016804908ca1d8c38d872525d623344e087810f06211413d87050896231c46189610d4e16142c1865f0b9a1f3c2528e451e821e4413d80b7254e2194212874102e603f4152848510ee208a722cf451f0202dc24288649c870cec91a94a29c6b1a4c2c24e338e1249d2717d27f26b138b62528f1690f321e47094e27a9ca1602701c5710c1a380a709c04900a63c6a707c80f1bf521e643c85629c1b07b4945487990f23742705c7db0c05380e30185e90a2233225c8c5e9199125763fc8b9090f300b413d895d10f201240f78f949bf71c7439d487984f600b44ce86cd0b561d8c09088789bef1e8c35c4df583da49fc9754df38e3613ea6e8c04900aa3cc243cc8c7119e23344b088a11382161494588790f0532b613d899c92bb4a2c93d88cd13391ca639284fc8ac701247cd446791a24d62187c04f00920154029802d00260044368846708d201fc18785ab1f360044009802d061e16ac80e8011002600b418785ab21da0044009802d061e158c2d5920a8ac70044009802d061e16ac90482df0d76487c46388cf24ba223c2d5869f0ac6) (q (ReplayFast.packedGroup 6 0x60c7d148798e9621e2475c04111d54b9e2009470a5b7097c9db52c784ea49ca4f3c44513cd24b6222892c93a709fc4e9491f909e247a3c2c13d0f094ac62b493eea54b010422e52978a9e03e413389e126f6046a93fc3231439491651b924386422872675c6c119d5490602793709cab16ac72a523d9e4e0b541718f32a42f02dc3858302a17f17d427e50b58c1e4cca858c7a7283541fe321907ea13f1e3c1bb50878cea507c298507f8b1241fa842c023002a0844075507f83a2181a83ac83710621dd498c507380ee1282814c2430476087a7d7c6e909452b86039825495b72b847d78adb0aa633027d7c55d0aa22b527d1c2af07253e1e7c38119022e3c0a7c3cf8b0226403a7c0c5ad0b66425a7bec2ef01593d2e13181989e1b0a1422786f105353c2e4c589649ddf1d2415e4eeb8e9a1ae2431c27710c53ba606985fd09f937360208dcc9d5321443df43d190ba0f4274acc3b0ef6312a5a2c39d07362d12743c84b28a5398e33486671da216e47774e55807a3c32728ceb309fe3842727c76506713916425826527ce519a71ac4ad269d0ca609083289c634a047524b27807a49fc90f497192e2275246dc2eb01511d062f48e350e8103fea018f0a8103020473c85b31dc902062cf8b270d421b5498280811bd616ac6ec40819e3a2c9c36a859f0d424c1471886d11e16236c02480ff08da13243618ea51afa3ae476f852d1c8a020221ec391087a2792593c83d164e167c98d84c91056012499f8754964f167c78e86690cce2c9c90c88db29d6165a46dc8db1a7216ac6a648db827a485c2cf80ff1bbe017425a84470d860b7c72794ff0d2e232446d4e4f85be1b0c13d813f243e231c4328ea5017235f2720c8ed126a233a718ced10b4a3b02593c59f164d2ece3348667176538ae20888149c4b10640774e018b523ac26fcc6c305b23802599c03f08be2484477811f06723fe459946f98d0e1a3c37c934b08be1bdc9d046f98d0e1a3c37a86f9292937c6a49921e9bc71a5c44d4d8d807a05126c0c2ed260d220e91b88829aef1abc350873a9acf0104a794d5f84fe0c4c4e94cf981920c325c8c5a10a122e4264bc6d124e12ef636182d90dfd26be3c28db68dfb1e044d786fc8f0b357c0268cf905163b6441586650482092441c866715b2085c64b8dbf1d8a0d741aa835b0ca219540788bbd0f8221ac21e859f0fd6006c064887b262a398c72a8df91ca21d8c3c2844b04fe1c544e388c30db21b7c9518e4e992f33e46af8217106620ac3328667192e19526b1c8130ca9357e0558d7c8efb09fc35e877c99f333e479a4d0da5aa1caa67cc0ab1b6e20ac1ae8833102a357c67c86650cce34326afccf91db220ac41c835b1dd21f0472087b5185133e61ae86d31db220cc4158e31089233e46c08df11bc64a0c1aa835b057e20547748e251c821cec35f87650f6a1c1446286fc99f30d74419882b102a38c42848ed91072199c1ad87c11c56359c6b18d8d1abe3a543fc87b51aee17a467c4e2b8da61cec38e8e2b1cfb500c725c16101dd38c66df835d1db220cc41586651072199c7548e5106b6205475987c11c621fe43da8cfb0c2233e2723c83d10561d6a715c35d049220cc1fb8ed9105620e46fe8e7d1c960d541ad8e850f82205470b8e2b0ff20f643da8c8c92a71b8436f8f1c917f0c4c45f40ab815636fc79a40ab9db202ac6db8e470d8600e47a58f1912a63bac419882b10263a1a775c6650cce3baa4a9c8cf12522b642df89529e9700e476c86c31e9624ac4688f189e973b1456c89529c8f02ac6db8e4700763cd47628e789e6b20f441587569e4b1b545934e479e4a391c76f4f2d82520cea795c4010675391e055882b1c8e36dc76c824110723cac79a850d1baa0d7421f8e5106b638c43e08f2c9e6b20ac76282411b9e0d7421f835d1c963b64415883906b61f047158f2d885e1ed46054f2b815620ac6db8ec504823cac6e7835d087e392c5ff842f06b638aa795c82b1b6e09047958dd506ba10fc1ae8e5117fe10bc1ad8e309e5702ac415883d0eb6152476c8e470d7e1834332824101723cb4407843f184e2ffc135884f0cea26544598ddf048220ac05580b91e5a203c21f8bff1b6e3b1456c860d04920d544358bf112a64c9c7954e479b6e02ac41e882b04821d5c7628eb31bd63a14731835d0a1a10fc5ff835b085e391a796c6650cce193c32a859f03be1184795d40901cd398e6f5835d1cc53c9641e882b0e4e1d5a775c2190ca139164da8e03a4be0cb2677c1df0fd6194a675c4bb13b13366370805b05a60aaa64bc35d10252ce63608b38977b1b0435f8e849673117425b8eb895b316ec72249539cf23a947728ec10b4e3ac21e6c4ad08bd07ae4a98530815736dc76880ab1d4a07ac74a882b10721efc28886671d8217a466c41eb9da202ac75285111d2a3b64334866710f633ac77287b11d8217a467781eb15b233441e6867695b3199c3358cbf0a5a15447498ad919610f3633381eb072e265c4cf88a9123a0f3496d8b38879b199c0f5839702ae06ac5c28d3f03e6396c21b8c97079a0d745de82df1bbd07ae0f58265170a055c59c4ad98cce3bac2618d3f1d72045456c4cef8cca199c66b4ceb9dca20cc76085a31c0521ee77287b51c7915fe452819c890715fc2418864815739e441c882b0f7e3b4476c86c10076) (ReplayFast.packedGroup 6 0x563462792db16c1225e5af8c27189a2fdc06f92e70236225c485558d909619daac4c07d01ee264c4cc894b112a046cac480a128c2035c26b93cf183e037c5ab5589981e561e06f8b52a64715542ad8c1e944f30f45fc862703824c8c3384a23853e1d2c5e58a27144620a45e4854f2b1e0f045a5843b25ee0fec205841517a62f0c0cf8bd6853f0a7ca8acd311fa23fee555832115493f4654e8d319a620c9c1918bc49e5f0cf495548a7830e0e5214fc8a7015a1d2c39e958f2ae656040778fd12b0655fcac38ab1155a545414f8abd0e723fea14fc6fb154a04041d588451e5e561497b83b1154e0a7c4fa55878646021c5e48bc701be1bec7834fd181de02b457e8ba1153a2e8c5a4951501be3c0a797c2592ada2ad4422862d0aa2421c90a847521622a9a453cf2f0eb215b42a4874b2b1e3fec45395832b0a55fcabe826525b6265c4cc88951fa2561cab99580ab0f5614abe884704ca0eacabb8aa70762023a7e8c323010e2f2c5e480f901be046a453cffb01de2bf454e8b99174a229c7e88bb09ff710541154fd196922e8c06f8bad0c5603dc2a4873d0fd6211c96d9087133211d444a811b00fa134436a84630cb2405a7e2c4752a7e2a9a797c4a90e961aec34e88370da61b4439c87512b1255ccac780ef2b023fecabe95832afe3f14ac3825907562114ac692db1e5e265c03e9577287a2a9c0b383b107253f161918bcb1792153c06f8fd105823f127fdca9d174a2e8c2a78ffaab1f104c9e44ffb97462a740778b4901be3fec7e88fc520261b846d78dbaab1b5634558854d155d5636191958b8aaa2f2aac4d3891e66133aac3c1b92b0b2ae41918bd2ab072a1c1918b04ab032ebc55d832317a955fe54a8323169555f655e832317ad55ee1e192beaaf305d42e8557782da22a44eb819d05ca526aabac087242955ce4148837078a1f02455c07d05e5229e132826115411ffe42288a71156270c4ed87ff103a1ee2ab8c829106e0f3c3e0417390ea05caab7c2390c0d4ea69d48530aadb05bc96f956b82e20672ab4c62d080626e2ab3c39d293555960778b5101be403a0c0c1810b3541c68339071095a4242ab1c475216155861d99158a5bf05bc96f4f8d867a21aa797cf8d05ca0b64797555f82da427a434c0910d2e21a2aaec32f213d437e304860303aa4bea7c6d0df05ae3e329bbc84f26ee247aa12c84b12014b7e23b878d0ba524061328900a13b4b7c84e4917922e5092978c05d25e2543aaadc12b031155663c783a30f7520163178804aaaf30fc3148c2088c7118c36b555587660af2aa9c1c1281f503c0cc5227909e4e927f5d0b118093f969138feb1fc6142c7f25495a92a231aaa7d54f1f1214347845551867a0e42aa7c50b1f0555365e283a9160948e6189911493a70c4c0b9923913a5552e373848eaa93142c4ef554783b6074c2cd486780662cbc25a805d10cd55164438090a46f26ac91b8172aa8722ac0ce5541830e0e4aa9fd0b1156954f61e092f69a87350c463553b803a029aa9cc55d109654e2630c04118c154e61348677246748cc08d41738dce05caa9bd1e9204614348e24229a40e406429291b883fb13647c141fb83f608a40fe422b906220a4409419f8f264b6a0cdc19f0456066aa9ac22f03ed54ce2099342a4f318b496d927903f954c61f48364aa5f0b8c16490a8aa5b21349b5552b85320bdaa94c0cb01d9549e02480a6aa33076c1fc4f3380f20ae2791cf23059a3cca92bc0752a3133663708cd924ae1bfaa44c84d04c65222a5fc831105252fa910c78f10ed42767cb92211ee541ae8358f8121393a0621b8e811231549642295238f1e05b495950a7a1d20b34853552180da01ac1ca551f909654761328676a99f0044a67551b8a9a53aa49ac16d2749236691c82aa90eb236449a8874aa330e0c15d55158112023454e55138a7201e425154fd84ea1d72a20c01328814ef65828bd3242a2f024a7d3bd129d53ee60d83a917f952267fc9489086d53e61ce8b06a9e720a441b87c0927724ec33b536b84c64daaa75c263278553769a98676a9a311dc2e954c384d64f0a4dcd3331372247a9e1c84f2786247a978d2f1012152fe3238810a97b1ed490554b3843603baa58c1350b3952a641488370f7d526e3c787baa92b04844325295806a024494a89d8a9072af41ff8aa8a8e32e7c5d883ff1739516646280fca8af0324076545398562fc41ff8bfe93ab3fe43c788f913a91d863b08146a883006c0535437925224b2a1ac3f72872075c0784883806a12ec02d8cd911060242a14c04301d950860b793a4a83b01bc251525b8dc212dc37f89ab136248dc494925b08b9506e3b2811f067550266c1845ca7df047c72753e7934227564ea87b8a7af2a54554840115790cd63b483349c5f00e47174e338a0a38ca9e8c26527ad4efe4189436a76f0994a144b038d8e2c0a4e6c6bf13991be602086f89c0300fc7004df5807237d243bc84510ed38a63628e2881fb1af407e53b58c26515a9d0c55528414e76423941ca7030ed4a20537b84c250d24fdd48d13f54d9693f8a009b9b1b3c6e6534b8072487a9a0c03d243d3ac601d8eb0865316941944e358d8238d22f9c4290be5383601b8e0c9ccb00ec73243018d8e0c02994c41529794c9e08093d0a637071c9ce53158c364d92339c65d0ce54a9636792a49f47))))) (q (q (q (ReplayFast.packedGroup 6 0x20a441b8fd187961f021e9cffb1fd656140fe8829106e3f44ace832507a62aeaacec829106e0f4c5ea4ffb9fd656140fe8c0b1ff634c4555557d908e55f27fdc829106e0f4a7f5c74b264656147f582bf1a623feaa95c62917fd51b61e3952a9fd7212cac281fd0e961a7439e8fd11fd609aca36832515620f1c14c82f705e2028c04b8aad283a0af433b899312964e6423b953ea8db1d2c34e873d154a2f2c1e3829901f20bdc17880a3012e50745e382bd28da264c4a5853108ee42c45e7546b87fe1f443bd88009fd7212c3a5869d0e7a2f146008aab078e0a6417b82f10146025c5fe941d057a51ac4c9894b273211dc7f5559b820e0952accc25f152d4c8e3369322ab0b07f4abfc8292af555f6314866eaacb56145d65561974a2e8c9938baaaaab0c8c55755138c46189461554eb86462e72a0bd57f169115465588551155950165598323174d4fe6abe8bb0a6474c8c93553db8a4e3ff20c0c5e3030217729e1c0cd06194ea6a0f9326a74b26e45d6529797ae2ec41908c0ca47347bc8d584ad239946be98d93db264d42a6080899982ea2662843c7cf0386315e40088bb917607da62acc570ef6315279cc54d210d30469fc948493ab0ea4a75499988ee1e549d4496f82da0ec45f44917975e302c1908bd4912f0b641608f38912b211c9d247cd8f9a0a8c68248938f6a47ba402d513283a0bca3ffc40316bd1fbe60c8c110a9a303a3c5c7bd06421e2c5e447bd8f7a2e8a16bc2d721d11ef65d6854d17491e2e5e5854d17a5133e17282cb05ae42a214fc8450ef620120fec1fd105220dc14f87bf15750a7e26781fd0f162af439c94bf053e1d642b6889715562a1c34e83a905321b5ca21846d011e0bcc00895548f1707f43a58ab10cc6225c5438aab04c6133c14f869d10521cf441b88490532566455d83a90f162ab43ff87bd00fa5074ab68ab511c62a542f1840302ce4daa3dec3a91092107c17b82f30f7a0ecc14e8aa70f1e52247fc87ef282d1ffe0fe829f099e225c5438aab2b322aec414874b05321e2c5568aaf1562152c1d48849154a1a7c559877b08ae22543ac87bd00fa510c4b747bd85ee0bcc1d9829d13aa2a9a3c5c3a91092098c557856d0eb21c9c36884d500fa1e2c5778a950cfa18d4201863b086e245c55b478b95661e2ca028a948f171dec1d4814308061ffc0cd41fd853e133c44b874b0d3e20c441495732b2a1ef41928bcb2b360a643c595890e721d6440894bf0dae15b431e9443178e13dc5e8808903f91e2e1d4874b1796153c414878b178e02244628b4b11c62f343bd8457112a224c3ac48c581be100c94b489385322f343bd88c48f170ea42a7856d0eb21b443c58bcd15de2d2c26a80df080601f494b47bd912e0a7c26795952ae620c441482990f7a562439c822b0eb252fc36b881129664ca42b68c0308da037c0a180531f691ef614f8897099e55cc14c959b2b2a1d2c600854f10521ef45fe8089133246bc3a886d708d2224c1cb82f105ee01b4053489397fa02242a780f904c2238c5a8808f01be0ecc08d889317b546be600854f11c655924ccc89717fa300c3bd8457112a23143ac496fa2b63dcc176944121fa0c3491c48c58dae510c7cd48958da21d448d747bd8a9e15b43c58c0315de55923c5c77b23e51e26602816f032d133e2678ab9099e2a1c14f878904ca1d2c4188ab1154a2abc9359599157656341d489932786252c1fd93cf264e135c55b878b0e7208aa3c5c3fb157a520c20181db152a18241fa8643067a2acc9108aa68f13225c2678aaa8b6b099443b877b103a4e72267c897053e1d2c41888292ae255cc134959b2b2a4c8cac689951166133cac487392b3a1d64192856f053208ac231881107f64ca4601860d01be050c0fd44cfab3655c4134874b264656344cc88951326252c4cb896f11fa5654418873d0c52567c19280f7180214bc993829909ae301c267839705ee01f408d80df0a1a2d440e886090c16190c2b88c030ef616d2267c74b18024c8c134958d1326252c39e852f09b60a642988a39146a265c4eb884b057e1aec26787590ade12a42318c030ef621dc3de87890f162314a8744cf8e963004134958d1326252c39e853108ea14bc36887512ac201f404484cf17f95586134958d1332225490a811b17b61434ab0559f978a0ea4a7583fb07fe100c5e18b4b039e0fd4197833d2abe2f02acecbc5075253ac1fd822aab37566c19295991815566e5ea9599879253caacbc645270556565ff83251791564e60083251795562e5fe8c05011255b2ac4cbd7064a3032ab9cb05064a2c2aab8cc0918b70c945e94897912e316c2a481b90e9649ae5588aaf0a9a2ae262ed26b0f71316e14f957118b6225c3a5869d105220dc5438ab10cc6040455d82992b1e0f0417882f7152a10ec97b806d04b20fec205841515720af4ac68aa9157a264c0e087d12819316e44b8aa49447562c62d854f18b9224e449937a912f0a7c3a586a50d461a7c34e8829106e288c14c958f2ae60f0421d92f7177e0bdc17883fb0816105412b8239047608f414e806d06160af41c8832f112e4c8c619854f184d225e03e80f7112e5644077807d01ee1d2c39e8837132626544cc958911ca270c44a84a9063e046c2b7827f0eb21c9cac980df16c62d3c3149485108a2d82ac9ca4716aa2fc43c98c2aab23) (ReplayFast.packedGroup 6 0x14bc4808425064a28dc51d8bdb14164c640b6878f242a48f484f949b0f26066443f89a1293a047c06083e30bde24bc0e4490184ca56344cb88a9109628a45128bc12632240491e937b02e5282e47e8a3714762f6c98c816d247a427c60289fd865e56c23c9cc032ba62f6a297c3b32a290d1e3a38831039e50e41fa8287061a0d1c29743b996a207d61928b4a833f07f4414819f2b02297c52d8abb18961d2c1348c350aaa0f045df843b04de0fec5b0843f082a2fe462787932b21067e0fe88290e7a20dc0cf8ab917a6295c52c8b192aca1d2c1308425263230cc33183c1177e10ec11d826f16be10fc20a8bf7189a070442287d12b0a2f9c0b6878f1a69067e0fe882910960ee45df843b04ae09bc1fd819f150e282c5078af10e9610fc20a8b1116122c742aa87930ced067e1dc882908760fec5df826f04ae212c32e81fd106e067c5528a950e96109421f841515622aa455e810103821f44316935b1776264c0b6940d154d067e0cf83b9105210ec1fd8bbf04de08ec12b81fd0e9607d41d189fd169a28ac5178be1087e10542aa8bd9141a2faa4fec7490e961d1c1fd88372b920e44508840b0682292c98c8555088627f450a8a33141b1e4cac641f590522efc137874b047607f441b81f5141a28545098b5726321554510958516992836414843b177e095c3a5823b0cba07f45068a11081610545fd8bd7186e2fac21081c101ee15540b692d32b19284641b95c9072210541a08a6526312836425882908762efc12b83fb047607f4316935b132e264c4548905141a10fc508816d14420464a2a4a11945e2842510c84b27c128465ec8a2b0f25283641b95c907220cbc973840b14660d0498c41f590522efc137823b03fa20dca0b88b3141a07d4ac29318877320a4a99819f07720f04a0b8265072e212c32e81fd0e960ec421f81f5154a2a9c5548ab1149e10940b681c1020222020fac1fd087e1d2c132884b106220a451093f9082a20540fa864126b64c8c4cb89931422289c4a59560887f20a4205858b047210fa527ca9d2aee2a9a510c84b04ca18b49ad8997144e2e742008a20944f0c8cabb8bc09443286c5ce8a1f0f2528465cc8087277928365148323144122ce93f8a248b171d1c41883f507ee0a241a2830d0a5f009c98c43b9909619740fe8a87160a28345088af12ba21d2c13480f726320ee458885552b3e162c29789930cea18ac587452f884a1cf441b894b273214bc23a887f02ce17920fac8311052183440a419f905254cc41481f5177e10ec12b83fb033e2aec58d8c3d18962d843a58143186a15542058a26833f20a40fa843b07f62efc12b819f163230ec5af8143081610545fb8c4d03821f444228e950c66315a0cfc82903ea10ec1fd884b033e2a1c5058a0f16262bc4590840b082a2c243c98b1c833f20a421d83fb085a067c5ac932908162d8c5a7877b2739067e425882908760fec5df823b04ae20dc0cf862702862c849929535132e265411781c1074622a4459819703f6044c55395511551067e1fd8ab3149e294c3a5840b082a30b45fa8c3f0aaa067a0fac3c103e9574e0b6935283eb0e5cac094172aca212c12f95d1280a189c590814327aa4d4c4ca822f02da22cc0fa811307622a9aa02d40517995746ac18afcab5b0f1cad655cfa6a24d6aae6c26510ed4e763e8939cab97073c206833d07e957261428289071d54d612c935b132e265445488b31d0754d40cc496d906220a474145b7a8ce16dc4b68972a7e71984418873d0c664c5460395c717da0cf49f955c7a9161f4420089e310014c5633093150f9e57164bf89a6ab8722cc0fb4eeb892220123a7c74f1dd557060e088aeab7f09ac427839d0cee48f44cb55bd868a0fd2addc8450ef61ee2adcd351032d56de0ed841a94ef18ec53b55b5a7be507496354d182ea5342ad9d17922b614947f34b17923220541fd84368a5f20c439e82310376070c2978b1709ae164c30555b1906220dc2c58774ab5f012c0b255ad82b606d2ad5c60b180d56a6a34829d07920bd2ad3c58b2b4b17842ee81850945568e229844f0bb952be69694aeab430a2422987730d71567e32e88310e7a2c445838a87162a108c0ba878f04d203e433b93a1132e264c26b8975134221fc2e885ef037615c43058b16a7c324049f09214ab3b0f0420a843a94ab283450886b8949b297453086b89497292c52686b894a3294452a86b8a7270ed49c9558586820e4291ec79502ea20c441b897511fa48f2ab1c34127254d4e132814326a62c82a47d563180951b625380770729429e3ea81c70be13c9e85382d91e4d48f62e894130ae20cbc3ba4f2785824412698c58b259d245e5028a010d7120162c585dc87a748f41708f26877b09d434241fdab0a545414c8d31106e07f4ac2951507a63fac13a8685122e1d643a5869f0d3a20a440293df04ea1a047fd83bd11c618ec07784f728da2ac45578ab5156e11dc26c91caa8db0c94aca8bcb179e2d2c23b80df20090ef67fd9515077a523c5588aaf156a51b4559548f864a56545e58bcd179e51b622b847723450ef6a21846d05ee0bcc00883bd05793fee5e3832515593faeab88ab89a6356140fe83d318122aac69882750d3a0f1c14c946d05e2025c15e817b122e1d6436b948f2885245e13a88290ea21d721e9cfeb2b0a07f41e982bf122e)) (q (ReplayFast.packedGroup 6 0x1e4a1eec25d080627846b295ba833f04340cf92f707825742086c19f021a0f741f18bd50e9630d408081fd14c2297498c87490e7a20dc13b86851836569c6218c290a9656044cc844117d10f7608683e32b1e067c08692f7072e30f45ea874b186a0404331842503fa2d8412c8143076210fc5f48a2f17f104360cf8829021a238c086819f03fa20c439e88370b6e0e5c1d183a925ee2f6c5e28a371476300c3a595cb263230045ff8bed2b0a0d04331810102ce061c1c78c05053a1e349bc8c0d07ba098455543dd884a21143bd862f0fa2522c4d489e311ce22bc40083dd063d16de2db819f021a1d2c0fe88311052162c48d864b270a10643a888169237292ca8a873d146621143bd89ed2b265654331862f123627f420f832517822f0c3c787d1266251aa4fec845178a2fb45ed84250fa21e3c9f3491b8766246a4f6c84515562abc55494830c5e51ac4f6891d04c610da48dc77b22f516deac7810c837b15b43ac41bbaaaa2f22086c19f03fa20dc08685b7037a0e5c1d48d2d2b922f1451d8b510e96109498c8259180206ecac286630202059c11d818711021a14602897525be53ea0dec82914a606f4323891b297d06f6a8a81fd1466282c12c8845080610dc48c89d712ea245447c875f0e961cf450789fd064a27fc5018ab1154e198c080878f2ace522c3dc86bf037927f647e8bc102da48f484f89fd179d283e47c86b70d6a07f441b83b306824aacac2907502ce08ec2b8936b0d0a519c5078ffa941709643a58bc5146e28ec6008aab084a4c6408081bb0e9630043318a3b146e4c6441b8a2914162f6c0b68880837706ec0e18a77180d28a61d9834125565614ac5823b0d09283e0448ab492371d4433e48a582de1e34131884d080627849b5891912ea275c59545b7821a07f441888370e9616dc4528397075234b4ae48bc514762d446009319084a040412c866306825614955877502ce090c602857110d6519c5f695c112f5245e20789009173198c98d87d52b8922960cf810d0b6e1d2c0fe8a4b14a6050c50788a5109a23e445c860d03c60fec1fe890115520c945e141e384b2078c21b48b9828609644188829102a0fec21b8919123622a445c8199045e05b40fb863117bd23e63a4874703fa245c51483251449229612c8bc518022f6c21281010cc605b40cc88a511f221fc84f81bb03820cbc4358bec941f54541d98837141a292c0fe8831105209640a18a0f109a28a4ac2834102ce061c0bf87751e96165c454863d162d28a63a4874703fa245c98c83251451283e418883714764c64ac2834102ce061c3ba8199180a15c40b845b7821a1d2c0fe88310e7a20dc5078397075234b45e28a3714762d446018c0d084a4c640a186330ef62114ac283410486061c602878d262a16dc9f98c070ae2106c305873507f1283e0868a5314a204345078a331496050c5274a0f906e283412c81fd1466292c42281430ef622cca848a3b180a283c98c4a51821a2944529c3b9152929460868a50949f211412c8a4e94a30964a8a83b3146621145258143149f1dec4598a2b17b5292e6018bcd064a2aca519d589157924063a38831068a2402459c14304c6100c31989e103c7246448d88a911723a0a086c19f105209dc0f189f302191f365188a33263104360f1819f25ee0e5c95a82770e7a0f041d8840b0d0a505c9fc8259108a1f3421087d1038222cc5258be50cc21e34a4589a51346229411b8a4f021a0672459c7490e9620dcad195a711651f3655494eb178506f63c7816d084a211412c88f910fe26847fc909f037a1f32525cab517520c8c5e741e3833e4ad420a819f0e924ad497b839707820ec41ac8357056e078a517c16d2aa5078ea0b940527f209640a188450ef6078c5cd8a2b82da1e3c62e48b38e921d1c0fe891711664c620b8c17128cd243e4878408944f15349934a118e921d1c528931916422852507c1872b09283651295c9076649122c5c1cf081a162a497c92f10ee1e3c5ed9569169928161fd9438925f300cab48b589203162c1f9834783ae0c320f1d02b058240ba0e4ca6314ca1ae20cfc1fd033e54547f583e30f2607244808aab0e96078c553926b1441078e3a59323154a1d2c5588101075228045029319084a20c4414883729860fec0f18a95068e520cac28341102a4cb40c3817f20ea19342cb41e38752078c0b395849203067c1f1879303923fac1329515057e07f439e874b2b2603e42aa958d1326252c298892f295e2404510832517b524be3c98feb04ca1d2cac985552b1a264c425873d2742135c07c865d03fa20c441b95c9125e0ea45e28a3b084a4c64ac281670486061c43f8c051c8a15c42f695aa925f20dcae487931fd609943a595930aaa212c0fe892f064a530c51483fb263256141a0816706c604f4a6e492f906e57244188a3b263256141a08187180a39142b887748f2755cc54343e3a96a302a0e4c397033e3faca8a81fd03922a945028a0115561d2c98c83b3154e05b43c783e3156649ac0b682652b1a56fc4cb8ab511fa5574ad845efaad22af20f1c84b04ca1974ac694c329ba264c0f1887e87c71d2c558884b04ca20a49a98877152a2af420c932d156e4c8c55793a9216907260cf8feb109609941cb865d2a2a0afc0fe873d0e96564c07c8555274256344cb8993115223f44eb894b0a62) (q (ReplayFast.packedGroup 6 0x2c2a7fdd41f279d3f8e30a8cc89fa72d4c1fe8bee9f170a0c14b802a968b52bca7c8b1a95f32d1457c4f7f87fa2fc25cbc1350b2d2d161d48a50964b2d145cb83a916493d2ea7d8b0c9e5b422c2d3906898c31b3c6304eeb901e0d642e54e95825e0592741cb5f07fa2fda72fc3b32b92397a72ec3b32b92061caa095851cb90d1e98e834725fd3a068ce87b523313596227844d09a12dce6b283ff08062dca6b2cc8b07fa2e525b6c13b0b8d22ee45d880295f32db41cd8af8991b0d241b34c73a856195248ec91d123d2e5e5a28c7293db07544f64b75972e0ffc2018b74972f2e5c1fe8c8c9a9f028c17a4b2196420bd269ac2430496035c9164d318e3e14d427b43e5845e0f9262ec26918b932163bd8625283131ee80e851323c9317606f862b26dd0ab603282ac98af05841124c11908a492a2aec55d27652fee31f9382979f228c4d94a4f909a293a5e4c56d0cf90e0e17b838305e52a5e1318259152d224e8b8889323e52eee134958c97230ea4a8d4b7184d619da595c9c30ff92c86051856e962f0bdc178809705792bcea0f8674916f48cc33a411b916e046a0e4c84b03912b3609d859a8fab0cf43ea83f495871e3c1ce89fc957f0194aa54173862605ca549c043014d2a265498a8907520e8c55f4a93959a2a4c1cd8ac294ef20dc775874e94cb04c42e04a5f8e164b0252dca5b02263d041898f3694b73f4c1898fda92db3e2c4b6917086830d043ba4a598eca3cb252bc4ad2a1d294657b839d15e5293e4228ca89467458c8bb84ad22b528be2848523201528ae3168c1094530d041b0493b85de0bac1c944c192761302510c84d086d28565bd8c7b080232a2508c13102c9283e7f8918f0a1a460a506c3ff16e1282e37484a69407143483649ed93da182a4fec84d1d0127b630485910cb121b6019886c93c7278c259c4b3097a12c47bf44b39f2e12cc8e949e39f16473425a91ee93b73e8ca30499fa2460c4c8814999a332460c25d8f6692f33e2c8d584bb23dd25b60ca9080925f1ba424f491b87663bba48bd5a328bd24368ed91ab23d62e448f6490184be49e247cc6350c42335a473c0c7018a0952472c0530b7a4d5a45cc0d104a922961a883f890031d2c2b741cb84da05541e38c850442027404b81cb039a00ac141828906bd05d60ba843e8fab090c1c847cdab42171a39ec4bb1e051a0e0118164863f0e8c18f45b7908a18a49ad4593875222922c5c3a91165157691494848aa30f0421d443f8c2a070c5dd436f8782288218fc84504b2050c0fec77b145502be02680ae839356343c6890c833f353c265410da95204340cf83e2821b072408681fd10521cf40cf831f04ea27cc471875d0a921d2c34287cd064210fc5198a530aa20dbc2db88f904ba100c1ce923d123227822a8c10d033e164a18fc19f039204340fe831f0f9a1d2c7f583210aa2164c21f874b0e7a1a0c2c545518aba15423e6c7490e9620dc698817d2b46178c98c801f09450c7e18f81c9021a1e2e05195ac8d0723e4adf85b6887f301455a8325179d0c7e0cf95148393072418f83e283930c7ca8a81c9021a09d434287490e9607f439e883714960c841e395b50b26162c2db839d087e1dec51986830ea225b423580ef2b66192a341c2750d0a0c84525874b0e8e07f44148683270a18f423580ef09ee192c22b915922ae141c7f1464bab2a2aba2c9c1fd106e283440088f914764c6221fc43f0b173004555855306dd10fe42685b70f1e1ee44ed8979087e564c19294d1179d10fe55894d115690dbe5e28c01180a42a45ed43219ff62ff218fc10d03920f0c97b41c9833e0f8c0cf8feb021a067c52581fd063e07241ce883711f220042db41c983fa04340cf8a4b063e09ac3a4874b0e8e20c441481c902aa0dbc19083c70b6e1e3c43b8a330832192c40983630ea2568499190530b5645ba190c1fd0b1609ac20f884b0cba1d2c41888290e7a10fc3c78877252e106499688150f1618343378993129626842c983212ac1164e5e187d517a10dbe41b880111f107260fe831f04d6212c1b7892f039223e448b87cd064a294c2c98aa88f9b2d2c5e185938c4e0ff44dc443f97820c845cd41c98e921d1c0e48b630c4e26e41fd83fd12022fea1b7c1fd106e05ec50683b510020e445089319067a267c50a87cd123a0ff448f431f909619743a4874b0e8e20c439e8837178a28dc51d8c01084a1ae44008bdb0f1e22e418f8b510b162fb455593a1087e135c4c989a129161f546069597180d0c7e41b8a370e921d1c51d86b910022f6c3c78bc50e96300408084251096197439e86271642264c4d0831f181a245c5f681c10faa2eec603817511ce301218fc78f10961cf432e8bc5084a2c844c989a111ca265c4ba862710621decae387cf17da301c1a281db07f20be418680d5063e182c1b785710b26174460248b9906e28dc3a4874714761ae44008bdb0f1e2f14212874b1802212c32e883110521cf448d858b17da26646068419265a2054603860d11722ffa4ccc77b13f9246e41b8a370e921d1c51d86b910022f6c3c78bc5084a212c32e873d16a2097c590892f132e264c606923d1342245c6028bed0faa301c473c593259d20061da95628c9709ac425874b0b6e1e3c3dc89db13364c8c33b45b7978211061928aa6887f09a42aa8676833f55fc086c10d033e) (ReplayFast.packedGroup 6 0x37046a98dd71bc2141cac58dd299cf35b4ac94ce3a9965394ac9475f822a15822a2d5911cee151476e465b8076560494f845c8a8b3b8c35f86f90a9256ac28c85150a02151475186bf0cb6114438d94d724561cec3a588532a52005c016804d00963b9c0df94191bee1d7ca6495091bc21ae43768d488ebf198432e8ec31b6218f432085b319cd151632d8d6f19fa35fc38d873b10a61fac40788071ac215146ad875f021a21023afc75f0ed635d42d395930f0625a44e7454590a633f432d86610cba1d2442086ed0f46338c2a280cf09fa42fc31e86411aea169c6734ce38cc6198432e84f70c7a338a6adc451261e1ae46ab802505060a2485f8d531ab635d40208f22ab573b8c331865d0abe1afc331865f12aa255c92f892308ba00b4001803b09ce3a8ca948d7a8acf198c32e81170acd569e331865f01861c5427655978cc219746204df78e761d2c42987db10821e7c6fb55918df212a425b84bd1cee5586a5b8d3c930f13944c3936292bf198c32e855f12be53ae4688b2e927f198c32e850509ca157c4ab893e8df353ac37c549b90b2526a42dc85b293553ae3688f0aa9a3532c7484f0b8a921d62757c01d02c93a5e657858919613706331865d1e32045ca7546f98df239da68bc04b2ac11be67718f0b0d761be468b8ecf0a2a16b46e084589bf32584ac94dc19246255c76e8d898cc61974ad54d179a2e14547674d4980823a5ca65893711a2260a68bcf0b0da607146ee46f99e161aec331865d0df2146401d94d108b91be637c8ee31e161aec6bd8d890b4e3b9cac98035007e493449384590a2e140468b86d31b8235246fc8eae9a2f345c6c88dd31bf3085c9b94d898df236243698ddc9b133b8c7858d7b0c1a1a7c6fc85170a0236226fcc6630cba564435d86630cba37e4a6884589bf3198c32e855f0d421a7c35d86630cbe25544ab925f1246117400184e71bf11be676b8ee31e1656c437c4df9ab2e569a37cc1c50a021aec0208ee70d3e35ec07782172b4e01042d986f91bf156c6785851903895606331865f2b0156ae28b855eab4f36aca648db0ab3f16b4767559d8b764c2aacbc59f0b5a3b3c75f83df1d4556562dd83deab23534494753638cbe1974ac84ee78b4e117c9b195929b133b9c6c48eaf29923b22ac9c65f0cc21d8c2c04f0b9cee12dc76b46378cbe19843b185a30c6e3c2c2c046378cbe19743fa85a30c6d563632f86610b4e1d8cac689deab231fd431b558da6c61602ac5c71b217d558e330865d0a9203aca038a7f2ac5562636a846eab0b0314065854289cb198c32f870909c9532e33186612995560605c84e6930f497c4c3557f826200aaabbc85f0cf9559e02e8488aacb198c32e896312ae157aab1d2b10055558610a9370a9d7159c4ac88ca838b198c32e94ea817f494c05f8305038a219219cc7690671557e42b843aaabb0f6418992e4aaab00bc04855538a66130ca8d55519356543aaa5c7f70d8a1cb29bbc26b26ed236e023806d11b51ca606a8728aa3701e4a8d554188322062a9ac23d0a89486e90d82bcaa673ff480284ad2031546e37884a2a92f1e8c2f150998d9a525a836d09920da142483e55098ede1dac42045e58f3e21043b785e4a18f168c86350e38b4e438a813c5ad0b66409a92cd2592a1d53ee368846ea9f316e49c352978da24a5c23754eba54a53462af8959124938f63e786190ff938e671e8e3904a952fe3cc87970d7152d642c933d0f2e1f02a57d17322f6169c8ad549b8f361efa944c4912512092c2a254838ad61d2ca35c85f0eb52f3e5e78146a8bf1244269542784c2509aa0fc4f10a8d506642987d910821f6c5bf540d8d9621f43b28e60a80b1034a1c492f893e24bc9fcc6ed10814fce3688470a7db1b5423850f985820b5487c53e78b5e4252521c17b035d28fe51f8a430055245603780a8920b014c23643e58e4213da1bbc919122a23f448283e506ed4f9641888250ead1d7613a885b0eb92b4e42c875a851b09ec162805b15a60a329f0c05d0d7a0b9436f84b51a352dce90484b523ad28565b98a14a77b16cc91e4e558d9a39526d0c6c51b4138a601b8e28a2df085c8b74a4f9096293a54bc261152d4ea642b959ca73f0e8caaf48058f3e20124f9c27513e54e663a19398a6971b249a5539d8fb6565a9c4c7a72a813cce3788f328907111c2414d05850234124b3c84512cd4e160b693e48dd71bac9c44faf8a723eba9bdc80f06d14dbe8db90170a1a477a164c2c905c644129adc2652b714d4e02392f89eff2ffc7bf8b54a66346ac993c523201d4c568c1931518c24302992c06f1f5d4c8e80791db0a1a46aa98ad19921f60b1c86052ff8da252da973c61f0c5633a2969d177059a43da94bc0131be54a4e2dc8f2483c7050c0f1527f973e2ebc1ce8b9aa4f32e7c57e83a9175d49ae5cd8bad15fa48545d75261a2e23d6425e91769d073a0c604524b973e530c5d64ad181862b42922cc0316b20ff45fa4f2387b20cd244bd2611be5220e1898882899f133c44b8f22a47b36ec367804127d943c636590f087430e9c1d08bdaa46736ec9cf92a49d2b0da474a8360a4530da41be836691070b4c441508b858a422a8b7c04b0b76284285ac7630f05427e87b917705a63d62845c05b10d9414e36486bd21d140be01f85b325252b363b98acc9fa73f4c5fe500ba95e)))) (q (q (ReplayFast.packedGroup 6 0x3af401d80b713ce04843b1892110ca494c46182a5242d36262d385ad1d7a17d47664d7f8cd24f4a6bad3cb069135b636982f69ac314cc26192969ab716843678e649a930114abf4d43884605b44574d2fa1ce16c48764cfd84860fd22a8c8610aa105d642581748f770b3c16987ba99cf218421d4ce38fc256f262ec55b18b922e618480cd11710cde3b283d9066d33461e287c8998b17dc2ca46378d9218da660c129067132f665e85190a4a47d265ed1c50a3e46b265dc71b09f932ceaad825499630e8c632877b18d52a3e547900a995f1b1c36086cb24212d1636090f095db4a1c71b4aeba1623ccc9c447c790b20efc3e34ae9a7c60872573c0a30369235698c87568557235415544058812038c20287f304ce4aca572c09304fa109c51c8bc505430a844324ad7806e07b40734ac98d9249d49a54a998a6613ea547c42d168929fe1318267152129de3a190a894df1c2c3994a6b9706333c3168cca93d30154ac449d982264f824c4d40b13b11a1e189868692ff1b346f890b492e720f441594fb0ead258e09085ab12bf1d8c2c24687816e257c344868711b32364181495fa43e256c463868d24a60c0a4adcd43243d2566430875692ab0744138863f044124fe3cd85dc926325fc4b948f7a6321d6a0eac1d903a923960be867f84da06c22a0c5410cfe150a45dc5670d7213bc3044821847a5142119c6fb0465207e4f489d72b750f761ce83dc83b7076c3f383f48fbf20a441392888ebf1d2c2a041d583aa00aa3aec67d1d9d1be673b85a70b5a3afc2fa8ece8d0721447e844f58b122014a2385df105e1e8c12192310d7213d4305467f848a14fc3054437a75a10da0a1c1431dad18e6122860a8c6f38cc9ac45678fbe1f8c35c45658e96150a2b0c6cd0b461fe485a4233811a0eac11945458d963b9a239c0d309f908ce410822d046a206c93641c580261a0a0a1cee30286071437c86630cba15241198567127e15942a28ecf08e6532c49889590abe147c2b08e7688e7399c74485b908e611ac02484d28a8b159c331865d0a36157c4aa925d0a8a3a422b2c2330ace3b8c0a181c51cee18dc2b28ece8acf12c474842339dc6050c0e282331cee159c76786378a3618dc75f456784661be42b284a9097a55822b2c1430df23b8c331865d127e3afc751935d1b6a16acac9896312c2255c4e3855f1b42147c72c8d7b04364902119cee30286071437c8e770466146c28f8ecf0ac3159c6bd42338ac23b8c0a181c51cee1be41198d7b0aca3b3c2b3c5b9243115967718143038a39dc02786f90cc619742b3898912ae157c254846e846715847718143038a39dc37c86630cba08cc69e94d30b3e16e476793631312255c08b856484673b8c0a181c51cee1be425e895f046624fc6ee895b1d4601544c685671d9e16e423945678cfa4d8a2b0cee30286071473b86f911c9071635f84b70a2e36240e2893f12aa255c92e89230a8a4a3c22c92ad13b2169c016803b1af63a8c22880cb1bba3a446da8d3d1d7e0a0c098806f0055151625894ca892b532c69742338cc619741194493ab0207bc4a1898d0c7108ce25e875e828756442a28edd028608cca018d7a84673b8c37c823326ba16e42cf881f0d7e35ec6da8ebf24e21d8cac98121098a25ac4b08d3d114623dc46889c700622cbc4e68ddd1c760d5c1a68e591c424a2c79590b48467167c22686f91dc608cc02494b7098a3b3c6bd8e91299624cc498924d1282564c75f84932862381cad38ea329ae032c2c885892ac5124e2a484930a06541475144938cc6197c3ae8cbe8467113437c8ee30cc219742a48ecf1af634f4027927109a608cc2de84930a063a8ca6b80cb1be616442c48495005629fc57780ea8467167c2e28ebf0ec6564c4b5896111a2271c1198b2f1bb908ce1ad89cd1c75050eac885451dba1be477186630cba1524119814300aa3c94237859f09a6159c7678d3d0a3a32c408a85bd0ac23afc6fc89548acf3c942cf8ee30b723afcac9896312ae159a119c44d0df23b8c02494b726ae13142cf82330cfe3b3c2dc881f9d22338c75f467f8df2198c32f86610cba1524306851d0b8a1d745378cbf19a2335c53b95350cfd1d7633186610cba163c2c48a6b19a632f433f874f2a6908ce37c804926ae167c771935d0465050eac885451dba1be4771814326ba3a642cf82338b7a3b3c28e95652b263afa0dcc7190e36180a0a1d5910a8a3b746578ee31962050c2cf8d3d1d9e37742dc8b2f19ce3afa0a1d5910a8a3b746578cb10df23b8c9ab938700262b5c28381430372045469e41b98cc206e42488ae48287141c00985491a7a04540a181b99be63a8a0a1cecf0cc219742488ae90cbe19840dc8ac915ce198431f863d15322bb440f8233045a206c330877b15d61d742018a8f028622ea56bcee30cc232cc08b8ad69967198c32f865d0922330465d8cbf1d9e18f4662877b10b6330a658c44d0df23b8c33186610a92183428e8493270e19f4663945f197519f62d88db48927198c32f86610cba17146588cb314d6334c65e8cd10cfa124c2c794110e361ae2659c6630cbe12442c48cbe9963197c3308e96995f1be4771865f0cc21524269846f08d6089c009859f196232bc306851d1d2e1712658c0672b2625aca758ddc995f036432f86610cba33f46578cb31962162431d8ec299fb) (q (ReplayFast.packedGroup 6 0x36cc01e809308524d6436488c703f2381464d830b06123a8438280b108920a9c77041f9824a376c0df8d7901260c4c95341e5898a11ba0dfc05f1cea013c6d9811f024a376c01e8429084e3b843b28cad0d9a231c46788cd114227040df8edb280607e42cf94d52982051a0dfc765293e381402f8e75009e024c4fc870b1d9a086c9b880f11d4202c422482a6824b0934128882d047e091c215883b084e0d740df405f849a0944416823f048e10ac41d8427024a079402f81bf86ae0a8a02fc2911c3e07946d981bf01b2017c76d94ab1c0a10a411f82471cae08740f683d9169d0a460f28db3037e03640928455049a10a4128882d047e091c215883b084e52ec1a683511dc2171c9978e3903661f0c72b821d171e07b46968a5083cb017c76d8125295638141ae8e57049a094411f8247052106fe02f8edb024a52ac702824d04a208fc12381bf1cae0794148c35b03d32c7c71c41e588aa0aa470f8db3023e017c76d8125295638140df8e5707b235e49418ee106c61d942d982ef06763b5469d943711e906fe22a82a91c3e049402f8edb1af2024c1268251047e091c1ae835703f23b846d985cb1c7216cc45a41259bb60c0c70f80410d9e017c76d8d03012610747708765037e079472b836106ce264446388cd24a623bc4e0891105221fac3bf812529563812092c76507b20cdc97092e506761024203837306ea1c3c389831b024a07a459e4291808226444678929118e494c1818e1f0d9e024c1488eb11d4232dcaae8e04852301044c888cf111e017c76d84290b3e0a447028c9b0e3a0c4475080b10a1a039c07281df022607140d58d3a8523167c36780411322233c49482fb1d9a2334488888f118e23bc92983031c3e1d946818093083a02dc1ec833725c24b94961833b06e60dd4387871306363a8409284051b120a420f2c3031c3e3b8402086cf00be3b6c049824d04a208fc12394ab1c0a4bac46388ef03ca16cc6d983591c720db41618e4f00161a1a0f2c05f1db61b3c77083031c3e0104a558e0525d6233c49488cd1382228446380b70eca1114049827d1a06107484c8783108a3b54a6f86e1139a24b43d68359118636cc3878713023e21f40a289a503ca4e14aa142fb8b5a39920dfcddb00821b3c02f8edb08aa35e40df83351cae07e468b8ecd1d420bec2d685091ae50cd602f8edb286238141818e1f0eca0104367899107b2231c466833524a6270475e92c31d421c6ca6b94c91b12541c7664303a9763af477087630b4e0104181834f29be4262181d4bb1d7a3b842d3845505521b3c1268251105a08fc123842b1076109c6d981211bea395c1a582a39c7206cc3e18a8e852b0ea4658405f80be3b820f5c70b01260f646cd405f8d8e1114049827d1a0610a420e805f0b4e3af4a5d8e1f0eca0ce46ed8041052a381464d949f1d4235e4384850b017218dc9ac85cf118e233c3f687f124be230c447832d0dce1b9437180e501f207aa14ac2951cae0ce46ed804100be16cc6d985a71d7a52ec70f86c701261c2c97588c724a623bc1518e4f001a0c4c18142a381260934128823f048e0db41ac8e38852b0ce46ed804100be169c75e94bb1c3e1d943638727088a024c13e8835085220b41fd87f7052a204c46388cb11de4b541808ea1196e381438583d9066e230c1518c528673017c2d38ebd2976387c2d98db30b5a3b343938093049a20d4128882d047e091c1ae88131cae0ce46bc949f042e38141ad83d91c720db4456433980be16cc6d985a71d7a0d7472b87f72976387c363852506723a8465b8e0514de48fca52433980be16cc6d985a71d7a0d7472b803b0a4a1fdc41a8727105a204ca5d8e1f0eca1b1c222809304fa0934128823f048e10ac38480b90602341c4428b03137a14ac1ad86d90dce12a44478e391d1e5074072836d1a7606dc0448b2880bf1b1c222842900be381464d8ea10e12142ca4f8d790076279c05c89211256249c92f88a3138213ac19683391b662584384809304fa340c20e82a71c3e52ec75e87630242160c85a85eb0906230c3c081450f1a51ec3f886e318d90a9e477827d0eca047c4618865054e393a19cc8d1012609f49ac8ddb06aa387c3b288c30dc23b5202fc05f13fa3af43d585250a1614846bc8ea11d9a0a960258d5080bf1c2c3638d03012610746d983390a4a279c6e6805f1bb60a9470f43399b661c2c3638455088a340c049841d1af206fc154804d1c3e1d9408f805f251e142c2908dc11d423af419c889910fa077c9b8433984fa23bc4b088c306720cec6c394990dce1b941f0938f1262484a02fc11f0eca00fc222827d124224ac49388ef1186228c02f89c11c9e0cec371887d028a1e043c181c107c20964a924dc18eca013438586c7088a024c13e85170a16148475a8ea11d9a032c2fa84f90a663a3c37388c311323156380887c93fb04c44fe85250a1614846bc8ea11d9a17d42dd94c90d5e166a4fecdcd1bb61b1c4fe80928f5737346ed86c701261eac4fecc5508c20c4c9289253136a27f262ac92525aa27f6385894506ba395a3d5cdcd1bb60a9470f81290ae21d9438586c708aa1114049827d084e36cc2e3803f251e2484495892711de230c45189c106721b84372887d028a36843c090b505460db412c87ab13fa3152152c70b0d8e1154222809304fa0d54a5d82a91b66) (ReplayFast.packedGroup 6 0x4122126d04503f244d211fd13b208e07e62df8904812b3564299846f0022004ca6c84a280ff01fc04a80db849a036a0f4c31305550256289851f03d2004c03f846f227244cc6ac914080ff07a403f80370a3e144c14885b9229e025485989e9229607e489f84c913b23d320fcc6df0d8a111c05881210ec6450489c84c901aa3d3c885805d04fe297a04ad14f00fe0a442dc84470b3e09ec65688c7119a25844e0823f228e04843b1809503f212142c1423f888e1b7c8a281f98d8a1d8ca7a90b483d301fc293823f01b645140fc81e90e0a00dc289844b0242094402e914b22721af436f8725229e442c3b1827f016e4b02128d13303d2144c15081f904a20a52150c69f0d4e44dc261846f0022128c2999138852b1a7c35384c313d211bc85780110a66128a0fcc51f228207a434f829483d307a403f82910b7245120f4c1e90a3e07e48a082959d3a3d3a0fcc51f228207e4254807f0242167c289829500ba453c89c914b09fa13ec36f85e70a56122ca72895e852b07e4126c4c3226507e628f914100fe167c4f481e908de019c0fc8513049a094489e8a99226d094603f859f0a26025402d90f52272554c899424da15e2a6485641f980ba07e48a741e9a29e01fc29381e9228a08fe2dc914883d3113403f84690d4a07a401580570daa167c0fcd0b3012b0484225803704f632b47178095118d07a603f86d50b3e144c29381e92272047427e85e72166453c65688c712c2257c8a241e98b72164427e913a80ff01fc00a93570d3e11b401181e91e4a07e20f5c1eb2295036e28f914080ff147c8a08251047e01fc0f48f250986452c01b90b3228a036c899407f83d201f4792813d0e4e0364235846d00fe451211fc23f0a26149c12642918a4e4522128c23f0a26149c12691450b56453a06dc27b165e112c090805d024a231c06d8864849b44e40f29148847f07a479286af0d424d5c235801303f3147c289914b228207ae35e84a9098644cc859913905be13ec92c852b11d907a67a7851f288645020f2c5f50b35064e399923f2585063e1cd93dc824b0b7c433405f81260934128823f048e049470f94bb1d7a017c766818f1cae064c6d98355069e376c71c8ee10586158436681bfaa2e27420c9c18f1cae017c76681251c3e52ec75e8835105a08fc123813d03e216941108ee1102a17144ae418f848e049470f94bb106a017c3038ecd047e20b43408ebd01260934128842b1076109c1a883530696376c7708db30b8a38e43e186cd007a168c09082c312fe49f459387eb0c4218b414a8cf480bf049470f94bb1d7a340c049824d04a208fc123842b084e3b843b1805f1cae0d441a9834b1bb636cc71c86cd007a16ac09082c3243e25fc93e8b27119a063c0c98293138216143c087cf03861ecc3d783a30752317c628405f9dc2049470f94bb1d7a017c73a824d04a220b411f8247085620ec21381bf1db61fdc0f28db303d2376c1a682a283d31d8c2d581ea837f06fc02f8e7507f6049470f94bb1d7a3b8468180931d8a325c6d984a903d2376c1b486cd007a26441cb81f883d335a470281251c3e0934128823f048e07a20dfc1bf07f63b840928e1f29763af402f8e75049a0944416823f048e10ac41d84271af20a4476d8ec51b660874090803703da383444c927b119a26446ed834d295638e43e181b31c0a2be405b8ae485233b840928e1f29763af402f8e751c5236cc0f2d50d0d424d720dfc1e50fd60fec02f8e75049a20d4128882d047e091c215883b084e204c7628db3052235e410e81ed16d606fc71c87c303662be2148cee1024a387ca5d8ebd00be39d441a83fb105a204c7628db30b561d8c3f5824d04a208fc1238d691c0a07ac6ed81e9869a07a20f5c6cd007a1e0ca4992ea83cb049470f94bb1d7a017c73a80931a060934128823f048e07940f58e39069a0d3c7708ddb1b661fdc366803d0b56048476d8df50da235e493892eb095207e64648de5248e1b8416386fe83d710ac213842f17b507962158bea837f049470f94bb1d7a0d341a78ee11bb639546d9412580be39d40df8ddb0daa07949ae8093047e091c1268251037e376c0f2835b1c720db441d882d0f863b840928e5700be39d42268835085210ac2138ecd102a1fe463b8c6b18c60ea41d383fd16522edc0e58b6e83cb049472b809304fa20d4214882d047e091c2158db3023e07ac766822103e207e47028c9b2956527c7508edb102e35e422480b90ff600dc0f28b6f16ce0a8444541f9812610a40fc41eb9b66047c02f8e75037e376c36a81251cae024c148949f24323814770859f0b720f643b28ebd067623d4478896911be361c0f585e71db6535c6af8ea0852336cc0df8ddb024a395c197805f1cea08fc1238d79043a07b41b191ff05de52b469d41f987b20c4c5b241e5817207cc28880e6837f049472b8429037e3814a558c9b0616527c76d8ea10e0a35e436485130b9e1fdc77041bf824a395c049842907b20c4c5e14125812608fc123824d04a204941ac8e3906da20ec41687c30856537c5f4412580be39d40df8d7903f23b6c3688125088e11247478ea10e361cec6b08a47101e3ad428e8ecc824b06fc6bc81251bb607e476d94ab1c0a02dc02f8e750da236cc08f803d012609f41468d3b00923b8465688c710ca01940f28e8e83f306fc6bc81251bb6))) (q (ReplayFast.packedGroup 6 0x17a2007c8d70bd2113486488c10b3e114c8d88451234e113c8d180290032043c2ba8d9b1ffa00e400786890d1a1a4c97588c7119e49744b0888f0b0e002c24784db01ce077c5368c7302c9003e22690c90bd2230446b8d9b1ffa00e4087827b08a646c422891a7089e468c4648443001e15f48de86cd25d6231c92f88c308f213b22bac5e911ae043c22690c9118209ec22991b108a2469c22791a31192110c23e847708fe15dc2ba894309da48ec53c88bc821f113422891a7004e006405c810e9287113422891a7004e110c00c86891432043e0878ffc91af3544460400f84f6250c23d8477001e21944b588c711ad250e13d84ed142e251c4a1847f11a2493446bc8d70b0d285e007894709d9230622691bd08a611348d88a17219211448d3844f2346232422186cd1182419c635915b19620b541474cb188a611348d88769119a27044e691b898d712a451f8021003229f60d580a6943309ec50c4a17889a110c464844f234611448d384532362432489891bd1182285c8334a19807202e49e04a17889a0d4c1a78a1691831d8c366827b007a32b409088c711a225842c1858508fa11fc46084e310c9285e6bc915a8c0709ec364870928ca4baa2f4c44d08a2114c6588603234e46c42f48a19142d29e636191b89433114c22691b10b4646f2301c8c91962113c22986030b42473c25691f88c07006446484a9004228fc05482bf19621144229860323ba43842848a188c07006446484a9004228fc05482bf1962009c228860321aa1b3c020921f119e24a46ad9429200d180e4648603196128663678dec8c0712a40108019147e029c2f4860308a611346ed4a178b82180e228845314f22864a0a8c6b0c0629f411c88250d02285a6edc15b0b8532c665888c8866f0cdc99191a70a0e3ff26e0c44d08a2283a6b4d4491ad2469c2898ffc9a074dbc68191a70a223ff221fc847087d36ce21784391475366e0138019021d23260138d9b147e113c22888c9239643448e982d918c250a428690049ad3142c6b448c99b36359436788c89acb114486a8a3f004e2924a148d649193009c51f84511b76233c4648929248e4a94a148db305b2543a6d9d1e10a1a40626cdc44d089e468c86491b905b21b7c6c4c6c329dd35e61cb844d1ace460a6b9d0d51acb14347e44d038a12148c8034a3f9a06359451f4d698a4a401a6b3cce7085e28ea67ec33d071e0e344178cfc8f8f1e743e34a3f804e00a40108019147d358628691e49abf1e1c3c695a314d90ab637382ac9aa3113422985a9a65e46f484a85a923f934ee30891ae9a5f08642e34d178c7a2862681c44d089e427265ec27328a119be425866e94f71054aaf455d8802157250cc45108a6382a50bca170c6618b453d4a17942e189450c4cb7867a0d8265ac24304760882658c44d089e32768e891b7095a480263bd1f7236e169c9024c73889e114c636c17d0bbd2f2642f8bc898d70744a0a4c638fba205262fc26d02aa08821ddc3bb0f3a0e4411d8cb498a71dbc2ca49718f1a0ea4a3389710f713146137841304412ede93c88b4971f54c41b44b8b96a20c9c54a4b6f87fe32125b3c80b100e21025b2cc730cb12cf62998df293fb27f40568b29aa2a2c9e430957a963f54242cd4b0390be4da2576d3eb28392b9637687a7298d2a664048eac929f253c9cc4a5f87fe5212372c6fb09811b8e308862b0c462e2a241d3950ca90ce619c952f090517ee2fb87e885831b94371850d14be0b042fd4a5f9fae0b647de47178e964c9228ec7170e3221021f2c3e5266214747fe4a5182021d0c79c4a0b91ce566a4fec4c713b304349d7951493a30f0c21c495f93722ae24aec33d083523a640385ca91bb34bc812455d908e18b42ae48cba3320b6486048b5975a2e7c5a49569176122b610b94068657040c195437586ea43a2453d4bd240d222e0a581b290cf08f40d94835a02a169c80e48178dda1e6c25347fb977a4f1478c47cf997a408c65e9013197a145c80047b3a6921e0a3d5c7ab0f5b48242d990908f570d6c8bb47818bea19523bec6590caa1c4e2fa85c68e1f513432c470193da1952372c6e521460b3486646e585b20b0487f46e38dc60b6416091008dc7436416690a48d0f153c64e46378d964d122fdc2cd1f990cfe19f92aa8bd700fc22e45cf88264ba22b0d2cd21ed14563b2833a89e71b0492d44838672428416690bc88d3318485c441d8eb2043439d840790a61d6a202cba317fe0c9c557433985b243e219bc339066d0f9628a932687c321841efc10d0eb50dd63da90ec86e71c040a343398a0214348074337a3b614648034335904e20dc3ad430587b237a4182432b89e6150a18dc04705d603ca187c6cf1acd0c260b7956b28f50c0e3a58a0a85f7029c02382f0858f11b4187846a858704343ab408b8586022c54e808d150d022e045808915f90b0e5d08aad010e2c32155c7a7114d0a8e2fa8acc85432bb499c42959c4e5272148d5871559094646e88e90655093601789d8847f14cca8d41eb819e14dc27c40db8bf60f9203fc5252262149c03f80db209a24142df914881b7147c8a08513227201fc826852722924d742df86bb0d3e1a8436a83df2296132425480db088e144c36f9145229e42cc7a781eb0ec60b7c06a95510efa442a06dc07f0a3e144c29380db047e093404a914303f2) (q (ReplayFast.packedGroup 6 0x2364258265011a1b921b8c57906e1003e0078d489177003c45d4567801e159a27ac00f09e9235600788d483ab003c0ea4943801e2ba247bc00f11ed24c600793e29207003ca5a48d7801e52fa464c00f273523060078d34916f003c72f48b1801e3972457c00f1f15217600789da8397003c0e5474f801e1d3a40fc00f20e9204600794609007003c9d547ef801e50023e9c00f26791f3600793188f73003c8e0429b801e0a6a3dbc00f245d1e6e007922c8f2f003c918402b801e00aa35cc00f0d711e560b792268ed31dbc2fb859c8ecf1e6c411473f849605540d94019848e00621d7c849075d1a5612f86948d171a84345465b8a1a196a395cadb0fdd1c464278b708e1b1dbc66247038d9e2d1235bc26b14fd1ad63cb8ea886571d34195409589860252358c05527d9050e0a18eba8d57050c75b46a58cbe1d9a351c4232a451a6613488b68d2b211c515468b8d521f32310c621210d1a2613289668d0710b457c45f1875254b22f6c63125cd17a612c8c108b6f0e6ca4445878d8e1caa2beca01064628922bad51f074615d44cb401f9402007c512832526ca4ea451b428d80660a3200fc01f05120a1c2db8a630b0e15f420183f1039e284a2c3c5e914c616dc2c386b70d4a1acc35685ed078e29522f6c3b3072e098c4f08919079229741418575145917a648985868ba7217ca7e45b7803e28da2c3c01f146e490c512457d8afa28da2c2c50f1ee9160634286548aa3167c2cd401f8aa2007c00b8a1d0b0a062c05285808b0b1adc35286b30d5a2954144828307860d822c0c283050a133a2bec3ff146115ee42a863d0fb620422bcc93113e115de3ed88148aeb05b445488fd03324e7c09e94628ae70fd41f8872319f1154e1e085ce8a631a3496c44e991f62b949c544e39fde464c0f7905a89bf097c12e825b1595123e12f862b0ab6037c45b44818c1618143ed865888f7003c1258103020a06dc6a481b288f31b2c22f4453896a4552228c8590f7d113e7ab84ad1eb5113625784bb22cd0dc63ca83708777217421d83510775110e4188814875b1e3c1d644358f1e0e743dc4433905e205214fc81f053d107e8df90010a2246a21d7ca5f26124cca1d6c3a32b990dee3e8826b16dd078e42683a903c50dc62b99578862f153469d42fd84ca537216ac74b0ead07ee42a89f283ef4d4433941c38d7e0bf44e2414184ca16da094cb2b1329043e3b4810e824709b410e811b848606ca010c477273100661248840801f28fc226800f0032008417791b922b646f43e487b514c100660079335003211440078a3f0d6a1a8c35886ab05de47848b491e50f921ed4526401980321434524410f8252009e1ec833b246a4b0a010d335001d006600793350d46009c358844d003211440108a4901da340c6b48dff1b810086010800f147e0bbc1fd8d668043003c51f82ef004e006496e400f919212a451f80210032029c46484a9147e008400c80a9078e2324007844d089e28ca085c3c70151003e46484a9147e008400c800f014d03d691c84ab096e474a007c3970aea042c07a810f0d16042c007804105aa487c46388cf111e24a400788c9089e049c345800f0bd2232408d8eb10245046e92f86990d26003c2f4860d1192009c2218019089e114c22b811b239e1c0c80a80b909d213ac07380e508f6070c3e985f104b621944c281412641046e22b8693004e00642bc84eb0172046a085c00f1192113c22891cb095a478207ac0f5072e15d400785e91192110c227810f04f61b3c02082d5243e231c467925f1186223c494810b0246049e8c584ad2331048e013844d0032113c381953282371c0c22988348217003c2f4860d1192113c229850d0172039c07284eb09d2096c2a9810b038611e439f8531239e253470095c2821f359400740f5872e15d42f486a30e121c5407a90c121d6383c85540f58bd20e5c2ba87090e2a03d43518453232a47ec707912081eb062c16a800f00821a2490f88cd1206043c4e088c712c21c3438887090d1a07ec1cb85750bd2183446480f5001604a409381230236115c26f85810cc207dc21983711346269c4d4897511fa270c45785d3100612b485a87b7075e0dec18b895a86e31e543c683ae823700340c5800f05aa0104344921f119a240c08788c724be07ec1cb85750bd237342bd84e70cc607dc24083ac81eb003c16a80410d12487c4638961119228fc20f8dcd01ea069c6a840f5801e2324020868905aa487c4638961083e37342d385e9119a240c08d81f70866062c08781fb072e15d41d687872b4610d407a83af0f1a29a49c0919c81eb258408d87090d2a110c3ca83710b0e2a042f684e31c7a21944f580f5140d12063c395a314da357c3ca83ae886b1e1c6af868314e90eb638687110e1218344d389a51386266c4019333075a29cc68b8c7314e1107e22b84df0b090eb6504832514cd07de1cb81f683f70e5c4218435257e28ea0fbccbd1475046e330865f0b0d043e211841f075900a60fd825b0235003e2f4860d119200a4221844d0032113c22884531cee39cc8d191a723624324460859f11ae04f400785ed0af215ec0878ffd007202e42478c6b14324bac240915b00c6018446784df111e039c07281df04b6059443f88b103ee15d61fd8db2891f113453c4481807209ec50c92eb09025192087c8d71b36) (ReplayFast.packedGroup 6 0x3b9431b8e2284932b8c6618add0aaa33720f4ce791c8e039402484c912e506be37388c281ff1d8c3d940e5945a09241278e791d7207a469f81af1bbe00cc333866b04a603fc6be811504fa3a946df84f91dbe02c407294a126b109f608a82530cd62b54772852d0d9a422c78e40ff945a09241278e791d7234fc0d78ddf005a3b440278f1701fe2b7c7318ea50b7e3b947608db70ec604843668449006609ec13e4253806609ec0168ed115be398c7728ec10d9a112c3b182531afa013c78b80ff1d4a16fc6db812104fb515c704871501862644463828d118621942428f1c84a7199c335851f0a0e3b7c68f8ea4849f3ae40f48d3f035e377c22a86cf099a11d478e82c52116318408a8241848235f2124ca2d03d234fc0d78ddf04923b64367895329ed092645e8ed905be2cbc36194ec8483199c33585011c6107a669f86690cd612a47248ed8835f07a412481af04a607a441588390f86090413e8982848320e40f4882b0f8634fc0d78253049e20ac1208839177e2794170839116020d44524427d849e20ac120883906aa0d7421e41af83d23b6443d89af107207a441587c104a606bc0ca8b1a835f3b644a982bf035e167c6a686bf04fa34743b286fc84fb0ca476c8f1d1a9a1afc4a9883903d220ac3e0827d057e06bc2cf86690cd60cbc1a88a611a4e1d8c21789cd193e32944e4847724910ca676c8d4d0d7e254c4d782bf035e167c1948a610ec61bf2194c76506da4fbc93189cc84fb07a44b4425383d2093c12081b6835f07a4127824104a609f43c281af1b6e260c7728d3f00623b6435f887b05ce2bfc5a08e930b562ecc760427d83d220ac41c87c284a707a4124c253049e09041248e3883d3298c15f89af05d237bc13e8ed90d8200fc22a895306b620cc69f832914ba16cc3598dc511064c147168e8b0d5e33e475981e91c2120ce53182e91bde09f476c86c112a6167c52e8d3e84fb09f402a86d514c60ba4141802d1da220f44158249107220cc704875b0eae25cc261871d1c1e1bcc9d88a4d99c61ae2419cd3f14c60ba46f780551db2254c4d782bf005a3b44333866b00620ca479a8d1f267e16e47528ec1024207a213eca631db2254c1748def135e0afc1ad88330492199c3358a4d1a560ca41ab834d1c2e0fd408f8f351a3e39ac0f493b11bf907a6224827d018607a2531d1ff1cf23b643608a6325060d6c1ab91ff1afa19ac3338d1f149a26bc72d8d3f1d4a12ec28680b908ba24ac4488ad694c70d5c533824106b6092410e8a6294cf0d5c419882b102600b476886650cce193c32a91ff06b619a43338a671c26171a533c1df0b3e199c335928123fe26bc76c8e231a7e39e476f8ea5023e12ec285845a94c700b47688833105619943338d6294bb0b3452e4a618cd2199c68e8e131a71297e2928c6094bb12ec6c1892c94ab008c18848838226016c36084bb11064a542868e508e83497c4b08740949b293401f80351a2529366d180311a5529262178e5a9307094c12782410492260a22dc03f08b528fe3b187651bb239bc6e44a3b80461672506ca0d170128de947803f1b5912b6256830e930738e469f81951b6d1ace3348667023a04842cb8eca805b00b43328c270d66260a518c16118a11ace306802d0cce394c3594983930600b45aa4a2d907a20ac332866b0ade1d6a515c043111202a2512c01b0151260e01686150cce309230cc60f19ae337c30c8cca8c1f260c312860f19b5260e667861319910bf60b782fc92d320ac1208bbe91ab18543168cda8d6730943098c2a8a07140c3138fe28a072e143078b828653016c02e8f1c805b0ca43358667005a13dc7524329865214242888503107a20ac3ab86650cd61acc2b78e6c8d6719943358c970ade35c2194cf350a2235f43598ed912a612a4284802d0c1a235419484c91b9e1b0c16c94ee86531acc28483291179235612082490f0a1b4c39d80ef0832088245ece93098639e2194c02d0c1a20cc415847509a21b4439d8e4d01dd00b601683290d67140c75c43298d661c6c752402d8d661c6c75285111afa1acc01694030d5e199c3348e3f0b3a03bc306832902c236da194c13d0b8900b628484490d663b6438e86a70d5e19a43338dfd04fe030c78f83291c7e0044016804b008601342ce92a31b6e34ac6e78e711cd20174a4a898286531424359871d1bfa09fc35786690cce12a471f80ed0b3a006c7388e8508923b644a986a70e0a1afc3b188c3117a26ac4b486ff06520afc16c82cd135e0ae485146b390561a7c35986af11a92876214866510aa1f742bc48ab8b6e05b414e88ab0be128365068b78933b267457a83ff15ed286698d854d12fa264cabe4a178c524dda509cf3321610bee17d80ac94131d9436287f70e161e0c4e3925311de0c123d9c6cf0082169c3d94a078d9616b429087f51dda277a500c5bd1d31244e1a4834b135915f62be891293e70f243e44913943a28945008325122628da4f8c74b13d715a43ad49e184ea4faa489c3c11225276e2c485de855b05b40b782ac938b0f1c05345c38b22053c2e149a980ee2b824d1c58f0b81261642b84151029259e06a87250619256e082802a85bb0ed49ba41bf8d9a0b740df89cc929b032c43ac04f01d90946128921686670ccc24546e98b764c02372c63b0d0208eca1542ad90ea0ab22bcc6e927f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d42e34dd588360cf41fc49e585a627926e7c8410835373624c802a9b93106c1a58d629b8b52a43ab4dc18556546c8584dbf86a20d5c1c84afb933a2bea6dbc64d0b9536ce1588d269027214c4094dad8daa49c23b8c77106c1349e39b87390536349a6d1c8090e321cea6cdc8530e7223da6c1d497057935f614e8093057a2a644c848678496219a452c8a5083535e627a87a8946f16cc51b4d139a26106a6bac05f02e135c62e385a91625359e06585469acb11dc2e3452d8a12478a0a8c15100550fb61f6852c9aa3235c3df482390a635440b847c785e201b4178882310761f1a2e4d4b90b91358e3f395189abf14743f44d5b90a61d5a652c05f1a4d22be1078ca483a70d441fc81d703a622ba078c4ab01e1309600d8c249aa315e4252879f0fa5353699d82bc9a9311dc97d4d3f99662a642514d3b8016129269cc9e921390f763c783dc9a6b39fc11e93c30d4e10fa695c73710a61ce44048d278f4a05c268ed3f128cd346e2d786b29a2f1acc2d991c29a270d2c1fc4d118e321f8435c4ca79afe1e8c35c42318462123a649c5b32039319e24b86f295bb045c7f34ac18aaa324a546cadd151a2b142db8ac096df319c5b78ca69a03134426a8569267133fe3688dfa99f309945454a198c522862677c85f0ada1d6a671d0091e053376026945699b704d497d4cc986ba172a501ca0320f933167d68fb90a163ec2661c5b30b6246da659c57909451e963d287a10d7132c62b381d50c11329671f80ed031212aa64fc72102e131ce9ad951c98d71ea40b84c518e3a1ae2016c02d06c930960118188982343248128bbd8b5e439a5d9c17107f20b843d443ed87da03925cbc809101a05c25c2c10d12b12e0e00e80a897031b4c39d4b7985ca29725b8c35507e92dbe1d18b30906701dc4194b6784da08725a2ce61028d2ce67a0912509764452595c05f01c92c7e39d87d70d711f0646b87c08e7b406439e8ffc962b53cca434b079d024542582d11b222a14248914b01902a20bc379829a95ff14742f2873a95f34c74096883c95eb111c224918695d31ea428e4ae390a60b0a115c85304561d5a570c1191fb12b568a88ad51ecd2b7e14e809305c20e2456dc51d0d712b6699c84d095ab065482e4a81853a024c07287b7087d293600f829914990886122823d044129fe108820501c929d619488d30c9d29ce25a92f094e30b841b34a6d808a0da2534c18901c9299e368873a8d9f12ec8cc404180821b3c16c94f094c7013ca2b4a618d3a1a9c20e4a5d8d825022524c1ad034a12aa51fc1ad034a0392516c2f314173ab415e49fb876653824f2c05b0dc2346a4e6c04328ad26be9df83f693532164a79875a8f8f216496887c71323090415e4983895603b24b9c93101c903a69cb8ce728a2510407449698f364b2a4abcb07160a2c345888a771629254e1928bc0925f2aac553839d157524ae06980e491cf035c01546cd8d9a4d0245ec7970bbd22e606980cf06d9064e3858192910747ac8a0911d2322043c8ed487b82b60d8a42ec5670c111d0609081ef006e1d04789484183ae074c01548338bb64fd2075c04b0342069c255883301d607fc13e483d85321cea41ccffb25b51f8e215817b01c918e64d68acc89df13bc3f186390a8d20ce2be84ab0096200c075482b84ea1fbe0be81b28fb314cc99c47c380ea01c407243cd8d7e16cc1e647b98b76386a0bfd46f02fe16723d9c6cb269d1e162d9887d257611e237ec1ff01c91ace35986fd211a16b483246fd8b42168c83746b39e5a426a352c0d101c919ae1d9885c8cd313ec27c87210c0d002e00589a88ccf002c9fd4579801615e2332c00b14151476005851c8be7002c58f45e580162d9a2afc00b196514b600588b889ff002c6ba44e780162e5a266c00b0bc912ae00588e688ef002ca84445b801624ba21fc00b243510f6005936686db002c9484329801617ca170c00b2795082e005820a826b002c09a42cd80161fba162c00b27f90a3600593cc84fb002c964425580161f62129c00b0f710906005930283d3002c4fd412b801604aa0b8c00b108103960058254815709b481481b28103002ca8494b080c7214ca3a882f0f32240c4094061801626a4251402d867a0af2005c02d1db2002c6df84ff015615240f4803f04822ce449292d50d823b7c9768e0880173cd412982bf01ca0a349a9827d1db2094c1668cff015615240f4803f1db2090459c892312ae249c4e0892124be4974360895302e23c74040852d1bd6122c51f80090016018c030878309ce116c21f855e851b094c15f828d04fa3752146d35301c909f676c80ab0a9207a401f82411672248c923895302e22ef2129c25303d209049478ee4848307a405585190481094e491924702e207a476c89530d821bfa127c2ef25f105c60f480ab01ca19a433584a90956344474940ab815612a479040ab81ca3c8475c84c71d263b640b88ec1005a093c772402d805a3b446db80ab10e235f2127c1e90b4e1b0471a892b124e228c4e0825282e33c840728eb91db2131c7498d0103d201f40168ed10cca19a4333857115b239bc7728db71c4600fc2d98e35049e1d94490892b124e40bc47788a313821ed435293ef10fa48540b6825919e605c40ce425383d216cc01f813d08aa00b476886650cce15c494590b50b8e33ba127c1e91cde) (ReplayFast.packedGroup 6 0x1472734c10d0a8d13369be84cc9beb192462b4ddba0d63e042d7920e90a321443e043a187422ff26b9c53329b25072473c93111cd33368c9901103da420a663c1db0e51326e80b81ed211d25761b4895d06c91eb63d691b8992b167c7924c798e52076c64d4bb98b4247f25d4c40318f12cde8c19233218122d645a8b4885930b2496948b5975a2ec434a8b9c8ed3471c2d891be8e43090435c46eb992a333459b8ddb198d13e62e585c70c76167219cc59f1be9029605689d90ad2029439a84c9067235a419c80a51cc210149f48958891f48f46b9437da1d248f48dc4339814a3984a1742bb85760ce486585111f810ce6284850d1f950aee7e190c50a46435a052c0a50f920294137c3c52a29094e2e383670276244c2ce40a5814a4d4c5c29514814b029412980ad13b215b42a4807d1e4e49aa052c253015a27642b4856d098e1524730807d21620294137804726a651f4464426f85760ce473483a5175e2eb454e8ba510c22efc42580f904de123c5a440a5815a276426390b10ada152403e83970576011c9a980a528fa0d34a9042bb9e4e2ebc57e8bad28962ea2129cbb900da1baca4680ad13b215a4264856d1cc21da427d84f91be61a9c34f86af0e422564a3e82bb04a60e9420282292b660df46b18e17116a0b647e490c90a4a43aa3b4c06d056a01b4375876910c225641d8843b05721a746d182408ed302b44ec84c90ed20e9420292f522b51da605689d909921da44afcd6908091da61be8385015a276426390b100da029400a8bb90dd6523495b84c90ada1d4c0b8836707f620242028d030c1a1da42e3895e9ce708ec10e40638792018a23dc23d08f52bb61de8aec83fb21140fe4943803e250a718c6ed24c923564138e30879b00fc1e64785807e1e12426c62b11a910d64268434934719044d145c38c86170a1ddc3b1077525c64268970916316cca0647e18f4e22c2345c6af0d150d163f083448e9b097c93444ef8e9a13ba738c4c925fd39be2fa85b90d3e13f401186a10b3539b6050809b0afa00aa66cc7390e6e15f435c4241853a09024c4c035131107f61d181fc817f09fc05f4c63881e318a0bac42302e90b4e1698cd8902357244084c99ab6e37524afc3a50b6a257c9d24ac5821a33ba560cac5158232624afc32712bd39ae6018ba7064e2aca734c339174514068ad91690a0245c2459c8b30c5e2e52733cd7f11662e32732cfe70a0e45a2731c9fd09953986009929a96d32da46054c45988a3012444c043111202921d2c3a524f1397e81e85b3225139768db91bd0b62419a654c5c70b96190c2ce4a2580262892650cca9193218bc6504e5b949e211c65542d785ae3e5a6aec8651242117a68dcd5d0e5916962d28d1b2369395e85b830f22b139567b482e5233d31ee63d920a8dd3182c374885c9193572446441bfa3ee480490290e70ec606fa729c60b0b7221725b7c9e905ed12b685d915d22ca12b48be4b25964a2dba728c50b22d504de09b80e4917f016c37088be9c9f023c74e4cfb82fa4f7c41d84cc916718c431a8cf0868b0d141f9425186260942424ccdf170e22cc6654437909210da63acc75115633ea726c3e5202e47b428c91b69c931e5c2f04125a402439c8e881251f2932061fe8c80890717e424185ca9a2f470c68b91b30d6535fe336943f1afd391e09a85f29b8b21646e24d7f94d618943138b888253211c09486748fa71ce442987d3053635fa71ec7cd02e12e4658c8c4b0752302245acb9f17622ebc5d28ba3175a0ea45c888b507fe572c5ce4e3b9aee23da6d9c853053a024c1428db2994f329c0b84de9a84a2faa5fbcbf70b6d310e5f48c1b17aa30d46148de9188538d671a8b189c7346bc5f64b0996122c2a34ac4010d2938d65858b1d2ad22bc270bcb0b16322c2470b4e3391ae3aa23ffc7ff181138c6142882f0f4a07a2717c0d309f138b63e182b8984730a46138b0f1c8a308a713ce011875387e17282d91e61381670f85b51c023812711d52b1819387e2da89b91c09091e1238b0a8033074400c4e09987638246104e179c2e387c9bb4e2188022fb25b4cb610806313a409c3fd16d11ad635a8ea9105e1e643e988129c3f2c3c2a68b109c2f2c743148b0e96132c741ff8b088fff1ffc6264bf787fe2fda622cb5b08063112708c14d02ba00aa6afc84d1092313a123cb1d08062bc200cc2470032073c6af43a1983a100c5a9415982b2052c01543998742302c1cc8be89c171e9437943a59c16302c1d28b1a9c170e9c1d58b0a9c1315346164dcf9262373a481c9030f3251d2703c29d056e090604982408c0711243014e05989a2c646258c3b0b162d7a509ca13055516d66048c0b161630342da8c029c03544caab4309961e2ffc6118c2904c60c226ffc6bf13c937f624b8499196137e68618f6905be467a3a0d05d232e46547f8918f0b4a1d023dbc24301ae1eda2afc9310abd37de1b38df58b3216a26f8c0231be537be1b3943b069137b642c8dec8bf3172c2e382070bf21952534c27d14d137b619a87be9bd7106c371c33d2725186e2818cd71996186c5c345038dc6140a6f4c54b14ed12c600d84a681eb48e407a91a3096246e2266c4cd292e1ae26f2c7a30de5319e3d18c669a5f1954697864e9bbf035c49881d70835376e0b785f080ef01dc0be84a69bb30c0cac2412b8256)) (q (ReplayFast.packedGroup 6 0xa606f802887970f241e54f3983aa182a3b6c6ed0ed93c5e78b90dc9e6f17547954597802a01142cb4f358b8229942ce4f31a616186a0b9d0fd222a05cc8d14f2da36e3c748734cdf99be187c67b4f2b80be1472794c1f103e63eca532ca650b95336e02f8cda9e47409c8154f2183de07cc82f4c939dce324c0898c611e51395612f867691d7395498b82e511d5157e0ae855e825704ac6544f1f8d66329a78ed08f277a4812770c34f03b53b56860923d23053b4618790c09d133b441878e8923053b4676890c089b74094187906682ff1aa4709817e890f497446184db090d31d62cc8ee106cd27ee08282bc81ff20d428680ff23b917b64fd8f328a07140c76a85ec968f31d45a34c81a602386c354885c975326b42d2421d848a08f410e4a0d819e37ca1ebca0d19022ea41eb840114190a8671b82a10b7648a26ddcdbb219d3c6624e90b092b7040c4ad4f17861e46aa76fc74f1dbd110e41484428d170d3c3454f13826613fa773cfbf061e3fb2219c82708652cde59b8ed124663a2244bc8971a3d3b7e24e8de49be3165497d8df121bd2df67748b7c992308340d8476f9dbe32442d3850d1f9d0836106820101c917ee403876f0bf53b9606b87969dbf32442868fc69d970d9c31c85a89d833a247424dbb9d963f3a648d0d30b4e436a629cedf232d29e63ed8c5291d7425c0f6901e90631c0c53c46b390621aca2d0cec10b42324215dc2bb11d636ec97586c3083d3b8623b930098ef3e447a88f691e86043c7c2461b8c3631da648d0c7219d32066408c909d8343bc87190ca9773144429191808c37186c2d68ec08c372ee48de45ed8a0617b430d4edfa33a16b48c14edb82fa17844a4c827129126b64d68acd07e60fc43b795469db346fc80f850d23cd3b5630d86170c622e4a733c1d10c0929ae7338a6a9d5f00447574949905e20dc65345a18b5a16848724529929214a2768d0e12156435408790b29d9b123c86443cb87960292765c50d21b520ee41788371076329a239c71b08e50ed61da80a49d83168c8d846398c7252e254fca9f0a1a41dc2d991e49d7b2b341b34ebb8a1a14948f44bf3986e30041ff8bf29d53345c32c4a5581de057410489828ccb084410286648e5f3aa439742d585aa1d62391c64f0b490fbe39183ef14aa13fa305c5670c153ae617a928285ab0b542b74eb7978a4e646004eb581be1cf2749cab901be2d7a6b3c2751979343ea5c87e71599328e6048c4b073a2f9a649cf5d02263fb2647c00b01ca0184081802a98df2f141ce8bc098cb1e949c546a597c630f41ce8c028ab3033435245578aae156455c428d851a3a4a1f6d3c307d9303e25592b885230a4460744b1a53a3f9a229c32b0961113e1818cee889b114c226844e873731bc1cd8ca298b30e8c1d48c64959f2b3c647832518b12de625d8b7896fb14dc0724ac181de22be076801b115d2a8e5438d0f15551dc63b88ac0954303146b34a9f99263ed24efcf7302263ff22c3c58713bd2a1654f8aa3150a2a845b5c2650ae90946089825095ef0bd40db46838d062dac57b83a316f904a631481289d671d2cac24453a2be114c7aa4ea9a5ae11723dbc24b0f6d3a3e5558abb07522a1a728c0cf01c9307e170836285a71b041694b8d83a6106a513cc01178a289c6034b2d96a2037c5554555984e307c2aa8aae94bb297459685211ca129768b0917f0a1245b2298c45d0a622972548c25b15212a0e134825f1505161e96b858696eb0134a944b358b8e175c7474b2da2ba143c8ab4afb88ee1652560c3612a160da24f0c9e922b51a1e3438ac08ca319446a4848088d311a48ad499d933a2bec59a83fd16590e965ba8b8c859f1b4411341b78f920b3c42f8eb31d524bdc1d292c7257a06d425c8275036e1f8c4f0868120e63b1475a83d3173e2ebc5cd8ba1073a28ca75ac05125f10e9616792f7074a3ace56282ce87330e6493f4eb18b12175438f4ea9859e3a5e42f82c2874b022c1d28f58997b217c34042e7aa360b9a655c05327e520ce4198546859f0b3c65e9514897308f498f42cfaa2a173c6738a7b0816127c1e982cf23fe0d4425c808b1eb20b8c7cb449f94362eb450f8a9d16922ec45ce8393a7721d32173d389093e41cc3768392859f427c16782e71e6d25e6252801b1d2d12e66558d0085a325e41688f97096e3dca168c4bd097246e2167c2d1059e3e5a173c2e7059e4412752c4571cb93a8628591de9d2f4b8c2524e938fca1ae2747c5c70b9617545b24e8b8816339a73fd4b30b9537f60b885790f51373e3d2838e995713449558e3695d737f4985415182c605420c2caeb056a3ccc15b8185292d31f630085c4971b39fc63e840119552cee08f812122892b1e0f88fb69093212459d46878d0e156c2a68ac68d0f1a1c56545ed8bda2e32689cdcf1a25141e7d5850720b13a2689891b1234e043c88a4e85941e4c52740cc3f1806100c5ac4e739ce63ffc0f88fac9cff2dd45be4e7383e607b48344ddb848639ca68bc213040e0392662c1d50c152226107820301c904de01f934c826704cc09b46b398ce0a6a052c8890149169668b86b30b621692501ccc51406144c2929062993f0b64187471f8e3e13da0f2d0bf0d5e07923b4d06b1bb61da2389c7130b951c7e38f8c9e9cf3066c13295ce96db04bc5b645978b2e16a23cec42b0f3a) (q (ReplayFast.packedGroup 6 0x1bfc4d889b31252234414790c91d9a11620d1c2ab07923ab43a887530ada35dc359854905560bbc15f839709520f041d987a903460fec1ac83ef00be05c42478bab1cba23742d0862f1e39123e3868ce887df172c2e38d750bf617dc2068654834735dc75682ab07661ea41e085690ea21d4c2b686b305de0bb425481a300be31d4674834f19da017c0b88a7501b621c49d88b371d0a3e042478ec08347167c6bb8ead05560ecc3d483c10ad21d443a9856d0d66152417780a10136028c15f83970afa0fbc1a7816104f2068c0778f350b8207542b88c2300be340c28e8a0c834704f42b6865503b6068a1f7c5c706ce094ca5d83ee8b4331845de85a126023c8a40ed37f2615057e0778e3f28ae057c65447fd903a1ff2474c26919f11c8e51d84fc8d670aac1e482ab0afa1c8c42987370e7213543a888e917be0bcc1ad82ab0afa0f041ab85cb102a1acc53c8ced8c36292a5efc4d110a63c345ef48e9855615f439188530e6e1ce426a8751100e2f7c179835b194a13441e088e900be3c7a474c80711d2017c6fe847719d316a452548e980be23a25efc4d11a02538c6534a17942e2c3a18bcaa9154a2ac455b8ab9062e2aba391c2ab09aa15a43a887530ada134475683b3078e33b4678872305e62674a718b3d02e217546aa8bde8e4733c467682ab076613543a887530ada13443028ce90932017c0b885d50e4533c615584d10e3220f442a4bdf9d5a0eb45ef8d0299db0aac26884d50ea61d4467688548cd32a9c55d8669150d33b61d9835b107a171c38c8f3719d335dc02f8dfc9943382431e47239d5a15f4369835b107a0a5c38d8f390e46292a62ecabd15562ae41d78aa897bf25dc15e462f9c0218bc626460f8c1e33c430e8ce8967b1c6ca6d84fa8c7b18f45894a1798522f7ca128c268cd3509455c460587820aaa1cac6690c090b4e5cf8bb1142e2eb2155c26f05a5060e41b82ab072a060c1814b1990a6274256dcb190ab62a1a328cb4b06462d22169c65105a6398a4e8c3030eb50eb65878c2718562f7c61483ad1841040607b8101156122d653887a915b50dee5548ab915562af41bd8aba8ca30b4c26a431f95662a545538abd15760c7c54344819b921952169d515078615b41698413081610541d880a506ae22d2169c9d1014a13449e493c704724ad42138549076238dc169835b17290b4e05284d11c6e1d443a98569095215f462e87370e723c7c47482d31bee37ba169d2f9069a004c00a8e51167a352432882d30902140a474cd6511d237f262ece37014a15246bb8ead1942196462e92f90da60044009873b050e129c59e8719272a21341694ca1966a172c7d485c69757300ca618c3a837706ec5d14b9997462e645ce8ba5235e2eaa45acead0e4e0adc26788b498bb3ab415b8b95899e15d24fdc9fb0a8d283650684fb004629a2424c65910923cb2092cfb702492d1ea618b46846308c462e4b9380be11da5c3c2410579285673882f68ffb21143fe499f8de213424cecd0105e50b4e9009103236e3e544cf82d2909b21346248b87172a18745c943a5a9720ac4ad041a9853a024c3a9875119da13fa0d1c07d0952152467b83a5133a285452793d081e306a402581a302aa03c2643c5690ac929ae7b382e52331043e0878ff0916718746438b4319ea31c41ff85b6909329ac6bf8ca1116621227dbcf950226405a7d5d1990dc243ea7d4c6550bee37f27c2c0df120137e618193ae9447288c192868699db0ac456f460f99da183a63bcdf918ee267404393d69e4328542ad93d6821f3f7c7ed9015021e401a768cee50bbd349e10e8f5699ef3b448c148e7844a488c0a688e699db18443148cec917f188c30b862f19ed0b2e16588be91f310ac693484d909a23e26b9c4c71ae5018e00f806295db09d45764d358f463e122fdc7190bf531461228d34876b0ecc1da4287850e31426efc01b1bbd2ece2148bb28dd3159c3744df78b3e37da199c4470665394e2b38e529a4f214c6934a81850a2a0256fc28915bd1ad600f86b49b37366c3ac4b79806a2de256ccad905e932063cf930a973732043509300958f3444a1c4835906a19ca542d31705ca3c845638ff48d2b312c34a8bf88aeb2e6c5428bad16922ebc57e825b0ae93b96121824b1dc90e463d28390999b1edc0f981f11f51053e0af814f0055138e2718ccc8f6f41448a981ef1fc1078e5ff8b551efe30a458781e318410e463db83909ac318445ae461f8c3e2d7a3b7c0df156503fe3b780ff1ac1394638e8347276137be2678ba68bb7176c0724dbba89e37ba541ce3f01de4f641a443ef87de05c242ac5ed05e511ce2398c25197520d61328a828c7b30ec5f19425187915de42a863d0aed11ce2398e511975123e41a848e9ac335846dd4835906a169c28691dc9ac30c3c6b088349077027c04c802a8937209c41d42b384d2566203dc49b056601ea45bc7a5116d0e363db838c9f23037c7f34f8b9ce20bca66fc99105e523e647c8cde9f0b125c2ee4f81a25247f48f2810f229d3d6e2a382450fc9323600a805319193d5e0e680d6870310ac1c0851c9eab196432786391a113d363b9813b0e9f256c3a785429e533fc48c78511232d386e10e854689c73ca42714c819c3607446404b7396e63e6a093c127230529f60228a7c90630054a9d470390621c0c86786bf2199) (ReplayFast.packedGroup 6 0x306c5ee8bfd0b6e2c32366cbdd11562ff2240c62b090102460a38de3012104ae2e58a7f0f2e04aa35bc0311bfd1ace7108c0c8d17111c02e886880cb0c4c03288d883c7078c84e8fd3141d18be2ea86ed0ed61ea20bbc1771115189e19c83648c4b18bc71345798af212920cdd54f0335107e76c8a2f083d17de2fb86270c4a2d8a319cc2717fe3dfc4dc461f8d620d82302c429083654421eecc1317ba2ff460d8b5307ba30722fec28500f200aa2fbcc4d0c662d7a2f4c29d0126290c634843e8b93389c6bf862f184d16861ce8c0086e32fbc6098bdd182a0dc460b458d995e16348e386c52389163635e86bf23910d1609683448a5b148429645858b920d8a2b3c5fd1c5d14a632a8f3489b71b2c776448f891e40048118521203d123e24791c50a464832247c5270a4a46fa16bce1f05ad1206623861f184d0d161a286b888c744949048a0922951166294899488a31adc47443078d6e0c1c1308aca889f0964548442b950a23aa1f2c5890ace31aa1d6c115155d0c1e35b88e9166105fe0bf80ff0eb10a866158b55155e29145238bf10726309a0bfc17f03130f0c0c1c3c72a2905fe22c85690ada15241cb818902c2172c2e38643060e0edc1d983b509a2060c41388252b9605fc1d682a10696284a150c1610b96193415084cf07c90eb61d9834d142505fe2688e131a0205fca364183860e0ed4268818902c2171c07f83b308564f943ab85790e8e3ccc0c1834d0dae5682183c18902c2172c321864d08b20c1c20685cb0c1a15a42b6854907590c1e0c481610b8e116407f844f104e2094414885907aa118c22884c705da0bbc379836716da52e4ad08e6d060e5012228c459089e21641ea818902c2172c321864d0ad215b42a484d108a248741a6885488a318341d6c39706f70c5c1d6830f86f6192a0c4c0ff15c611642b6827901fe06241ab83590bf2106c2e58481061e0ecc247430f8b8e15b42e586550b121c3c214947d08a20f54187899c831311642b680ff03120edc1d983b5091e0d6c268856d176e3ccc267448f81de172c3be895e831303fc247835b027a11642b685490b3e0e5c254947d08a2136c03e82c31086062226dc3d506b62154268448f8ada172c3be845901fe03bc243cd690c95118e14c846288b32184227c0ff058510c6a618e2287cb2e7c70b8bad175e51c44ea43cd95fa2d245d68baf153a286c50f8bb1173a4ee42f4437b86f60cda1d6cc3318022fcc9bb437b86f62f5c5e98a1917850dee1928e38866f301c1928bd0861f39b40668a6886133e842908f9e85573d4c2908f50851f3de42c28f6e83fb1484285907883373de47b785131df105ce3a48c6682bf008c2c68e4881ff0aac1d986b3021a33bc0af8ad3014605cc3ad885310864ebc07f807d0e4e0e5c3ef828f033607f4124419b875a18bc0cd428f9c120c220fec68714461adc55c8aa724422af20cdc3e31fd619bc4cb899513ae270c0cd877b0ffa56ea0cdcb1d126a2faa0b9c2ab0d66057c086875b01fe1f7c265859f10a620b467793af15a60bbc05080a300fa0afc1cb84a91e2e09241478173027a0d640b0819b1daa03bc45487ff0c960f944cb883482e7172c2e385d70b120fbc68f83370c95057e30282ab0d660bb43a880ff098e379485885690ada15242e682ef014601f415f8397095215f41e4815f00be1f4c6bb81731816312c5f48b1b1abe24d20b9c397061205cc09e8359069e07f40ed864f1e6107f65278e1706f64f441308be703fa31320b9c703075a0e5c42487ad061e46f40b991a321921de44b384470dbe543c13d91a7090e26aa187c30f1d960fec20685b52986316c1bd430fa862259c54f4309975630ec5f18b13180610c449a415f85560f2430286b305da1d4407f84c71bca15b44028cd907c6293c2cf86b3098e152415582ef014601f415f83970952057c09e835902c2062676a8e3527a21ffa0afc59f0952057c381837d09b6468c8de90c929da1b320afc30f0e060df426d90d121da37441e640ff85560f24359845902be03fc15582ef0142026c051807d089e27444168b191bf20e5c1d9818906b211d46bb8ac10612393419b8a4b2a0216a20c4c9d1105a2c646fc8475072e123c2be8ead1aee129c5258df72602053430d895b03120832247c0ef06121964726415f81fe057c15586b301362c6422cc0ff0995057e07f82ab0d66026c0af84cb04a721644e8415f81fe0aac359809b02be113c265415f85561acc04d80ff099627444168df9014601f41d9815f06b2172ca59835908ea0e5c2e58309066e1df4389821308e5057e15583b30d66026c07f84cb277e37e417780a300fa0afc254859f1e2e3b5423a83971aee0c240af8253069e05841f98f2082bf057c4b3833687df03bc1088982851f2b6c58741a38e721cdc70588f881ff0a3c15583c103461acc263854905de0bb4051807d057e0e5c254856d0ea61d442b4873700be0fbc22c87d708ee05c42d4835901fd116639b8cd90de620bc07f8359101e37c42d440ff80be1fac63a84331bee0d3c4388e5108b22cdc07f8ec088b313ec68f864503890fbe5898c3918761e54601428f8d66068c775859f098e0aac17782ed057e12a42be87530ea215a439c828f19b20a6c34589a306ce205468f87b91ca23a22147c6d90de61c0c2cf84330c9a19040778d1f06fa)))) (q (q (ReplayFast.packedGroup 6 0x43c3a880ef0ada1d4c4bb857d009e24c453186d11c7e04b4101838104dd080e4a6875110ea03142a380ef2b1e1d4c4bb857d009e24c453186d1280615241cb9283069a2be41e382e90406193458042038da21c9c2be8ead1c2e394c18b833704c2076cab894c3276a30320edc317066e192c5f9830f0c2218746264061821e03bcac7806106ae389410782031d5a06e471683b3087d018608780ef2b1e14bc087812d01de563c030856f0ea21d4c64b8e3f0afa0aec66e9283069a013457c83c92a52256c2a381db06f635dc14f437ba73a0f5a14fc83d053e14742ea8ce88577043c09680ef2b1e1d443a9836714e25454179943112ee2a0c50540618ea21d4c64b8e3f01de15ac4aa88e304e24da49bc85f3040a3ab42d48061213a304a15bcaab154e2aec4558a86853f20f47568ae8821f0624087426f86ce29c41a4828d25de3ab20f1d2c504ea002c2b58275290212820edc5c7024a18bc0b841258b9617ec2e3410f8ea61d4408781e30da2368c0b8812503b60e1470341db83b6043c1ab812507f615241cb84cf04de0f14925426f84de563c20a840b079909be1fd8549072e492a092c7510ea6078c08786d11b4605c41ab81db07660bcc13783b306ae0bcc3a986d11b4609042b48b3d09860a741e083c9057e1e1c1fd8549072e1c9c15b8419081a35dc67f87a905e60a7450b857d053e119427a8ed10b7204942188c091166313214fc5b51942530c5a3829f18950ade50b866909520edc06f90191e0640747e49005165e1afca76426f8da2368ca7d80111321078e087835707f6076c07f81e304de0f14ac7841508160b5c1e6426f86ae0fec2a4839705ae492a0f1c3b307920f04179829d0a9219a40f186d6821f076c3a88753025a15242be82b7021e0f041d883c52b1e47fc1b3826f0ad2130c5ca829d057615d421583b684df47fc2a494fb00220ad45ca410f856e1b440ed87510ea604b42a483970afa09bc2b484c307ba0d348ff8f2507660f2417484cd15f2116c13c864b021e171458084771d5a0f94426837a821f1d442be8055099a3c9426185690da21d4c57f9293021e35dc7568d790b01043e39b864109ee0c5c52d810f01be2d2a22dcf2509861b441128ddb0c9a2bfc949845a899b1c747288a6688b7177c6bb8ead0f510f7615b826f03b604b41ee951487030d9c3a8875324520e040d18a6687bb1d443a98367098615a42a4857d07660f247c5829d0576089438983b795e22d7c5a6942516c10aee53886d115fe20bc37788b519b20a1c59e8f5508ca16e4768426f856e076c3a88753025a15f4a7d89e90ade29c415d951513d253ec008854907660bcc14e866904de1c4c1128b5315e22d7c5a68b610112485215dc0110da2526c1db87bf0f3235442528c8d050e1c6c7ad42b783b604b42a480ff056e0f041d883c52b1e022c7818f1b1ece07b45788b5f169a48545b042b7aa2a04b40ed82b70da603fc3a8875307660f242b783210c9642742998d0315fe18bc2e38ce8856f03fca8a83b307920aec17941db8ea215242b58cef03b60f041d888632b1e4ad4306880f06ae102c75682b7099e0f749c3863b17310f765d18b49153a3ad45d041db8ea233bc3a981db07ba53ec00895150da2368c1ab83b319bd0f760ed875119de15aca8a835707f60ecc1e482f3053a546c84e86d683b71d44677856b0ea604b42be81db29f60f74a8a441f97162d221eec0131be627a4538836700224e1c36883b305e63234a8d826f0d0217149bf82390476384c266871d0fc909be3688aff105e26420edd5150ea233bc09681db0b9608943898b5316aa3a945ac41db87920ecc3a88cef0ad61d4c096857d0cf6076c3698aff06422664137944f11c625541ebc5f319d109be84e882f0c5e1bb422d85c70b521f4c74041db8ea233bc2b582f32a364274190412d825a012c52a887101de54a40b0940301fe1d4c3a8958f04960d6c9b4856f0a8e17b40dcc2f32a2904b60ed83d7025a0f0ca8a412d8ea60d6c1a783590a9215f413780ff0ad23b1450086d11d3205841ee83c51aa21ad438e871b025a06e44268c7717310f7613780ff1d3205845008ec506b60d642a483dd07620b5c2ba43dd81fe130c2b483dd080909be1ad813d072e09bc04582d71f2e3e6c5d68afd17422ebc54e87b128e50f5e0ed835b06b20f1c1d983c907821d4c179829d07ae03fc4f88ec51d3228040b084c30a92285c1eec7510ea604941ee8a67037221321eec433102a225c19487db1e523a0c2408d6087af0b3c15dc29d0a9219a40f18c19161a306c5b58bdc83c7277c14e85490e7a4274089823f1f06143450b41db86b24ad4a8a835b069e0d641e383b307920f043a9856d0ad60bcca8d82cf07ae076c39c857726f24c7468f82bb0c1a191c0f142bb857e1c0c2be88150536427436c82ba83b715b416783d7057e15ac179951b053a1d4c7568d77167a076c33d843f057a0804757859f0b76427474443d79ca20afc2b5856d05e6546c39a829d0ea63ab46bb81db0cf61c749d8830d03ae10fa0edd3690d0208e411d83d703b60fd441785e31e6a42741ee42bb959e107c6d782ba87af42741eb8c53232e3b9c5dc8c9315190b4e1698ba288c7118c90347138e26516c64d4713a0ba3fc40f791968d9b1b3460d470f8a1e469a386c5b926ad1bfe30682248daf) (q (ReplayFast.packedGroup 6 0x12a4677825706c20af419e8085037e4c340e2425782b60ee402280a505e201b405384a9027a0fec0e2c59f0f9202140df8abb1852313c7c28c4a837f023c0e2837c824b1b4c00c83b901d201143e487390ea61b4439392f708762efcabd840b0472029415f82f100da029c2548569098e04942cf8085011e0df40df81c586ea1ed464f91bc837f1a54627413b8c6a18ac62641258da21b4c32c81c514220e5430d8503037e12b2074c6d101d2171c369801907721f2439c87530ea21a8434e836906ca2db4a5d813b04ae0cf409281710f4e0e2465482f1083655ec052425786d217e41b285cb0b8e52e45c7840d07d61df42418bb282770d945b685cb0f921a8497b88e309f219ec4ae87ef06ed03a6369801907721f2439c86d106ca03a41b48c29187a16a419c94bb027642c40c384c7113e14ec60d856b1d523a9209dc3692972102c1f140e980321b4c36887510ea61ce41b2836907721f2407485a906722b3409d94b91a1e2e3c205940511a618bc12b882b06ef2a3c04742578cb217dc6088e5d193a3c7209dd4df2162061c44f853b0ad63aa43b48e5d011e1ed49f3920481d3006436987510ea61ce42a4836506d20fec3938ab3187e3084074813b067a2fd43e88a4b25ee2efc3128c3b04ae4c4209dcc390f1a1664a6f86d306d20fec19787c90d421a743d48be302e21f2c1f58bf502761a94601837704ce288209dc6d3077201f436883be81d3006439c94df0da61b443a887530a920d941b483b900fa03a45f1813b07760efe97b957b1ae2485461d43bb8f921a94047413b98422acca6f83690f9204ec27f8d0f171e102ca0286a501de3e4404240e9984242c40c39389098e227c11f89fd0a7615ac7548a4b01d2340a1dcc2f7036d0e8600c8362873f08941c2c71301090dbe26388fa864f4d4c0db4085810a2bc454a8b4b282e4e5c1928b5085fb1cdc39c88b6845f0ec40db41c980321d5a042c08516c20724a4d8b5a839302145b083dd070a2a545af840516c6062c0b781c91692021c193889516a20e5c1cf8b4d169202941dd83d283930f745af840516c6211c1c2808516c22a540e4942100fa03bc25883cf077e2d4420a8b4c83930e5c04287c916c102161ee8385152a2d7c2028b63045e2d6c0b7836f169202141d483a116a102160b7836f108e099433b899712ea51ec4eb88a91c8a1e341f2942103920bf47438877010a1afca878121179d0dbe04383ab112908be1ee8385045e1e9c5a68a9507ba2d7c529957506de2d22117ca9507720f741c2810d084e21840b887cb07ba2d7c54a822f07422d22117c3dd16be10145b1884704ca19dc4c9897d010e0eacaba8895169a08bc21692870b1215c4215442d880a2d8c1ee8b5f04ca2d6464283b107f610ea215cb5d18924d8220fc765023e2d1220ac3dd16be1c443ca899700fa23f4ad44405880a294a1d0c3a116a9101620293a91691101620a840519a22d8220ac3dd0709101654a83dd16be215c2169575169a4ca41d8843a87cb05bca1343dd96962a5419286512a7a2d421ebc3970f910f364a88020870b2d7c1c28b5487430f049d48b6319ce212c3148a9504d20e1433a899513860e843938b8487430feca42840b169d0e162ad8a948703212c4238c4e83ef09940fb819886f72f849e78bc0856f0adca2240658dce0192187c6c51a1a23c215bc2b727b646ea169c0ad036d0b061cb81b6857702940db42b78a46148480d429fa50e5382138c63b0b121b94340882f2add091e019877683f707ec123426f86b23b82123c3c10642006416842038e6e1ce420e41fb83f60f1c03e83c107920ecc19081dd0aae192a0fdc019277e0cd442f810d02e1006602f801883d300545c140618ea21f4a00cc06100321524738818901fe0ed403e80ad07920f040eec3e31fd6057490a879282bb2f042208bda8033018473880ff003204b60218977138a28aa00cc0611ce203fc1da83970ea61d442b5801907860f1c13a81ab034a28949a98681025a4de46bb8dbb1a2e041e0348106825b28946f982750d024d4c2be812d0e7207ec39b880f100e179424d8df703d210141608ba6825b28946f9935300fa3ab49838405083e0b0454e8ba5173e23145d8401980c20f2c2b587510ea639c407f83b50afa02b44189441078237cc096827126d2238c9bc863f1d5a35dc2cd941d00321ea42be942f1da2057467440198a3a05c400c87e9059a3392096c56b00c239c43a887530a9204b439c80ff015a0f0417694411efa0f2c1da942f040651047be8831076a15f4037941d196634fc50e8a7d0fb6077413742038e7215f41018de50fa5080e41880ad00fa15f412383fb0aee2c04323820317c630b46098bcd14ee30e2101c59702ca37da0fac0df2a6504b607f8ead283a3df4a208df3015a0f041e583b500fa080c09681f517fe2ff4596953283eb0adc19283e32ae622ac5e0412da88220c42be83a10c96340ca998b2d053e04b40f681f515290a7e02281650b7622f2101c3c1072e080c123cc4312ae1b345f295330be22cb432542038742091c6228b690c9654cc54b956d165a30dc2c98b56825b3ed483b850d20cd043ea3882d280c315f4096810f01de25dc71f806101fe1d44a0186d1129a013c43a8931018a1d4c10194b30832368c44485c51aee05c430485d90b39080e03080ff0986) (ReplayFast.packedGroup 6 0x47e20fdcead0e761c6ca7089fa82e705cc0e2c0191c3a07ea03aca931c2a01a40358a7e80e30a7404994cf00e201d453f41738da211bc00894b713d20ecc516806382e6018c4f48739296e083c17b417590a60f7a031c0810e721cdc42981c50c1a203c323864d00c64ea420e85490ea200647f583e3010a19bc4cb88fd160e191c7f5864b0afa201c65286410c9a203c0ba8b2d01be080c2178aa708520d1c653832f28262ad20bac3e30afa32947f383f9151e24bc21780f710f60cdc5ed82a902ea329c6024203965a037c1fe8aa8838b07140b9885303f6006441f875a838b080c3a8839110121f740e282f11b661dc20e2c3910fae1f7440487390afa0a6c41782030ea205cc39b81c505d61bcc03782fb09f2056c2c241c5872220242be87390e6e080c3a887dd05364ea4170817315ee36cc378858502b6071419043918722214c66488148723080c3a881730e72214c178829d0482024c66c847708610b862be885082e70e441d380a3074a201c4078391074e026c07f885302e60bc41b0829d0482024c66c82e114523bba0b9c39102e6171c07f83a5101e339c320864d0c8e18341d3885313e21cdc2be87390f8202041aa82eb1b9e0d1c0428317151e3f9c06f863282e70e94320880f07220e9c39b873901fe16ec9bd836305d656840b98e12874f214c4f880ff0afa13542688af715b21d4437894e30fa50e961c885cb02c24ea41c885c10b9603fc42983a510120d74178829d0482080c0498cd90ea211da1d2c3910b8229945e488530e6e15f439c80ff0f820e9c22188150d521d6c3ed859d0a92319c24b90b126560eda1c8c0810e721cdc429857d08ca055c5008ec51c662f2410783a506ba0d541d38c5708862054673878b0d521f6c4f888f7112e15242618e5107222c041dbc29d076d0e9610787390e6e285420e420f8032080a0abc7390e6e055c00c841c82af1ce439b88530afa080c3a88e7105ea0a7404981570b8a203c4038c1f0e41055e14e809308ee1ae412088090fba0e941b1408180be03bc32687390e6e214c040874908320e9a040c0ef0c9a020464b8e4b0b950206077808102c236dc077408181de19344298875129a013c062939d041e260c2ab80810aaa055c2e245578c9a1ce439b857d0fa6252469a8b970b7a32d22aac04f041e260c077864d0aaa39f465a420f81de25349ce87370e72193471f88530476082410783a70d524c4c2ce85c48aab03bc2be8d2b115d153e2718084874f15f41d3452fa5562b7c9c4438f9e5e23ec1c7414f8afa017c11e824b018a04140a78c0e859b4ce41c7425584aa03ba13ed4e11b0509560ff835506ba15cc1ad8155042e0954aa08161027a09f479292e91b8a0f8c5258af71606314c03e87591fd6293ca3e8b090a924f441c78d2c84fb0d6c1ae92e903fe0d542b9805f0412055410b82552a8205340b0857d00961f0c3e4802b019612ac7928a4b0c36314c5cd8b0928a60f8c2eb90b11a5a297212ac6d3029a055410481ff042e0d541ad835d0afa017c025854f088610cc2aa852f071e09f405382cd018a09544298f1f14d115561ae82170a9e10cc025952903fe4db42219283029a08242be805f0f8600ac062816102aa214c6d98e4729c217742af454f86b60d7497481ff009654a43698e7d02c2085c2be8d771d5a21742a6d30b19d914be1ad8eb885731a7414c82b88a47085c40c43eb806a0faa075c05f01d51476a0180fe89f31ae41588c6489eb07c42d78461807e051c95d8460899f2a4c266c06d06e912b6136857d16ce513c41d92c4890315542408ab90a9a2ac2240c54f0ab630ca0b8c5db02e10ede5478a17076e12048ba445b8da200a426a44418d961e0a074c0e507ee03a40b84387850a04cc1c3892b005507a62cd8595261607a4a40443f849629544c18043271910ee07a941d05a110c62e082270b890e9e21688150e7509261248687074e1ef2216c719163d10ae938878b1e49109e36a94b6882b16cc3d94409830e53821dac3b51b01101603784c5014d02a6036804301510b7e36182df1a2a2cba201c6c329da4d02073c45d01ce24921fccc6f07c50fb62fa872887d712ec35e8b790d1a1cba1f2c21114fe069433343dd94923982073c0b711be223496a94a301ce100453743d3a37a12ec90443cf994e15e21dfcbc706462ab21ddcd11050e2b7c1fc4395a94a0f64470891108110e2e01f803b1f750e267509202870329b4053437d90a61d520afc15f1b9907f683681fd20d2143c8314377a08e142c821437585e2029212bc24b106507d63b78c20838b2a3c22641bf808a06ca092c59f25f6186a074c38b1e2500a636985490ea21ce400c87c9077203a409e80450052563c0aa80a505e201b40538cef098e0ee403e808f1d1e2e44547838104d219dc8588997115255cc1f183a90f1100a6074813d0da600641dc807d0f921ce43a886d10d421a7c34e81250c0a06fc52580850052071455e8aab108a1dec201858b04ba2c1c3108a8706a6106c55b81a1034e0fb46b141c5810a03bc0fa86590bee071480b41f58f9201f409e8029010a03bc2b6856b283a095c61581f51839095e04280ef0ef640740e2c0df0c9500a6042854916d22aec6148c4f0c62037c014890101f2312c2b58c34837f0ee4022813d0f921a742a4859f02b60294178806d014e))) (q (ReplayFast.packedGroup 6 0x1b143c1934713cd0016072835b000a3eb484a818d069a3e9c04981911f4903961ad80e520ce0d1c003800306b642540c687f70d8a3c942cf878313964b5409c872d0e621c2c28f903881cb0d6c78d835b01ca419c1ad9095031a024c81e8191800604e61ab834d18f10396003800306b642540c6834d00fe410c07283ad209103963fb86c5012a27a479290450952167c223805d209e070c36f852b25fa1cd4818400786b642541a6800680070d6c84a834d0006001e3b2904c80070d6c393800501ca280c84a818d0fee1b140018783139e272c49492d50e661c247d889e720c5000e1ad8357212a1c9c0c687f7000a039450180030c1a16b411288191ce62e22001c35b20ee0d6c393800501ca280c84a818d0fee1b141a684490e121ccc4da89bd111e000c7d6904301720a0400388851e2a1b6417789fd076a41840c8902c80070d6c84a86c5031a1fdc393800501ca280c3848733136a497c272834d072e413400187aa820f0d6c0028fb481cb0d6c84a818d0fee0f343b280e50e124254792859f03c903961ad9076812732545044007805e49da002c35b212a06343fb834d0126039400286d52526486466e859f03fa411c82587090ec60792002c09306b642540c6834d000a0ddc66e81072066444c00341078a1640dc3858007827226d4aa5400581ca1834049804d06b642540c687f70d8a0d3466e8193000a29bc16d89b5137a3664821925f125233ac78782ef208e2b441ee852b0bfe041c10283e4800b365c81890372066000e222876505021fdc362870906020c3c44289b513761b6c36e925f13821e0c3bf85a70f621bdc37a85310006001400384eb0a2a108c1ed95c5214d0b6e3fb86c50e1629bc4da8139a4a623bc09c4193a09e41ec82083d9032504e63b2830481cb0d5c049835b212a06341a680e51e4a167c66e813883fb1fdc3b28a0903ca1c2481b4139a09a282481e40e58e4e206484a87f703fa30aa049c72701261d62067c04d26e1024e1ad9095079a1d94140834d06ae06bc16d8f2509ae06343fb86c5072e0fa4306809314121e0c8198d95138e11144778961026a40ec52c8cc11b0e52642f3942d25022dfc4c085330e0a23f481a88c30dce51a2049c35b06ae0d340d784851cbe0d6c84a84850b4e032c1ab818d05b60d340d783cd07d21d9402687f70d8a0a0c38583d9091653242fa86af250207aca80859b019e14cc3cb90850272039404986e71b49122e1ad9088890b0d6c1ab818d05b60d340d783cd07d23c9473a83fc87d33c9484a87f70e4e20641f485a5135a1214834903307b2320c31186310c2e322c5bb8955191112162d6908e87d31fdc5048ccf207e148481943cd86b60d3482642db869a0d5c0d7835b212a0634826859f019601343fb86c505061d94504878303ca271c4e5870524ba258496a8b7f24561cc42f38d87207617d4300858f0b2240fc01585210a36015c81990390daa49c426188bb0952539c81a41e58d8a346c3c141af8e4a331ca744191888e06ba0c6c35b06ae417209fc783268e24b2067c281088a1a6c68289c1023a154422040c1879a4b7a05ed0190a3e00348f7809523a5005673785b926ae004c00a81e4807b033c4ad84fa801b4784289901923c2142c8dc91e10a0a00348f7401d9a5256ba006c597009e136402f9209001a42442df81f9042e162c25484c31a523e5c8e9816500ba062ca3c80f122ed003626c85972412013c145827b23c2112401e8cad118e233c466925d1142221c4e0848523f216e438693a328864a3434e84a909863e5c8e9805d001a02f443284dd1e22122488285cd25f6166416b801d2296352c1b582bc817b3e5c8e9803d051604fc16b94fe801b136436491d300ba0b6c8bb91f924ba00f47698ed704f64784224800d10ca047408f92fb0b36452c2e690b10692123448983e90d1e27dc8cc400d80ba003405e84dd01823634244848b032206343c8935f1101121626c91e10b0a16ac2708763024200f413d8449195a180c46386d912c221942c180570b9a12148e984c30949165e8f0850f2401162ea2180eb0b15165693e82bf145513668f0850f2402478428584d92371164e32686451599009e08f8765004d13668f0850523de136487483471f2d0e9626483a500e9136626c85bf1e4a43a226cd1e12122136436a90e889b3144c80c90e924e2130c8e9804f0e1a49c425493570b3e47e402e803108920484904859324ba25844b184e109b22194348848a8b2704840188899138e05146d0819523320d5c8bb458b8992058470a45859b86258a2bbc6c114ad0d063d08340880b01242024257906e095a2bac3c11d151146081941e860f0c1c3368450889f097c22745738afa0a7404988531c790ace104805f0df909ae13582b28abf167c76545598026377a298c6bd0a61155e2cf8596851b007c146428985123d322aac05f181d07260e4875a861b1564186425d84b2096c12e8a8a89f333343db8fe903da415a23bc5e10bbe1bb425144658da2367a218c36902b2508a214c3c105e90bee17d82f487fb167c2d48135a99217d435781eb0b36421409a43b789761b041db43eb8a4a0faa1dbd295001226221d3c50b07d50e962dc947e8717032c2be804326e601d43cd8a7e81cf0e2c29280e687232ca405243478daa3a72170c0432a510aa68e78f8f096a) (q (ReplayFast.packedGroup 6 0x22c40f582250109066e0ef80af262d064e7bd8f9f06121b1c27a413f800e3e6c09a800113d201fc00380030eca1b143fb813f138e1e0c2d98f72827f04d400089e900fe001c002800312c2337409f8ef91c520a3c7b8413f8fee1d942d984410126272c96a83011dfa1ca41f685e712c63c0209ac00113d201fc003800500060d5c7d08f6b1ef204fc7a28135116221f43fc889924f63e744b08927251e33740cd872907da179c4b18f92827f00140038fa1000600044f48f790b6601fc1ab8f6b07b204e4a0d8f0911ea0134450887d03be009c9b88f88826b077c0f680af1e11000600280071f32001c1ab8f67095201fc003800500060d5c1ad8135027e1d9436287f705fe064c0008ef903da02ec1ca85b11e7a3dd4147c3ed03360a1c7b740018fee1b143b284a91e4a4a4c2cf8819262e089450487830176107c5c489c71de63c14000851b0a1e497477f8efd09861cd47838d471df5064e00184a9027e01fc3b287f705fe04d4003819303be07c4057828f1e4a4a4c2cf8a091e850bfe01f85b302ad0a3e0578f3d004e033c7b74193827e1fdc254807f000e000c3c2819319ba3cf4101c3d905dd07ae3fb86c500fe001c002800306ae0d347ba85b114123cf40d7828f0405064e09f87f70d8a01fc3b28135000e3c949498cdd0b3e28243c18f4313964b54933894d1e7d04fe0038f9a826b01fc00380031f363e3c2d58e2914123c0c66e8f40817700dc0f6841e80ff0d34002914d069a001c7a781350daa015423780fb098602ec386834d0326452c8a2834d229e1fdc362800308961d8c714913300fe3f7c36f92fd19ba442a09ac34d22960d34003813f1e9d04ae10880cb0bea532409a81eb0d5e04aa09fc34d226212ec1a6914f000616cc01886c508be248c92381930fee04fc155c68f01f902ee1a68357017644ba0c9c34d06ae44ba05dc0fb069a000c0028007229e452c0c980bb00aa1b5423784c31e9e01fe36a805508de12a41a6914f000a4534899807f0dbe3f7c66e910b01fa1c2c4db954a81770aac89886bf0976453405d914885570aac7a44193869a45241a6914f0d7e0d5c0028819000e000c1ad85b10ff207c46678b89044a01342e586d508de130c66e84a9229a3d3c899910b0dbe4bb44db80fc81f700143ac40bb8a421fdc01f85b30bd6249c4e084410d26161a02cc7850c6e0964477941b03824fbc3b2811f050216cc01f844501f60f9c38588c300b2064c36d86a280b3016405d886481f71e3c211816d023e0a0401f84451212242c48388fd13ae08dc4d38b332ab203ec36d8707063a1d12177c90f28350b6e477941a850f1c2405c8945137e2b5a12ec2e91c6d093e17491fe81cb16cc0724221844207c40f6902084433fdc0f791a0840722c420f876500621e0c7bc8f6f1eee272c38492d5294d07f6231919883b747cc88e914123e228248c841c39ece3e6c3fb8f9881cf1b1c07341939a862774aac41918d8a1b2c8c2418d9cba330c2d79204827307b401b811f0eca0f642b1814681cb1b2c08f876505fd031e89891bd234e009c88a400785de0e42002c0070032041c8ff80e5078e0ecc1e483c1000a1b4c1ab834d06b60a0c1cb93bf07e604341f1875b10a6217c2328feb02721074756864b1e4a063443a80c70656394c24081db1ec506363ad885308ca217c19a80550da6063410e82251bb6159438685e10902385c5f2943c831b1d6c42f830710a6119442193bf00aa1b4c0428279262e18ac386858109a63e1c2a08475154a2944558413993d2041e048810680af3db47ae87851e8d001602b80ff027200120abc4db08f104e602b809181fe071202bc05701de0a0c1ad835723fe0f0402b9403069a1b4c0c882f902720244110894d07422bbc9df80630aca4e0c18b811903b64642048c283069a0d5c369819105f2015c09c9403129a4a4c00c86430c9a192443a873b06560c5c08c888280af47fc1e383c1057e064417c8055000600c403e86d306ae0d341ad8283072e00640ab81df043a0894386933f0c9a27a4269859f08ca3ab42548d27066a159472484a700ae3e1c59d809082af015403e86d30e4e0a0c0c9860d0e1a4cfc4f4813902ae207c677818c83271c9c08680850eb64efc12e84e310a6217c1f98119157a4f5c7f58aab15521f443168436832347fc3938357069a0d6c1e080e5032200649df83f3021a1d6c429885f1fd6064c0898ae083272aac5548abd0aba0ebc37f8084832303943698357069a0a0c09c894d28060f0400c80ef10ea2bbc06380c500c615947568e530902076c88740e586ae0d34a17801901a24ec49df83f481031afc072400386b6000c040909282734c74756834481cb1fe42d6813e81031b4c0838297010211bc0e2408181fe041c14b83c10da603940018357069a0d6c1418019027250c4a94940310ea020457c80ef1c7e031c6bb8ead15de1d3c729848103b6416a09cc335277e0a5c3698283027208943069293267e1dd453081571bea0a1c1a2818d9f0e317209cc6d305063c940ab8d771d5a119447b8287068a217c042864b0272080c7908fb28273141c82d410780322762072c00306b6424c003c047049d0016594808a80070d6c84a86c5000a041c292803b031a1fdc39889bd1252117425480070126115400187ad20e212dc67590811e360bbc5128d728127) (ReplayFast.packedGroup 6 0x54f461340b5837619b43f5864b2b1e15d41504037909605bc722947b276e11fc0cb80b5006e000a073c05f0092132474e9443144a10f434f84fd1dd231f2072c05f1305038e16480011e4d033e1368942818f5384943933881770d9c00083628167380c46340af8b5a4252041d2370aed020602f830c80ff037c31584590ce10166407955e80af07d40424027812e0274420400980123164589400987362d02003c33f0bf9001604b809d0055000e22581210ec1000600280030002016403f876500ae009c3fb800701c600241a6808103be33741019114810302bc06780c6800f001402b8059004e1fdc004807f0eca001c00180810b660bfc4588a0903be02bc59c4081800a015c02c8027001201fc0018081283623c496a87f70d8a0bbc0ef80af1b1e445a040c0050012015c03f83d919ba445a002c05700b2009c004804d00fe1d94000800506ae0d3436a846f1e4a33742cf81fd0fee1b14792859f0f06272492384a901fa1a340f240278012015c03f800519ba009c1ec9126804f0204792859f0012337403f805900ae000c0008031023e0014a0d88f51142051c0ef9127004e49048f140818012013402c807f000a000c2c68081010602c4059941b11ea228462a40b3801201fc02c876500ae0004002800307b2337489584bb01c610043c2408380b2000c2d98057000200c403f811f0502001405980bb00b6020c47793ef28360dac1ec8cdd2232097487940838b6600c444c8921028a020c20a40bb888a047c140886510de22644e388f301c902ce222805d095e3572040c0052375002600280b30006001c03f800100ae0164004858d237602040f6811f0b6604dc2308139213a12ec3e78ebb299a44aa040c7650062047c81190030b6612ec040813708be038c0f389210fe64e4416d40b3800a00242c6807f00b21d9402b800700060d6c3fb80b30e7a0bfc7fe40b38fee07b405d8395016622c40c685a9234e0fb488a40e389760bfa059c513050d024e08980e28013000c03f805900121b14792859f0002015c3fb87650f06272c96a89c9248e02ec36a805508de12a480c80fd0d1a552a004c6d500aa11bc254805900ae000c0008031000a024c94980b3203647ec0f68e0d113a226c446869702260b9407180092aa902ce002920681273c942cf805900ae000c000803100fe00141ab822124061fe420f86bf240d016600180010062016404991bd00aa1b5423784a901ce0ba4883920901661af480e811313c9039e02c91ff237902ce02c91bd0daa33748948f250b3e015423784a901260004001807f023e0a040028357069a482405991d70986076c08c82cb049e441a059c6df00ba111c018824d01fa40744d589b110ca22840588372812700149054059800a482c22a800107a60e5c1ad83570006001c03f800100ae115402c87ab031a017c04983a723c9024e22a85a90b3e0fb489489ad07b2024c1fe80e72039024e22a84d523e6145c63f40598d8e00c408f813708be077c0f689211246482480e88ef248e02bc89483d905560cea02bc357233a024c1ab805700b1024e00283572335015e002835723361b5402a846f00ae00041ab80fb09864664126918a80af0d5c002919b0166024c792859f00ae077c0028357069a3fc405781fd06ae00048c891110232093c16590fa8167024c02b81df06ae3fc405791110daa015423784c309521b1403f876500060004003800506ae0d3405989f91392491c8cc918b14d6543a059c70b05f21b5402a846f09863c942cf84a9032607f4362876505020644a2c409386ae01661ad93ff00fe000c000800706ae04d44cc8e590d8a1d940188157082a40bc3f887ed12420164491405786ae02cc02b89e92305015e05986c500fe000c000803106ae024c02b841e8127001c049870b027e134c36287f509aa01fc3b28003000200c408f828106ae3c942cf9355028e0dac44c825d1f56230c2259197252646520c9c44708962bd48c68015231104fe0498003000200c403f811f06ae04fc02a86d508de3c94261859f028e22640c984472315064e38586c50eca0a044618191a3161b7c8cc413f816604d61ab9182816701fc001800106ae1b3c3c2409386ae444466e8ff080af167c79291828003000c03f811f000e00141ab834d072e00044f48135027e3db46928d2103223d742d9805705f2024c77b81af015e3d840ef850b08c1024e2d9803f088a1d9408f85250126279c51b84610fe21fb4490892704b2078447789c127de506ca48816d27661e3c484890b120e23f411b89a706f202cc38382a680af001c00089e906ae04fc7ae81351eda000c00281911e76015c947892525aa4bb202bc13506ae04fc0038f3b0e1600044f48f5d1eda000c01f807f0eca281c7b4800503220d3428b85250a163d8c77b8f61009a064c7b293711eda3d742d984450eca348c14081df0422081402b887d1132258446194990db2173423e8d3b1ebd064e0268007027e0d5c00089e91eba04d47b68003007e01fc3b28a071ed2348c1ad828302564dc209fc007000601fc0008135027e3e6c4f487650d8a1fdc0c9803f0b6622c450480bb0882077c77989cf009a24a4aa493711e7d064e3fb8765023e3cf41ec80271c860bbc7b78ef903be033a09fc135000227a4001807f023e001c002835706b604fc0c987f70336))))) (q (q (q (ReplayFast.packedGroup 6 0x27a46d58cad1ba5081e73b821d0076050c05c8ee3012a081c1168227046a565c4f48ebf0bbe17741198243105e181c0fc8db4846b025411d8234844f19849fb82c71d8e089c69b423ba88e209c13842358cc619842b58c2e845b198c32f86610cba08b4679856b19c108b604a86630cbe08b411a823b18da2cfa11dc0950ad608b211acebf13d21d8cac9896b11a2177c2ee823b104e1e8c34081f9046636446d3803905264d2c1438d9d057e495c6c94233ab2625ac4688cad1bb9081e4f4893712662344926898d2b2607a41038ec3195a07e46d8422d9b1627a432f865d197231c449f8cf518da2d0c1198e91045a24dc49988d1249a4d2cac98dd6845b0e8c11682351036198414389f51ff2527447f42a7999e162466a41e783ce332a10ec1430a2602d20f3c65f0cc21974669858919ad00ee05c8ee30b3e087401d959f0eba241473d403b8b3e050c05c8ee3054e00ec059c6631cee1ac40fc80151bba36d475180b3195900ee2cf85b31b6a04c4292803b08aa1b1433182a90cf20b046838ea30bea34c40f342c18b3e198c3f587f71cb208641ae86571bba1be49ac80b31d450aa62cf86c50cc6197c32e8cd70df23a8c19689471122341ca6287eb2a050a9e1538e7700763afc292958c854f167c1638ebe850f198c3308abe844f5274746421d9dc602e42d6859f0cfa241473b40b980ce02e476e414380ce3b7205cc0b9098613240a141e98a4e4d8a0a1ce9103d23b5a05cced7095239dc01d80b90285081e6e98de1002a375a0f4c24d1a79050e748828703d102e605c84a91dc61b2c32d814300ce3b8c331865f2b3e3b7475185f50a4a14cc65f41439dc61b2c32d803b00ce198c32f8479124e3b74751898d0a4a4d8c2998ecf0bea32fa05cc4a91dc600ec2a28ebe80cf019c10386aa80cf019c73b821d017235ec28680b481730aa4751406780ce050c771821d00ce0aa41138d8513d2379c65686d10cc6197c463925f1d560a9c05c870509d9089e36882271b79019e1678db5043a0aa435593870b3e53ec00b8013002227a43688e9d0ea2197c32e806705820c341628dd306123782186c65f0cba34cc6a083098a22124a162cb2f1d46231c92f95810a223b3a160c6631ade354c6858b2f118e497492f88ed2b4e35ac6ab871d06221cec3ee81fc80cf087415486ab13d253ec3688e9d29f235ec3688ee30cbe019c75f8963058225aca758dd28583197c4b1896b12ca228c46889411c1a2cbcad38dcb1c1e371a154c6ab0e3600a4153c10d0cc6198432e873b0ea615f415387db041630bc2b58c40854f198c32f865d186215ac623406780ce34da143c93d2995095e468898e843b197410e80ef2b1e3faa10ec6ab0ad654143a98ee30cc6197c33080ef186230bc9ce88e310b630dc616877b186908362b780db0cf207d2103c6630cba15b42b48c328407142c05a41e98d8e36a20f1c6630cc20174257848883c3142c27241cb83c21f740e541e18e6e1ce43a585690afa32941058d75102a4cb40f081e30476376c12b8155054d078e6ba81e10afa082c1439343270e078c29b820d19d1078e6ba88d7194a082c0f1801100a20b2c70d41e383c648940a6895a83c7087405d876d0a8d07865bf804d04ae0aaa0e5c7390ad24e1c9a188070fae1f6c0f081e312ee38fc12a80190176072c0d482fa83c7153411241e180020c9a0e6c52d0e1e46ea0ddc389236d06ae04f8099100625a20a9c0a5058103962f48af680e70ef403940cf84da19fc04c809f01ca033a0a4cb67039a12b2039c26d00e605240a983c7078606ac31f864903c6078410381bb1cd627f40f4855683c3000475e85a91cd505e642f875682a709b439f8073029205e40a9826d061a18fc32481e103c64bdc67441798afa004400d8179041a25a20a9c57d02a6068409a42018afa027404b813483c701cc18493f680e701cc0a4c26d197901ce324863f029205f403985e318da3204472414982aa19fc0bd81e304da192431f81490c1a304c2d493a328760dc20f1c15504da192431f8149258a078c23582c70d3a080c15441e385a2078c84e41498f724e340f0407382fa15f4136867f058a05240a9820100e6256c12e84770d5256720f4c17d0bbe178c3cf81e8861b0554415430984da192465e41bf82fa09b409a81bf24e50c1690c84d0801f0b9400742379aea1f6c11b430185e617b417b405f80be0e92095c05f02550bfe02f8a3e81d3017c074417180be05c217cc05f070d0bbe02f838a80eb017c03a42e580be22e216dc05f087d0b2e02f83ce80c3017c03041e380be078a164c05f0af103c602f80f0858b017c64842ab80be0fba153c05f08e5083602f820c8543017c76d428f80be2df2143c05f15f50a0602f866484c7017c53f425d80be323a127c05f1d6104ce02f8132846f017c38f422180be2e5a105c05f194d080e02f8d3a83fb017c41141f580be32ca0f6c05f0f8507ae02f8afe8017017c00541e780be17ca0f2c05f09fd078602f84e683b7017c25541bb80be10f20d7c05f249d066e02f836c832f017c105419380be0b120c8c05f2019063e02f81ff1c22082400540af8b5e02ba0abc263031d051e0aa8122828b021409fc8130d6504e69cf832f017504de014873a826b017c136897281f7563c04240b5837602d432593a9185502d632580b50376) (ReplayFast.packedGroup 6 0x6da00ec569098e007457b933904aa0bdc0c2401d898603c400e420d825602d2078c0ff04aa05fc1048215042e12a42be818f069e032406581db01e204ac59b40f18bae2e6a00ec0f102fe0072100c8590401081e42c82d483f321644bb81f91f5e080607e875683f325dc42c8569102e1efa0fbc0631aed07c61ac8e7e80d301a42a3419983320bea0f4c05b154d079ead285e104961592075cabb154e016c55c403f81d600fc70a41e580f603ba0f1cbef277630720f0d1b718c2439a0e8c57d0f99073617882f700da2e1a01ac035281d072e01a948a837700d443f41b1806a26920cbc035134106360aa819682a34274268832080f706342be841700f6191432681510432043452588530f9208ac39c8737100e3a640aa820b194a1ee454794ae82a301ec326818d082e106405d81510b263c94674415188320da203dd541083201ec0a881b10886089405d88531c7e07920d8d3d9082250c41124151aa8201ec0a8857d083232d417e419980de0bd203dc18d02a215f49bc8853033204343ad87570e72018c9d881b106ba014412a81cb086620540a69223044615bc11b829b1eae239c736807a8363214c3ab82f105ee36cc0368b871afa1dc20cfc26d043e40a4122820118d106663ee8e2a831b10640c64197a05209b40d8821f048a08020c6c20f0455055e0cd80a482a3105ca8a413982f604d2057c2150a4501de72e818d015e423a004c19908ca132c4fe819908ca0024abb80ff0f9204349d780770902224c1f140778146119438d84cb01fe1f24170807d0e763ab46bb83fb0a7e124409c8cbb02ae01dc532841b04f2336ca3b4139804613c40928f35027101de03e86d307f632ec0ab81970b86393431386ea80131c6c0cc846501fe1cec756810d0afa132c0a8819f0432084c342864f0bea0024052809f12d206cc2788076801308642d48213099601bc07f87c90da64ebc05180a106ea0d940478009250e4a1417c419f82a20434677865882a304346778d7708ca132c0dd819f033219543be8781018e01bc2be84f102a106ee38d86490c8634bc68f84910e45067e232819f0ba6056c3be419f88ca1c6c07f81990e761b4c1ba419988ca13520c5c4cb033e031c967837482af39b4a6341399c9a1baa02dca8704ca0e8c02d8139132e19cc3068157157a105c0428615156e1f6c4c241578ce618343c788770e9a184c5598085156e0744518413980b61e3c1d1816d109622a447e89d728aa0de43dd807d053a10a454e405b8f1e0e8c0b6884b04ca2aac0c58abd0376073445488fd13ae04e40ab8199273e0de421a95590f76021402d80310eca16c435f81f10f0627544e784bd2a890736555818b157a265c388810d0a92101a09cc3a302da22a447e8199027a106409c41bb874605b44dc933303ee0fec4cb813d0375062e3c783a304ca21dcab48ab3010a05840c58ab70c2626e499983fb132e06ee47e813883170e8cab4808504ca1e3c43b8ab303a2190c0dd860720fe062c2b88ab51a3a4cca0ddc78f074605b442582650fce2aa41ff89d5123e4dac56183310b6e246425e88a90d6e06620c5d569010a190c0e8860720fe15c455a897128ce1fe448e897a828711dc250412b839a06ea07ecded00321f2205cc4c324e100fe01f942281673a4c6134093805e024a033c53300de083201dc527016900d601d8d7b006a1aac02780670b3e02ca033c6ab006a013c03380b3a88611b479284c30cc63b5c69e8ddd01663a42033c03500ce3b8c09585b91dae3b7476780b91d4603f41708d3c81fb1aac01a80951d221b7c0338edd0cc623b425a925d135603f2095c12b1dae00d43558ee30cbe198475f87632b260a544b58e9111a2130c5978dad1bb904ae09585c51d7e04ac35580351a7a13241a38e9d00ea1aec0c58db51bba04842ca412b9dae00d4355858b025634f4771876304aa019c331865f0cc21afc0a18edd1bba3a4413d805d0dbe12d414a83330b461c2476782a51d45050e01a86ab00ce3b8c261809503f224142cf8ea31d9e02e476e412b8d5600d42c5812b24ba050c11384a90986078424a8d4483c300d4355812b24ba050c11384c309520784a688e9a83c3198c330956682871aac01a858b00ce3b8c3308d371d923b1ca4e8e8d098602540fc89051d3e3b0c2cf80b882571aac01a88c704aa162c0338ee31a7a3b749548ddc8173143c4c3403f80d601a41594035806a39dc0a18ecf0a4202d201ace7701721aac771812b1a7a00d44388db5007e07842a284151d7e24842fa925d2502078c2998e9083c312ec76b412b81721aac09584a900ea03ac0f3803f80ce3b8c76e8db51d4600fc2d981e083cf01d49b982ef00e614dc2b7412b81723b8c09585a70b663afc6da80eb22dd04ae0338edd0d5602e42be80431dc621c46da803f0a8a078475f8ea302564dca0f0c1e1253e552205cc03b1af502ce7208b2e80771aac0a1803b0a4a02d201dc2071cee00ec0a180b91dc627a4059822703ce36446dc81e908ce263a0f3cee3028600ec10e8e77017227a410380b3044e08b4767803b0286019c77186610cba1fd429381e9131e263446889bb195a0d0c6e38729054e15ec0f3422d9ba63a9c6d581e904ae32b2113c5bd120902ce2dc80b2840f39dc10e803b028602e477182071d3e564c4b5896511a2262c0f48ea703f2)) (q (ReplayFast.packedGroup 6 0x456c08a917722e2000c7ac808f01f63f9c0218117217203cc17582bf21ee50c42b084f2822f0a2c02d811922b6045495082bf08d103ee07d811722e1046608c887501f62b748b8411980063d640d89441021a04648b88cef090106c60018f59036206ee051805a836345c42e9872b02331d2c07d9171022e3f9cac2887481f71d64393811922b6023c08693af0eb64efc555885f10a62ae423280fb157a02140d8860d075e26e46fd8a05155106c68ba93830c262ada08cc0b5022b11548b880031eb2140428c82e11fcd044e8bc8fe700063d64047851f2b663a748b840b18006393c7ac4095840645a2017d2f30169000e8bb8003005e01f41dc80950976278204ac10d12b20c82001c0b1022645a4017917900fa0ee4001809522b60fac5ba8fe6822700bc8bc807d01620ee400184c3074e456a001c02f22f201f48b184d1049a000c7f340b18eb200be03e802f22e202c408984d5022a399405a4115836e11940318f250771044e017917101623f9c08a807d24c22ab205cceb3090102c603e802f24c245c408c810d155a135456288752b0a1202017c0b921ee01f40db810d057e00bc8ad84bb011e1d4c0588fe709622ab41db8d010ad2267c286852f167a45a2058c0ef0b9e0c84018c01d09a100be0d880b921ee01f404789e91e4a2b14261859f0ea606dc8b187c9057e56b4031844700ba02d441e8dfb08ca1c64795910d22d21e1c13f80c3005e3f9c12a8e3f01de41540ef940500621d840d480b0805f00bc0898ab9150e29cc55d8abd0d7e1a220d8c07d0771047e0f781f320aa0d748a840b9853a01f457b40b1823e44b2001c727011e02e490c91630b3e095466e805d20aa4434018827f129a21d407791690162077c00191730b7245d4aa0917b0a1e1fd4615416d881223ea0abd54d17a9050e29d81428267076c1c18c2481770da405d813306fe0d22080d4b70d3a531a063d3390baa031a07dc5ef155503e650885990175023623d8564810f16e4a21402d805a106a02fce9d0d3a510c26494c700be171202dd51500b6065c97b405b80b6021c5d8951510c204340e48a7a810f016ca8a8861021a1facac78087093d016e02d951510c20434043c40b0392339a02dd51501f6077c0779515164e560c080951510c2043402d89eb2a2a2c9c22780a503be055c086808b275e038c2a4829d016a021c06f8e9305222aec334884b011a0eac37d926f08ea54fa043cf0705c60b6477a80011de1016e0809515164e029407c80871572016c1178aa6810f040407c83ab010e05b4a8a819790c204340e4416daa2a2c9c0528ef501be02d207cd515164e113c052815715762fe461a808701f206dc0e08421072e25bc0cb4101aa2a2c9c0ab94832b0604040d88aba82030964a8a92f7072e09dc59381b1154a2aa455884250202070434280b501160efc2a581970df655b44a7816d1f8906c612c951525ee0e5c191808717962f0c07c84210382065c0b683b11781065e0dd857e830708c405a416f805207ea0abc2bf07a202941e281b682a713e40424141986a2c441d48c0082534e24158852e818334e417b403787ae0e5c2e7807b03063a3c0de83e32ae655341d48425181a2fb442287d1006e1d641ef87272762217c5c88bff0ab604a40a087b50f5e264c88f8315032d00de03d83970b9e0f5c0c183e31d1e55cc1d48c0d17da1f444228a352a9a03dc21281bd03be15240a98e971722547c4cb899b115225d40ab8c050f1a05bc06093b71c8a51ec0d88c01038e15c423a83150ad20cdc2778f4b06160224a9c8c73225216ac01b415787ae055c1cb85cf07c61524747957302a63a5c5c8951f1326252c4cb89392a9a03dc1d490b1114e11d475b85691e962ffc04495390a4a12fa0a9c54900f60e5c2e783d702ae060c1f18e8f2ae60ea46068bed0fa2211451a954d01ee10940de81df0e4e054ca41856917223d2c5ff867702520224a9c89970f6a1dec4548975098200dca4741538ea601ec1cb85cf07ae054c0ab818307c63a3cab983a9181a2fb43e888452a9a043460080c1180a4e2495582b100522b7a060c7430a9210943c680c103623d2c4cd856d2a3e2e420dec26704c22c2a0dcd2ab094e1bb4166418590be15f42b68e3b0379060e0ab818327ca572a0c1c1cf02ae054c1cb840d2b9633f465b8719056229320abc3970b9e0f5c547411b80c60df2068c84d1d5a32c2011c2390235006ea1780d10046004c38e93c3061601ec00c801b02ae05940cd886b06aa0ee20abc01b00321c7418587dd285e03449e18183101e0fd41aa806302ae0ee20c1c71d18c60c2a00dc0190e3a0c2c3ee942f01a2006c009840f1f1a2e1c0c192f906d1060e00c871d061650bc06882f505e239c4369886b14f61c7418587dd0afa04343a9806304160ce4525410f81fa3712078c5c117263cd200ec0ef098603c41cb801d0ada1524ac7810f07f652cc0f880771755043e2a481f9098615b400e80f1030a131c0c181b9021e0bcc1d980bb053a0d2c0bf863d0abe01dc2d48c510bae098a087c1f9098e130c2b680f1030a060cac780ff27ca01ec1ea95cb05ae0e5c2a4810e8373563c68081b8830703c4ac78182830b0004078c01d0ad2130c263857d15ee267c99d933901e2004c06580c729c2175c95582ab0772172c56682b9196103c626380ed28ba) (q (ReplayFast.packedGroup 6 0x16c1d9805b05da5384269401181fe0004368805b00c6214c9ab801101420bcc00c891b0eb5045635482b10229020638e808082173cac09b40fd9d5a37ec0a288410519035603782c8819b033406a8546806300c426a40f381de25dc0398a9281972f842d08c3481932a243418231164902c680e8525237902be112815281571ba41b4408b84da0b72025c4a9237a4e8c9fb938708d631ec6ac8b72807f24ec052403d82aa02aa00fc1550291005e35384528017016c1d982170412002c3408825104e016c00b81ff03da0bb412a8215003e055402581611c2254a40998bfb29c20af435481808017005c10481ff03da085400f8e1100b6005c10481ff03da0bb412a800b03b60e0ca7082bd1dde1a745508161060a15ba00bc0170096002c2c5803f2a52085c106401784aa0bcc02d400b82c21d6410a8209278e012c10481ff042a007c0aa834f0016053428e803d01fa005c1ea403da162061c6e08f1904b9005ea01803f0766095400b82f2801709540aa8215003e07fc104800b0eb2500c01f82f30266042a005c1ff0412064c1a78215003e0534045851d007a063c0058dd9094100f64569403042a007c10b804b015e1c6ca82803d255d02be5cd80f301622432045c0af115a085400f821702aa022c0c780cb019202e45cd88828117278c2698c1d0116070a07bc1bb031206d2079cb9b1ccd03964538002809b213c72d403b81e60464086804d00b603bc03d897701da00ec0398cef1d2e15ac01b94411d5a128c0008553089a0c8201dc04d01da03142be80ef12ee24c408680b500f6016c0799529021e152412a80d90002154c1f18feb149e00ec01b826d026a06bc09c816707f224bc19280f71776388c6028171132e264c3c6807d12ea252c57b80e50ba25384756857115424f946848a2682e3328c34c892e81e703bc3ac800125061b4c08c810d009a09543ad88530eb254a49d7857d1c7e3ab46bb874f02c609b407280a301e504668ff8001023205960778163806e000a0a8c7c705ed053e00087c8822b1ab408a4101898a040209ec285077504be2218b00804b00942ac4129853e177a08fc33d071d046e11e82da82330a642154117803e2b1a08ac69d1dbd00fe07f803e80d315f42b280690a8e1d4c1654113a98e23ec57b410b83da384207dc06308c903e6299856f0ace036c33d8679001607d2079c43b0641030e2df81648027016c17b80f300b60bdc03e82f100da0434009801f1086209c412875310a6216442f80fb01f2052c0d081a70146030c190951b195603d207ccfeb07c6292c09e879301f2021401b95131cf103e607c93d481f73fac1f1815b02c21e4c04280fb01f33a3c54783a90faa28d451c8bed07263032079c05b05e201b4086805b0eb600a41788361025e06a419e82bd039a1a9c99b873a807700040014017a9c20542009c16301e60e5c07c810d00b6011402580170026004401d83b302b238440e4885310be0c7c2e48e051f6e05141378652807700ec07940f9832e03ce02280510771039e17281588187256c01580c30a85034e38d873b101a0f7a061c0d31655001e9c48007122d02c62a4875f0e55021e5f394c317b5017e02f808717ce2fdc6044087a84a2f6c5ec83ff13a9017e6f48c4c80932a3c001403b8792016a01cc0c3007600e40618e96807300e40618f0b0ade464201cc0c3007200ee2648758807302c401c815b007227a41b4803b078e289201dc039296e27a41b4869f01f203cc024801f021606b4024853701ce13f417f809703a900e670c80390186465c8cd803b1fe100e68cc94b70d7627a407980c30162167c2df808720ba0da402f8113015a0afc176919b1fe2430487d919d232a00e4656827b0dc202d4225876312fe53d44634113a96e27a405885bf00920da4079869f01f206b40d2828f021701a4085405f816216fc079808701f2030c02f8aa1285103e607985350a7a14e473440f38eb2030e06192fe81c708942a740c3816213145628e712322030c860919923161b7c25488cb0ff612042018ff110f2053c82e40c39ce2464456284c5016247fc0868481023611943af40b1a7ee131425480492332462c36f93570daa43048cc88cb1b11025641b862f0a8d01a60378068811f011c02881b48107037c04240678006016402087c9151d0106020807b101e007c40588070e721cdc0318ca50f9a1f845148341052e03e2020c17b101e007c17e401b84d6137c5bd4003811e000c7ac80fb1d3a456c04780031eb2006c18d90b9050a03ec03387530ea245dc02d804122c6131c378836f2a360184094816e80cf023c0018f5900360c6c03382bf00b5019e8bc915b2172019c0018f5900860252033d17922b6006c07d8fe70226297c56484a90e1245a411f8a328037006c017c2f100b5006e07d80031eb2023c02380f3016200bc38e8753003620f2017c0fb00063d640588e7122b6023c086804701e6038c14190f7221a1584017952901de45a405a80ed12ee01ec498871501861424062883d1d5a01948ba87530e32458c1088171098e25e2017c0fb00063d640588e7122b6023c02380f301c645dc87b8fe70106458c03784c705f60454033802e822b3f9c0018f59011e011c0799175023e063404240b1a2f203ec058915b022a044c05a411580063d640238095aa52025207dc7590232) (ReplayFast.packedGroup 6 0x4ba40098368801f003c0b08009092200443b38ac5000e008c67384812322224c5b44023801200443a98137098e2bdc0638f2a801f002424880110ece2b14003800f004610e40da817d15ce131c06780ef0caa02bc12480e2804700240078ac5000e008c07786550709008e008800700461b4c1b44023804602940048dfb00461014263859f158a12a400882bf014200b401d9429006e02e472b402d801215f40038023098e12440078d1f1a4e0cd40af40238012116c07f8023000e00440048ac50922339c24b845b022e15f42168d7703a200b4261803f15aa1e4a01fcb09090225b2016c0110012135457b8753018e35d2011c007001212440078ac50caa008c2618b34804703bc092400f8012125c008857d0b12003c011845b0e761c6c305824302522bda011c4050b8d003e0da93a7098e0cd2004c007002200240db8915008a4d4c1b440098022003c173874b00124e243d380231b66061a004c8fb0011008e008800f05ce0cd47d180070afa045494392ab0ee6008c35c871b06560a2414b84310601008e008833f250e0cd47d1857d0da635b41c0847b000a0da41728564801f5384008857d05e20bd436987170012003c38e93b109360ca441e400f8012004417a81990afa003c353871b283a008c19a808d03cd008e00882f1001e27a417a81990d4e2bb4a0e871b0e321cdc0048767000e00ec0a3871700de011c3698ce70afa1d4c29d8d75012a3ce432a81472532008c02f8740801f002400882f50e2e0bc436981990afa126c150800f0ea62e4c35c849d0ade07ac6b3402382b601a2007c01105e215f417a871700de4efc0fe883c8013004417a806f05e2129435386a90012004417a806f094a1bb4354871705e21b4c0038ce70ea627a475681eb00c6046452540098afa366c41e400780f2023c0ba808f001e35dc0038023002200249c4876701a6028c5478090804715f4008886111ee1b4c1784009800e003c756808f0012034c051806f094e0c0c2b293af0496004417889a9007d001e0078ead011e002406980a1098a01bc0088335000e129c2b28d4d02062042003c0d305d6023c9df800f0012028c15f800709223ab42628ac5095201bc0088d4d0372167c01183530905008e00880370045001e00784910022034c175808f066a4efc7568d770012028405184c5158a15f40c58d4d067e001c2cd81d902c64e52011c4811cad003e069808f00221c5c9d78023005a23ec0078767250e0cd49678048805b00b4011c08f01a61c5c037857d00221b4c18d93bf066a07f40118ead0225034e069808f00220bdc4f482d10301034e047857d0022135422d80d301aa125c24c810b066a0bdc01d8f2500aa03fc1a88ee50321042e0088af681ab116c047801115ee034c00893390aca092ca7083351b7e0bda047c011011e01e406a82f511f6130c68040d58ea6131ca638a9901a9023e03c87530ea2023c110810a8047004401192cf0331023e00887a7011e538417a408f8f4615f43cf8061026e1c7400887670f4e38c42ea882f00de131c0a194e105e206640e99397037e106a03cc9fd02e5008e01185d50ea63cac03c801117020bc2011c5d500f23ab401140798022088438b8af6804700442eb8023036e4d4c01740238afa0044016835d277e066457b9397012e023c0118867283a04d409c88a4805b0044178400f8baa15f400886f100f2546c3a58221030e4ebc08f847b0aca06fc17b800f0059047e2ea951b0e96088408f81878ea6042a08fd51b0e964ebc2ea951b0e960884a7085d50022047c0b1841a81cf004497f80e7270d05ae266952682d305a40b588728303016c1908b850022173c2ba8085170a004497b886107be15249d48a41147a2ab40f18c1882e700440db415997da50b46034153801a54da098c00d240d03960988aeb25f501ae072810d0002115403583e10eb22b4c677875b0e4e00fc1838feb10a6000c1258465006e3a3c6438085144601fc05a406b81ca043436a831b23fe000417d87c900d64ebc01fc79307c60cd4001803f1a5903968ff80a3084d02c6001822901ca1ed4058414b82aa067a0a4cdf30ade51043a98bb481ff00446fd80e780c606da025c45723721ed4025406993e6052421c806901ce0d5408680130ead039e21c81530afa009c1f84069829215f404b80e70296028c0d081a70aaa01140ac83610c3e0a64115873701fe1d2c4ad8069100e05c668180b482b310e41aa80130455052642987c5104a10e40a483f302a505263e280a3104a025c2be80e7034201141aa843902920cf40a9c145029b2c1c1f1414980060bc421c857d0c722c5c13e86a5198a1a74354865308e2046209fc21b042e0d7a092c48101c50466092861b026201da083c15910cd0246008800280bf05145d48e8080332b1432a4011802201ec02d80191bf61b440484019802201ec6bb81070da20744756857d085a02d4000805b072e0f1c1e483c107660064a02946b023212a415f879307c63fac0f4855b00be0a74a1982f300fa50f415691cc82731c744b393c30ac9046602d81c50da22c8c02d8001078e0714a9382f30766004403d8a0a81ff15bc1ef401180b603fc00881c481ff016c0088173270d004602d83c1003203fc00880010da2016c9df811905e6026c0508dfb0afa344c042857d007204fc42089ae8233)))) (q (q (ReplayFast.packedGroup 6 0x140bd80ef1bd600640ec81d70caa051405a803913dd0066077819b16ca0e7a004c7c90032173c0038029000600241cc82f107c600ec14c94b7005702c405a40098012008a014c5cf02c6028ca8a401982c600ac46d826d02aa00a4a1d85cf002e15f400381770366219c16e803d02fa183447d800f162a15240018399194624bc002801904d219c4414899312fa00942a3845107c6057426b839d02b100ae0aa80f6805309b40aa806d0052028c16e82b48053010c00780170056086c054826d02aa15f40d9816d004a2004014402b8086003ca94806d0afa24c462f82ab004a200408d816d0a8d008e011800728fa00ac023944111b623240078549002e01f416a886103b900ae05a84cf02d6001c15b800728fa4f9400b802305aa214c430802b006e00b4017c3fb151e1f540a2402b800e01d4007802b1fca03e45198180805b005c056800705aa21844298843004651f403e803701923e8c0539423008e2572015c9e902d500a60a58aa112d100962b7800e8047005c00382068033001c9f281cc802f217c009c0070585003e0038758801305540454007800e003c0048ac50901001e00780090a92001c3a5875f0eb6214c23284ca801f06040048549000e03d497f84b28013002400b8b27001e15a400980e700f615f439b87390ad61d4c3a5800719f600646ba81eb04420ca43eb87db023203c42819245232d006602d80130e6e1ce42be87a50012005c0078b270ad2039c008890300c6000c35280b50302012c1f14017802615f400889030e6e1ce400180170f4a29ec54740178022003c00485690afa004c48182d30006019c39c87530e96001c6ba82210536339c09782b1151d004e007874b000e004c2a38105020615f4008810700220aec00980090022003c3a580070a8e04142b482fb002600243a98011001e1d2c0038547047a2efc12582450afa35dc7568137010200a40b7813d085a000c01b80ef1baa05147f880b50106005a009c0090e3604da004c00f000e1d2c3af875b10a61194004400f80221f24007889307c20f8a004c4cb0011003e007857d002239c4014801926a600ec02382eb0046004c97b8a7b19ce173c09b8dfb0ade0d7438d809b0b9601dc0688c2100ae2f3458283131fa9004e007801926a60bac3a88013000e15f400887c9005600940d18048804b060401487530ea2004409b8719004a000a015c023001e00649a982eb0ea600445da8b208047003c00c935305d600a4009857d0022008c39b8e3300b2000c0208a8f1a9e0602011c75100521d4c0f5882f001e00649a982eb008e00ec73880130afa004409b8d771d5a37ec011871b00564bdc67385cf005e0d741a884830f920e343d4402b80521d443a981eb105e02440c0802580221f2401b8dfb008e4d4c2be809b171a03f40a6401980521d4c3a8800f002200640f5882f004a27340779429042252cc10280c501d204fa012c019001e004c0088025057600b40c0802900220aec1ba8151005637ec6bb87510ea607ac417824100da001c2be80a1158a000c01b87010caa39b40ea80d7104215f454790b1193202aa017c1630cb100ae0088066804b00643a880290ea607ac00780130022008c39b802f11aa028c0c040238afa003c59380230ea200a43a981eb105e004c09b8d771d5a37ec38d8181000e15f4008809f01322b1446086590e0219544ed802b03aa1ba443380d6804700a4008807b02aa01cc09181371bf6219c2b7871b004a06aa00cc05b001e39c400c802302e200b600882f10ea61d4438d8d1f026e1f6c6d981cc8047028c008816480330604009c0130952003c00392ff01e9004e254800f000e00443a887531ce228cc01480190ade4bdc0799533002607ac4178007016a016c0088a330afa020c596842f024e383c407841b0e76005c04b8027171a37540e64019816a12a40a48e710ade03cc681400f800e004400784a9018205ca007c011036e008c368801105ee27a479280630e7637ec75680fb0f1607dc0a7805500760bd4003857d001e134c38687531da23cac3d48003055e00dc79c8018801f0044001857d0da2004417b8f2500c63ab421689e9030a03ec3c5814f007602d422a8727001e021409d802d28a215d411c86091f6e0c5a016c44f1d1e01fc5c84023800e007e2688180802f3a3c3ce8aa2802701cc01b400f829600da004c00701ea0602003c013001e00440118ead000e4ce400f84a6800f00240118d771d5a003c56280070afa00442b492b119ce4efc0168101002e1b4c0178369008a3ccc05182791d2a14a401f856513da256a01fc57d03aa14fc2788a80802f00240078023005a15a419a92b104a6001c0088ce70e76005c02d8011014602844088048805b00242b48335001e15f400881b708b60bdc26a82f50e760154a7080170cd5008e004802310a627ac0118853001e002400893390eb6131c57b4023801e00443a583032672007e0378af6801f00242be8497001e1ce439b80610839003e004849100222b14003800f002603bc32c85c9003e0da46bb80111d32339c0168e81028a008c30d8735135900b662980571fe5008e7408145103a186a00fc009158a172432c80ef1aee001c2be86d31e4a1cec38d801f00ee186c02880e4803f004402b8ff319ce3a02009c0090026001c01d801f0022058a009c0070022) (q (ReplayFast.packedGroup 5 0x2dc176806521fd00b601680b5008a001c0984045807e012426b800f0ada011480c8085008e037c0598aa51562213c3158af3279d011601f80490e6a135c007856d003e01141e08b2c808b00fc0248fdd021a004c010884315562f146008c09062a4e8201fc01f007b003c2a4810d0402008401f8050803f00f40c0804505ea02d402c800d00a6007c11f82d080b3001c9034053808a2dbc01ec007240e00f405a80592032017c04180050952011415f80bd0a4e021454389ff01c203747cb800324021a2c0ca811d2122014c061405f800a058a01ec059016a001c0a9848f0f9e011457b84d1007a5382022c0b5000e0024030804500bd0186002802280bf08a49b9813080b300ec077800905ed015e00691d9225647a44e99108809b001c80c9207129a003405a403d8a661f64943933b03721dcc3d380db054600f42fa824f036a13dc33c869f0ae6058c59a4041a8ae50d201cc0410c3100ae0038b84804f00143c94021800e256200dc00727c9006601584ce800b016c1e3810d00b6001411c827504e609b40038dc507c63fac042800f1ab64f94a3e8a4f0a92006c0518059034e00640c0805727be0a740018e5500be265c01c835f11fa0514622842f065e1b8c3c68d188037016c0da82f706ba2c1c5b88144800b016c00284b9257a06d417b82f50fc60d54a70801f06ba21ec792400580b6028c0c0810d02ee00140038b27290e003c00c8e97001200a49f2947d1fd615249ef801b009a000c33b89931296017c01c842f028a31145e286e3004e0fdc01080cd0195017e5938007021a521c74b8feb00520134042807d07f637ac0c1892e80b3028c015404784be096c55c401b89be09ac023801a80af0bc401582f480ab02ec59540498ad2003a00fd09d003d011e1338a9a8023004474b805b008e043c0078549009201460c083c700970ecc075879301120772024c00f0a92043c02380ef00f60fec00883970ad2016c0868757108610341e383b31c2e0f8c7f580872a3e1e3ca61942513262fb46068bc50632072a023c41301dd0116264800e800b15f400240278afa009a020c8bf0c1d00fe0038178805700ac7be8022807300e4093402b80560f2c3e4402b800200fc003803b164e00ac1f1403f868e01aa01ec7732b2900b62a4800e804b001ca3e4019a72e1c5c0148019002e00940078533001203bc0808007090d00a60038d5a8033005c0128007003214cc3ac4019813a025c00480170afa006432c865503aa4e9c41793948033005c012849d003200a44f48b16805302d4004800701de27ba00cc017004a1c5c9cb80090afa001c2748ae51ab6003c29d8533067e) (ReplayFast.packedGroup 4 0x1c014802b005a0b7c2018f1a805b4954875402ba3aa143c8e54029a3a23e5416f90e6804f00ec000402381de0002010c0010062005c00a801f800200ec17b40038b924e0c01c4001821e0434014802b016a007c012801b004200140138001000600dc747802f01063fc41ae8ce28043008400f83b305ed0086087802b001e007c00b8549000a0f8c7f58027151e03ac001800105e60a74a12895317b5007e00b800f000a007c2648020803f008c0078549009227cc002807d002e001c086802b004e02d40148feb07c635a4a8f921509ae264c4a5801f06f60ecc0048003010a055c41c81408047001400b8021802a008a00fcbd7279e30da00ac181001e1524086800500420804025400d802a003400f803f057e001c01882ed01420b840079457003a015c05a4015801a0364026400d816a406401f8049000e003439a8130801b00b401f801f057e0164292800f001a131c2618f77222e00549a580332199005605b803f0986131c7bb81df119e223c049400d80b2149c90080590a4a003400a403385d2094487f4015817a4692006c059001e1494006803f0952007c1cb82bf088e01142648001002a47e476990e91f2e4494829827b00664d2c02e870b016e231c467886d048e219405f8169022204240908034808b0afc88b84d10e16))) (q (ReplayFast.packedGroup 3 0x1c0058011000a006c018804f251a010402a4007800200441cb800f03ca006c2a4807d008603bc9e48017009215b40518307000e059c0208e17033a22a40098feb132e210c33b40078002010c1558001001e010c00b95290ada12a40029443000e079400d82bf000604ac0f040058002001412a801500160bda00ac001000a0064005c00b01dd00160078015000a13240bf80150033000400480ee800b00540008021000a0062010c015002f04b400040158042005c012801516dd00960008021009e003c012801d004e03bc01585b904221774002813301d900ae00780010042013c0139529003a12a405a800d057e) (q (ReplayFast.packedGroup 1 0x6013803d000203bc0078001003a15b4003800503ca006c006800b0062013ca9480030051002e000800705e601c4024828100020844102824b0002) (ReplayFast.packedGroup 0 0xb6008c0008009003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37181 : (runProg 6 (evenMask 217) (s37181,get4 s37181 0) p37181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h72 h86 h87 h88 h90 h102 h108 h116 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3200,(R Z6998 u116 116),(R u1 Z3 1)⟩,⟨Z704,(R (R (R Z3986 u22 22) u72 72) u86 86),(R (R (R Z7843 u44 44) u108 108) u116 116),Z704⟩,⟨Z1510,(R (R Z5365 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2339,Z6318,Z2339,Z2339⟩⟩,⟨⟨Z148,Z3345,(R (R Z7153 u44 44) u108 108),Z148⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1775,Z5671,Z1775,Z1775⟩,⟨(R Z2503 u108 108),Z6562,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z3579,(R Z7374 u116 116),(R u15 Z320 15)⟩,⟨(R Z1045 u22 22),Z4926,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1925,(R (R Z5934 u44 44) u108 108),Z1925,Z1925⟩,⟨Z2671,Z6725,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z551 79),Z3737,Z7689,(R u79 Z551 79)⟩,⟨Z1371,Z5156,Z1371,Z1371⟩,⟨Z2104,Z6088,Z2104,Z2104⟩,⟨(R Z2989 u26 26),Z6854,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3242 63),Z7032,(R u65 Z27 65)⟩,⟨Z720,(R (R Z4192 u22 22) u86 86),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,(R (R Z6431 u44 44) u108 108),Z2358,Z2358⟩⟩,⟨⟨Z183,Z3418,Z7176,Z183⟩,⟨Z934,(R Z4780 u72 72),Z934,Z934⟩,⟨Z1813,Z5734,Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3632,(R (R Z7474 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u24 Z1187 24),Z4980,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z1941,Z5985,Z1941,Z1941⟩,⟨(R u113 Z2743 113),(R Z6747 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z593,Z3765,Z7728,Z593⟩,⟨Z1403,(R (R Z5198 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2141,Z6130,Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6883 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3263 127),(R Z7079 u116 116),(R u1 Z45 1)⟩,⟨(R u79 Z746 79),(R (R Z4275 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R (R Z5404 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2380,Z6480,Z2380,Z2380⟩⟩,⟨⟨(R u1 Z212 1),Z3463,(R (R Z7243 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u24 Z971 24),(R (R Z4829 u72 72) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1843 u44 44),(R Z5792 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2544 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z466,Z3665,(R (R Z7613 u44 44) u108 108),Z466⟩,⟨(R u90 Z1265 90),Z5040,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2024,Z6015,Z2024,Z2024⟩,⟨(R u63 Z2824 63),(R (R Z6788 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3820,Z7764,(R u15 Z621 15)⟩,⟨(R u90 Z1431 90),(R (R (R Z5314 u22 22) u86 86) u87 87),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6163,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6907,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R u120 Z3299 120) 127),Z7128,(R u1 Z101 1)⟩,⟨(R u15 Z763 15),(R (R Z4308 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1737,(R Z5589 u102 102),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6530 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z265,Z3522,(R (R Z7278 u44 44) u108 108),Z265⟩,⟨(R u24 Z987 24),(R Z4879 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1880,Z5823,Z1880,Z1880⟩,⟨(R u49 Z2598 49),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3697,Z7650,(R u90 Z504 90)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5086 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2052,Z6059,Z2052,Z2052⟩,⟨(R u49 Z2917 49),Z6831,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z676,Z3868,(R (R (R Z7809 u44 44) u108 108) u116 116),Z676⟩,⟨Z1465,(R (R Z5344 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2238 u108 108),Z6219,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z6971,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3212,Z7012,(R u1 Z8 1)⟩,⟨Z708,(R Z4048 u72 72),(R (R (R (R Z7847 u44 44) u108 108) u116 116) u122 122),Z708⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5369 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2345,(R (R Z6332 u44 44) u108 108),Z2345,Z2345⟩⟩,⟨⟨Z159,Z3359,(R (R Z7158 u44 44) u108 108),Z159⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1787,Z5701,Z1787,Z1787⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z354,Z3593,(R Z7395 u116 116),Z354⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4940 u22 22) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1929,Z5954,Z1929,Z1929⟩,⟨(R u49 Z2706 49),Z6729,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z562,Z3743,Z7699,Z562⟩,⟨Z1382,(R Z5164 u102 102),Z1382,Z1382⟩,⟨Z2110,Z6095,Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z6861,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3250 127),Z7051,(R u65 Z32 65)⟩,⟨(R u15 Z726 15),(R (R (R Z4256 u22 22) u86 86) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,Z6454,Z2362,Z2362⟩⟩,⟨⟨(R Z190 u72 72),Z3434,(R Z7185 u116 116),(R Z190 u72 72)⟩,⟨Z939,(R (R (R Z4787 u22 22) u72 72) u86 86),Z939,Z939⟩,⟨Z1818,Z5749,Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3639,(R (R (R Z7482 u44 44) u108 108) u122 122),(R u1 Z426 1)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u56 56),Z4990,(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56)⟩,⟨Z1950,Z5990,Z1950,Z1950⟩,⟨Z2761,Z6753,Z2761,Z2761⟩⟩,⟨⟨Z603,Z3774,(R Z7745 u116 116),Z603⟩,⟨Z1413,(R (R Z5202 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨Z3068,Z6889,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3268 63),Z7100,(R u65 Z65 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5411 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2387,Z6494,Z2387,Z2387⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R (R Z7252 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z975 24),(R Z4853 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1857,(R Z5797 u102 102),Z1857,Z1857⟩,⟨(R u49 Z2548 49),Z6667,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z486,Z3672,(R (R Z7623 u44 44) u108 108),Z486⟩,⟨Z1287,(R (R Z5057 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2030,Z6023,Z2030,Z2030⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6808,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z643,Z3843,(R Z7768 u122 122),Z643⟩,⟨(R u90 Z1435 90),(R (R (R (R Z5318 u22 22) u86 86) u87 87) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2187 u122 122),Z6184,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6912 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7133,(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4448,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1758,Z5606,Z1758,Z1758⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6536,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3546,(R (R (R Z7284 u44 44) u108 108) u116 116),(R (R Z294 u72 72) u86 86)⟩,⟨Z998,(R Z4890 u72 72),Z998,Z998⟩,⟨Z1894,Z5843,Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R Z6700 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3704,(R (R Z7662 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5115,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u120 Z2062 120),Z6066,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z685,Z3876,(R Z7815 u116 116),Z685⟩,⟨Z1478,(R (R Z5350 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2300,(R Z6230 u122 122),Z2300,Z2300⟩,⟨Z3175,Z6978,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3224 u122 122),Z7018,(R u65 Z19 65)⟩,⟨Z712,(R (R Z4060 u22 22) u86 86),(R (R Z7852 u116 116) u122 122),Z712⟩,⟨Z1536,(R (R Z5374 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2350,(R Z6348 u122 122),Z2350,Z2350⟩⟩,⟨⟨Z164,Z3380,(R (R (R Z7164 u44 44) u108 108) u116 116),Z164⟩,⟨(R Z887 u22 22),(R Z4747 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1796,Z5716,Z1796,Z1796⟩,⟨(R u49 Z2517 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z364,Z3602,(R (R Z7439 u44 44) u108 108),Z364⟩,⟨(R Z1075 u87 87),(R (R Z4944 u22 22) u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1933,Z5959,Z1933,Z1933⟩,⟨(R u49 Z2717 49),Z6736,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z576,Z3756,(R (R Z7713 u44 44) u108 108),Z576⟩,⟨Z1390,Z5177,Z1390,Z1390⟩,⟨Z2116,Z6103,Z2116,Z2116⟩,⟨(R u63 Z3035 63),Z6870,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3254 127),Z7069,(R u1 Z37 1)⟩,⟨(R u15 Z732 15),(R (R Z4266 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u24 Z1621 24),(R (R Z5392 u22 22) u86 86),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2366,Z6464,Z2366,Z2366⟩⟩,⟨⟨Z194,Z3451,Z7220,Z194⟩,⟨Z952,(R (R (R Z4791 u22 22) u72 72) u86 86),Z952,Z952⟩,⟨Z1824,(R Z5756 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2535 113),(R Z6626 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R (R Z7592 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1247,Z5008,Z1247,Z1247⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R (R Z2777 u22 22) u56 56),(R (R Z6759 u44 44) u108 108),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨(R Z613 u108 108),Z3799,(R (R Z7754 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1421 90),(R (R Z5207 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2155,Z6147,Z2155,Z2155⟩,⟨Z3082,Z6893,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3291 127),Z7107,(R u65 Z69 65)⟩,⟨(R u79 Z754 79),(R (R Z4286 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5432 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2396 u102 102),Z6504,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3496,(R (R Z7260 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z979,(R Z4860 u72 72),Z979,Z979⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5802 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2573 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3684,(R (R Z7638 u44 44) u108 108),(R u90 Z495 90)⟩,⟨(R u90 Z1319 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R u120 Z2888 120),Z6814,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u79 Z648 79),Z3849,(R (R Z7787 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1439,(R (R (R Z5322 u22 22) u86 86) u87 87),Z1439,Z1439⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6925,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R Z7140 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),(R Z4604 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1762,Z5643,Z1762,Z1762⟩,⟨(R Z2476 u44 44),Z6548,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3557,(R (R Z7291 u116 116) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4905 u22 22) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1912,Z5849,Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6714,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3716,(R (R Z7668 u44 44) u108 108),(R u15 Z525 15)⟩,⟨Z1351,Z5128,Z1351,Z1351⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z690,Z3881,(R (R Z7825 u44 44) u108 108),Z690⟩,⟨Z1494,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1494,Z1494⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨Z3188,(R (R Z6987 u44 44) u108 108),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3229 u122 122),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z716,Z4176,Z716,Z716⟩,⟨(R u90 Z1545 90),(R (R Z5378 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2354,Z6414,Z2354,Z2354⟩⟩,⟨⟨Z176,Z3412,Z7168,Z176⟩,⟨(R u90 Z905 90),(R Z4762 u72 72),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1800,(R Z5721 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2522 49),Z6588,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3616,Z7459,(R u24 Z372 24)⟩,⟨(R u24 Z1136 24),(R (R Z4948 u22 22) u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z1937,Z5970,Z1937,Z1937⟩,⟨(R u113 Z2731 113),Z6740,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3761,(R (R (R Z7724 u44 44) u108 108) u116 116),(R Z588 u44 44)⟩,⟨Z1399,(R (R (R Z5193 u22 22) u86 86) u87 87),Z1399,Z1399⟩,⟨Z2133,Z6118,Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3258 127),Z7075,(R u1 Z41 1)⟩,⟨(R u79 Z742 79),(R (R Z4271 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R (R Z5397 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2370,(R (R Z6474 u44 44) u108 108),Z2370,Z2370⟩⟩,⟨⟨(R u1 Z201 1),Z3456,(R (R Z7233 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R Z966 u87 87),(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1831,Z5779,Z1831,Z1831⟩,⟨(R u113 Z2540 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3654,(R (R Z7607 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1259 u26 26),(R Z5024 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2009,Z6008,Z2009,Z2009⟩,⟨(R u120 Z2790 120),(R Z6776 u116 116),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3813,(R (R (R Z7760 u44 44) u108 108) u116 116),(R Z617 u108 108)⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨Z2167,Z6155,Z2167,Z2167⟩,⟨(R Z3094 u44 44),Z6899,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u120 Z3295 120) 127),Z7120,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),(R (R Z4300 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1733,(R (R Z5464 u87 87) u102 102),Z1733,Z1733⟩,⟨(R Z2400 u102 102),(R (R Z6515 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z247,Z3505,(R Z7269 u116 116),Z247⟩,⟨(R u24 Z983 24),(R (R Z4871 u72 72) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1873,(R Z5809 u102 102),Z1873,Z1873⟩,⟨Z2594,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u90 Z499 90),Z3691,Z7645,(R u90 Z499 90)⟩,⟨(R u90 Z1326 90),(R (R Z5081 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2043,Z6050,Z2043,Z2043⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R Z6824 u44 44) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z659 79),Z3861,(R Z7794 u116 116),(R u79 Z659 79)⟩,⟨Z1452,(R (R Z5340 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2231,Z6212,Z2231,Z2231⟩,⟨(R u127 Z3152 127),Z6939,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3331,Z7148,(R u65 Z130 65)⟩,⟨(R Z810 u72 72),Z4656,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨Z2494,(R (R Z6552 u44 44) u108 108),Z2494,Z2494⟩⟩,⟨⟨(R u15 Z309 15),Z3572,(R Z7340 u116 116),(R u15 Z309 15)⟩,⟨Z1023,Z4919,Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5868,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2657,Z6721,Z2657,Z2657⟩⟩,⟨⟨(R u79 Z543 79),Z3722,(R (R Z7680 u44 44) u108 108),(R u79 Z543 79)⟩,⟨Z1366,Z5138,Z1366,Z1366⟩,⟨Z2089,(R (R Z6082 u44 44) u108 108),Z2089,Z2089⟩,⟨Z2968,Z6846,Z2968,Z2968⟩⟩,⟨⟨Z695,Z3885,(R (R (R Z7834 u44 44) u108 108) u116 116),Z695⟩,⟨Z1499,(R (R Z5361 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2328,Z6308,Z2328,Z2328⟩,⟨Z3196,Z6993,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3201,Z6999,(R u1 Z4 1)⟩,⟨Z705,(R (R (R Z3987 u22 22) u72 72) u86 86),(R (R Z7844 u44 44) u108 108),Z705⟩,⟨Z1516,(R (R Z5366 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2342,Z6326,Z2342,Z2342⟩⟩,⟨⟨Z150,Z3351,Z7154,Z150⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4733 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1783,(R Z5679 u102 102),Z1783,Z1783⟩,⟨Z2504,(R Z6566 u122 122),Z2504,Z2504⟩⟩,⟨⟨(R u79 Z341 79),Z3585,(R (R Z7388 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R Z1046 u22 22),Z4935,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1926,(R (R Z5935 u44 44) u108 108),Z1926,Z1926⟩,⟨(R Z2673 u56 56),(R (R Z6726 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u79 Z555 79),Z3739,(R (R Z7692 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1375,(R Z5158 u102 102),Z1375,Z1375⟩,⟨Z2107,(R Z6090 u116 116),Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R (R Z6858 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3247 63),(R Z7034 u116 116),(R u65 Z28 65)⟩,⟨Z721,(R (R (R Z4253 u22 22) u86 86) u87 87),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,(R (R Z6432 u44 44) u108 108),Z2359,Z2359⟩⟩,⟨⟨Z187,Z3420,Z7178,Z187⟩,⟨Z935,(R Z4782 u72 72),Z935,Z935⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨(R u113 Z2528 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3633,(R (R Z7479 u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R u24 Z1188 24),(R Z4982 u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z1942,Z5986,Z1942,Z1942⟩,⟨(R u113 Z2744 113),Z6748,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z594,Z3767,(R (R Z7736 u44 44) u108 108),Z594⟩,⟨Z1404,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1404,Z1404⟩,⟨Z2142,Z6132,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6884,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3264,Z7097,(R u65 Z62 65)⟩,⟨(R u79 Z747 79),(R (R Z4276 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5406 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2381,Z6486,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z213 1),Z3465,Z7244,(R u1 Z213 1)⟩,⟨Z972,(R Z4836 u72 72),Z972,Z972⟩,⟨Z1845,(R Z5794 u102 102),Z1845,Z1845⟩,⟨(R u49 Z2545 49),Z6659,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z472,Z3666,Z7614,Z472⟩,⟨(R u90 Z1267 90),Z5047,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2027,(R Z6018 u116 116),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z6789,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3823,(R Z7765 u122 122),(R u15 Z622 15)⟩,⟨(R u90 Z1432 90),(R (R (R Z5315 u22 22) u86 86) u87 87),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2184 u108 108),(R Z6166 u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6909,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3300 127),Z7129,(R u1 Z103 1)⟩,⟨(R u15 Z764 15),(R (R Z4310 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1752,Z5597,Z1752,Z1752⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6532 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3524,Z7279,(R Z268 u22 22)⟩,⟨(R u24 Z988 24),(R Z4881 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1891,Z5824,Z1891,Z1891⟩,⟨(R u49 Z2607 49),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3699,(R (R Z7655 u44 44) u108 108),(R u90 Z505 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5087 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2053 u56 56),Z6060,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u49 Z2920 49),Z6832,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z677,Z3873,(R (R Z7810 u44 44) u108 108),Z677⟩,⟨Z1466,(R (R Z5345 u22 22) u86 86),Z1466,Z1466⟩,⟨(R Z2240 u108 108),Z6220,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z6972,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3217,(R Z7013 u116 116),(R u1 Z9 1)⟩,⟨Z709,(R (R Z4057 u22 22) u86 86),(R (R (R Z7848 u44 44) u108 108) u122 122),Z709⟩,⟨(R u90 Z1527 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2347,(R Z6338 u116 116),Z2347,Z2347⟩⟩,⟨⟨Z160,Z3372,Z7159,Z160⟩,⟨Z864,(R Z4740 u72 72),Z864,Z864⟩,⟨Z1788,Z5704,Z1788,Z1788⟩,⟨(R u49 Z2511 49),Z6578,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3595,(R (R Z7418 u44 44) u108 108),(R u24 Z356 24)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z4941 u22 22) u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z1930,Z5955,Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z6731,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z565,Z3745,(R (R Z7700 u44 44) u108 108),Z565⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨Z2112,(R Z6098 u122 122),Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R (R Z6864 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3251 127),(R Z7052 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z727 15),(R (R Z4261 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2363,Z6456,Z2363,Z2363⟩⟩,⟨⟨Z191,Z3437,(R (R Z7197 u44 44) u108 108),Z191⟩,⟨Z940,(R (R (R Z4788 u22 22) u72 72) u86 86),Z940,Z940⟩,⟨Z1819,Z5752,Z1819,Z1819⟩,⟨(R u113 Z2532 113),(R Z6619 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R Z7486 u116 116),(R u65 Z434 65)⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z4991,(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R Z2774 u56 56),Z6755,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z605,Z3793,(R (R Z7749 u44 44) u108 108),Z605⟩,⟨Z1414,(R (R Z5203 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2146,Z6139,Z2146,Z2146⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3270 63),Z7101,(R u65 Z66 65)⟩,⟨(R u79 Z751 79),(R (R Z4282 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5413 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,Z6496,Z2390,Z2390⟩⟩,⟨⟨(R u65 Z227 65),Z3491,Z7253,(R u65 Z227 65)⟩,⟨(R u24 Z976 24),(R Z4855 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5798 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2549 49),(R Z6672 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3680,(R (R (R Z7624 u44 44) u108 108) u116 116),(R u90 Z488 90)⟩,⟨(R u90 Z1315 90),(R (R (R Z5073 u22 22) u86 86) u87 87),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2031,(R Z6026 u122 122),Z2031,Z2031⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6810,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3845,(R (R Z7771 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R u90 Z1436 90),(R (R (R Z5319 u22 22) u86 86) u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6191,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3124,Z6913,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,(R Z7134 u116 116),(R u65 Z116 65)⟩,⟨(R u15 Z768 15),(R Z4598 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1759 u102 102),Z5607,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6540,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3547,(R (R Z7285 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z999,(R Z4892 u72 72),Z999,Z999⟩,⟨Z1896,Z5845,Z1896,Z1896⟩,⟨(R u113 Z2633 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3706,Z7663,(R u15 Z517 15)⟩,⟨Z1341,Z5116,Z1341,Z1341⟩,⟨(R u120 Z2064 120),Z6067,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u113 Z2952 113),Z6837,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z686,Z3878,(R (R Z7818 u44 44) u108 108),Z686⟩,⟨Z1480,(R (R Z5351 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2312,(R Z6232 u122 122),Z2312,Z2312⟩,⟨Z3177,Z6980,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3225 u122 122),(R Z7019 u116 116),(R u65 Z20 65)⟩,⟨Z713,(R (R Z4126 u22 22) u86 86),Z713,Z713⟩,⟨(R u90 Z1538 90),(R (R Z5375 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2351,Z6402,Z2351,Z2351⟩⟩,⟨⟨Z165,Z3394,(R (R Z7165 u44 44) u108 108),Z165⟩,⟨(R Z888 u26 26),(R Z4749 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1797,(R Z5717 u102 102),Z1797,Z1797⟩,⟨(R u49 Z2518 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3613,Z7445,(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),(R (R Z4945 u22 22) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z1934,Z5960,Z1934,Z1934⟩,⟨(R u49 Z2718 49),Z6737,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z577,Z3758,Z7714,Z577⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨Z2121,Z6107,Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z6872,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3255 127),Z7072,(R u1 Z38 1)⟩,⟨(R u15 Z734 15),(R (R Z4268 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1623 24),(R (R Z5393 u22 22) u86 86),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2367,Z6466,Z2367,Z2367⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R (R Z7222 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z953,(R (R (R Z4792 u22 22) u72 72) u86 86),Z953,Z953⟩,⟨Z1825,(R Z5757 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2536 113),(R Z6628 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3647,(R (R Z7600 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1251,Z5010,Z1251,Z1251⟩,⟨Z2004,Z5999,Z2004,Z2004⟩,⟨(R Z2778 u22 22),(R Z6761 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z614 u108 108),Z3800,Z7755,(R Z614 u108 108)⟩,⟨(R u90 Z1422 90),Z5236,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2156,(R (R Z6150 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3084,Z6894,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u120 Z3292 120) 127),Z7111,(R u65 Z70 65)⟩,⟨(R u79 Z755 79),(R (R Z4287 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5453 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2397,Z6510,Z2397,Z2397⟩⟩,⟨⟨(R u65 Z238 65),Z3498,Z7266,(R u65 Z238 65)⟩,⟨Z980,(R Z4864 u72 72),Z980,Z980⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5803 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2574 113),(R (R (R Z6677 u44 44) u108 108) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z496,Z3686,Z7639,Z496⟩,⟨(R u90 Z1320 90),(R (R Z5078 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2037,Z6035,Z2037,Z2037⟩,⟨(R u120 Z2899 120),Z6816,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u79 Z656 79),Z3854,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u79 Z656 79)⟩,⟨Z1440,(R (R (R Z5323 u22 22) u86 86) u87 87),Z1440,Z1440⟩,⟨(R Z2214 u44 44),Z6203,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7143,(R u65 Z127 65)⟩,⟨(R u79 Z790 79),(R Z4608 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1763 u102 102),Z5648,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2477 u44 44),(R (R Z6549 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3559,Z7305,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4908,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1913,Z5853,Z1913,Z1913⟩,⟨(R Z2645 u116 116),Z6716,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z530 15),Z3718,(R (R Z7673 u44 44) u108 108),(R u15 Z530 15)⟩,⟨Z1355,Z5134,Z1355,Z1355⟩,⟨Z2084,Z6078,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z691,Z3882,(R (R (R Z7826 u44 44) u108 108) u122 122),Z691⟩,⟨Z1495,(R (R Z5355 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2319,Z6298,Z2319,Z2319⟩,⟨Z3190,Z6988,Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3235 63),(R (R Z7029 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z717,(R (R Z4189 u22 22) u86 86),Z717,Z717⟩,⟨(R Z1550 u86 86),(R (R Z5380 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2355,Z6418,Z2355,Z2355⟩⟩,⟨⟨Z177,Z3413,(R Z7169 u122 122),Z177⟩,⟨(R Z913 u86 86),(R Z4764 u72 72),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1801,(R Z5723 u102 102),Z1801,Z1801⟩,⟨(R u49 Z2524 49),(R Z6591 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z375,Z3618,(R (R Z7463 u44 44) u108 108),Z375⟩,⟨Z1141,(R (R Z4950 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1938,Z5978,Z1938,Z1938⟩,⟨(R u113 Z2732 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3762,(R (R Z7725 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1400,(R (R Z5195 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2134,Z6122,Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R (R (R Z6877 u44 44) u108 108) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3259 127),Z7076,(R u1 Z42 1)⟩,⟨(R u79 Z743 79),(R (R Z4272 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R (R Z5399 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2375,(R (R Z6475 u44 44) u108 108),Z2375,Z2375⟩⟩,⟨⟨(R u1 Z206 1),Z3458,Z7234,(R u1 Z206 1)⟩,⟨Z967,(R (R (R Z4797 u22 22) u72 72) u86 86),Z967,Z967⟩,⟨Z1834,(R Z5789 u102 102),Z1834,Z1834⟩,⟨Z2541,(R Z6643 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z452 65),Z3656,Z7608,(R u65 Z452 65)⟩,⟨(R Z1260 u26 26),(R Z5025 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2010,(R (R Z6010 u44 44) u108 108),Z2010,Z2010⟩,⟨(R (R Z2804 u86 86) u102 102),Z6782,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z618,Z3814,(R (R Z7761 u44 44) u108 108),Z618⟩,⟨Z1427,(R Z5268 u102 102),Z1427,Z1427⟩,⟨Z2169,(R Z6158 u116 116),Z2169,Z2169⟩,⟨(R Z3096 u44 44),(R Z6900 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3296 127),Z7121,(R u1 Z91 1)⟩,⟨(R u15 Z760 15),(R (R Z4305 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1734,(R (R Z5477 u87 87) u102 102),Z1734,Z1734⟩,⟨Z2401,(R (R Z6516 u44 44) u108 108),Z2401,Z2401⟩⟩,⟨⟨Z251,Z3517,(R Z7271 u122 122),Z251⟩,⟨Z984,(R (R Z4872 u72 72) u102 102),Z984,Z984⟩,⟨Z1874,(R Z5810 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2595 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3692,(R (R Z7647 u44 44) u108 108),(R u90 Z501 90)⟩,⟨(R u90 Z1328 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2045,Z6051,Z2045,Z2045⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R Z6826 u116 116),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z660 79),Z3863,(R (R Z7798 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1454,(R (R Z5341 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2235,(R (R Z6214 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z139,Z3333,(R Z7149 u116 116),Z139⟩,⟨(R u49 (R u1 Z821 1) 49),Z4660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1772,Z5659,Z1772,Z1772⟩,⟨Z2495,Z6555,Z2495,Z2495⟩⟩,⟨⟨(R u15 Z315 15),Z3574,(R (R Z7348 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1037,Z4920,Z1037,Z1037⟩,⟨(R Z1920 u102 102),Z5871,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2667,Z6722,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z544 79),Z3724,(R (R (R Z7681 u44 44) u108 108) u122 122),(R u79 Z544 79)⟩,⟨Z1367,Z5144,Z1367,Z1367⟩,⟨Z2090,(R (R Z6083 u44 44) u108 108),Z2090,Z2090⟩,⟨Z2977,(R Z6847 u122 122),Z2977,Z2977⟩⟩,⟨⟨Z696,Z3886,(R (R Z7835 u44 44) u108 108),Z696⟩,⟨Z1500,(R (R Z5362 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨Z3197,Z6994,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3203,(R (R Z7004 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z706,(R (R (R Z3988 u22 22) u72 72) u86 86),(R (R (R Z7845 u44 44) u108 108) u122 122),Z706⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5367 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2343,(R (R Z6330 u44 44) u108 108),Z2343,Z2343⟩⟩,⟨⟨Z152,Z3352,Z7156,Z152⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4734 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1785,Z5691,Z1785,Z1785⟩,⟨(R Z2505 u108 108),(R Z6568 u122 122),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z3589,(R (R (R Z7389 u44 44) u108 108) u116 116),(R u79 Z344 79)⟩,⟨(R Z1048 u22 22),(R (R (R Z4937 u22 22) u86 86) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1927,(R Z5943 u116 116),Z1927,Z1927⟩,⟨Z2700,Z6727,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z556 79),Z3741,Z7695,(R u79 Z556 79)⟩,⟨Z1376,(R Z5160 u102 102),Z1376,Z1376⟩,⟨Z2108,(R Z6091 u116 116),Z2108,Z2108⟩,⟨(R Z2991 u26 26),Z6859,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3248 127),(R (R Z7048 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z722,(R (R (R Z4254 u22 22) u86 86) u87 87),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2360,Z6436,Z2360,Z2360⟩⟩,⟨⟨(R Z188 u72 72),Z3432,Z7180,(R Z188 u72 72)⟩,⟨Z936,(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),Z936,Z936⟩,⟨Z1815,Z5741,Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3635,(R (R (R Z7480 u44 44) u108 108) u116 116),(R u1 Z423 1)⟩,⟨(R u24 Z1190 24),Z4987,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z1943,Z5987,Z1943,Z1943⟩,⟨(R u113 Z2745 113),Z6749,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z599,Z3771,(R Z7738 u116 116),Z599⟩,⟨Z1411,(R (R Z5200 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2143,Z6134,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6886,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3265 63),Z7098,(R u65 Z63 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5407 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,(R Z6490 u122 122),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z221 65),Z3467,Z7249,(R u65 Z221 65)⟩,⟨Z973,(R (R Z4850 u72 72) u102 102),Z973,Z973⟩,⟨Z1848,(R Z5795 u102 102),Z1848,Z1848⟩,⟨(R u49 Z2546 49),(R Z6662 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3668,(R (R Z7618 u44 44) u108 108),(R Z483 u26 26)⟩,⟨(R u90 Z1268 90),Z5052,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2028,(R Z6019 u116 116),Z2028,Z2028⟩,⟨(R Z2829 u56 56),Z6791,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u15 Z630 15),Z3830,(R Z7766 u116 116),(R u15 Z630 15)⟩,⟨(R u90 Z1433 90),(R (R (R Z5316 u22 22) u86 86) u87 87),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6168 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6910,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,Z7131,(R u1 Z104 1)⟩,⟨(R u15 Z765 15),(R (R Z4312 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6534,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3536,(R Z7282 u122 122),(R Z270 u22 22)⟩,⟨(R u24 Z989 24),(R Z4883 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1892,Z5833,Z1892,Z1892⟩,⟨(R u49 Z2609 49),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z507,Z3701,Z7656,Z507⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5090 u87 87),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2054 u56 56),Z6062,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u49 Z2921 49),Z6833,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z682,Z3874,(R (R (R Z7811 u44 44) u108 108) u122 122),Z682⟩,⟨Z1470,(R (R Z5346 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2241,(R Z6222 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3218,Z7014,(R u1 Z12 1)⟩,⟨Z710,(R (R Z4058 u22 22) u86 86),(R Z7849 u116 116),Z710⟩,⟨(R u90 Z1532 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2348,Z6342,Z2348,Z2348⟩⟩,⟨⟨Z161,Z3375,(R Z7162 u122 122),Z161⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4742 u72 72) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1789,Z5707,Z1789,Z1789⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3596,(R (R Z7429 u44 44) u108 108),(R u24 Z359 24)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z4942 u22 22) u86 86),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z1931,Z5957,Z1931,Z1931⟩,⟨(R u49 Z2712 49),Z6733,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z567,Z3746,Z7701,Z567⟩,⟨Z1388,Z5174,Z1388,Z1388⟩,⟨Z2113,(R Z6100 u122 122),Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R Z6866 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3252 127),Z7058,Z35⟩,⟨(R u15 Z730 15),(R (R Z4262 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,(R (R Z5390 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2364,Z6458,Z2364,Z2364⟩⟩,⟨⟨(R Z192 u72 72),Z3439,Z7218,(R Z192 u72 72)⟩,⟨Z941,(R (R (R Z4789 u22 22) u72 72) u86 86),Z941,Z941⟩,⟨Z1821,(R Z5754 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2533 113),Z6622,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3642,(R (R Z7573 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u56 56),Z5001,(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56)⟩,⟨Z1978,Z5994,Z1978,Z1978⟩,⟨(R (R Z2775 u22 22) u56 56),Z6756,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z608,Z3794,(R Z7751 u116 116),Z608⟩,⟨(R Z1415 u26 26),(R (R Z5204 u22 22) u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2153,Z6142,Z2153,Z2153⟩,⟨Z3073,Z6891,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3271 63),(R (R Z7102 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u79 Z752 79),(R (R Z4284 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5414 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2393,Z6498,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z232 65),Z3493,(R Z7254 u116 116),(R u65 Z232 65)⟩,⟨(R u24 Z977 24),(R Z4857 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1866 u108 108),(R Z5800 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2550 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3682,(R (R Z7625 u44 44) u108 108),(R u90 Z491 90)⟩,⟨(R u90 Z1316 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2032,(R Z6028 u122 122),Z2032,Z2032⟩,⟨(R u127 Z2846 127),Z6812,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3847,(R (R Z7777 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1437,(R (R (R Z5320 u22 22) u86 86) u87 87),Z1437,Z1437⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z6914 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,Z7135,(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R Z4600 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1760 u102 102),(R Z5623 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2454,Z6544,Z2454,Z2454⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3550,(R (R (R Z7286 u44 44) u108 108) u122 122),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1004,(R Z4893 u72 72),Z1004,Z1004⟩,⟨Z1897,Z5846,Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R Z6710 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3708,Z7665,(R u15 Z518 15)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u120 Z2073 120),Z6070,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2953 113),(R Z6838 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z688,Z3879,(R (R Z7823 u44 44) u108 108),Z688⟩,⟨Z1481,(R (R Z5352 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2313,(R (R Z6274 u44 44) u108 108),Z2313,Z2313⟩,⟨Z3182,Z6982,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3226 u122 122),(R (R Z7022 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z714,(R (R Z4128 u22 22) u86 86),Z714,Z714⟩,⟨(R u90 Z1539 90),(R (R Z5376 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2352,Z6410,Z2352,Z2352⟩⟩,⟨⟨Z167,Z3395,(R (R (R Z7166 u44 44) u108 108) u122 122),Z167⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4752 u22 22) u72 72) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1798,(R Z5718 u102 102),Z1798,Z1798⟩,⟨(R u49 Z2520 49),Z6586,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z366,Z3614,(R (R Z7448 u44 44) u108 108),Z366⟩,⟨(R u24 Z1133 24),(R (R Z4946 u22 22) u86 86),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z1935,Z5962,Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z6738,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z579,Z3759,(R (R Z7718 u44 44) u108 108),Z579⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2130,Z6110,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3256 127),Z7073,(R u1 Z39 1)⟩,⟨(R u15 Z737 15),(R (R Z4269 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u24 Z1624 24),(R (R Z5395 u22 22) u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2368,Z6470,Z2368,Z2368⟩⟩,⟨⟨(R u1 Z199 1),Z3454,Z7229,(R u1 Z199 1)⟩,⟨(R Z964 u87 87),(R (R (R Z4793 u22 22) u72 72) u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1828,(R Z5760 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2537 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,Z7601,(R u65 Z447 65)⟩,⟨Z1254,Z5011,Z1254,Z1254⟩,⟨Z2006,Z6006,Z2006,Z2006⟩,⟨(R (R Z2779 u22 22) u56 56),Z6762,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3810,(R Z7758 u122 122),(R Z615 u108 108)⟩,⟨(R u90 Z1423 90),Z5245,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2157 u44 44),(R (R Z6151 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3086,(R (R Z6896 u44 44) u108 108),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3293 127),(R (R Z7113 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u79 Z757 79),(R (R Z4288 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,(R Z5457 u87 87),Z1712,Z1712⟩,⟨(R Z2398 u102 102),Z6512,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R (R Z7267 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z981 24),(R (R Z4868 u72 72) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5806 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2577 113),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3689,Z7643,(R u90 Z497 90)⟩,⟨(R u90 Z1322 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2039,Z6042,Z2039,Z2039⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6819,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u79 Z657 79),Z3858,(R (R Z7789 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1445,(R (R (R Z5325 u22 22) u86 86) u87 87),Z1445,Z1445⟩,⟨Z2229,Z6204,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z6928,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R Z7144 u122 122),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),(R Z4616 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨Z2478,(R (R Z6550 u44 44) u108 108),Z2478,Z2478⟩⟩,⟨⟨(R u15 Z305 15),Z3560,(R (R Z7327 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4909,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1917,Z5864,Z1917,Z1917⟩,⟨Z2655,Z6719,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z531 15),Z3719,(R (R Z7678 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨Z2086,Z6079,Z2086,Z2086⟩,⟨(R Z2961 u122 122),Z6844,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z693,Z3883,(R Z7830 u116 116),Z693⟩,⟨Z1496,(R (R Z5356 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2326,Z6302,Z2326,Z2326⟩,⟨Z3194,(R Z6989 u116 116),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3237 63),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u65 Z25 65)⟩,⟨Z718,(R (R Z4190 u22 22) u86 86),Z718,Z718⟩,⟨Z1553,(R (R Z5381 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2356,Z6426,Z2356,Z2356⟩⟩,⟨⟨Z181,Z3415,(R (R Z7171 u116 116) u122 122),Z181⟩,⟨Z917,(R (R (R Z4768 u22 22) u72 72) u86 86),Z917,Z917⟩,⟨Z1808,Z5728,Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z6598 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z406,Z3619,(R (R Z7469 u44 44) u108 108),Z406⟩,⟨Z1148,(R (R Z4951 u22 22) u86 86),Z1148,Z1148⟩,⟨Z1939,Z5980,Z1939,Z1939⟩,⟨(R u113 Z2733 113),Z6744,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3763,(R (R (R Z7726 u44 44) u108 108) u122 122),(R Z590 u44 44)⟩,⟨Z1401,(R (R Z5196 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2135,Z6123,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6879,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3260 127),(R (R Z7077 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z744 79),(R (R Z4273 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,(R (R Z5401 u22 22) u86 86),Z1655,Z1655⟩,⟨Z2377,(R (R Z6476 u44 44) u108 108),Z2377,Z2377⟩⟩,⟨⟨(R u1 Z207 1),Z3460,(R Z7235 u116 116),(R u1 Z207 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4798 u22 22) u72 72) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1837,(R Z5790 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2542 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z459,Z3661,(R Z7611 u122 122),Z459⟩,⟨(R u90 Z1262 90),(R Z5027 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2013,(R (R Z6011 u44 44) u108 108),Z2013,Z2013⟩,⟨Z2806,Z6783,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z619 15),Z3816,(R (R (R Z7762 u44 44) u108 108) u122 122),(R u15 Z619 15)⟩,⟨Z1428,(R Z5280 u102 102),Z1428,Z1428⟩,⟨Z2171,(R Z6159 u116 116),Z2171,Z2171⟩,⟨(R Z3097 u44 44),Z6901,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3297 127),(R (R Z7123 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u15 Z761 15),(R (R Z4306 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1735,(R Z5484 u87 87),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6522 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z256,Z3519,(R (R Z7273 u44 44) u108 108),Z256⟩,⟨Z985,(R (R Z4874 u72 72) u102 102),Z985,Z985⟩,⟨Z1875,(R Z5812 u102 102),Z1875,Z1875⟩,⟨(R u49 Z2596 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3694,Z7648,(R u90 Z502 90)⟩,⟨(R u90 Z1331 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2048,Z6054,Z2048,Z2048⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),Z6829,(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨Z669,Z3864,(R (R Z7803 u44 44) u108 108),Z669⟩,⟨Z1455,(R (R Z5342 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2236 u108 108),(R (R Z6215 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6943 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z141,Z3341,Z7150,Z141⟩,⟨(R u49 (R u1 Z827 1) 49),Z4672,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R Z2501 u108 108),Z6556,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z3575,(R (R Z7357 u44 44) u108 108),(R u15 Z317 15)⟩,⟨Z1038,(R (R Z4921 u22 22) u86 86),Z1038,Z1038⟩,⟨(R Z1922 u102 102),Z5879,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2669 u56 56),Z6723,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u79 Z545 79),Z3733,(R Z7682 u116 116),(R u79 Z545 79)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2093,(R (R Z6084 u44 44) u108 108),Z2093,Z2093⟩,⟨Z2986,Z6848,Z2986,Z2986⟩⟩,⟨⟨Z697,(R (R Z3910 u22 22) u86 86),(R (R (R Z7836 u44 44) u108 108) u122 122),Z697⟩,⟨Z1503,(R (R Z5363 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨Z3198,(R (R Z6996 u44 44) u108 108),Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R (R Z7011 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z707,(R Z4028 u72 72),(R (R (R Z7846 u44 44) u108 108) u116 116),Z707⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5368 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2344,(R (R Z6331 u44 44) u108 108),Z2344,Z2344⟩⟩,⟨⟨Z158,Z3357,(R Z7157 u122 122),Z158⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1786,Z5698,Z1786,Z1786⟩,⟨(R u49 Z2509 49),Z6570,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3591,(R (R (R Z7391 u44 44) u108 108) u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨Z1069,(R (R Z4939 u22 22) u86 86),Z1069,Z1069⟩,⟨Z1928,(R Z5951 u122 122),Z1928,Z1928⟩,⟨(R u49 Z2701 49),(R Z6728 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3742,Z7697,(R u79 Z557 79)⟩,⟨Z1381,(R Z5161 u102 102),Z1381,Z1381⟩,⟨Z2109,Z6094,Z2109,Z2109⟩,⟨Z3018,(R Z6860 u116 116),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3249 127),Z7049,(R u65 Z30 65)⟩,⟨Z723,(R (R (R Z4255 u22 22) u86 86) u87 87),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2361,Z6450,Z2361,Z2361⟩⟩,⟨⟨(R Z189 u72 72),Z3433,(R (R Z7183 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z937,(R (R (R Z4786 u22 22) u72 72) u86 86),Z937,Z937⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3637,(R (R Z7481 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u24 Z1199 24),Z4989,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z1944,Z5988,Z1944,Z1944⟩,⟨Z2753,Z6752,Z2753,Z2753⟩⟩,⟨⟨Z602,Z3773,(R (R Z7743 u44 44) u108 108),Z602⟩,⟨Z1412,(R (R Z5201 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2144,Z6135,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6888,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3267 63),Z7099,(R u65 Z64 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5408 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2386,(R Z6492 u122 122),Z2386,Z2386⟩⟩,⟨⟨(R u65 Z225 65),Z3488,Z7251,(R u65 Z225 65)⟩,⟨Z974,(R Z4851 u72 72),Z974,Z974⟩,⟨Z1851,(R Z5796 u102 102),Z1851,Z1851⟩,⟨(R u49 Z2547 49),(R Z6663 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3670,(R Z7620 u116 116),(R Z484 u26 26)⟩,⟨Z1274,Z5053,Z1274,Z1274⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6807,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3842,(R (R Z7767 u116 116) u122 122),(R u15 Z634 15)⟩,⟨(R u90 Z1434 90),(R (R (R Z5317 u22 22) u86 86) u87 87),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6175,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6911,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z113,Z3318,(R (R Z7132 u44 44) u108 108),Z113⟩,⟨(R u15 Z766 15),(R Z4368 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1754,Z5604,Z1754,Z1754⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6535,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3543,(R (R Z7283 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z990,(R Z4889 u72 72),Z990,Z990⟩,⟨Z1893,Z5839,Z1893,Z1893⟩,⟨(R u49 Z2610 49),Z6695,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z512,Z3703,(R Z7657 u116 116),Z512⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5101 u87 87),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2055 u56 56),Z6064,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u49 Z2930 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z683,Z3875,(R Z7812 u116 116),Z683⟩,⟨Z1471,(R (R Z5348 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2295,(R Z6223 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3223,(R (R Z7017 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z711,(R (R Z4059 u22 22) u86 86),(R (R Z7850 u116 116) u122 122),Z711⟩,⟨(R u90 Z1533 90),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2349,(R Z6346 u122 122),Z2349,Z2349⟩⟩,⟨⟨Z163,Z3378,(R (R Z7163 u44 44) u108 108),Z163⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4745 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1791,(R Z5708 u102 102),Z1791,Z1791⟩,⟨(R u49 Z2515 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z360,Z3598,Z7437,Z360⟩,⟨(R Z1074 u86 86),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1932,Z5958,Z1932,Z1932⟩,⟨(R u49 Z2713 49),Z6735,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z568,Z3749,(R (R Z7707 u44 44) u108 108),Z568⟩,⟨Z1389,Z5176,Z1389,Z1389⟩,⟨Z2115,Z6102,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3253 127),(R Z7067 u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z731 15),(R (R Z4263 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),(R (R Z5391 u22 22) u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2365,Z6462,Z2365,Z2365⟩⟩,⟨⟨(R Z193 u72 72),Z3443,Z7219,(R Z193 u72 72)⟩,⟨Z951,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z951,Z951⟩,⟨Z1822,(R Z5755 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2534 113),Z6623,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3644,(R (R Z7583 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1235,(R Z5003 u102 102),Z1235,Z1235⟩,⟨Z2001,Z5995,Z2001,Z2001⟩,⟨(R (R Z2776 u22 22) u56 56),Z6757,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z612,Z3797,(R Z7753 u122 122),Z612⟩,⟨(R Z1418 u26 26),(R (R Z5206 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨Z3075,Z6892,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3274 63),(R Z7104 u116 116),(R u65 Z68 65)⟩,⟨(R u79 Z753 79),(R (R Z4285 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2395 u102 102),Z6500,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R Z7256 u122 122),(R u65 Z233 65)⟩,⟨Z978,(R (R Z4859 u72 72) u102 102),Z978,Z978⟩,⟨(R Z1867 u116 116),(R Z5801 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2551 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z492,Z3683,(R (R (R Z7626 u44 44) u108 108) u122 122),Z492⟩,⟨(R u90 Z1317 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2034,Z6030,Z2034,Z2034⟩,⟨(R u127 Z2849 127),(R (R Z6813 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3848,(R (R Z7782 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1438,(R (R (R Z5321 u22 22) u86 86) u87 87),Z1438,Z1438⟩,⟨(R Z2211 u44 44),Z6196,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6916 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3323,(R Z7136 u122 122),(R u65 Z118 65)⟩,⟨(R u79 Z787 79),(R Z4602 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1761 u102 102),Z5636,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2475 u44 44),Z6546,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3553,(R Z7289 u122 122),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1010,(R Z4899 u72 72),Z1010,Z1010⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3710,Z7667,(R u15 Z519 15)⟩,⟨Z1349,Z5126,Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u102 102),Z6071,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2955 113),Z6840,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z689,Z3880,(R (R (R Z7824 u44 44) u108 108) u116 116),Z689⟩,⟨Z1491,(R (R Z5353 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2315,(R (R Z6276 u44 44) u108 108),Z2315,Z2315⟩,⟨Z3184,Z6985,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3227,(R (R Z7027 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z715,Z4164,Z715,Z715⟩,⟨Z1542,(R (R Z5377 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2353,Z6412,Z2353,Z2353⟩⟩,⟨⟨Z175,Z3397,(R Z7167 u116 116),Z175⟩,⟨(R u90 Z904 90),(R Z4757 u72 72),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1799,(R Z5720 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2521 49),Z6587,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3615,(R Z7450 u116 116),(R u24 Z369 24)⟩,⟨(R u24 Z1135 24),(R (R Z4947 u22 22) u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z1936,Z5963,Z1936,Z1936⟩,⟨(R u113 Z2727 113),Z6739,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3760,(R (R Z7723 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨Z2131,Z6111,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3257 127),Z7074,(R u1 Z40 1)⟩,⟨(R u15 Z741 15),(R (R Z4270 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5396 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2369,(R (R Z6473 u44 44) u108 108),Z2369,Z2369⟩⟩,⟨⟨(R u1 Z200 1),Z3455,Z7231,(R u1 Z200 1)⟩,⟨(R Z965 u87 87),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1830,Z5764,Z1830,Z1830⟩,⟨(R u113 Z2538 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3651,(R Z7604 u122 122),(R u65 Z449 65)⟩,⟨(R Z1257 u26 26),(R Z5022 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2007,Z6007,Z2007,Z2007⟩,⟨(R u120 Z2781 120),(R (R Z6774 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3811,(R (R Z7759 u44 44) u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1424 90),Z5246,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2159 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6898 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3294 127),Z7114,Z88⟩,⟨Z758,(R (R Z4298 u22 22) u86 86),Z758,Z758⟩,⟨Z1723,(R Z5462 u87 87),Z1723,Z1723⟩,⟨(R Z2399 u102 102),(R (R Z6514 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z244,Z3501,Z7268,Z244⟩,⟨(R u24 Z982 24),(R (R Z4870 u72 72) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1871,(R Z5807 u102 102),Z1871,Z1871⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R (R Z6679 u44 44) u108 108) u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨Z498,Z3690,Z7644,Z498⟩,⟨(R u90 Z1325 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2041,Z6043,Z2041,Z2041⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6820,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z658 79),Z3860,(R (R (R Z7790 u44 44) u108 108) u122 122),(R u79 Z658 79)⟩,⟨Z1447,(R (R (R Z5326 u22 22) u86 86) u87 87),Z1447,Z1447⟩,⟨Z2230,Z6211,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z6929 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R (R Z7147 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z794 79),(R Z4619 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨(R Z2479 u44 44),(R (R Z6551 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z3561,(R (R Z7338 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4910,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5865,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2656,Z6720,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z539 79),Z3721,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u79 Z539 79)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨Z2087,Z6080,Z2087,Z2087⟩,⟨Z2966,(R Z6845 u116 116),Z2966,Z2966⟩⟩,⟨⟨Z694,Z3884,(R (R Z7833 u44 44) u108 108),Z694⟩,⟨Z1497,(R (R Z5359 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2327,Z6306,Z2327,Z2327⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3239 63),(R Z7031 u116 116),(R u65 Z26 65)⟩,⟨Z719,(R (R Z4191 u22 22) u86 86),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2357,(R (R Z6430 u44 44) u108 108),Z2357,Z2357⟩⟩,⟨⟨Z182,Z3417,(R Z7172 u122 122),Z182⟩,⟨Z922,(R Z4771 u72 72),Z922,Z922⟩,⟨Z1812,Z5730,Z1812,Z1812⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R Z7471 u116 116),(R u1 Z414 1)⟩,⟨Z1155,(R Z4955 u87 87),Z1155,Z1155⟩,⟨Z1940,Z5982,Z1940,Z1940⟩,⟨(R u113 Z2738 113),Z6746,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3764,(R Z7727 u116 116),(R Z591 u44 44)⟩,⟨Z1402,(R (R Z5197 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z6880 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3261 127),Z7078,(R u1 Z44 1)⟩,⟨(R u79 Z745 79),(R (R Z4274 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R (R Z5402 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2378,Z6478,Z2378,Z2378⟩⟩,⟨⟨(R u1 Z211 1),Z3462,Z7239,(R u1 Z211 1)⟩,⟨Z970,(R Z4827 u72 72),Z970,Z970⟩,⟨(R Z1840 u44 44),(R Z5791 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2543 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z463,Z3663,Z7612,Z463⟩,⟨(R u90 Z1264 90),Z5031,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2016,(R (R Z6012 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u63 Z2823 63),Z6785,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z620 15),Z3817,(R Z7763 u116 116),(R u15 Z620 15)⟩,⟨Z1429,(R Z5281 u102 102),Z1429,Z1429⟩,⟨Z2180,Z6162,Z2180,Z2180⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6906,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 (R u120 Z3298 120) 127),(R Z7125 u116 116),(R u1 Z100 1)⟩,⟨(R u15 Z762 15),(R (R Z4307 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6526,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z262,Z3521,(R Z7275 u116 116),Z262⟩,⟨Z986,(R Z4877 u72 72),Z986,Z986⟩,⟨Z1879,(R Z5813 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2597 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z503,Z3696,(R Z7649 u116 116),Z503⟩,⟨(R u90 Z1335 90),(R (R Z5084 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2051 u56 56),Z6056,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2912,Z6830,Z2912,Z2912⟩⟩,⟨⟨Z671,Z3866,(R (R Z7808 u44 44) u108 108),Z671⟩,⟨Z1464,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1464,Z1464⟩,⟨(R Z2237 u108 108),(R (R Z6216 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z146,Z3342,(R Z7151 u122 122),Z146⟩,⟨(R u49 (R u1 Z830 1) 49),Z4678,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1774,(R Z5663 u102 102),Z1774,Z1774⟩,⟨(R Z2502 u108 108),(R Z6558 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3578,(R Z7359 u116 116),(R u15 Z318 15)⟩,⟨(R Z1044 u22 22),Z4924,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1923,Z5886,Z1923,Z1923⟩,⟨(R Z2670 u56 56),Z6724,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u79 Z550 79),Z3735,Z7683,(R u79 Z550 79)⟩,⟨Z1370,(R Z5148 u102 102),Z1370,Z1370⟩,⟨Z2096,Z6087,Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R (R Z6851 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z702,(R (R (R Z3985 u22 22) u72 72) u86 86),(R Z7839 u122 122),Z702⟩,⟨Z1504,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨Z2338,Z6314,Z2338,Z2338⟩,⟨Z3199,Z6997,Z3199,Z3199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37181 ok37181)
