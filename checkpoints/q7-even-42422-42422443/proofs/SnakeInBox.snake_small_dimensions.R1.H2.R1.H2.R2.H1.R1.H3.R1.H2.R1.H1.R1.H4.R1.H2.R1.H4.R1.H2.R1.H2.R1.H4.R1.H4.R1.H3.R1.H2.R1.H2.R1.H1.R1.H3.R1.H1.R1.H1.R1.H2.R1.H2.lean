import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 7084333436405832597532) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101206735) (lf 891787499385962504) (lf 15101206735) (lf 15101206735)) (node (lf 13577380161132323209296) (lf 8117540251321749930004) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1138699) (lf 878294296783290396) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 8265069178910537269288) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 16375513183) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1099005860212703268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5704425491) (lf 1080971125435793466) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897448) (lf 102266258800686) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471084095537232) (lf 909801896485879816) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 114362363281476) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 6862945479326081286160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125357547602052) (lf 117661569302606) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 882806686598234124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 9002902921859335503928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 138548935098396) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 118753631862796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 828755793682972708) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997285959254020) (lf 878304193193394216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 6862972516317008347180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 990900776048754758) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 8560118003799113007142) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (node (lf 12953542829) (lf 927837188803641390) (lf 12953542829) (lf 12953542829)) (node (lf 876647) (lf 114358336749576) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 120959835799626) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 8855211853688846254096) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 138552827412566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 891794094777729044) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 9003056044246666379320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 107762072748165) (lf 3506545) (lf 107762072748165) (lf 107762072748165)) (node (lf 1044936279962468488) (lf 9297933724652820332584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734814781461) (lf 105015708942372) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 891810587452260388) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 1008900885470511148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 1044950569250971730) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 118758665027626) (lf 16980549853) (lf 16980549853))) (node (node (lf 14564139169) (lf 117653516222499) (lf 14564139169) (lf 14564139169)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 9002956938666584981512) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 14496399448) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 117657408552976) (lf 1318945) (lf 1318945)) (node (lf 14765654218) (lf 8043744299713359953998) (lf 14765654218) (lf 14765654218)) (node (lf 1126030764498567338) (lf 108861583835156) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293515) (lf 1098986069003436100) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 8855274917277769089064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426780905495) (lf 13154115652) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 107759387836452) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 878304194132918326) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8855364991469339918380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 909801896485683208) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 120958225186866) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 113262583201856) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044926379994693644) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861))) (node (node (lf 15101075617) (lf 1008885489422041104) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 1080987063925211232) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 7674674278363839266836) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 8560280160873489334360) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9297942725255005323292) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595473) (lf 990866691188293640) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663541480) (lf 9003001981259928535060) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 92367030485032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769429) (lf 1044936275599810616) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615707) (lf 107763280150566) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 107215269298240) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 9297996778346138517550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106390194929471083827036192) (lf 1044909887320260616) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050817) (lf 127556503011396) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345243) (lf 8264898028930557345808) (lf 14832345243) (lf 14832345243)) (node (lf 12027736546106338197510) (lf 13825409102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 107759387836428) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 7748569360841078079544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 85769960718364) (lf 57728185999397) (lf 57728185999397)) (node (lf 981902380672499858) (lf 9932890132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 12348489764) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 107213658685480) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 8264925065921484406828) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855771) (lf 945866978798223434) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 9002893904764476096550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14563860629) (lf 983107) (lf 14563860629) (lf 14563860629)) (node (lf 16980074669) (lf 9298167915131978907694) (lf 16980074669) (lf 16980074669)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 118761215164496) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 783705505637187600) (lf 1319063) (lf 1319063)) (node (lf 13893197963) (lf 138553095848026) (lf 13893197963) (lf 13893197963)) (node (lf 131957033566376) (lf 1044916484390027284) (lf 131957033566376) (lf 131957033566376)) (node (lf 3260741) (lf 9002902928456405270596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 100066832859176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076821) (lf 114355585286180) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443654372) (lf 97863783039012) (lf 16443654372) (lf 16443654372))) (node (node (lf 10035172900632860393480) (lf 1135014320024813612) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 8855301941074556616748) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1044953867785855064) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 134151828045866) (lf 1056863) (lf 1056863))) (node (node (lf 972878685320429716) (lf 131948912214051) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581247) (lf 8855401025763917086774) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 9932275724) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 134155183489116) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 9664659472) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 9298140911126400680014) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 118757188632596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457359) (lf 9002956972751445442630) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541129293829) (lf 3408255) (lf 22541129293829) (lf 22541129293829)) (node (lf 24741897609229) (lf 8043645199630836695080) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 13960208464) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 1044949469739221028) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10134659219) (lf 963877534855512118) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1080958476085788716) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520860) (lf 81372987424776) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 107764488110136) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 131954482544752) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 123158187999296) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 12348489740) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 8117540267814424346674) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 12818677855) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 8560117993903508357140) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 1098997064119713880) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 8265006121918684200988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 132506252353681) (lf 81370235961356) (lf 132506252353681) (lf 132506252353681)) (node (lf 140753663492304) (lf 801731996492808228) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 3691405331) (lf 8265123222106065813544) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248956297300) (lf 909834883244310596) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8255135803) (lf 120957419880486) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175943) (lf 13826023502) (lf 3691175943) (lf 3691175943)) (node (lf 16845856947) (lf 864786794020339758) (lf 16845856947) (lf 16845856947)) (node (lf 123709622460577) (lf 6789149491433807593480) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157563658807279808) (lf 114362497499206) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14832345237) (lf 6715389541134645952528) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575865442498) (lf 15033172052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044900) (lf 990910671452045324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 9002956965054864048184) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 7084324435803647606824) (lf 101716168335497) (lf 101716168335497)) (node (lf 51133264076883) (lf 936830092729516052) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 13959299108) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 1135014319756378152) (lf 9731956871) (lf 9731956871)) (node (lf 3825508373) (lf 100067101294636) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675162) (lf 111057922941002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 8560262118987189125158) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805747849) (lf 16913031292) (lf 10805747849) (lf 10805747849)) (node (lf 16980123805) (lf 105565330604086) (lf 16980123805) (lf 16980123805)) (node (lf 1876131) (lf 9002812823478508863496) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 134154378182736) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 100065222246416) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 16107110512) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 7231871355800711905300) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 7969939303522319876164) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 819747499211669544) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 127556167467044) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 972878680487821348) (lf 8121147495) (lf 8121147495))) (node (node (lf 114908697059465) (lf 11677491246) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861148) (lf 1098999263142838335) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007679) (lf 891806191956049962) (lf 1007679) (lf 1007679))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 864793391090106426) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 101158828146700) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 7231952437086679138354) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 981863889644453904) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 981902372551442516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 134150351650836) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211601) (lf 9002956974950468698186) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188972292462395396) (lf 117660831105059) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417386) (lf 113260972589096) (lf 1417386) (lf 1417386)) (node (lf 119311441649815) (lf 14967046232) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 115455969345572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 9298140892434703007788) (lf 4362543145) (lf 4362543145)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 115461069619256) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 6420169578360718196752) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1008911876090396736) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 13959299084) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 9003001997752602951730) (lf 3506479) (lf 3506479))) (node (node (lf 3020234789) (lf 7895963154052764991516) (lf 3020234789) (lf 3020234789)) (node (lf 62128917192783) (lf 105012487553032) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 7969876226739257507860) (lf 16040714415) (lf 16040714415)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 119857237147676) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 105015708942348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 1044926379994693668) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740957921293) (lf 107212853674012) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 9298167911833444024360) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 990899676537126980) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 9002812839971183280166) (lf 16980598971) (lf 16980598971))) (node (node (lf 1499287) (lf 14362894422) (lf 1499287) (lf 1499287)) (node (lf 102816351084699) (lf 119858445107246) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 97865662087176) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227907) (lf 13288439878) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 7600833256674315042832) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 119861129461846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 747678904554389524) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 9002983986652628320312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 7895981175048344272936) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995625029) (lf 1044916484390510612) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 15570108452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 13087637548) (lf 13892706443) (lf 13892706443)) (node (lf 1387172460663029796) (lf 819749698234925100) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 53332555817045) (lf 114356457824336) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599005) (lf 97867943788586) (lf 16980599005) (lf 16980599005))) (node (node (lf 14563844233) (lf 1008919579315667022) (lf 14563844233) (lf 14563844233)) (node (lf 138551351525532) (lf 113261912113206) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892515) (lf 7748515291257270468616) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 14093746258) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 8265006115321614434320) (lf 1564823) (lf 1564823)) (node (lf 14832722117) (lf 981897974504915022) (lf 14832722117) (lf 14832722117)) (node (lf 16040943787) (lf 93468420816916) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 9002983993249698086980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 837761895305265192) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762974726248130400632852) (lf 12819185706) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 1098979471933243428) (lf 16577880279) (lf 16577880279))) (node (node (lf 114358941237384) (lf 963877534318641198) (lf 114358941237384) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 11543707692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 9126903816) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 111062620389426) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320480) (lf 131953878499386) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 127550328438796) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 828760195219259442) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 8265105194513416765456) (lf 1581217) (lf 1581217)) (node (lf 114912858300559) (lf 981902374564741206) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 7969795161945964691476) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 8560280156475442823248) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9731907717) (lf 927848735286345744) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 123156577386536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 15570821224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 118754504278052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 107214866645050) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 7084369475098456277038) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 801715503818375176) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 12348915768) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 8264843985735028801552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 981890279936835648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 884748) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 7969876246530466807864) (lf 3391797) (lf 3391797))) (node (node (lf 30239724216359) (lf 756690507358601244) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890756686) (lf 12818907144) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 9002947938064399990804) (lf 62129856946257) (lf 62129856946257)) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 95667980976156) (lf 96218610196615) (lf 96218610196615)) (node (lf 16174948559) (lf 909801897895477256) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 8560262109091584475156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2885787659) (lf 878296495806578716) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 8855364989270316662824) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 860288695843356722) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 93469628776486) (lf 2056315) (lf 2056315))) (node (node (lf 5704491029) (lf 107214866939962) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 8264979110216524578862) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 936823494652755976) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657838145) (lf 115461874925636) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875768844) (lf 92368640737296) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 972878680487821324) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 7969903268128231079992) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7896134290838605381660) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092909203) (lf 127550328922124) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 891806189405683748) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997286160605188) (lf 11275624488) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8929061901273685835922) (lf 7084333445201925619756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1044943972181205062) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 828753598149492774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 12953542813) (lf 981880384332185646) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 115457848393736) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 13556875338) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 774698308798349328) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 123159932829786) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 936830091722522644) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 1098979471933669432) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 127555698237576) (lf 95668786282536) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158293) (lf 107758515421220) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754148) (lf 936846584397053988) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 7600923344060025405484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 115455969452114) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 120957688315946) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14564139145) (lf 117660831105108) (lf 14564139145) (lf 14564139145)) (node (lf 516155) (lf 12214796342) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8560262102494514708488) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 134154915053656) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 119856431841296) (lf 2214830097) (lf 2214830097)) (node (lf 14765605060) (lf 8265105228598277226574) (lf 14765605060) (lf 14765605060)) (node (lf 68727060930667) (lf 111060607123476) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342667) (lf 9002947965552190685254) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 837761897721184296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151174) (lf 13289119814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 1098986069003108388) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 963864884029325356) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 990866690986311688) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 127555295051826) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 123158389522528) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 12885590080) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 11408850956) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 7969903264829696196658) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 9298240000213807661152) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 7748461254658811691028) (lf 16175194343) (lf 16175194343)) (node (lf 3391829) (lf 990910672525819992) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079633) (lf 1044909887320743944) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 9003056024455457079316) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1134999473396285480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900407449987498068) (lf 1098983324787834936) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615675) (lf 108862791794726) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 981891934036115520) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 105564793733166) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890961617) (lf 74774038741000) (lf 123709890961617) (lf 123709890961617)) (node (lf 17248952545) (lf 13154222148) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813397) (lf 8855193839290336739344) (lf 10805813397) (lf 10805813397)) (node (lf 12027736550504384708614) (lf 138552290541646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 108858899480588) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 9002947957855609290808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 6420241649148895789096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771729391762) (lf 882786897200971796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 13153894436) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 981891932425502760) (lf 3154239499) (lf 3154239499)) (node (lf 3422855189) (lf 783720901215895596) (lf 3422855189) (lf 3422855189)) (node (lf 138003407790235) (lf 972888576562495562) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 7969885243834116915238) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416376969) (lf 1597560) (lf 12416376969) (lf 12416376969)) (node (lf 16980074653) (lf 1080959576134516782) (lf 16980074653) (lf 16980074653)) (node (lf 1925349) (lf 9127690248) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 120960238452816) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 8264925050528321617936) (lf 1319055) (lf 1319055)) (node (lf 15772377291) (lf 131956428636256) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 81371108507668) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002920942854914785348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 90068884532266470469812234) (lf 819747496795750440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610181) (lf 115455096930340) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754148) (lf 882806686598234148) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035389081661512728588) (lf 878301994572759086) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 864785694508711980) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 1098997064119550015) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 7969822195638356869162) (lf 1007735) (lf 1007735))) (node (node (lf 972878684649324680) (lf 131954482479188) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564859) (lf 963870383869182006) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 91262015537164) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 15570141288) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 138548129792016) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 1008919574282502222) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314408036) (lf 120956211920916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 9002983994349209714758) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 8265006128515753967656) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415315) (lf 13959422032) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 114356457701412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094675) (lf 981891933365026870) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 94566053740588) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 6567707497755597504520) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 108863999754296) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 13153894412) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 8560262125584258891826) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 92369446043676) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125265038) (lf 105012487356424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 828743702544842772) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 9003056064037875679324) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 113260167282716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080987069898670224) (lf 6375637004) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255348851) (lf 828753594659684388) (lf 8255348851) (lf 8255348851))) (node (node (lf 909820593553129611) (lf 981891931620196380) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7718002739) (lf 8855419032465845207080) (lf 7718002739) (lf 7718002739)) (node (lf 15101272279) (lf 936856481008582724) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 127554489745446) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 688163) (lf 5838921751) (lf 5838921751)) (node (lf 12550758555) (lf 113261375242286) (lf 12550758555) (lf 12550758555)) (node (lf 141302345441441) (lf 8560036922513145774088) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 118760544075846) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 6862963493724590800912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 16107044948) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 1044953867785797644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 8117540271112959230008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 94569274638376) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933972369477) (lf 945837291984273428) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 14093533220) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 878301994438541356) (lf 11745239183) (lf 11745239183)) (node (lf 7852204069) (lf 7600878308063751618604) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029609626) (lf 945870277333106768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675347548) (lf 8560280133385698639910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416458901) (lf 113262784577614) (lf 12416458901) (lf 12416458901)) (node (lf 16979959965) (lf 864791189650931766) (lf 16979959965) (lf 16979959965)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 118761349382226) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 138554572243056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 7748380189865518874644) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 8117513256112264724548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 7084387486198430908456) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 127550328922148) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 990893079265738788) (lf 8121147479) (lf 8121147479))) (node (node (lf 114909770817673) (lf 13087653934) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 119858310889516) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 127550597431391) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974959) (lf 9002983978956046925866) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669792) (lf 12482936890) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 107756703219724) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7674674294856513683506) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 1008885487811330064) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 1008923970718318676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314358828) (lf 7231925398996240449556) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244369) (lf 9002983996548232970314) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972292932182020) (lf 119859854393379) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1433647) (lf 11274977320) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 14765514844) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 1098993765584617508) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 878307492936286266) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 8855446056262632734764) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 747672307484622856) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 118759604551736) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 7084252365015470014480) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 1080969471202066496) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 14496235532) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 9003056040948131495986) (lf 3522863) (lf 3522863))) (node (node (lf 2751766533) (lf 8043537106642709839900) (lf 2751766533) (lf 2751766533)) (node (lf 53331750412305) (lf 74773166325768) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 123155772080156) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 108858027065356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 91266713174052) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 1135014318951071772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 1080956277599633448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1044942872669577284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 7453313359374526644262) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 14631329882) (lf 1761431) (lf 1761431)) (node (lf 138001260109995) (lf 123156980039726) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005126304) (lf 101164197019656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 134153707094086) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 774698306382430224) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 9932406804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 8560280143281303289912) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237606) (lf 8264916056523206393896) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 81371108990996) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389599349) (lf 884772) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 927848737165393964) (lf 11745222791) (lf 11745222791)) (node (lf 1387172460663029780) (lf 7084387488397454164012) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725987057755) (lf 1098992666072973375) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 101166478721066) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14564139157) (lf 1080977173353726030) (lf 14564139157) (lf 14564139157)) (node (lf 1135012671697289372) (lf 12214501430) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1990891) (lf 9002893888271801679880) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 134154512400466) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 8855301925681393827856) (lf 1564815) (lf 1564815)) (node (lf 14832771269) (lf 1008919572671791182) (lf 14832771269) (lf 14832771269)) (node (lf 16846250187) (lf 97866467393556) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 9003002007648207601732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 7896044225443127574568) (lf 129205167022219) (lf 129205167022219)) (node (lf 102762974726248130400518164) (lf 12819251250) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 945863679390810148) (lf 16577880247) (lf 16577880247))) (node (node (lf 114359947894926) (lf 981891932828155950) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 828737101985054728) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 114361155321906) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 12483231802) (lf 12953526433) (lf 12953526433)) (node (lf 7852564517) (lf 134148203511820) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9002839868166017318962) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 963849493148254224) (lf 1843361) (lf 1843361)) (node (lf 131405666967751) (lf 9298140915524447191126) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 8560090972305744085012) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 8117540285406610391122) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11342520453) (lf 107212048072720) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594819598) (lf 131952670539816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 1564780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 1098997064119549988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7748434236364146507923) (lf 963877535123947578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 828737101985251336) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 134152767569976) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 8855139796094808195088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 8855446067257749012544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 16375513100) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8117450199120411656248) (lf 3424565) (lf 3424565))) (node (node (lf 56628003282983) (lf 94568469331996) (lf 56628003282983) (lf 56628003282983)) (node (lf 1513262256791076880) (lf 9127583752) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926084186217) (lf 7969939277134040809492) (lf 70926084186217) (lf 70926084186217)) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 8264925057125391384604) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448465) (lf 936823495659749384) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314385) (lf 9002983966861419020308) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5033271307) (lf 878301993364799516) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 1008898681950863400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882133) (lf 882803389875388466) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615731) (lf 97867675353126) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046450943836164) (lf 1135014320964337722) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834533905444192282) (lf 8855274920576303972398) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095537184) (lf 972852292208590856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 118760409858116) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361557) (lf 7600815242275805528080) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 123159127523406) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642343) (lf 1044936275599491084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 8560199078488010473528) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 8043708243428550230044) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 81370236092436) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 909820588183601188) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 3825623077) (lf 95669054717996) (lf 3825623077) (lf 3825623077)) (node (lf 138003407855819) (lf 108858899685446) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 9002839861568947552294) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 16107724912) (lf 10134659209) (lf 10134659209)) (node (lf 16980123835) (lf 8855446057362144362542) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 118756383326216) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 134153975529546) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 9297933711458680799248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 128108541542568) (lf 945837291111481364) (lf 128108541542568) (lf 128108541542568)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 7600842277067709333544) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 108858027065380) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 972875381952888868) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9346855575561) (lf 1080971124496269356) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 864785692092792876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 1098993765584617535) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 127554758180906) (lf 1056891) (lf 1056891))) (node (node (lf 828750302433935496) (lf 119859854393428) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 9002983960264349253640) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 127558113624156) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 123154966773776) (lf 4362346525) (lf 4362346525)) (node (lf 14765654212) (lf 963883578008715342) (lf 14765654212) (lf 14765654212)) (node (lf 62129722712109) (lf 114359142055956) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359055) (lf 7969939304621831503942) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 105564391079976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 13557555274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 108858899480612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 927848737836482614) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 981879282807242796) (lf 4362543159) (lf 4362543159)) (node (lf 139103322218653) (lf 74774038544392) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 11946262578) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1135030262339436640) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 117660629778496) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 891806189405683724) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 9002947954557074407474) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 6346436651858344083484) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 1135030259722158176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 7969822183543728963604) (lf 16175194319) (lf 16175194319)) (node (lf 3424597) (lf 9003002018643323879512) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 102265050841116) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206673) (lf 105012488142856) (lf 15101206673) (lf 15101206673)) (node (lf 140753663541456) (lf 765703198936973348) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 8855401018067335692328) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977364) (lf 891820491177246788) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8255332411) (lf 114360350015526) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 12550824107) (lf 864786791604420654) (lf 12550824107) (lf 12550824107)) (node (lf 141302345474265) (lf 1098953083654012936) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952513) (lf 134153572876356) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 756683910288834576) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 14362001492) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 990907372917112844) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 7969939296925250109496) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 6715389554328785485864) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 891794096455729172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 13288128548) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1008913530189774888) (lf 5301985295) (lf 5301985295)) (node (lf 7852154917) (lf 9297942734051098345516) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029675210) (lf 990902975072010314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 891803992932794406) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14563860617) (lf 16912449571) (lf 14563860617) (lf 14563860617)) (node (lf 12953428125) (lf 9298239972726016966702) (lf 12953428125) (lf 12953428125)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 127557308317776) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 783705508053106704) (lf 1564833) (lf 1564833)) (node (lf 14698504331) (lf 15033368672) (lf 14698504331) (lf 14698504331)) (node (lf 7449976939) (lf 1098959680723779604) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 102816082665643) (lf 7896026211044618059816) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972254741) (lf 118753631862820) (lf 48933972254741) (lf 48933972254741)) (node (lf 16913440996) (lf 909828284765110308) (lf 16913440996) (lf 16913440996))) (node (node (lf 10035389081661512728584) (lf 878304193596047406) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 113261241024556) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861204) (lf 1044956066809110620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 9002839863767970807850) (lf 1007727) (lf 1007727))) (node (node (lf 972878685320429704) (lf 13087211604) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564855) (lf 1008906380142968886) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 294924) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 134155988795496) (lf 3473693) (lf 3473693))) (node (node (lf 6510092321) (lf 927820693713305616) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 9298167932724164952142) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144620) (lf 127553281785876) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3539279) (lf 9003002008747719229510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 864783495485456424) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441748119) (lf 14497079384) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122649) (lf 1098992666072973348) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 1135001672419541036) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 7231790284410349322248) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 111063023042616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 138551552344184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 12885884992) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 13288128524) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 9002983983354093436978) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 7600815248872875294748) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 74773166129160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1099005860212736104) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 10469670940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 1564684) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 972868784883023908) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319406406267060242) (lf 8855446054063609479208) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15034163414) (lf 945863680263340100) (lf 15034163414) (lf 15034163414)) (node (lf 16980599019) (lf 11140956198) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 688195) (lf 1237139) (lf 1237139)) (node (lf 16845856939) (lf 11677630510) (lf 16845856939) (lf 16845856939)) (node (lf 9445746397716005191888) (lf 747672312182259720) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195139) (lf 120959567364166) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 7084324422609508073488) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 983124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 1098997064119549964) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 8560262128882793775160) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 7600833269868454576168) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610195) (lf 972858889748545556) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121131123) (lf 14496235556) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892722831) (lf 878304193461829676) (lf 13892722831) (lf 13892722831)) (node (lf 7852204053) (lf 819749695819005996) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956382669815962) (lf 990906273606893648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 1044926380263669798) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14563942549) (lf 963883583041880142) (lf 14563942549) (lf 14563942549)) (node (lf 105565599924380) (lf 8265006136212335362102) (lf 105565599924380) (lf 105565599924380)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 120960372670546) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 14027415749) (lf 16912449656) (lf 14027415749) (lf 14027415749)) (node (lf 7181262891) (lf 8560036929110215540756) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 9002956971651933814852) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 7248535588) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 1044936275599491108) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170760) (lf 927848737299611694) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 123156845821996) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441811996) (lf 666607512983797768) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 101167015591986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320504) (lf 117660227125306) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693637) (lf 108856349065228) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 7969822200036403380274) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 79172890951696) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 131949449314388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 7305712375291212873748) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 9003002010946742485066) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9731907719) (lf 878304191582781456) (lf 9731907719) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 117659019165736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 14764728412) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 990910671452045348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1008900882584829996) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 765686706262540296) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 120958627840056) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 85771570872336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221260487139394) (lf 105561170018368) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257831) (lf 14764703756) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 7674728341350577111096) (lf 3277107) (lf 3277107))) (node (node (lf 88255274378863047984037892) (lf 8264898035527627112476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434513) (lf 860280996443275272) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 9002893894868871446548) (lf 1974385) (lf 1974385)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 131951865233436) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 111057050353676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 1098969576328445988) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652990688889487364) (lf 774711505823563816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 1134999473396580392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 909835982755938374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 7969822193439333613606) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 15033172003) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 11677925422) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397715736690848) (lf 107761266884616) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3285391) (lf 114362765934666) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 8043555114444149587984) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 131955757547606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 801722100888141844) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506497) (lf 9003002001051137835064) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 8855211866882985787432) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 1564708) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 16375513124) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706439) (lf 107213927120940) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460662915092) (lf 102266124582956) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 53332555816989) (lf 972892974609006674) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050869) (lf 107763548586026) (lf 17249050869) (lf 17249050869))) (node (node (lf 12416458889) (lf 113262784872526) (lf 12416458889) (lf 12416458889)) (node (lf 138550948757660) (lf 117659958689846) (lf 138550948757660) (lf 138550948757660)) (node (lf 1925315) (lf 8117477194329896861704) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 120960775323736) (lf 3178773) (lf 3178773))) (node (node (lf 1826959) (lf 113259361976336) (lf 1826959) (lf 1826959)) (node (lf 120960239354052) (lf 1080977167783460942) (lf 120960239354052) (lf 120960239354052)) (node (lf 16846250155) (lf 101165002326036) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 1044942872938086468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 8043618178033072422952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 12819300408) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 972885277557686308) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233928) (lf 1008913530592428078) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 927836086876094508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 882780298318807048) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 115460666966066) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1080983770423492698) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 138550948364346) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 11140382732) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 7969876243231931924530) (lf 3227941) (lf 3227941))) (node (node (lf 12953329809) (lf 8265123208911926280208) (lf 12953329809) (lf 12953329809)) (node (lf 114912858267791) (lf 9298167937122211463254) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 801722104780570644) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 9002984000946279481426) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11342585993) (lf 963877532305375248) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 11275272232) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 884831) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 1044956066809085988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1220629) (lf 981891933633462330) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 8855256906177794457646) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 882780298319003656) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 108864805060676) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 6346436645261274316816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940565910645915652) (lf 1008911877701107776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 828760191729549324) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 9002893914660080746552) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 8264916049926136627228) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271052884099088) (lf 860288693024784392) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 8117513229723985657876) (lf 62129722695761) (lf 62129722695761)) (lf 3539291))))) (node (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 783712105122873372) (lf 100616656707719) (lf 100616656707719)) (node (lf 132506252353743) (lf 945830694914506760) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 8560280123490093989908) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033517067) (lf 878304192388087836) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1080956277062533160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 1044940129259290680) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615723) (lf 101166210285606) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957909034) (lf 837765196256067630) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106390194929471084095471648) (lf 990866690986508296) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 120959433146436) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230805) (lf 8043537100045640073232) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 131955220676686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454243881) (lf 1098979471933243404) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 9002920936257845018680) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 1008892084881096732) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970954113218) (lf 12819005460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 11945787428) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 92369916166184) (lf 3154255887) (lf 3154255887)) (node (lf 3825623061) (lf 783720898799976492) (lf 3825623061) (lf 3825623061)) (node (lf 120410684874907) (lf 936859779543466058) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 7748515307749944885286) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416376981) (lf 983075) (lf 12416376981) (lf 12416376981)) (node (lf 12550774941) (lf 1008901982096457774) (lf 12550774941) (lf 12550774941)) (node (lf 106994141370981130044981282) (lf 120955406614536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 115462680232016) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 95667175669776) (lf 1319067) (lf 1319067)) (node (lf 15772278987) (lf 14630715482) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582760) (lf 972858889278357524) (lf 131957033582760) (lf 131957033582760)) (node (lf 3227973) (lf 8117459212916736180292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 7084369471799921393704) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672078421) (lf 111057050353700) (lf 64327672078421) (lf 64327672078421)) (node (lf 16913441010) (lf 1044932977064558628) (lf 16913441010) (lf 16913441010))) (node (node (lf 44531361882121) (lf 107213927415852) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 8265006130714777223212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 990910671653404760) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 11409391658) (lf 1056887) (lf 1056887))) (node (node (lf 972865490509791368) (lf 123158389325908) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 516143) (lf 100063611879478) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 81366276538380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 14764834908) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 131951059927056) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 9298122896727891165262) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 115458653700116) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408207) (lf 8117513257211776352326) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 864783493069537320) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 13959299135) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393817) (lf 1098987168514752548) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5570453523) (lf 107214598209590) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 1008900880974118956) (lf 3825655849) (lf 3825655849)) (node (lf 16980353181) (lf 666607514057605128) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 134152364916786) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 1135030264486920288) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 119859653066816) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 11945787404) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7969939293626715226162) (lf 3211559) (lf 3211559))) (node (node (lf 352291) (lf 6862945485923151052828) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 1135039055815180400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 8117396136133673811988) (lf 16175194287) (lf 16175194287)) (node (lf 3539285) (lf 1044953868054364248) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 105563585773596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174948497) (lf 74774039224328) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 11140382756) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 107212853379100) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 9298122875837170237480) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297302) (lf 891820484734795844) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255266875) (lf 118758396592166) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691175955) (lf 1135014321366990912) (lf 3691175955) (lf 3691175955)) (node (lf 12550824091) (lf 8265006131814288850990) (lf 12550824091) (lf 12550824091)) (node (lf 141302345441489) (lf 91268592222216) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248821441) (lf 111063962566726) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378013) (lf 9297915697060171284496) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 14630469716) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 1098993765584617484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 8117513249515194957880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 6862963506918730334248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8929206034056095482002) (lf 909808494965243924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 13556596772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1080971124227833896) (lf 9731956875) (lf 9731956875)) (node (lf 7852154901) (lf 7084369473998944649260) (lf 7852154901) (lf 7852154901)) (node (lf 8191345281055680184474) (lf 1044946171204460618) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 9002956955159259398182) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14564139159) (lf 16912449603) (lf 14564139159) (lf 14564139159)) (node (lf 16980123821) (lf 1135002771931463726) (lf 16980123821) (lf 16980123821)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 13959528528) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1269911) (lf 1269911)) (node (lf 15772246155) (lf 138553498501216) (lf 15772246155) (lf 15772246155)) (node (lf 8255283307) (lf 91269397528596) (lf 8255283307) (lf 8255283307)) (node (lf 3162439) (lf 9002947964452679057476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 8264961092519480180776) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610133) (lf 120952655151140) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 936849882931986468) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512712200) (lf 11677319203) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 11543412780) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406669852) (lf 120953527591004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 882798992701292586) (lf 1007711) (lf 1007711))) (node (node (lf 972878685320413320) (lf 138551552344148) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 97859890610188) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 16375513196) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 963849490866536464) (lf 1319069) (lf 1319069)) (node (lf 100948774286038799349235726) (lf 1135020364117508174) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314407980) (lf 9932996628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178833) (lf 9002947967751213940810) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 107213926793251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 9298023796645367906344) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415303) (lf 14496292952) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 972892974139195428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 107214598504502) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 8265123224305089069100) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 7748299118475156291592) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 114361557975096) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 13556596748) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 8560280139982768406578) (lf 3457327) (lf 3457327))) (node (node (lf 1466531) (lf 756690504942682140) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 666607518017028104) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026200147) (lf 778252) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 990883183660941348) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 1080971123422527516) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 1008898683561574440) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 972885278027612228) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 134151559610406) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 1597524) (lf 1237127) (lf 1237127)) (node (lf 16845856923) (lf 117659421818926) (lf 16845856923) (lf 16845856923)) (node (lf 8302034753247350751392) (lf 93467615510536) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 94567664025616) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 16912449620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004648) (lf 1099005860212703244) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 972878681830260792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 774711500521963560) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933972369429) (lf 990873288258060308) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566579) (lf 14764703780) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 7852040213) (lf 8264961094718503436332) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 1044949469739343952) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 9003056034351061729318) (lf 16980599029) (lf 16980599029))) (node (node (lf 12416360585) (lf 981897981551394894) (lf 12416360585) (lf 12416360585)) (node (lf 138551351525548) (lf 864791192066850870) (lf 138551351525548) (lf 138551351525548)) (node (lf 1892547) (lf 828737105475076104) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 127557442535506) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 864770298930003984) (lf 1237135) (lf 1237135)) (node (lf 14832771275) (lf 963883575726997582) (lf 14832771275) (lf 14832771275)) (node (lf 16040943819) (lf 9002758786880050085908) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 8117540277710028996676) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 129204227498123) (lf 7600896320263237877800) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135043605) (lf 12819152934) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 101162317971492) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233928) (lf 107214061338670) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418967) (lf 131952938975276) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305051) (lf 74769206706184) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 117660831383638) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 123157785346106) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 118753161674764) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8560118010396182773810) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 1134986279256752144) (lf 1319057) (lf 1319057)) (node (lf 131405666967755) (lf 8265123247394833252438) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 7674647256766074994708) (lf 7584211051) (lf 7584211051)) (node (lf 3293521) (lf 9002956978249003581520) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11342520455) (lf 13087408144) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567594852390) (lf 119858042454056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571270) (lf 15570108479) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 1044953867785797668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161240211) (lf 927848738104918074) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 9298167914032467279916) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 9127100424) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 127555697705016) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 702640712344371216) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 963875881427320896) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 15570108428) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 7748515317645549535288) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 9127321608) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 9002902902068126203924) (lf 62129856946281) (lf 62129856946281)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 10469965852) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 115455096930316) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 11408850980) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997286160605194) (lf 878296496611885096) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089971177395601554) (lf 6715398563727063498796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 936857580520210502) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 8117396146029278461990) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 138550143057966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 111059801817096) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 118760812511306) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 8264916043329066860560) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 14362280022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582820) (lf 882786895388770324) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522881) (lf 1044936275868319800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 774711502937882664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 778276) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 882803388063301668) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892968591) (lf 981891932693938220) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 837764094328520748) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 114360618450986) (lf 17249050845) (lf 17249050845))) (node (node (lf 14563942537) (lf 1135020368882270286) (lf 14563942537) (lf 14563942537)) (node (lf 138551351410844) (lf 123157516910646) (lf 138551351410844) (lf 138551351410844)) (node (lf 1925283) (lf 7969939270536971042824) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 127557845188696) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627507527822) (lf 9664364560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13960298692) (lf 113257751412814) (lf 13960298692) (lf 13960298692)) (node (lf 15772246187) (lf 107762072190996) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 9003056050843736145988) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 8264979106917989695528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48934106587207) (lf 13154902084) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 1044942872669356068) (lf 16577781943) (lf 16577781943))) (node (node (lf 114359947894920) (lf 1080971124630487086) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653869361651826838) (lf 8265069181109560524844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 891787497707765768) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 118759201898546) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 1135026965952036954) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 8265123232001670463546) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 828753594659684364) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 9002893911361545863218) (lf 3260709) (lf 3260709))) (node (node (lf 15100813457) (lf 9298140877041540218896) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967695) (lf 1008926171352268890) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 7231952420594004721684) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 9003002015344788996178) (lf 3277139) (lf 3277139)))) (node (node (node (lf 756683911430455428) (lf 981891930814890000) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 127550597431332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946329107) (lf 1008913531397734458) (lf 1946329107) (lf 1946329107)) (node (lf 12953526441) (lf 819750797746552878) (lf 12953526441) (lf 12953526441)) (node (lf 53332555800657) (lf 891787497707962376) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969249) (lf 111063828348996) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 6715371526736136437776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543813) (lf 13825114190) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 972875381952888844) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 8560181064089500958776) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120682653817520134) (lf 9297933718055750565916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890756624) (lf 882810539452432392) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13577380161132323242064) (lf 9002956945263654748180) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p33884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11da23cc4f908f1146627a85189d8f179476344b589ee12d2258c4f7096112be27b84ae896713dc259451789ea145a28ac4f50a29146e27a851aa1b70dc486d50c583da43122a2c54521c940de27c9036a0db07bc8365043869a410a2e7c1eb0b9d44862af864481bb037488fc0590425447672584571cb103260e18099019206740bc4289841e08542bc8288a23738f43558e36a23306140df5117806e0dea88ac5350c891da642887688fdf20543f7478190a21e026dbc5e70c1121263d588489b6336c46db511380b2443c10951118dda0a0c0df510f817602dc011437b86c60dea753c4ed0e0614126d9cdb3086a113c2258dee9b6736cc221843f1be136ce6fd84571f6110ae1b8842a9b6336c46d984571d4d36c6221843f1b6144361a780b32055442e0e2815302f944262218fb2a20f05a405781bea20b1bec27890ff082a1fd43fb886710ba202c3f590a7032e1192881c6fb0912131c8779101838e205c0be87518f421d42874c1cd21d143fe0ac8691082a126a284c4ed0a110e0601e8380a1fb13e427a8494a1f715d42d250f98bc617842a350f7869a046416c50f5838e131c879c4ed0df6429c33b90f1901e213e428884ea1df13b40e384c70a0943b62ba85a09d5f38247dd84411fbd3aa636c86e10d8510ae316842a9b6f36dc75784411d5143ae7868dd108823cea215c0f9085543a627687030a0a41d41ac50e786de16fc2a350e58a6e006c10a50e3834e06bc0a250e181de10b286fd0d921bb015410a50db89ee13e421350d98afa15e437650d7839e051286ac37101de10aa837c70520dd434e1b8842aa1a315a40248597219f01c4866c8270e53202439450cb83ae05327d7c11905bd3eae1b6857307293ea67d48fab07923eba864c1eb0aea0842863c0a704f543162df809104c5430e378863b0d5d0a2e1a7828aa183153c2cb50bf850e42f62f785eb0a8d0dde1b183768497079c041824a8ed709b43b5435f8e1e0d7a85dc54f06f50f5e1d983d7078942e62d981e70106147412590170e5942de68d80c71ad142d608d847aa167069c0d78146a163079c043824a86fb15541be476b8aaa16cc1b181e7010600cc125876b06f91eae40487aaa15f069c0d7814c8e8b20243a250ad83de045c07882150a6a0a7a855c6c10c8d1d1e3c987468d4714cc29a86a2a00315fc80050a9820605f2853c4890a0942962ee8347014e09e2851c0b301b542862ee85c90bfd427e37b8356a13b13b437f83f70a0d426e1b1855506f11476041882e81bf1c3c28e40d981be06ac06c451d89ea078428e40d783ae02d406b414f9c560874744414b829606a40a742c5868a0b1284cc02d06f201b484bc7250f493fbe1a08feea12b00b41bc509386da016c05f8398a12313e4804802302b606fa847c7950edb219c3b6508d9b3608746d7508b901a422642e874aa10f0764842c11b0299406680c87c4a1071a543498546a10338c4746821d1a4141fe2db85f2842707ac109500183d6400283ec34906bd41ee2af85a0a0f3055424e43e989f602fc1f4507789da07347f7850720eb1e74409c815102541ce08c81d905f60532838c69102b20c2234fc34b0d3e41be2f086eca0db18b407c829ea0d702cc0ee80d4a0d31874324504f8a4e413c2e850678ada013c1c5506583ea01bc831c75b0e4b215c39250618bce183282fc04900e1417634c86eca0b71c143615059a0821d7282bc22b03e920be01380c701391c6e38d882f0b99415638987a2a0a714bc2948394a0a3149c827c82b10aa2062826c5fd209716c42e6474383b2052238ec7a90e3a1d0c0825049862606fa823c3790ba241163d39041909620ba3b5d0410ed5410e330812305b91ee63dc904190aa1e8a81fc7b910aa1d6281ec131024a06fa81dc559006e115c1be50398c561a8415050378cc2048c23d5035906e1d0a819c7b910aa1cb2818c403205f1794306502d835606a414586e505bd40ae2f3828aa0531a5c25845d389ea14722e7c57504660b3c02e82148a3f174c28f85cea04f04cc308c127037d182e30586db0c2140962d885d0a047151c2f9861f0dd903ae290859481d303ac07481be87d317c41f45021869e0a2280fc4fb0be20fb27fcc1ef1ff1407627d83e88f6f20243db501b8daa1804432901990ce20e23d7c8550f711c4e38987ae90471ebc42a88229c4b16cc2d88e24a02f21543b547b18f621eea412c11b037d1f7e38e87de8e2f1c5c41245238b2e148c32047758e3a1dd23d8c7170f6140562e890138f72215441547c18de618023b3c8570ecd0a161a782848e3f1c7c3e0476590aa1d92808c36b0701403e2b58596a01b03bc085500b90221cde41f8736a01304740908022a00f045c08a8022a00b1a5c0b084b0a007029c066500180c20852763c4f708060e941f4435986820d62326c0ed053d032604c80c88c8f1934296864694a33b1c17982e505e22942763cec7166e0b9c5364ec785d20bd45234d639ac609bc7634fff9a9a38ec1368e1e9ffb09bc6bd4ffb93aa274c24389ce9ff303b4311829e9fef073c08c814c8dbb1b7436d836d06de0fb27fac45108723e420fac1e303e90a660f585350532085a7f9c05900ba06fa7f8c2fd0232052a6a3c433088a37f266acff119aa009c0158d4699ab3fc4673803119a93fc6014802f006a335a7f7c1cd06ad) (ReplayFast.packedGroup 6 0x477e37b8358a3bb029c06551db89921bd428351d98e16146a8ebc5632021209627c8824a3ab1c2c88951d38dee47461ac86b1239f211c3cb51cd8212041c01151cb848e0c2a8e4c493210945368a685fea38f443c810512f8dfe44bc84e514f8e0e13848a745eb850a0a2c2f58262a38b1d8c3d651c3836e05128e0c1db0a31461e3829186a37f02b41e951bd8ba201c43958834a37713248af51b9838a13248d651b78e1a46728dac6a1096946760ec919ca2bf071c1fb8099213a457c408819d0e6e032a8d9c07d01b146c603e91af83ae03528d6c3f722b146ae08c82dca3531c3c0f0919ca34f0d648b280caa34b093481051a3a2a217fa8d0c16b0965467e1d983bea33b0bfc83e48638ea2218a8cdc1590d220c2a8ccc17f0e9a032a8cbc26504e146560d581b7028d464e0eb80daa3230154109518fa0aa0e228c6c26b1d05461e2059186a31715d41095189a2ca0d628c3c4e1230b076c28d518383aa139428d518189c2146a889c1d5222545fe0b084b2a2fb176c1e8517b82aa130c8bcc689093945de1d284b2a2eb41642e8515f838e457a049c3a9012545ce1d283e8a2e302d406d516f828641f28b6c16b0d4212ca8b5c6e508f945a60e291678e020d628b2c7390f39458e0599020a2c31c0c1ac515fa13a422c0bf515d816645028acc70322b20d628adc14b02320c028acd0750a0d455e0549128a2ab157c2d25153907a18028a8c79f1085453e0ef840d0a3545368a18508a297014c03f514982aa1a2420a849aa28f176c30051458a0e450e4098840a283179c810513f8be2408289ec5df04f544ee2b085730b4944e622b8ce8a26f36cc875474d8e6e1d3289ac7df0f5144ce344849aa26306dc0a6512f8d6244b6423880ca2574274894d00b0199449e1128e3886bf0d241af511389c6146a888cef91d763ba43b58d68a20f2074405510583a641f2029c05100a606fa87fc1d920f943d62f28606a1e702a406650df9c56156471e50c7887e36fa85fccd91a5609b468b50bb9aee3d2c1368ec4a17320f42ff50ad8bce0a1a853c0f90c5a0a82850cd2b0aaa347284fc00b002e042a84cc34f22210f5e1b783d6a08f0d8c82345238a9a148a144c1eb051142563299104a0f312248794faf869a3eba83bc34f217d41be0f590dea05b0d8c84c500383d6444a436c48921e921ae37d90a690d31bcc8504867868241da432c4f7220d217627790fe90b709b485c4857805a42ea42ac69520dd21461a390c690970464856483f8682427a1bec36306f920561b190948a3b09b428e48098e1a18323fdc4ef20f109e60d6902c84930d1c13c41e783ce09223d0c1c92005141e2768506870b0d941c2438b86ca0e2a163c345058d07fe0f281fe84f70d1c13d4275868e09d21d0c36707410b0e1a282c2860f0d0c1834277868e09da14ac1e905290d5e1a0835686ab0d041aa435386820d4a1bcc36306f10dd61b1837488370da420d438786ca0e1a1c4c365071110661b48418893b13bc24e43d189e60f423a9c7a10ea51e7e3d0879e8f231e843c847878f421e1a3b9c7a10ee51cee3d0873a834b20540d2474f902a1d3a3e5c8150f951e4e40a87fa8e73205439c40098f2600223b1c7930ec51cce3c987328e571e4c3954805901220123ebc8090fad1cc640487308fc320243f0483d907e20f23e4c83f0f911dbe41f876e8fcb21443f2477b90a21dea3f6c8510fd9211e42e885a8fef21743fb47e390ba1f8a3c5c85d0f151de642e8778903b219c40e472190ce1c823fac8670fe91fa643387e88f8b219c3e2478990ce1e223bec8670ef920de41b8846900720dc40147f3906e1fca400c84b10011f4e42587d28f7b212c3de472f90961cba3f8c8570fe11f4642b87d09033215440c47db90aa1f6a36ac86d0da9208643486d4903f21ac36a481d90ca1b52293c81d0a4d206e40d85269033206429347579042149a3aac81f0a4d06963aa81a48ea71d5c0d247218ea60692004c72100111c6638c80088e2b1c54004474b838e13b4283880d10ba1d2c0a9817d10b61a2c357880b10ce1e241578308a24b0ecc1ea83c4860b0d0c182430986860c22185c3430615126e277849a88c713c4231446589e21192233c4f108cd0f3e27983ce87a713cc1e9439f86ce0e7a1d1c36707450e761b3839c883b0da420e450589da1412280c4ed0a01140e27685029a8f11346a34ea7839a3a9a1c0c36b070140a627b902886bf07841af50dd83d6437285ac4f92169439e0f690e6a1c30dc4870509d839642727f7c7031fdd42c62da90b0a2470774851503b86c640ea829c05720a540e60f79038a0e30d0c838506786ca419a815c34f205543962b09010a00b137c8024287869e0a1a1f6c4fb07d909760f6825c84c307b4130425f83da097a256c4f709590ece1b783b28c9b07bc32643e789f60f9a1f2c4fb07c90fae27d83ea85b70d3416d42df869a0b7a170c34d05c1109e1b88426863f0d2c18f421583d60852108c1eb0421085e0f5821684c707b4131429b83de0a6a14fc1ef053d10be1b8842e88530dc4214420f83d6083a1cbc36d072d11fe27c847e88fb13e423e447b89f211ea16cc34d05b10b761a682dc854707bc151429d83de0a72150c1ef054109960f6826487330db41cc439586da0e521c8c36d07210e4e1b68392885b0dc4216447789f2)) (q (ReplayFast.packedGroup 6 0x3036042849907452fd682c85cc97d7315c9878bf517d6318a5facc79187a315c10c822b26352fae63c8c7b18b22fac61e855103ea1d643b0875d0eb61ebc39890410e2e306463d8c5917ea2fac61e8c790aa2305463483b5077631946068c72983315a42fe8594981b40942d8927497ff43342ca4bf598b22fac61e8c790aa2315c9878bf5045607d43b087290f564ca482f8c8c97eb2fac61e8c790aa2315c1a5834d069e4cc40fa8c0d043208a4107821125a6306400a853317fe09941bc8bf50f5a1e9c2d980830e66410496e533197d630f463c85510ec21eac1bc8c5ea6374b4c5fc4c0d987a31e42a88c5703ea08649698c0c98b3316461e4beb98ae30f401c8025069a0d3c5f58055042e14a48088c5e97d730f4015803117d530665f5931b18314cbe04283a0a65330f4015837898f34ca463c47b18f620e8262ccc5704ce4c2c62c826918294cb631090d2a65706e40d6814ca6530d3462b834f0aea085c00590e518be315c1a6834f219208d45fc8c3d0aba0d3462b834f219208d49948575042e010c10c9310a65300e40168bf0a64f07d43b087ab06f14c963db8754a6170d2c1a6834f04be4c2c12e45938e2e164a991c0ed05454c861758b46a63f14ec322531d8c42435298dc23125a54c660249311a6220de298bc34d06920c0298ac2ad18b54c4e2df809104c94c463d6872b00e11ed63ef87b4a0c7418c0fa47e18fc21d82987c34d069e4c362bf8061042d4c2e2998015042d49d6042927501414c263ac87610eba1ebc3989041074202741fa85cca60f480c0be52fd810a4bf21c2c56907094c16234930380ae0e5a980c0870b6a0e8a97fc08501414bf63b0873101414bee3108642a5f300fc87252efa5de027297bc1b9035a051297ac62305394bce8f980a0a5e3020c05052ef8e5e1d72976c03f23ad4bae0dc81ad028d4ba6310920ea5cf15a4024838aa5cb11a486a52e388d24b862b98396a5bf186c073841aa5bb0d2c1a485d101421a940b78338a5b700fc80852d98ac60e0296bc56107014b5631090e0a5a70d341a792d180aa083a967c5dd0bfd4b361a1868b10394b2e0898657051e0b94162883f0efa1e52964c701234f07248d352c7a58e4b245c283f513894b261fb83f113794b1e4e38b8707e62eaa8e2c03906ea47140fa52c58a6a0e5421152c383da07ac1434423884611fa8f6c62b23d94b0634586b0a57f37847c582b71c9d4896011910f24494af638581df0822146a95dd021051609441028546a573076c08d85190db211f295bc1df08221c2c2e952b5835e12d28f7c0ad23dd4ace08d8146a5631b643728608a55f12ec34486f5038e49048ed52ad81160efa955c047005a01c484bd09706ed4aa60b586a10961490e37a9242a54f02bc0588022a54b05740ad91f980f247e2951c1db23031c1c8c05165a2ca0d5a950c1530d160c22917c1e1245d4a7e32f82e0a53b1bd425d8506a537075428c520183960fcc90052998cae044c1635297864617aa94ac78b10411d5e3b18756a52713245455291844e38e2947c55d06f54a3671d82291e954a2e68d8ef7045638a2944c3f114394a1e32a82c6a50b35dc1378e38a50735a41378e28a5034a047cf86731fd94a0633786751f4541e631c9078a28f163c8a3527f9c6a3d041378d72a4fb172435a527b824611fa93cce3d1ffa3d3a93bc6530cf503ce07b80f3037d49d626183a2a4e70d2c0af81bea4e327245d883f5171149be0b083ab096549b62f880bf07d549ae4e4926b176121262ac837910921902049c15d0172024a91ac113246949ae1fb8baca4d3167c11f526786161e2c3cb5161839a4582932cbad13920fcc5c452638c461922930c1c9214a1c043b6879506ad16a60aa84c12151169e2d385290b51497e1d983c2a4bb02a40e183f324b7476c805d00b0195082e05d820b0515493e92781650535496602381fea46f17c491b524fa0da493c14e52578b7a098a92ac63f1e9d494e34486b0a4a30ab46964f71897e3dc2927c62b096140e6370903905b91f263e48810a49b0b6432d82a0a4970a3c838523f822648fa924c0ed0535491e091847ca48b046c23e52438a0a490689686aea47f13c41a18657051e0b1491ec7870da948ee887828aa4730dc41b784aea46f02fc14552358cae0b121d6c3ad246705a4259522d874a48b2918c165037d48be387851aa45b1b5c36d922b896648a60d8901ca44f0be483e921f8db21b6c90f512f90c605fa85cc5c907ee1bd484e912f10221b3485c474b89921d2a912c24f2041488e0aa849aa44306c4259521d84020a1c14286e52439487e100828b243b06dc16f521b8afe01841cb513f817e44fa90cc09d242f1ccc3d650d18b8e434290ac7170f49484e2af9010a42300ec0298022a41f157c32451778d2e45da906d08902fd45660e69158a41702bc06d52098a5614ec32451a184c209742df91a0a40f1fdc406520586b205fc901c74f0f39480605480caa3071c1c8c151ff8e1641828fec70520c147ee0ad815d004547e603a80228f8f1fdc3e351f78ac619228f3c5dd014e1f343e2873b0ee620e48f351f58bba029c40588110eda1cdc41e91e7a14a479c06551f38e6620d28f8c6590dd947be2ef83d0a3db189c37651eba0220f0a8f4c5df0491479e13685fea3cb165c8f1c7170eb547863ce88130a11) (q (ReplayFast.packedGroup 6 0x85212cc259066d36867338da1055e3902a38d0a705c151be26d86c2a8db05ac18f546b80c2084aa24c05d289151a636d919ca8cf33ac686546586ae31e433f54638c764d7c28454618caa4d82a1ec1b1287a0a12a2fc16b02c20cf2a2ec05f08e20e5aa2dc30f054151661479402a86f1b8c36d9436a8af1bc431d867aa8ab173c0df54538c764052a28d43915720b945654e11855e3842a27c2370b4d513617f85a6a89741141be5449859e0852a23c02d208d51160a1812b08f947860e691e0a887124c92254418f461c4c1c5543f805233f2a1ec313011a17aaa1dc31304c550e617482f3155d50de27086c2a86b06dc06a51e18e0647847f7538b83ba41f27f4c6711fd14d76348910681474e2c284409f84024d72000c0a30002027aa19c0571f552b861f98ae0a86343c4284542f81660a12a16c27f0be550ae0d381b101a901ce01687ad0e5601caa14c0570729509e2f893f2a84b48541bc542387b64fcaa10c5b1208d507e28584e8a83b001c05053eb83a203529d6c2c9275a4cea9adc02b27d5436e86d935aa44b4b0c91252bba17a4aea1ebc5b707ad411e2aa90469ec307247b053c789724f1a9d2c5532749506e0198378a6c31bc49b0534b804e4d2a8e2c55d238950669428f4aa4fb1bcc93e5095890e4252837d2d320dd5036225940ca82f15541ba53e981ea4fa29f2c1c727c94f2625e93c8983300c460c51178a9e445a82ec34b20b941362a5904ca3bb07248ee51ad839646b28a4c4c1229121ae276886aa75315749d441e784da079a9f6c70d20f94f6e08f93eca0af00ac82b5339844a4ce29aec11926b9337601c8cdc8847196421152b989264ae2937c4dd24dd477e0e291dea3b7071c8ed517789b645da8e4c1db2391215e1b18856a00b10049ed44f789ee4012a0ac1a70362036aa09c1ef03da0cdc19f815f063d50462a7881483cf020c2d981e6a81f11341bd540d8ab20deaa05c19102155026074810aa48f198492354078abe43eaa02c56f0ae21bb29b0c48926c1500e32a82c48f93141c3e483d289630584258540183aa145a9ffc5370a5e167a9fcc69b27f14ff602f8392a7f706bc0d48192a7f3058420f84dd09614b1600b811d25894fde2db83b2a7eb137421653f38aee0e529f8c6eb0dca13e4090847d27df016c0df53ed840e0b7a948d28b211f08b49484f739e523d9669280c71ae53d861a9908f10a1382e70582ab056e3d92705cdf9055a375a6eacdd5055a0aac6fb4dd59baa0adc7b04ddb9c163dcc15b8dda9c170ab41558e0a990f2fac10f821b190d4fae10e906497f32fac10e8bf8a7d306d40d993e7a3da0a8227dc4fb016a06fa9f2c4bd0a094efe24393bea7c7134c3eec8010fb94f8620a84c11bf94f7e14782baa7bb17a42a353db89ae0e949ecd22d0a36069c0d584b327af1b8c80e48678e06219a9eac0a907ea176c1e953d383c21c3c28c5397a68216c41e393970b9948c636d86e30d8521960eb886523f213dc91853d183be104406d53cf816a4f360ee80daa797176c9ba53c982aa4f029e3c48310ba481c28153c5838e05f29e1c1cb07e64a729e0c1c702fd4efe37d9276a77b1f6c20d53bb88be4b7a9dcc2fb02914ede3118644a6b312649ac8c0ca76b4cfc3db8760a76703b408553b1801640429d7c2c90c994eb600b829e8e7f1c9439f53ab846243729d4c03906f14e9e14f831ea74b1aac32053a386061daa9d0c01d0215013e1e4804ea73f485c050539d88be2e7a9cdc3c910561ebc9a050578aa2415a9ccc55103e928a6514809913a93a9e0e6870306ae41d475353978bea104a9caca1f097a2eb29c9c00f20214e4624c80e6a71f188c9c6c0ed05414d0e3119342809f013c2b683888e331c643de9340a71743c433f5389801e14b4808442f8a7610ba9c3c0910b7e0eca9c2c62305414e0e1868334a703087495551e9815a47a29bfc1c726fb450c28347f18fe21e929bdcb9b07e62e02397c40f0c1d1c9e036809b0e5e1c9a9bcc7010bb607241fa9377a2a60d5a9bac6ff07ee42748a1d1430c014a56348929524954dce3808354a2a7454c3cd5371864a098a9b7c1cd0e061a2425d883f26db473c357536b81de10ba86dc62121b54da60778428a6cf015c1c9529b8e0e139494d51d18dee1a248e853658b62318e2aa8c62a3ab102c8ea536383d608ea9b0c4ed098a18e4435935fa1e219ea944d28914254176382905ca6bb0bf416f5215a42a16529adc0f321a533e62ba933a8f171e2c1844ceb99d60ab41578ce699d733ac15b8cf8a6b3149420e5309810a16c49845357861a43129aac30d05920a6a9a9c69709594d4629a8214a69f09842998212a69b478c0fa534b818e028a9a4c3c726814d1e042809ca68b050409781bea6870c341505341810a0e8299fc569267b01241c443a18b620e82125c5b304da092a99dc2c904294ce62b59258a66f15a42cb47678ece1c5299ac2c9053d49ee330927aa02b02142d8901507413376018802b19b94cce89a837aa663127c870528f80724a3a994c147046e052298dd1df0e421e52902c6210c91186e0e2920481cf039c30d530f8d820ce230dc61b08394b762d985d0a4eb1bf433d8c8d86ae31e63cf885298e7209c3d5837498d31bf41ab4c658b661732631c37b208a173262cc34b069a4bd262bc34b069a492260cc26f03e9) (ReplayFast.packedGroup 6 0x33be7be84431eed33b669c8ced19de10fc6784d399a72115c2208d409a7334ec2218d389ce7110473955938bfa34aaac8cec104d63d02ac7cf4308ae3722ac3cf0d1e0a113c6df5127a24e34a4ac38cf6a24f563c8938e0eab1f08ac10e8e92ab1b34a41148cf6ab171e8c3d783a2ab1343ac22184571e05561e115821f1a1d396e72d8d9f0886398aac2cd251d1e560e10e8e34ab03163c33e557f890a2e6aabecd251c6a08ac79f557b892a55e608d847ea6fb1bfc9be557794fa29e42438a74aaeb29f4539848914f153be13f94eea0ff0f8483f5573a00e0532ab8c43308963502039c07310291d9e07287669d5b01240238eacaadf01240238e8aaadb09bc8ba55378c5a54da06bc40501ad55ae01a8cecaad338c41378d709d7b3af41358e2aaacf1bfc8a14503838e140a8a9c70122a645a2ab2c1c52a5d5316a6281448cfb1bf433e8356848f091c8f44dfd9bfa10fc6f955639e0a3dac71a55618e0217fa863d0c71b8d557e7798f3f0ce23d0aaaec2c70ede09da8a6c6ff2299556e0e687030a1241d48b041798e9e05e2aacc3a507cd555e8a8916688c7194c23155558d120554261849aaaa701ec12155518ca613cc3789277109a4b345a7554f8ef64f7aa31c6fb28c550c637d848728624efa3c8c68b0f0d1dfe3bf94028dd71bac37485b904ca547c04481be8f0f0d0c32a82e9051e1b543c387912a9b500caa5c19b0611552631c8489098a490aaa3c3f316c15516270840b078919f663c867caa8731e4a2b4829853600744145495a14e49ea1e9c5d507a60f441c1839b29293dbe1f98b128f174c4c138477f8f161dfa414c29b002e3dba3c1c74710511dbe3b78782aa8318ec37881c905e620fca9fcc7924ed54f62498148aa7707342845539848608ec03b821681471bec329848701453dbe0608f6eaa6f03e4216553589b21b0aa99d2a30c8d2bfe1728afeaa6353c423f552f8caa0bb4a8b4f6b8aba3daaa96d4bd176554ae0ed85d2aa530714a8b5063a0c601c2a93c5b1209d525637186e52929140e0a98502aa4b103c1df5523852e0ce2a3bc0f924f53dbe37586e901e251da703ce071cfa0aac7b755218e020d5aa8fc08d2a29547632486c2aa37188c14f5519816a0f9a5bdc6fb0dfa2deaa8bc6fd28c9419601590649d5701240238eaa9693194c32a8b489c07380c73b4f5d9f720ab47ae55158b720992a89c4bd098e2e3aa88c1df0ba5543e2af94b4aa1b1584a5a550b8aee0e42a84c1df0a3150d60d49434a9f314a4a7c47798ef21e5a340d4a90d01541e138832704c954160f68270aa070bcc5a155018dfa1c045d854ff96ca2db42428b62a9fb121c58b54fb890e2d92a7cc52b0be551e637586e904fe0a04a3c50498dd61ba4a709499209153de005800d018153d6005810aa9e703d4187829aa9e3016c1ca54ef8b72098291ac28f24695116a149444a9db02340df54eb87de4a8aa74c2a105c1539e0e89415032553963388fe4a99306a4a64535d89da4d749f24b5f8d122d7aa5dc63b0df652eaa71c3712552257aa70c5b904bd537e32a94dd89e6391aa6dc8b9116e151a94cc1f9253153663e5879ca9af00641ca54d580fa046417e90caa94b102c2e9548183b6178c2f286db0dca124ca21851929025292a62d4c50295534e0e583f30a1153461798ea6a99f071441f8c792965533629a853b0be5532e2739230823f0b7416d811f042553260db80daa98f103c06c48638996218aa5ec6f12979531608d8494a97b071ca5e54c382a642a2a60c1eb03de0b6aa5fd0f10cf952f6264863b2977422c28254b990b21abaa5bc4f122921a24410c7f7104152d62b7859ea7bb17b49ee54b38de218e433d54b18e02391aa57cad115b2121456754ada88650a48e454ab88f611dc0908394a9530dc41b68476a94f07bc1b8862d0a8d489e17c9227040209e29afcad507e22b32461c63d26bd230646088c30a8d39161578e448d8f1a440ac849a8d03402423e467d8d021b1c33e54a5a8520e441ca92b3002e4fc40c3810aa94705840c9549d8c761beca4e4973838e25caa50c4db0965527e31f810308b12a2e31e863b151552768458500a9370fbc280508b901e203442788470cf61b2c8614503a116140a392c47d0e4a11daa4cc08904c1525e207860aa92b12d40d7847e90c71abc431817ca91318eca4440dda3220372a49c4df22fd5246186825ea91f13bc723548d8df61422a45c40b0c15519e00e801701814f0609182e0a52b102c0f09180a25b044c23251018c7644b2723c3452529376e880850693330fdc1f889989bab376c6ea8e471d01382e7058e6d1b460abc721508ba1164f02675cceb28cd522635686cb0cf5391e15782b71c8d48f61a28657247a4a62a43c6f5098a1412a42c4d70a29520e2648ea68e4b047421647158e4a1c52a40c00b072951fe25984ad02ca434aa3ec6ff0a1151ee37f85009bab376c6d44da19baa3682a3cd43d037d51de07a81bea8eb1a9c40e535b808e4d6a993c12305bd3dae01c93269c07380c1558f6aa8b703d4a2d5473838a20fa81fc7f70f2d34c60ef840d01b533ae6758cf1055634c20c1d03f074506060c081950305509e0a9927d8206440a896c4c923b644b493e474b8dea1d2a860c39501760a12639d46b00c2509a4c5cc73218126164c589851ccf0fc44c44e4180ba)))) (q (q (ReplayFast.packedGroup 6 0x2d240a2819302be05740d8828b2042002c96580252166124c90d8e47166e1c8a965c70f065a467417d82630a660852723c40124d92cde27187070666098c4d8c52b0a761a54a8e472383aa138c0c98b492166124c0d8828b24364fec0a291d52b7e07dc810816105c61204a15815d02be191c19b825107660f0428793e91eb6086410095e50e462e545da8b3716862e7c4e48b5b03924b2a391c6470df233ac6ea8da10b0a012482f87230e264cfc1c584f30bb6194c4d88b4516ba391c5d449b18bb61be431d95512a8226c27adc6472bb657447ad8bb5174e18fc889c4bf1e913d6e32395f51ba92d261a781d509ea2d240928f5b02ba02dc0df4f5b83aa138c5a481390a321b6c08481072bda2d3e9618023221e01541454b4989c647540ea819327f606c40b0815d02b634c45a791130a3210042408493028641f45a483332962408412883b31eb552c683e93f71eb551966e68f4d056e38e293bca890c7e2a727add5052bda0f0c01e8381004614b403b945b1eb52d260b0815b02ba057c0d8943d169207ac02a902127ee57b41e1803d00452d3e0ea84e3032606c4698815d02c2057c9fd86db0516408402a8b4f0a2e0524200823100fe00f492f8b55a18a0f0a5a7c6db0926143c5a4921b04a20fac1d983c096934314131852b07020f0a59ecb3d16d62e1c5a08bb1174a2d645a486fd29b92cf659e8b9f16da2d6c5d38b4309e2195ca584b3d8df22d3c5c08b551732537c59e4b4f89e2194c93b88530f3e0d545a78b671c8e2cc2a1bcea90d8650dc2c090829eb7169c3238dd5028a00f403f805505b22944a328a7d151639647ad82ab1bd951962d38e532be657d4af28b950de65192ae8d5d114fd57d62c795e4abe72ed42c78bb2abe314a480855e597622e4c5ce84852bc9497e128925e9ee353fc17983550f2a3dc45c089c116aa2c5c27985df259a19a49bc8b9c9ee313c4329848516fe2d4c58a85df25992de60ea84e30a2e103420085190dbe1b5c36c8825288642d4a78805b0a6a03041d690e096a30bf47fb4b378c7e2d4459b8b79051e3dc2ae1c1c906b147be2ef91ef2b8609eaaf7c4bf082a3f7aaf6c36f06d60f0aaf5d165019557a608c8144abcf10041f455e596d62e744e39541176519f60e4867ca4d307ac29c853124d148f656c8acf0c722b6a4dec5350c9126ce2af859f0a6a483a4d8c9bd136626c44e489c1139613cc2ed868b05da48f2adbc61d241d563e11c85750b3d561e29a859ea9af56dcac79586a31314e4a6b40cfa312033aaf1c8b71172008aaf0ca7514fa260c5328a7f090a5502aefc53529e156aead58f071e92115c6e555dd88a63c0aaedcb7f172a26fc5c98b6314e657662c79378abaf01fc028805707d54b261fa92c89d633bdc7588e28abab4a2cae9c2f105ea2db2ae8ca7514fa260caa08a64ab9f0d249398145037e0bec0ad829aab9b0e5c02d901cab97015c03f5465a8ca12fc4e18ba714ee2d9c5d281c90c72560617b9580a8cb2dbc5d989cb14fe2ed45d081c905ee163c32994648eff3c1c79a84411b9506560cb81950efd552e3cc87950f021e24aa582c4ab931b8c36b8608a8e3048c923903728d651c2ae3c6e30dae1832ae2c11905c1570e3e58770ab83166c2ce9082a3471c048d18354ab7f08cc2d3537f8dfe4dfaacfc36d2b3d2a4613f8e7293eb2a4454c84c313e934d62638d34a81f00a4a0755b98aaa506a84ac4b9212950b62dc942cab2b1574aca4b7b8df22dea8dfc5df237d4b1632c92c4a81b00b4a064c198aae3062a49c69729254c9e3309326a8d715fca354423823a108a937c69d24dd55feadc957f175a120c5cf5567aace51f2749ce93043638e2aded5bd05de0bdc5984c73a4f615e62bc8c729d3b3e54728821f1d3956f65a182eb16d93ac610f8e869c2b3ac411482231c293ac673b821b1d61567e2bb85469c2f088c1148e169d3f3a9410f8e589ca73a7c7cd821f1ca53ffeaaf86730cea3d326b1cfff2b3e358c1348d78ab77087c74a557fab721224abf55b997222e542438b8cab6f561cadac44b089a3742ad9cab503f22a9a3b4c7690f3125564aa895d082a252aad8c05727e556be09581beab1338d479f821f1d1d43ae2bb83e1285139ce02a8d389b5b023c253816c9b4b36947398dac9b4b10fc22b8da4a18f562486390eaab5b35dc10f8d5cab5756ac6e884511b7d56ae22a84531e1956a67188f2d043e3a32525c2ed1495569e05980d4ab4b15e410851458dfe45142ff542d8af250b2709ce131a35568e9af8ad6ab432b044338ad49a6f29944338a789a2b28c451f82ed1459342e68a8e572b42342a68acd372b42086c68a4d379a6e087475155a1844e088470d559f9ffe09ac6b1559d9e9634ac1158e3aa19750d486543db8aee0f6c2f9559b94e229e41f88a7aaac350d40a35167aac2459aaccca6b149e0bb454b559788a20deaab0d1512ac138666a68d9b02ee38da6f1c2af1c7934d625c89f29a27377c6f6843f1bc5344617b82ef155d343e1138d0e9a13156c7a74cfb8aa23fb2679ce191a223424679822319f5344668882290436344a688cd111a693866709822d0442089c70c4e13ab2e384c1128e54ab2f08ac10e8ea0ab2b15542a78e7ea1bf15442ab855d1f7934e62bc82129a23087c6884cf1a1be156c2ae8f0c99df33bc22b84411f21) (ReplayFast.packedGroup 6 0x1e9a811c61f0c3a1bb27c6c23321f53dc60e486fd2a7e0d5a7adc1c3013205fa758c699063d3a4e056913c991b177c0fc8850858b07241624c8b9f1a3e6421f8f7883bf077c387907c96f34d1c8199340858b4594066429185220b123c8c70b0c1d0eb637f83ac8e4b1bec1798c8d277d0eb60e583f70a1109662049170803314a429694ab0e4a10b400b83948023138c8ea81d509ea096400c80110236124c95c83ad24e6146428b929b06da06cc0b0815d0dde1b64200847b23122de464582fd1d261b7408492d521c214b480887911d6218f431f8bb49d633d0c7a484451e191e465cb8b7f162a2e545a98b3b09e6177c3c84e9386da015c03d90909917472403d8c8a96f3075427180110926146436c93d309ea006408d9273257234c412c9471060247240a481092b952cde7588e930452088c707478b8722542c391c57b0dd9168ea02859e8023138c27a81d523aa096400c85a30e464a6c383832b16f2064c0ae8b3702c206cc19991eb27f60cc4af689b107660f0c6b180111d523d6c87182dd007a0e0496b8c8b0a5229448c88eb1146500462b190110c92004429a878a9eb71b0c3418f5b05fa169c9654f5b85c62b5c55e8acd154a2ac456c8ad10df2177c91f4b79825204ec0c281bf069a492461e8c5b054a31723c5c61d20451c8e5bc84e30f1600643918f7102be0cda645c07723f614e4298859f26c51c8e5bc80191a6209640ea84e323aa13d4645815f24e6064c08c8117024e3d6c3919183ab1e169a391c243041e449c3914f5b8a52085c11c85a71eb5322e5bc878b066d2de63c5825903aa138c8ea84f50e1e4f4c1af919d0646504c0a185a70326057412e94b08f170cb427181d5064e168c00c8d3104b2475427a878b1916146436e86df24be075436e81091fee053408b8b79202214a42b09539042e3d6e893864714a23bec545927699171e2c27181d5064e006427a86471eb6064c083813b025206fc1a68beb053607dc11c8c8394a2310464582ad19053d6e240878b03aa0c9c00c8d3123aa06bc0ad8185028a3d6c14d82fd0592471a7adc25909c60c9c7ad850f230609c29f4c0c71af5460e98983c09eb705840ae81b3035e12043c584e303aa0c9c2d180191a6209648ea84f5030a051417182712a3e0994299852b0a7616f42cf86ed1eb60bf4331478b89c60c9c00c82591ee205748c1878aa3d74fa4a66945a8f171e2c1e15183807a40442959196a22714ac1d94f7183aa13d40c9903d02721b7c28c4b7983aa14643778f708dbb42cc0c945a3803209640ea84e309ea1004917851b23061b6c80e83a9074e1b7408b927304ca168a36ec4010032138c0ea851b0db640741d486dd07d60e5c29c91cd03260e9c12c815f04ca460c91785a384e20cda00cc1d509c647540d881932826168c1d68019080202e405e91830a2e0f04240813902760dbc8e681eb29bd0eb627181d5032609642498b788033138c0ea8019011247ac28c929b0dae191c1d682711ac62b6c91e8ad322262b3a8f5c4e30032022c1e181d509c606c40c9813b0272042400c808b0112007c08390110ac214a41218271200647aa2d1c4e303aa103428b813901b1006600c85a304e13dc67b89551aaa22ed431f8b94aaa318f431d8b969ee3191c7a18f491e1a11145cb8f711729547677a8ef90d563beaa6fc239238f169c89395d08033471c27181d50362064ca098259066e453c060805b0031504e9e9813b06bd006602c81b100a2006400d84e3238e168c0ea8193066e4a6c09d941323d70754271819302120f0c8f585610472449ca1bcd631465504e38381d509c64ae40c991d524d20ecc299852b0a76167c3249436a4d313dc34b931d0d85471e2d181d509c606c40c991d5064e0c8c19595ed238e49a41d992a90d42504c18f91cd0856016c95c526989c60c9caf685a303aa06c40c98109020e06ec27a9269202215842989211239a358c02c933fa24e08f4519526989c60f0a8e3c109020e06ec0d881d509ea14cc295853f24224734953805b00b24ae42cf9127047a1c8eaf08a728b47075427181b10326042412c85a3064e526429585bf23d5168e1329313267d09662718723020e04242d191c70e46096409481d5069e13d488c4b49a4360a2c2f8950a84b3075427185a30e4604240838b4909ea4f4c28c929b0db6471c93495ed029a045c0f69573244a0962934c34f24bf049c88c51c783da57b48874b3d8212041c1a7910f037e05748e645a38e462cf409d835f0212041c5a491d503aa13d48e385ef24be07ac29892690b46537689388a2a4bf041c084813b238e04a41a79119221e0a0c9ff8241224e22928e3d2c32042443c9ff82432baa229259ec7230212041c27181d50a321b6caf692c3238d1c8e39186db0be20754271819302c22d24859849327f6051417184812856057c0d891d509ea497c14295bf04e252c419894dd040217549188631167953766b18ac115b22b5c51989972bb22b32a58c19302be06c49fd8647066e4674ae78d6325972b6456b8a330b1e375292fc7230be20754271819302ba05845a490b309264fec240942b02be4754a3c942d166e0cb492f950d224e08f4ae8472383aa138c0c98b492166124c0ae815f03620a2c810921b1c8e4b2ca58832d0666335439154b1a18a098c99fc52b23d54b2e27193fb03aa)) (q (ReplayFast.packedGroup 6 0x123c23d86e117762f3e1d2901c977706c41f184b4905b11e423b81b70dca0faa34ed20306ad123e27583fb190213bc1f7848f0d3a1452247c4eb09c23204277848e8d3b1c1c24743fb89de13b434e83fb105a1f4c640496587ca0f9c37281b708fd1f660d884b487f72eec34e83fb010213c42768bcf17b20dc45ed8bdf17ba25943ec4bdf97760fec1f78bdf09b62f325efc69d17b213c4276846917352f6e27884ed07de40741f281b108d245dc5ee4bd997760fec34e8bcf07de12bc27684db175d2f461f784af09e213b426d8bdc979f320441686390d3a13b45d64bcd87ca0f9c3719220895f12b425786e324512f2e0b591b497771a744168c8109da13cc31e8bca9063136c256482d8d3a13b45c847d9883e4f723d9d005178d1a762498c810d3a135c27784f117b213845e8863917b51a7624987b307f60fbc9ec8493190213cc2788bb709e613c45e286390fb22f1a34dc69b0d3a151a3eac5e520390fee27984f1105a1f541d283fb178a13b45e18c810fb22f1c31c8bb6905b1f541d283fb190213cc41688310fb22efc31f8bce906320b43ea83a509e613b45e5482d8faa13b427983a50926320431e8bba8fb31c1c34b86c28fab13343d947d38c7a2f7a3e7c0b507d51ece27884ef07de32045ec8bd109de13b42788bd70c724a8c5ed43fb89de13c41fd8b9909e613c427684d7074a2f0a2ccc7631831164605a919289d713bc2768ba287f70fec266c4ef09da124c5d1448f971e2ea431c8ba687f7320427984ed09ae136c1d28bbb0c7e2f321fcc5710cb2151a1c3c387190231f41fd8c60870f0fe463e8c8101020e041dc848f0bfa15340508387188d123e2a68bed0b22304a1fcc7cf07f231f4640854d01020e045f78c0887f331f42fe8c810a9a020427984ed091e16441fc87d5100613ac22a9011007e3092247c0811902123c22a83811059123e6408c7d0bfa1aac26687b30706123c240808109d6200c418851f07022fcc15b826f0b311f3e6408c7d07f632646408c7d07f6133464a87d90c5a32141568c428f67320463e83fb0bfa13cc27687cf0f66323a3e7cc7d0bfa32042a6808109e613b41c083f90f9e1c4c1c28c010b2231123d9c3850f661f4c1fc4bef8b22313a247cc8118fa17f463784f309da0fe43ea87f30cde13c4276848e87f7153424683fb0f9e1f4438987a5070a40ec1ba909b102a10fc019859897d31144663482da5b62fba413c033073e1f763dc83788b33307c3ee8c1b17da14d42cc47d78e0e54422ccd3051841164611585fd09e613b41fc87d10fae20b441385990b2a18ec29085ca814313cc276839d07f21f443dd4081810202842b08c7d07de182c2fe84f309de13b45c38bab200a2e921c3c4f309da17f413783f90fa21f5c41688270b9a147c290863b0b2102860408c810ac2314c611803119a609bc27984ef09e213b41bf8be902de301c66686ab09a21ffc40387130e661d8c050934b000230640018c0b018608641c395cb1945301e27784ed09ba138c5d14be9984600c4669826f09e60fbc5f483b9195e2de415b80c7056630e4605813719112fa66118cd309e613bc66683c1099a33045f48a13074a28625f4c177201a30e23f8c63f202902060408c608fb313cc27685fd099a0fe464a87cf0faa1c4c401838509d6323c22a844718564b9464b448d89e613b42fe83f8891713bc278846909160e945cc448b89e613c45c043fb89e213b4225866f06ea1fc4245439f89e613bca9c4081990214b4040848d0f460e7c3d783fb181e2fcc1ce80390fb2300c603849f21c20adc5f743fb8f4a1f4427984ed18fa0fec0638c130f461ebc1ce8549005a44d429682b7183e30449988c1c8fbb307c6088c1b25ca3082246c549102a303c5f9803921350e7e3d48803073e303c604845109d50e7e3d187130a5a152427984f1005a44d41cf844b08a2115c6638cbf186e4b94a858ca0873f1ea44018c7d09d631d2040cc810a9202043d193a906ea40ec2258c2502723132040c7db010210fc3ee408181021ebc1ce852d0a920e7c09c8be906ea12343d44be9889611445f4448d90061fcc27884ed091a13ac5f4ccc7197a4cc4655439f873e30fa275c4ef09da54fa1cfc2b7185102062a48c55007244d49d487a30f5e1c4c6618ca501020adc61d408197d214c429784f309de13ac01d80ef004602041cf95cf1961329627984f10086015c1c38ca4ab9f023c045903ca26b10fc1bd91350fbb13bc27886150831133627784f10c2a10ec26687dd0831133627784ed0d5610ec26647d989de13c421f86150fb20df2a9fc6ab09991f6689a8418873b13cc27785b1073901be037872b0fb10e1627984f1070954e6042839eaa3f03bc011550b80920e1a89ec4f309da44f21d1c5b107454dfe2ed84c707e24dfa8f7c6ff0a0d02b605691ee8aff01842bf545583b6145a7f9cff3042d374ea2a82b7055a374a2bfc57f0729537e1568d18a963197423e5257862a495aa2acd9f055e38faa09c5e7205646268c48286a6c714cc29585a4a47f48fc20580dea4ef47b414e525fa4be253c31e896ca4bf18fc31d894ca47f48fc2f3870d0a16183291fc40b245d47aea2a902a8c4b18a431286eca38f1964376862908fd462605b8262a27b4ea489e83f8a2e33eac2b994f100c240aa8b2c57504290ffe1ff913d8fa6) (q (ReplayFast.packedGroup 6 0x52e2314c629084d533e51882f3147d528e0e79272a92b0764386948d85f641f2a42c1cf2945517e201857e9a6b100c30549f59a6a27d2a01d23727e60a2a252c6ed094a5006312842c862f517c18b86a2a7b34c4c1e153d7a90627aa9e0c57b0cc24c0a750c1f91d414d2e0a19588a6630bec993531f93d61d2c52a530594aa055c53f52c987e229c295ac49301bd1e462088790a4cf16f418a82649ba71794ad84bdd9ba62f726ecce051b4e0ab46ec524389d20f12914c6d920f92b8624f84e8934326845708af2952b495c1ae86ec95072a0c1f98a94a44744d407c9036a443136c81450df8d820f12737ce5d1cde11046d34e618c4210b272fd0df2b2a39842a58e5e9fd339dc3388e7a9fcf3fa47f3521987ee1d2a90bc1cf167a0522903cf77086a3df2901c03323eb153c2b59424a3e339543378e58a3df3cc4794844b1e0146d6059828aa2df139c1e25167839652328a1c7051b6d44f608c8e40a26b19849e0512f9dce0aac6e84bdd97ba398a88ccf4f1af609b4764511583b257a284dc4a302d941d61ea857ea05b14d4296859e9fdb0854864805920413f2e1ea83949f8b158c3254fa5893e10b27afc20105153b3e242867e9d7b131c43340cf83920264067438f8bca0e3c1f54d89a92a410a689c1c7097a47bc903849a9a1f14ac98f4cef8a7610b2669c1d922dd332627c91f0998714d429685a49983108423f4cbda3da0a8a658c70b08161832652c3f522cd328e0598d30993703a408581292231322618782a2990b00eca8f47e38892111c6e8445b8a0a116c3f1880c98df1bdc0aa84c30c35315605492c898a7141c903849c988f45a40a992668c1f1794201860e98530884112867e98470fcc8ed4c218afe491a60fc70d27152fce12e825f003a2fca60ec5292229306e12e808929d9304e10d821d1a3530466878e86981f1774605c6ff075a0fdc8a14c098dfe0eb41fb91f4980333bc6894bf38a6614ec150811e97df54dc93d4bed8dca39cc16f409ba42e026a5efc5390a62167a5eecdd31ebe0aac6fa4bdb8aaa153c2ac8fec85870b0c7d24bd98a6e14bc2d04b718a6614ac2cf4a6b89c650024ddd24728d64c9a3c6c34f0e16179c37647879d7a3b3c73082691b111e0e2ab8bf518311df62b585948eef0bac0fc8e868e8741f438685a68e3747cc978441d818e40b2184d21910290c1e22f92e685873f2c21f8fc48347185420e41958aa208ac82b91e3266d055e174828f0caa1a2c378863b0efa1ddc426885927be0ae4a2b86790d5e1ab401a84490a9606543c692a106120c1c0cf81570b6609ac3c385f7020a1c6c3a041958c761a2c378828f05d21df442c86ad0d5e12dc32a884d0cf2152c2c1877727be515c2248481057200d407e954b032a20fc39a82bf0f020b0ca01821f0ad6068408681a3021e1e1c2ea85f70f0629ac4dd8b7105fe1d0a4ddd3d303b6515428c814707de1c2c032807d019a26ea535ca6b27a60c040ed81488f07112426481050f061652535ca9514d62f5e3868608832b0ba414781948efb1df43c4954c97a30a3c95081032a9e1e325e7d46b017e15fa5e2c4c9038e490a5ddc3ad20ea54823fbc4bf10b91fae26092228bdf1fdc3f540a1869e17bc376408187de0284a998080905b15cc1c847d189b240a20b4c16917b91eee08d87b3839e051a35dd12f0d5d028605085ed89e60e762768b8481430e74050808107de48b435d86468bd308d42d3439d81420e7427545178abe167a1cec707073914563828646899b473c1ac44b187ca2eec80e43b18d36151c1d884b2895f40145c740a187de02848c2839d09c20282247c2ed299d0fee30f862109610286040864709de13b427880a117ae02041f784db09de13b42788bd70d2e0e94a3f8621095d02861fd84ef09da2e8c05081ab07de124c2e943fb814206c48bb839d8c8e0202050c39d07de2f3c050839d07f611a404083ef07c212bc246c4db0c8d0fee1f79558873b133405043878c4242d2050c0a109de13b41f7952b174502861f78bcf070e0e94050438781020fbc1fd86210dca52a42f485ed070e151a050c0810ac6157c63e839d1922326c2fe80a0873b12341ce8caf188e17f489e448d8f5e1e8c3dd87d1091a4ea462943fb8dca20b423d83e117b50e1e2769005123d02061f783fb091e2f44a42848f17a2135c04083ef07f6123c5e88bef0dae32042798517034e12cc5ec8b7e81030fbc1fd848f17a2145436c8bef070e020464084f32022135c005803f0a2e06a423e8fab17be2dfa28acbd1091e13cc2788515200a2f1228acbd1091e0fec64084f309e20fbc5f68bf30c721ecc28a85d309b206ac5e78bc68f6732045f9863917a2123c27984f10e0e1eca5f9c4f309e22edc5f7cbd1200a123a5f6cbd1091e0fec1f786db29092f7e664844f18712f760b2802297b32f642258447086a326424f8c9497b3325c21f8451197a127c6634bd189e613b45e88b8497a7107c32c94aa97a3123c1fd8081190213b41f78bd106e22f4c20f891f17224f745ec838d0a8e0ec480e81b122ee2ebc31c8bac97b34f741f283eb076206dca58854697a713c42768b9a97a3123c1d284f109da2f642478c8117a218fc5e94bdb835e06dc9eb84b497b3123c1fd83ef105a2f6437286e307c24ad423d4bd987de123c5ec81b7179d2f661f783fb105a) (ReplayFast.packedGroup 6 0xdac1b88db31f7238142208fdc8f0b072c38187850a12205c3cf87032b851f1e478927b12b11e161f783f30bd62442374c36b22dd1ac620185ea8a0f072c80585068bd70db41b7951e837b12dc35841a582361f1a0bfc4052a31044e089817f034a06f4444837106de17ac5e5890b02aa243c34486e9121a1bd40e3954b121117ae2f586e99946044a2f5c11302fe06940de88f3121e22241b5836f121a1d2c2a2c3ef077d074e443889b02ae22120dec5410042074c19082a10166006c29785370e9219142a28215221a0a2c36d938b05c641ac09b925f17b237540de88f511c6222c5e889308a8b02cc8d841d383a646dc17f807d27fe090a0e9c1d322c602cc145833d003614dc10a830d0e9107768be95cf1135074e0ee86db2716074ca3c812b20d5074e36d938b01660d3c00d8537050a51a4144933b0e9106f6454894b0b1e25320d2c17f0226241c4188325003e14f4197826322c61ba405985eb0e124e2c0ee834f004214dc0b681bf233a51220bfc113120e57b4196817f0166007c29e9297034a458c1918262834b074437286db0dd21b8c9c582cf031242620bfc0b3003e14f429b832d252e0c8c13191630db64e2c9d5906a8227241caf6811302fe06940de832d03a60cc446488c702ae0c8c45a41d389ce14bc27188770a8213742a2864b03a515164b5896112ba252c0e586892a9225a20e9c4b706d60dc40e9894f0322431a0e9c5c9217249544a341bd90ee069444b9539111a0fd42a082bf00420a7c00d8537037a085444082e703a60d7c2098eee83a7225c440889917b2074c2c791270d8204dc6ea41d39136220444b85410a5e22645ec86450b1e18ec7a641bd85fe21dc0d288972a7222341fa84b7003e14f40de889b064a0cbc1318d63110506f61af889506e2076483e86d911320ba4a4e8481090e42d444841a5857e06940de91b7110106f6386853d03a60cb419193ed282657842a241a5803614f429b8219042a57cc00d853704320854815923f10ee54e4446889507e648fc44a81ab27da0b8c0db84b711320694a4e889b065e06f20d2c36d06e212042438479112105fe08989072bda21dc0bf8785034921be16882148f0b0cb42a08021003e14f419182630542358c3a488b2834b54e42a0802106da0dc4446888503b249ec91382fb27da2244440889707ea06943a6c3210b1b0a843a441a5912e226c25b836d06e2220c0f885c9217239947388e6b112a117c2858e7882ff1c24198888503b25232089c9072bda16340bf832110ee54e408980a9127e23dc0d281571279044e0bf832110ee12dc08981a58386150401082a1034a1d2447788f111c21bc4345954b11cd1d260ec82fb023248a416e41a580420dbc1b8815102aa054c47e88e1096a0bec08c9038822754e40d2832106de0dc41a2811302a205540a988fd120a23dc25a86830dae240c378865521860ba431d885f10b2213c40e86790bb6160c6db8900834b0db41b884ed09e213cc49c893509265532089c2bf0642070ca9c801b0a6e1d3440b8853034a043408987490f0a21bc10a88ac8f0b227c0ab8963184624f23a4c36d06e2241448188fb05d21954a2b848108f106961a28721034a1d243c2878f114242a447c48a1914225b4174945891430a3c950474d868a0c840e195390ea21d4c08681130e9a2282457c6e5050d228600d82bf0a6e08542978013003614dc03f85a5224e22a4a6188a0915b006c2978537002622c403f85a5224d227e089810d0f8e23ec0ab89568f8f0db41b8849308f11d3643787c706da0dc48d4919d0e9a254a437c36d06e225643a6919c8f8f0db41b891b7233a576436c847f0e9623ea3a6c6d908fd05fe45c88772a7205fc91f874d0f8e553c45647c78132244492e89308e9b46dc0bf461986de0dc447a8bcb123505fe43b8099038612dca9c861902fe35e42e4893f01520fd40658737102242748d4896682ff02640b7836f06e224ec4b5817f12ba2f2c19e417f838605540bf9089101a4f0c8d489608c3321dc04c86191a9a35e42e481f111611866aa788ae8b1b241caf695f710ee13840b781bd0e1254e48ce86a5096e0c9487f84db2bb21634462895d12760264900874d2791163627681c306c21bfc8af909d10de22ec45f88b5113e202c05485db279605543488343103a45142c685870f8e344c30c9526a1ff070c2a0852f0a7a14dc460893911fe258404c80a907ea054c8cc47d98e1243fa0dec01f0a7a06f49f681ab064a098c8a041bd8e1214f40de83252bc106f6384801f0a7a0dbc1b883250d72098c0de87d9228157de1978906abeb23b493d8952abe70cb41919412abcb57944b186ff12d1579637c86fb12c157866db82332825573eae78966abb30fcc1fb893aabab221493d8890ab9f12f44af55b19dc23d241568e36ab2b35ec6b382ad1a9906f6010801b003e14f429b941304c605b410a9141035606f40db907d05a24262aacc5db2299553e04c81f11a9945f68be84c30992256a8bec8950976224a3fdc7fb099613244a347fb911e131444a47c7a2fa1f1c3fd554d823611e2aa5c1030c7e218a418c36f06e21a5c41855398be20db41b780bf07d954ce1b583711fb73f6c7db843f1fc9547e2f283e4a473058491c501f817e407aa88c8e724f6250aa76d385214e03d481454b98d12452437886390fea))))) (q (q (q (ReplayFast.packedGroup 6 0x204c3c994b30a0245e417183cb271621e224dc68b039a5522233c6e912560c2c0ab88ec832f0c2c374892b114a065c233895312ae256c47684170bde1fda233c6e912560c2c0cb871502ae23a20cbc94f12561ba4378868b0686229424d8947128a250c473875302b224cc0cb879d103e177c46b8c2302250c2e49586e90de21a2c1a188a506da0dc493d894f0a6e126c4a38945128605643a98933032e1e3c3ce881f0bbe235c0898fef05ee0c2c17188a9048a48720cbc8130fde1e4c282850122f2065c1e484668ea72294a9c817f0d62235c43d894b075a1774883453786da0dc493d894f12561ba4378868b0a8214bc176864306860dbc31c853712a6255c4ad87f7082a1e4c7e88fc9103e0f3445e89390d62258229bc6e9125618e41b6837124f60afc378868b0e2a25440ac85372a921abc0e6885902261e248e588ca8a6f229424a85368e2b253c374892b212a194c31c86f10d16552435781cb039a216443f8113259a05fc46d85df126d1ba617689308d1b49ec24a466b834a25622ffc2ed126217fc26589168bff24ac378868b05da0c0c4528541004217fc24d925f05421abc0ab885f11ce213c33d82f30e92241a2ffc5410a5e0bb4321836b06e2431c0b78c0885db20c417643618e2a01c2176c91705da0d8448d85ff125619ac20584c1034a1a442778343124a246437c85db0ca6208442e466b85da004444545ff92220d8420082ec86c30d84176449b92560db41b886e886c30dac1b784e107790bb649582ed06c2256c24d88bf0bfe256cafb88a50f0a21fa2ffc36b06de549224dc6fb06d60dbc35889370936549443f449b914a534c40588170eda1e7cae18113048e236a1b0c923122e0dac1b7836109ce0f0a1b0c88b0972071c452892b0bfe2fd2176c9252bca1a941a1892b114a0d84176894510e6256c48784ed093624dca9c817f11b621fc2ee81cb07ee0eb44b68c0f101645342c2858b103a1a34347904e8937229424d8893038e131c87785ff901a4224a61449b87e22434452953b102e1e7c0e6835885db0bb44914417882a44b2176d5e51256229420b887702fe126c2ed85dd1266235484a84b9022623941768ea68937579420b887712560db41b8849b07e217fc33586e98ca61954a88466b8d2213bc1a188a5103a4d74405888f2a7624322ffd5e5082e21dc24d83f10d2213bc1a1892b114a425425c850110162074327836d06e255eca548918893705fc34884ef068624ac4528933212a12e44728655103a4d74405888d0a020fbc374441782b21a442778343125622940e583f7075a202c20b8653278e126a20bc8a5075a202c277892b06da0dc420b894324f6239c32a849b903a176c2ee88bb1265105e45283ad10161fd41fb81cb09de1a9425c8c530936105c3a988710bfe195440e85db0bba24d4a9c88d88bff22941d68811107a202c1fb81cb06c2344c40e85ff26ea19442d8858b0cd6413c5dd896d0226232a3a9c8a5075a205c40581cb06da0dc44698d13103a193c23f810d0ea6029c0548ca49a27176c2ee8ca591ca54e446548d3914a0eb440581cb0caa20742ee88d302260bb45dd48df8bb6177c46f4c2385da3fba487c36d06e2194c32a890e9047208c99b4c098042004c0854bf58df64f925ecc70927152f460e895a692db072c604496b85e63fba3a6c54100421d32463c36f06e220749668689118d25a675d8e2904d235a24b3c1cb225123361b78371103a4b3434488cd1796236a4b1c6d91f5d255e1b683710ca61954afa494f89e213bc4a8417f86da0dbc0bf494d8e16104430648e586da0dc4472927b126924f65e589048f8f1bec452836d06e219ec9df86550f8d232e1b68371119649ec46c493b86da0dc432986552ba9243e4a8927b11d52436198890692170b9c94c4909886e3eca481c5db194923ee2188dee91f33dac71448f39c523dac77448efa40e112c2198f9091c706bc0a448c986820d1c08988dc918f256c5e588fe918b09c4190826491831c0430048bd8bb6177449c953911b922964528917090a24aa452c8a5123122eea9c88d691734c1cae148a58902229245ac5dd127522ce10e8d18916342243cb835282fb07140aa817c915b1a2437b86ae914b0db41b8954c8c37026430d48a1ab2238d20dac1b50dd9222601c855d1111225e21e84531f6122461378d8291134ccc9c847b99c6a086c747453d8f724d0229bce350a820084297853d0a6e0dbc452888925360cac19983312926139c15088c1117e241c45082a51d4e12e445e48898a8214bc3258889112e04dc44848a58026008408588910a8214bc32448978a8200841b5836f114a0acc1528f6d1fa63ee415093a906060c343d188971da522962a0802106d60dbc4568f7905424ea4181830d0f46405c45248ad9eaa0ab47cc48a59f0642c476548a186de0dc47b48f6709323d8a44fc02b0aae2fd40fa4897a02e42c2448c881122d222671a8d2506da22241b888911de608e444b927b12320dc4799854100420a9476f82a10606186420a8916912f006c29b88e3042e0b9408948919a4a22241b78f1f06e23ccc2a0852f112e224476f82fd11c60a3c30c84991e7a2266360864a912315040108890912f15040108f43055a3b7c448c2fd053d222629788a51c6a560c1158e8f21f63cfa443c5551029220e2ae81f49103) (ReplayFast.packedGroup 6 0x20464f4831802614fc88748218de2522240fc6f121151fee0e38dda8fef0b8c7ff47ef8b7241223e3c2f32a511e1631090da8ea707142d4474d878a13741d941138226383c714822119ed172e2aa85ca8e4f1e7c8ef471d82a6552a38ace151d391ba66d582a71c911b4624494868d6b3ac419a46b381520b12358ce431c9e0a9c6d1466b9d463e7c10f8e568caf0724481453f8a8614c429f853903da358ca8294da8c33103c8d945ff898622b22f7c5430a6219222f5c6f30b921ab22cbc6fd0589163600981d701b2482c8fc45458d6a1b1435945418aea08d486e45378bb6074a297cbaf1436130c5d1450588a611047c745018bce2fb221bce35086e38ca233c56b0aa2087c2cb436d806e0db220bcdc90fc6372a1e6cf3106e3371415b8e3086df00dc072836d8e3a0dea1b5c03d00fd0c2e37b936d06a90bb622584351f650b0e223844508623ed20eec1c7038a070c4dc41d38e024dda0d2c1390485065e32b841682ff131ca614159881a0362089cc13182100861a081552635007e31e82f31ee1006e01693108027004c0898159065623d2009c88b02fe245c0aa8013032e248a009c1a50026056418589168027044c0ac80210036007c0098371229e138448b861910ee23d400883291116578c26080991b19044e4988113122e12fc0bf411382fe1a24089417f82b21862089c113114a1504297864302fe245c495863906d6074c0ee82c3079a1bc427986af10b20bb440e436b999633442858cba85db245c0bf85410a5e190c49588a500420dac00983710022042c49d88811d5e040c2858df8858722941b5836d06e20b0c7e6850b1f85044e48b892b0c721bc417681dd09e60564452836f06e223fc46489571796256c34486af10be216442788c72966177c46e82f302250ef636c957a85db2294495817f122e0ef426282ed102e1e7c407884f24be05641b7837112d6241c233849b11c22f2c47592af0646221224dc65505d252ca233c8a5125605fc48b83bd098a0bb440b879f12d6241c2a0802106de0dc42338bcb0b19119e452892b02fe245c1de84c505da205c3cf896b120e044c408883d101a211c407884f1016497c37d81dd09e61abc36586cd0da21a24466846729660bd44554467a36e1d344ae8869117d0ef692f84fd122e05fc2a0852f0c86056449588a506da0dbc1b889051796257c25c82ed101e213c3e382e905e623c4483927b12b20c8c20a84e91fbd077648b892b0a6e0774491893102b21864452892b02fe245c26282ed101a211c37d86890d5d07760ee8401122107760d2891702fe1504297864302b224ac1b88931061618e47eb417f922e0ef423381dd02fe056427484970c310ef62f781dd02fe126c1f785410a5e190c0ac836d06de0dc47e483c9077a13a45e588ff11ee17aca8c8504877b24ac49886f106da17bc2a0852f0c860dc47e4849b079233140bf83ef02b20dbc0d286191222222c48c83e50ca61754a5b41dda4be05fc2a0852f0c8617fc0ee8371077a3f7a0eec15906de0dc40ee87fb12790ef61f785010936150429786430a8a0f242ff88a5087254cc1b6836f06e20ef424a45ff8a8214bc321815906e206942f789310c3257bc48c45ef8a6e24aa2a2c36d06e21514228843f1f8d15161b683711f9210e47e643bd92ca24420bfc3bd24be1504297864302fe03f41b8836b218d05fe280836d0a8214bc321837102fe3f244528fdd02de126c6ff8d8f010a00cc09c8d41018e0124393417f89ba138c280849b0a8214bc32184410a8a17bc20a817e8a8b0db41e481911bed140628083bd09ba497c2a0852f0c860dac1b88fb50a020ef41b783ef06da3ea42f7841509c605fe0bf86b1122105fe48883ef06da0dbc1b8817f12ca21f42a289528bdf0fbc1b6836f06e224dc271817f0d6225944ad887f0a8b0fdc4aa43bd87de0dac1b783bc8a03126c1f785410a5e190c495836b06da0dbc1b885010a8a17bc2ff86391136538c2608fb31f4e10541e4895912ca24fa2ffc36b06e23eec7da84991126132ca7145ef8a8214bc321815912560dac48288fd0c7212fc7dd45458a8214bc321815912560dac1b6836f06e22f2c5e6890511ee18e47d445018a8214bc321892b06d60dc42808fb50a6f18e4498450187de1504297864302b20dac1b6836f06e214047d4846709d22f2c47b88ff02fe1ac4282c87507ee2402233c15908cd14060ac892b06de0dc431c89051796257c27484150cd5126e2a0852f0c860dbc92f8f2488cf0694185c919082a1862176c6fb0a01074e452836f1f9e3f542858fd2832f49f44954159832e00440ac4197925617fc2a082ed0606008415081d30e920ce20acc6e90bfe0bb4181892b0a8200840ac8895111e126c48382a10e92074a0acc6e902b248e40cb894712b612fc233419782b248e4374892b032e251425d830b02ae239a0cbc92b0dd21bc434588a506d60dbc31c84c50d5e21841de88132935056648b84b709ba065c49586e906da0dc423381590c9e55e20acc49b0226137425b850502b2236c2ef85dd126e1ac44ae450589da1bc43458343114a0dac1b7881f1026151428041598936044c31c84b70de21a2c452836d06de0dc40ac850512ca0fbc92085008a0b237c45a88d482b3056424d8907096e1a2c358870d0c721bc445295490d5e072c42f8861109e)) (q (ReplayFast.packedGroup 6 0x6d27b6c98307e629c2117c2eb03f208ba7b4d54713693d9e4e58b8b07e62eba7b1c69b09653d7e2d883670aa61854828904a9eab1a5c0b64f538816169a40dd16d06711ef671a8dc905563b7a0d1ce3d1c5e38ec7078e371c6607942a985b106ce126430a881b0a4e1ef43ef81a29da70f245bc4ecb86921c3464f4e659bb20adc1558f6c907f2b6456d8ad1158220fc56a4dd79cca0ac41528dd69ccb37841558f529c470aac1588f549aab3554732826d1c453a8e06d941501f6237a74ecad915a2121c56a4e99899212ec50c4e7982ce058c0114e71881e255a204c409205d39ae31f8489098a3f92733c1cf00ea23940df80af11b6064a727c1ab238539261a68119037d390e05c80af082538560e88c868ed3075c05981be845f08bc3b48fee8f9f29ec4c18a790f9e4b22340c3f90d01226e1c8889b270d384687383be9c1b09f40df4e09861a429a702c70709b214626ffc6ed1276508a6fec70709c214626fbc1db023654f202ec05d00b206fa6fac0f90c5a4cd220dc61508350c2601683089be715348074c11869e0d346088bea9bdf07c471c4de39bc637cc6ff84511bdd37ce21c843b1be9378e6fe8e089bb702340df4db38d162f126d5ce3d1b1b3d341158d2c9afb09fca8a491b881e0f12321c661024651c4911802311be059c0df461f8c86246c30e861f0c061814376491bab0e190a27ac4f5123524ee27a893a8e4713d4391495d89ea257249ac4f51269241627a89049a2713d493b44a589ea129267cc4f52801334627a94a2952b13d454a401389ea004a64dc4f51935332e27a9344983713d460d4cbd89ea32f2050c4f50141331627a91c6997713d49f345a389ea168a476c4f511d932e627a91ea8c4b13d43124cb789ea408a3c5c4f50f1532d627a8ff2996713d48a54ca789ea5022652c4f52079327e27a9404992713d482e4c8989ea47b2643c4f524e503ce27a80f291af13d446b405389ea014a642c4f52131215627a885498e313d486c4c6b89ea41ba34fc4f50d3d314e27a90268c2313d430840e989ea03a2376c4f50dd906fe27a81be98a3423cac6469d838a1a7488548b1838a22c43a94c49839e4fec0a443fd85ee1224753406f8792012403783fc986313d449d83949827015411a918a95030fdc54045a18a6a1682608cb3f03f22c6a2d0c52d0b41303e1378f6a981300ac023821d00e130161198cf897f303b4a054bf58076042a5f6c7af0fb64d625e9c02d26312f3613592dc8f6b117c59e87b525bd0956138825506712f2e2af8f8c885f10bc1d9473f80e21cfc0824bbb826e08f25a7d395174d2cf622f90668613031c18441a38746001c0d14af1890e2e8227ad0fd09ea31c24efc2f7264113e62af8cc30c910116022836089eb13d427c957e907f07342438653107d274657684bb15c926e626284b915e125ae4e884c513bd259600a807e92c32a6431d8a9692bf122487748ab990e22aa4aec08d027a56ba486d46b248d15be2b7856127620e52411d2e7045a208a20dc0e50882106a08ec90d023a11e24adc55f276d148e33783750f521e9441b87170a4505460a8917692b3026492d49578e0a18324aac1ef03d60bf487b49539aa2361c1568d7c8eaf1d5c60c49518d2e51ba4a7cedb1e620ab4718494b9df638a41568ed4928f38046a38df29233130c48c494599ee1f369288d188ee70ab475c473ba0520eca065c1cb014e1bfc2ee87cd0f8a479c3b9873b1072429413d80cd01964b3c3008047004e16cc2a582252379250e96e9013260124fe6e88dbb055a366a49ec4dd02c224aa49dc05f27dd1ab6379863b05e61ab48e7937292730bcc0e481d2926f02648d3493591ae064a499c8f5032524c604885bf04c124ae0e88192924b02f401149238396552248dc31f037e09f488f471d8d161c7248cc155226640fca394917a8d60fa42bf491187ee072c895490f87ea399a486c477248e196414f4389a64a0e22483c5390a621692482c54710aa167a481c4832ab5240601480708e4715dc391483f85e6550c41f40138026485a47fc013247523f60098c848763004c1d8469b80261a6a1fcc01307f105a6009816891ef004c5a748f5802647ea478c0132b8123b60098b3c91d7004cab948e980264f72432c01310c9239e00991f891cb004c95248e18026489246fc013254d237600992ba91b7004c8e648d9802642f246bc01324212356009900291a7004c87c48cd802641da465c013212123260099082918f004c80348bf80264022011c0130045151e0098546917b1aac28f45ef8bde07ac8938b37117a04dc45f48bd83d6449c59b81371b5d17be07e85ef03de22f46ea821f1183378c71348bf9b36087c6e648bd83de07ac45e8e1d05563a6245ec1ef03d60adc70848bb8db2174a45acd4b04da38323a6c74d077d22ae5f58c5104463102454cd5f043e36120dac1b3036905fe0e3817e85db111c176488988722222452c5dd11810dde0198376913714d45e94291839a2eea087c10f0521225603292908fdf51e43f748838072220a449cbf918790e3e05e838e911f179c7af488d81ea3222445c6972941221617d911491030724a90478d89ea1e3243fc081186121f60408c6a90f7020464948798102301243bc081196d21d60408cb490e702046244871810232e2434c081194d21860408cb290bf) (q (ReplayFast.packedGroup 6 0x372415b8f42863f0c7c95b8143254e06ec698431f83a20c7c60f888d254e0d341758c5ca54f307c88681d10eee04b410c9319120e330c03c807503ae0b7c16c8fd301a206fc62080f50541223618f87b9263201d44468fab03a22fc436c840f0c1922360eb8258863f086498c93631986443403a81d703a2050c09b82591f564a9c98d870d05f648549908dd920da0a744469491264a5534765831ea64b0c4414e532183a247ea98dc1d1263220fc0a181d704b204ac9039445081e3f4a98cc1d126321b942f185e5166e050ca22934b256e3a7298ccb3702861e440e891fb2b111dde5588aa50eee2b02553cab5158a1ddc553530b80ba084a984cd9b043e36ba70ac33f1c2a0cda983cab703f22aa2980c6fb0c7a52fc4af52eb996e483a8fdcacf15aa122456c4ff3a3c22bd27cac6fd06a939e637091fa8c870d343214e5181e610b25fec16311cd2fc62408ff28d6b1ad419f422197d62ff4110821b17e13446724808f11cd0bae6888acb05d62ae2620c34b1cf12ff65f58bfd043a3102699ce511f2a08ac69952cf8cc21252964cac12ab62b5295dd2a908561a82957c1f7042231c65f58c70a54f1b9c9758c6d28663fca952cac123c22b5294cc639061536c69ad8db0a52f2b6c56089fb18de2b4a949c60721ea4fda486c90d22694a4625f8aee9d33083c14b80228a5f14bc74c8a21097a2ea2945ca7f14f213244f54e799cf2404a940d29313dd026e019809b06ed49f62159136914f17bc453527789922852751d4c91d4549ce628928aa31b45b42164eb7998a52c42a34d5184363ada454c8a91aa1109621290289ce7179c7395123ab5a35323d8ce2b1e1a0ab476b4399869606fa0e8c40f03a2182a02fc05f02360e622dad18d1c1d0ffe1ff941a89470ecc25183c4810f023c0b483b2809f16d404383c90f62013a7cbd3b11f5539de463802301d20522685c5bd04bd22d64b490bf044e088445a8d0a83a3099c2078d630c3239dc891906101661c1406d81d1067d39de9b19499232531ee532955b14f111c649d8471037d305660a8c7b04de30f2682ca511de530866109134845b39dc1168d0491233e5c4488e5091ef0234131826102c6179c47b525f975a2cfcab28a1a9d17153c2a58f0a9cdb159c2b58569072a3a2a6fccfd305b934262ab8d089b47368c73682b31bf1497687c82dca4b707649f65255a1f246aa912c1392449173e0db85cf05154946046943aa4832b841e2519f89ae467a91fc41f27ed48ee1df83c509ae4e1a91cc70b03b65292914c5c10a8d489609d8238a417482c11c5223811a098a90ecc9f20f5485e87d929e8cff1be433f4be38df61bc45f145a38abe1adc2d152158abe484665b8644a41715d465a52078ae652c28fdc5c107f147e637091f8a133426460d51e78b7a479a8fcc5c121f11a86350946ca3db1c1430451eb82be47328f3c31504bd473e31290d2a39b050409d8192a03b0ea480e51cb96de18ec5b6511f96ae447c59f41ad835a06ec06a51c78a5232d26c9cd930ce236528e1c01d0181198e65b86490a52198a8dec05d041d443e6388cb4891f195424746b98d72443a8ccd30b035646628d3d47f084d4666a4c8533196945f687c86eca2c71b8418882dca2bf0d3c143902100b244b28a5c0590429332600a8cc8a20329ec53f8a7d13d6440453c5145aaee299453f93d714f1436e53291e114f137ae72b90db1bd544be08c827d05c144b66388214823b41b408e512b88a6378a837cde308ae3aba664c00b20dd2df6664865d0a8d2cd659a8b7c9ccb1954722c2e928c537666ec8e651c8a39ea4ebc53b04c525de4bb89b713a6520c4eb51298396248c3659360a23f055c5d6496b92d612e425d89d6a1270d3c39190929fcf4a047f35115893e4e1a887c6bf0dd9360e6c1866f1b092b8657083bea20f441c22984551ef9441e7bd84571f3943fe2288de6a1fb379c7ce84431f1d43e632f865b0a8d43be35b86ec854714ec15145bb8b761bb286dc2ab1eb1436617f8242a17b1be437d8baaa07315a481c50b19a2603ea854c5db291d0c7e376831f1912198a852c3130669426618981bea12b2cc41748b6ca1230d3c4638768a11f0224060508b9722544c50a50838132283a83bc129026a06fa437c57d10dd41be00b88f6800b1134a07836d0f5a001439589009b4739b46d1506780ae15fca01505d839e209282cc0ed1b1541462b4904888e311c41c950498a9e50924aec08912b940f609e812b037d40e62a792152835409e164930ca04731c410b5013827e04b40df500f91ea06fa761c0ed00451aee0aa86890d75230676188c0a017158c97d48c991921b0a804c2b1056a38f2803c69b1ee1400e29d829c966b0ba459a4fcd9f9a265a7ffd5691e5d3fce9228e9c9fcb06b40dd80da9faf1a6c2564fd5856238c27e9c6d90dca18327e8d3bd0e7939b615882b51cd93f3e18982709f9b3f345664ec3856e44ba135ce371d8609ac7a34fcd87e62b527e4d2831df13f1e9848c189f87155c825905903e93b461338d631da243127d9d05911793ea645f84789f4f09bc2d88782830716c40c14f99811e022c6524f9196c20fd45b54f798e1a334a3dcc7b91de53b4695493869b17322414f4d659f5e15c42d244ab89563dc26aacd551aca362c1348ed09acb09ac1378d649ee316ec1d944a98952) (ReplayFast.packedGroup 6 0x37a472a82ab1ead47962a891e503e94d869b08270a7af36fc21c8dc6a7a30a24a174b7d89522df29bbcdc126ee3c6a1ccd51b0c4603d607a80f107320a729e5c2b71c694f269d390949dab36f477d82af1da94f1e7168e332776389a9e1c30d1ac54efe138832926254ef67b589dea76f38a46de82ab1da916eea668cb68b6f16dc2dd527da4fa3762677ccef07654ec62d98e1ea4d3099c934449f893e10a295fd2bf006e00cc6a453a7a012366c9cac2b31ba14e461558edaa6ef0adc716534d9c5e0adc6e1446788ce15449a64fd59faa37129bac0a1289232129b6c21f1d2d4d8612683389db338bc76c82ad1e49190e32181ef22694d762149136a6b341bc150534b9b8a0adc798516ba0de4e12574cae9133524fe10f8daf05563a123bbc777127d3ade8b58eb6a68f06ac1f6517d869a45f2869d0d3226d497e128925ea57b00e495e494d8a6614ac4a653338cbe46426d9ca7f14aa29e46d989eaa64b2dac7538baaa6431bb48da9266a637131c2628a208f9f0fbc3e7531980ae508a944d5bb1c752ba657383f715d149a64988d62a22b0efc88a83c4a33f467c1e24fdd88723f72748cefb1b7a115c7744a83a512286a21bc4371b351f8e3f18417089e3d22540ce911e8a087c71b4985a4d23c223fbc7f72abe3bdc3378efa921f26145418985121e2a02961c8d905154afe6b5802f1b7d4af60198d4ca56f082c47052a78d4631c2934ce89043e38aa144d2d300aa4b440598288a4bf08342a3525d9b9a38e41558ee2a4531f6c073489b8a6a226a90bc4cb293d466608c94e8803f121400f4021838a0082476c1cf11d9317613e9198979b155c5e640cb87ee032a47fd2c311fd237629f88dc919b14fc46647b98f723172315c62b26492f8e37c8be28ed30d3c3b4495f8df6257a8ffc40b23fd31c60fb8c709173070c45c402189de008254ac349152932e61a78cb8903f18ec40f51478df2451a895c4c129711e0e137878289bf137c93451098cc251c2392c1cd0e491b760e786dca12b36f471482b71df509a66cd8db904d23522747c1f91ec1013e7898ec11e523c7c0278e8e9c2338ac785826f1ad5368e6cd8dcf04de35224efcdbf1c560aac76b49658a7e4422177c9df16660bbc5ba494d8a76384241fcf0d1c560adc6df476b9e823c14760876b1ae51cbe6d192be8947128c1df44118e1654aa204c00d12c907460e884110c16531c96b81d108224af43858409129a4f4405783bf09ae4fda207d25d03d60b620e8c40f03a2182a2c8d2170b49074620781d1299216447e9883f069a0b842ba94150e5d4246138906f04c90746207859103de20fc2c6800f003a03d414b909103a13ed621e912b1f69074630581d126c6465a837c30d04e120fea4b906f107d230686a84b4907f1644a4b88c1107d186684a82e52a05164630c8590a28b189423d4a4b9512292c533510d8aae41922c8c591298d307e19482648b23525c2a0910d03a2164496b8c1e84af095c1384c1f84e20ca4914491b81ea06fa2c8c591298d241e9a391f3209516464838c1f14a216423dccbeb043630f22c8d49725ae074413894970a8244344838c1f081e246ca928fd329924c4c193859128664e1c24f957b08fe4514abf87b894df00740b393a6948f294452791e1148d294e75391e1096e0fbca734a4794da291c529815714dd2a6692f8b6894bf0714a9795170ca62932527ca4f15322a5c0ab8a5e941b283450f4b0385364b1414e4afb96522bec59381571605447e88f8bae9823304453c5229a62654928d9cb6d09122d8a8aec8bf08f544264699228920f241ca4b906f846e531a483c907298d28365068a2102ae282a3a5cbb5143e1d2c5ad4b43963a07e45a14907a92e075c2a0910d02564d8c0e8830106920c8448380d104e206fc0468264920f0744886890726c6163400e91969d9f194c7674eaf9a4e3a4410e8e369d333abc83791091bc539c627e957e9b131bac1384b7d81e633e247bcac105e62b620e8c40f23660742460c201221920fe20780d92992304c7e982de81a7034c06881be8f232df4376425980fa08f20e8c25903a228ca3bbc0fd11811cbe89e81d700ba1da41094259881e096406c431f8bce569212cc1d7043201d403c872f107e44340e88259183e0c7c372877684b3086439789071986075c12c831f0dca178c469855f254d0c7e738831e8e5f0c7c3828219263239cc397431f80f201d40eb8219063e1e4441fcc1326c645948ae80b311ee39223c8d2b704320c7c96981eb00f201d498d811926661e448ae80b30ed202344328c4111ca05b407a92b105b91e46207931b063e07ac95b8219232214cc29492551ce61e440eb807500f24c8460f81d1232608640f580af1d32362441f534585ea0bc45655333a636046495b8219063e4b4c0f5807900ea075c999915d01661da40468e76a667086418f81d700f24c6c08c92b7029207ac8c885290a66495407688df1c92103ca0a531b84320c7c739879103ae01d499092b7183e074410a82eb263615f40968bf11de54ade0e8831f02564c6c0a192b7292a01d410c886f03ae4c84922883ea64309642bf531b84324b4c03c8075042a083c299915d11ee1da218fc21903a2443498c8cc3120e0c7c37285e30bca234c2af92a7183e1dde7d78776a54f07440a18137288a4adc74e888d9c6a)))) (q (q (ReplayFast.packedGroup 6 0x120424751318aba393c81592f703fa12049b18b7724b6180c30283ef0226433c194827104ca007465d90f714a232c486d50ffa7ba4552867c11303fa120492d81d1091e044c99395d096ef496c5bb90ff047207f4661920f22624c9c86751318c9a441e528894a96ef496c5bb81130472294487b9471299d43fe0a58b7721fe496c11c8a50a1ff4c9caf481db09292dde08982391f9228ca5a5cb4b05ca2dda5a6c93b037e30c405c8022966b2cd417282f31699433e8ea849494bf472452f5083a1f23eba824c26711e5157611c925b209229440898e291dde3ba468d90b70aba01ca824cfd31f5d123e5328a7d149229fc4f5848f14e5401ea25851e9ff7131c7534ddb8112376a55ccab922613fa6a4c909885cf0bd41738b469fcf03b465d4fe3839254ba7d9c8f120b5129623584a49f3f234c3064e13a10626d26f6c9310785172e2e5837c9b0335240638dc49917384c2fa8d811915377e8838ddf21fe37b275bc53f247e234a6c0cee91d0e480c77b4c8b991636126afc2af1ea1318e2d98c6299b73da45b44c8b99b636040168d5f0ad636148248d8093c31a6419a478d9462556c51d45cba08a172a2cac5bf0122401c3c841fda4b63adc4f095c9256207f40fb8beb215e1e344f092b10c1607f42ca92732aed1e3638581db0f1a240a2cad45f248907f64f092b124b63ebc5288df9205627849588faf1c2617d45218a491dd2346c7438ef703fa3e7c0168047219e165248dc91b1dd1278691c89e091df23bc6454f87a40e151c1fc91449b23189421349e1a4b634d46c88575029644f40a681cf213e08548c585e702f237e48d2932b13c214b49c6855f129527868a082510bce469492d853f1f0e495464487050671276e2b090fa93b33fec4ed89d9090a27827c3c53f24be450271fce3f0552398a6c8cd9124b63ade69a8ef29c974914abb4d91822655d26a1cf511c960ab47be48ff8bce23fa69ad5d314ca34561798a7c9a0b26fc5c883f316fd2dee2ab8fb303e92a762d8889e9473573441649db8912120c4ed4179947205e49398a32952f005ca124a899f0a19bc7c342eb85d634520bcc5a702f2102c208817894eb037c1dd93d294db1fdc53e4a3982f20d7c8578df903b63924a3949bb930602644f5498d94f6172453f490398e24c2a448c57f1fd11f1e24484c729a10e1e08d87911d6e1b941c3959e8443046408d8d04838300fc6534179a65637e411090af1a6a05e47fb905d0382432c3e38a3b147a28c451c8a3712fa0fdc48147c79f9249fc5259599090629d20e0c1790662052c6fc932b215e41747fb87c70442064419186472aee293c0e089bb147d07064488d911512131454e4179a196350c69a822102f228ec51e89e5146225f48d684c7146d05e66a18d3502961f1c6fc822101fa42bc7e48a511c9207047f18a9714da27e454d898d16f61c0c8b0893701321e740ce81789fc7506433a927e9c8b131c8d64d439a6a1f1c6fc822120e6421c8d781d920fa1c246a18a3b147e28f44f28a2d147239144be4d439a86191c3fb4e45890e0eb41fb880f0f0239145208325145e0ba491a4e458caa071c7224d43952e27e454d898d23762a72448c8911a863f9a69ad47f0f8e34d26c8cfe31cea09bc6c84f6d9eda29e2a3fcdf90f8e4cac11090af0c16496ca3f8ff720ba3412a3fc3ef03a228cc53c8a7d130629c44f58a650df602a449b54798236491ca588214a8df15cc1f64d05aaee34123e3c7430b060884a378ff728f255dc93f8a3f146228e44f286530f8d51e67fb87430442410ca388a32a8df1d0c110946da8e628ca3a1c1d90e8544c651f82e9145939ae53e82e9149137e60d59130937729047358a36844349cc11085a72802044c2ba90fb227a157c0a681ab039e07646fc86030c0a51e4a368e9d2086198481b89bb0dda429c18d9140a8db3f24a38927928da51bc6a35479822615d489e814d03b250048fd947394a23f226fcc5a7022615d489e814d039e0764a0094731bf251c48fd54738b4e044c2ba8fd3227a05340ec940120022fc4ade8fc8a8e34f0c19a546f844e09bc695546d99b2089c6a64ab985ea0b9c55c5469996e1922a00d4011de5518e51d8a3d146a27949bf8a36a8b30fac05e918aa8af42dc77753fda1f20b7a7f4d32707224ff42bd82de9a873fa41378d929a67115c955422d9a6608b41148d42a893271404c8a1a9fdb15d47f6543b875e2592a17d2db077d509600a816d00b9508e2b090eca81f0034808411f823e4322a05cd2b19ee09bc66c5409805a01b27cfc54f0aaa3e7a6c1cd831b0d501631b8818a8070acc71a4d43844e350aa00cd25044e38d29ffc62328b54f9e0c2805c9c03486c23bd037200211dc23c857d1c8104864dd820f28d6084409094b09bf717748a64d478552389a5f0c0f105412dee54b83f71319251ea90835716f62f82484d3e7172123ee6a38909089223ea484cd471212251a6f8cdf11bf610e470053ef96da163c5b543f197222e4c5b183f116fd4f9e7538b629233105448c474d8e9a490272dcda51cb53d767ae8e5c87e30fc443353e587e255620c7c18f031206fa7dacfb51ded16d62da8e94a7bb1adc64f53058bfa373a8fcc6e523f1246e8e28e2881e303c448d4fb58bfa3be274cca49260a29f26f1ce991bc611547da4f5794662b642c78ad69bd3) (ReplayFast.packedGroup 6 0x2f6e5ed8fc11f7e154c7de4fc18a9615347e05101a20228ca3f0c7e101cd54ce4b4891a8c8b0cf462085310a8619149e454098236052284bc02d212e5022a97cb371145548e16c82dd0afa03726ebc1ef2a46237a358cdd70d615396abb94e49cfb39f453c40f7941a03dc88f528da51a3be26d6cdad078554b6a1582cb03da07bc13886b4894f08f40f582ca885f2ec450e952d175503de98f874b0b1e54b2047c0f7011e129c21754e594a2436a5fecbfd1ca5437633a94e485470c341519490a0d70d24a15906b2379400e73e91e127dd3ace8379003212139f65d6858f175513560bb84d4851301f496890dd05121da4299922297fb39f410d8eb282cf059c5fe4b4fa32a46c225ecb4f090e285c25e8b98a8eb17dca3a5529982a306a983d30714753d467808f511e510476923811ca9b7080491b52a799d24a9c69654a98cde536a6c5d4a91b15549e7a18edf055a38d2849d09305152bb655a8aeb15da055c55f5525818e5652a8dca2f148228b40ab8a3eaa232b148f08ae6a9c70a9476b4f51889a37126cac43d1eed2f9631e8be49aff3df41568f509aaf36546bf82ad1aad2f0e27684f109e62f0aa0dcf2d1c6208a477752c3a3222d1c968508f98e2085a5afc68b16bd3e6ea718f2a9d8709f48474bd59f36506a5dfcbbf13aa0fd45ea48fb890223ea212c53f258505960b28424841f01641074be389fa2f8a62ec1b118b916e62dc95108957023c25548c183de3b0a331c69b118113d636c866287130d2c27a436586ca0e2273cc6e51cf134460eb8d108b471af42d146bb89861aea30fc55f0c3d4c0624493009343175c2ec8818933326844cc899f07ea2b7aa8ccaa323c22aa2a8bcff51ef92f9e7748d691d76346c77d8be71ddd148e2a6844b0a4511d623a81beaa2736bc74b44b588d612d2a88c28129314e7e17e95e8a26308049934b4b8db244c2241c48316953e6e019939e9f0749cc876811292e7072c4b94a8995123e0a7c9cf9d1f2619bc7cd550381e20a6a8d1c6cd23454a9e15b8cf68fc709fc8c5436b80aa0daa20bc7e3082e3d0c22a8f3ca03f400480f92a6817b0fa4a3580bca9d3516c0c94daf9b5e0adc70754e78c2a185c76e54e39a4e031c6ba49dd9e6a372c2218f48841f09f410749d3840627724b5c96b13a5536e71c94d1855a3b8a7d4c0ef1f5134e669c8300a6774cd429a933aa99f163c24854c78316061402947118a1e1c424c5c54f1315530e16683110dd952e678491c51c7152de2208f00a9673c048e28e30a9530d2c14d54a5a9ae528e6ea930d97264c34539501d8046249480e544986420a729e5cf6b1c714d769e58dc8a61b163c5ca50c1801e00ec9ae4a8586ba1c424fac9f5150901ae015806a952f34ec986498f952e084a4bfc97f1302055c4c74d3ba27e34ea5a4cb49017602fc1c94d3ba89215fc29490c09a5f34ec1568d2ea94338f474b821d1a5935161fc92449a7f351421f8d3ea93f449c1648776a63f29fc98f8a78a93b12245cb549b939212244df428590620a124eec27f11c1274e4ee89d293c7071c28449dd93c612fc4ee51c3a13e329c8e1810aa92f33a41558d18a927431c8368776a91f5544a25548d8efe10f4aee548991f61dfc79984391e09520e016803719cd51fe024856908ba0e2a7edcfdb172d51ce7158f09045634722ddc5bb0c9151c690d90372619517e11e82fd2619206e40d852ea04708f417e90229a7343e494040bd87ce0f9405e8d38a89738f47b58f0ca89344fc2bf88cd2bbe0a12a12ce311ed63c029fcc20104793eee7dd92f6a7cf10c4781532b83ee083c5f5932aa7bb38c4796822b1a414d16aba9562a6574f9c84f53119062408297bce371ed63c1a7ddce371e8a08ac693431da16a1b9c7dd42cb91be46ba0dac2cb059a0c740da81bea54f51ac10795a500b20fb27dcc98314f60fdc53c4be78ab23ee25f1cbe30dea1bfc5f3492581722492940d5c5060129162ee85db148949be50f8485142d497e2ee91a29fbf051c0c6c18d030e06fa18ec1bf063a2f82314c6970c513f764e58bb307ea2e2a7dcc08306113ec6953821287bf0a6c689829d01e20f7ca6642ed972e28542618b8e85870bb41618fb908a23ec27dcc2c31fba3ee2542d28115093f6e25d8b8e9f77046c23d86d924bd0bb67ed82ed1f7610cc7ef525f8dc21b943c8523f8c9a0a7c08a81469b5b03dc6d65235853a533468951318dc21b94373879081eb03d414f4fb188763ec27fbd345299d3d5646d90d696670844638869916652d1e29485330a6a4e3492a4b3383ee2fac108820f237a31c400a80171ea9292e0c290e2944f289c04c89d28abb08fc0bc44b58d3612d2120c1911d5107f60fe824124b6157459942e594960bcc1728b469917022c46d4b75805a011c9884b3383fa322a525cb3305d22dd2177c2ef1495365e33986751b2d25660e589589c27384c8ac9448937726ec519455da5623ebc52841fd83fa47542ae4b77a4de4fe42a3455d9fee15740fe8495264e12045bb925b07de0c9c19981130472291a7fbc1fd23aa07f40e790851fee496c30c957f1de507f611c81fca19f12547794cc593920bcc4da4a5f823633120fecb770aba496c1f7858303fa330c24091310226433c194938d21ee294486d89eb14ca297c53e52079df23ba47148c0f1ad1480e0449076a28b)) (q (ReplayFast.packedGroup 6 0x56045a140dd83ae0e0459b852901b916360e880fb0b4e230c06c94c901ae125446f8b36891f074407d85a71186035ca0d41c79186075ca64941509f603ec45189e5122e071c46181d701b6036403c94c901ae03ec240858d147e1f3c0ef914f091e29066eb95228f9f53240e880c3092a1f3c52086e5198128fe4f288c303ae036c06c813901f64d9ca78846914e626f486349e5922e074407d81c71186075c06d80af01b2532406b848101860e04294852b29f22314a7890910f9e548c8a7848e922f03ec45181c701f6230c06c813901ae279451f94c9122e077c2498a7103ae548c2158d351bc129c60e380fb01ae230c06c813913ca28fc48b914f03be451248bc8c3038e16340e880fb01b2075c06d8139122e532406b849511be425c52084212af6378436c8cd314a1290692193bf077d28fe0e885a704ce4c347d691c51cd1279696c872e922f169c9b394f108d2371479685291e4e4c341c094b69187035c0e38405081a12544618891208649ec07c862d26b1230e0e380fb01ae10142068495122e07442d388c300ea01e406892d1166e29e453e8a7113d629ec53988a3149213b485e895f0bb6310432a880b102e29543cf92cd184629fc1978a64918703ec24081d113ca29e453e89eb14e6292485e895f0caa39ac46149fd8b4e4c341778ef693cb03ec06b81d10b4e49ca48bc11b03ae0d3cad380b30a7e21948338bef27a2093c47380f308fe1b6437086e518d646d244ed3bf078505661c98391001657c207bc32f0c8d035e07b814301f6071c0eb80d72b4e50ac0ac80d5035a125405780b104e2227432343a3810a0e8a12cd5511e9903de0a181c701b20fbc0eb80d5016202bc0ac8495035a035c09782590ed2074407d85a7027609c493380f7113a2a144819127122e2636190931e922f37541868338913b0cbc194830104ca14cc1098c31226a382493d40f785c603ec0e3848103a20a2417d832f064203da322c9eb07f3287c2c78a1c8513400c86d42598362050c8d740fba36202cc05781bb0362071c03e81d703a203ec0ac8495048635545b89091208503ee03e80d900fa05648d882fd05fe02cc05781bb036e06c403e849504b20eec09d81c7008254b41388eb301f6108423584e90d720ca4a8a4259a36202d424a82fd05fe04ec05980b1015e071c03e8259042e15fc29485330a6a15f4abd8289008254b413883f907850a261da901104e2003c8c6826484b346c405a81d1092a0bfc09d80b3015e06ec0db81b1038e01f412c8bdf16e20a24020952d04e242441e180fb07f310849c3428983a22dc42b0950d04e20fe4132932106521c4212ec1eb1139071e0e3825d051204e40a192a305d7191c9e441c783a2097403e85a7051204b40a1849511be425c3228f5705d62f645678b3713fa28fc4f28a3b145a29040e3865520f1227659b889c91bf01f403c81d703d6245c05988df179e4b44a3b9522922f01f496981eb00ea219448b8215200214d42be8d3108fd245e03e92d303d6075c8218bef01e2344448b464584ba074403e85a70286120459b8bc517b2191405a898c8c8b09740a18bc517b204e403c80750c892f160e8825d00fa169c0a18b37090237bc05a8bc49ca340446b1852b293137be14491929bc337847ba84411f1134c60eb88651ca10a2612e807d03a2169c12e80d11a6209740a1807d051237bc1a492d305d537be2028dee85d707447ab909705d63bda6f7c25d03a201f41448f57092a04b40a18def01a603447de4def83a22cdca31428984ba125409681431bde4e2c36c8c1501a603440eb8405213207ac2bf816710ca11fc14495370e91426660a943d2132358a6f7c40504ba04b460a80d3092a03440a1807d03a237bc7dec1eb0afe059c432828917df2fbc8214def8286120459b8bc49aab482c121465d8cba26344f58153064a29525e2d59b18f527fe5ca8b930b1e37ba32eca7313d6040ca9e407399e21ec4039894484bb0364206849504ba074432e85a703ae035405880af24e602cc4ff934f264e28cc9398e6b1f9127fe12e81d10cba169c939943684bb074432e85a703ae035405980b1015e27fc9a79127293214cc12e85b9016a1204a788bc5064a3ef25e2c0d907de31ea4ffc1d10cba169c6b182e30cba03641f78481254a21b60e88f5705c6075c17d906b13f6449c51d8a37260228fa32ec1d701aa02cc0e8865d293214cc295859f0486075c06a865d0166526429981d10a56167c17e8c5d0479197606c840d0cba120412185831ac635545ec8acf15b227ec56a955115b621b43658bc493fb27f426384c513fd35566b180d907de4b22676c0c31aa919760eb80d5016202cc05a954305fe0bf409d82e3092a50ac0d680d909020744061833f066a1ad434c906d2af61b64372865d20464bac887859f0a920fbc6b195110d860eec67655439f56517aa9eca7d13d629cc8818a78a7cb29944f58a73116229da877c6bd21dd27f657b84cb13f913d627a86ec931b26344f58a7b14e229e40e393e49bcf3dec2828de6aa772dacaad8baaaa732ebcaad8b6ea20307dc5f595e921c632d24f0c9e10d85425e99384949aab3f0485f87871aaa012484b49bd8a5226f27e0cae72ab62b127dfd4512549396e84589088633023418c89d717c136c65a5847e99db33b46d88e5a9f7b074406187cf2201) (q (ReplayFast.packedGroup 6 0x42ac05993c880eb023403980d100ea06146524075811a01d40398381077614c49fd8e6680eb023403a81d700e601e4059807d016a034c49980dba1564f22069c1ed1ac6097205ac08d03ae01cc059807d03a20cb405a81491892046485594d713f902d60398333011a034403e812d2026063c47285310a86192cad588a6816701cc046814301a629ac09b807903ae074406d80af016602d407d838125b214aca838e512b460f3207dc073011a04dc0699415125612dc0eb80db016a02cc0578079028629ac03e81d101f642ac0b340fb80e604dc0a182e303a20c9c196833307e2535c687919681a70234095807301a614fc472408d81b203ec039808d020e042416581eb29b903ee039808d020e042425340d783d654ba046c1d72ac201cc0eb808d21c65314285892a811b0b9c06b812f090201cc0eb81d127d650ac04680b3125612dc28580fb09ce08bc17d832307be306c0e8955122324b2a117c2e307de08ba173c0d700e607441938bd1065a0ccc180871100e6075c9f5942b016202d4495850b127a12547d891350cc2429c93d8c310d4637fa06bc0d705fe0b8c24083ef00e60744a15808d125612dc28584e7045f54e4ad095512a7617247a740d785fe075c9cf82e309020fbc0398327066650ac49584b70a16074488f932514a651ec5b6881f16dd0236a1590ab125501ce2f7807d00ca01cc0eb80d7011a1b7c2e98c6d03a255d45f5834d069e0d246088b43091208ba0e3cf6b1a5d023604681d1080a17ba08ac6cb0cf102360eb8073214617bc04681c7022a4b649e441c78bde01f40e8808d00f2035c09293b302160b6407792d1166e071c735835f03bf55d477941158bde023403e80d703ae052408c92d1023604540db81d100e6077c06f957f05ce49f4323932d07321b047378e231be10b9e53982e714e62c549868ea116750b6616c93332355077e9e480d703ae052408c8619023601f4032807303a2191c1cc87d7045e55fc6f481df1bc9071e30c89fd1de63bc421884351dea42ac77d408d811a02cc0399192811b01cca0a85ef00fa0744046812b026e01e403980d703ae13ec0df858d02ce191c3eb92d91ea2568c54181031b45059e2c694d71ca23d5ca32408d8bde075c03981c721460e04295808d279a02bc462408d8bde01f40eb8073038e428c1c085292322158c298852d00f204dc03a80d70602190c35a81b102ce2f840468dd88d6b17bc0eb8073038e428c1c085630a5604dc72480af21221dda117ca7316c62c549868b91045e2cea0e3c1d700e6428c0e885ef026e01e406b81c705f60cbc06f93cf06ba0c84a82923524823a8a0e3c073282a17bc03e830103ae01cc851813700f2035c7248271038e1ad43eb86471bae1dda35ad57f078a42ac446467f8aae55b460c45ef80e60362046c3390fae55fa039c1d100e60234202c07d0b4d0ffe4de907a80e7035c0398c6d011a01f41ff88ab081a55d21ffc08d00fa4c5c039408d835a01ce0e8808d00fa169c03942c3954e28da039c08d01a201e403980d703ae0b0c08d83fe85870234068807900e6035c0eb82c302320ffe653814885870234068807903ae329c039808d07de035c0eb814900fa4f243238bd9137a191c8558e410d7a542459b94e4811b01cc06b90ca80e7035c0eb808d00e64b5c2b092db2ac101ce04680d703ae01cc068813702560e040df8405081a14b4298856320a634c40b38be12a9a0356abf8dd880e702340eb83ff058600fc03980d501663942039c3ef00e60ffc206886d01e30b8c061408d80e607442d380f10256034c04680730bde0bec09b80d703ae0744a7986b5116e3d5c33f81671baa4f4c360833c8d6b0beca79812b026e529432389bd064a4eac6b1943d183519fe7ab91fb1c0517be171833502ce05ac2f793e481e3074403985a701e119765b188671721163656789ff14e5123e98681df82061912078c08d00e6075ca1a942b09f603c420681d705f641ac89381d110da55d432e40f1881a074406b808d00e60b8c1f780c3283249fc986858d2ae9023603981d10b4e123c0e8950501a2075c09581bf026e01cc06b8271011a239c07880f303be03dc89b94a283bf1034247950501a2075c09581bf02ce0ce4138808d11ce03cc06b8865026e0b8c1f7867f0d8252240ef467f87de44dc0efcb912116077a2c6c6451cfa3af49f7448f87fe074403985a687ff10340eb95a700e60fbc13883ff05f60cbc190906b224e4c7a1ffc2e301ae074418081c72afe0a2479f42c383ae035cab041df90ce2d8a0e3d0371c122432039c07303ae01f4ad380d729aa50ac5a792f9038e4b6a039c1d700fa569c03940c3a3f64a92039c073081a10141f782ff067e035ca6a807d03ae50ac06a81df01621afc35e9543078649a449891fb0d6a33b483682c280e7103406b94d500fa08640eb81d1018646c4ad380af01623acc1ff864700e50ffe13892670652227413280fb16e2408a0efc2ff067e0cd434c80d729aa01f40eb81d1285650d43b4910f047a40b45b8923f1fd21ad20e3d1c7047905d60148ed281f71afc54240dda1e219fa06bc8c303ae428c7f281c71186075c06d94c901b204e403c80d701f612040e885a7091e163427e81df229e037452081d10b4e036406192d113fa56f47748ef71b7a35a4743854f07fe19149f7845702ea) (ReplayFast.packedGroup 6 0x5254414924924b60d241978127236e07649b184a72826306c6b18aa514662ac455e81f983f20a3c74244a7894e3fb2698c0f5064a5254414924903a2496c1978127027604dc198870d03b218348308fd3205e10443758d631a6211ec6ebcfcd15e63ca2698d2e91aea56544a2894f19e21ec4184c41d00060c22414c0f5236e1c341a490ff105123fe8409424905303d43868325292a0d240ec88290c06344c3bb482983a21834830902f10521dda07ac3490e1a34c43019215292a46dc07a85610b4a3b2c315877725f203d23a5cd630e9503d63868d3101ea0d24a4a8603242a554493c8dd48e972fc4a9340f583b246dc69883490e1a180c90a80f524b604ec093949520b2375c29483ef08161d2c196808d03220424083914b0786549c47f926923f51d2e386834920b248542c182e32a4e554493c91fb0642283488f93010e95375e9b183490e1a180c90a853f1f0e102c537d57f2a4d03d61a4870d1a62180c8db949524b607640e88dd71a2618ac6c580f519120c34537801722be40c40604dd786921c346988603242a1dda6eacacf172e2e5459d832102ae2d4a698d1b70e1a525492d81d11fa640bc6988f79026e4b5ca198411248a330c1739121053e434c6828e0a9aeb00fc8064d31a36e1c3430685e30b4a158466191210bc240bc0ec83491a623eac6188015094534c62a49495236e1c34306831f1a6229f453f863b1a5a3c34ab7801a9a6352548db870d0c1a0c7caa894a09a5f3cc47188d1985663bba688d58f048533b693483be8af711ec23c857b072924ce0e789328df733b437d86fd16d133b65d6870316d900865c78b9716c6008450a4c1f892a05225eacc1f04e11636aa8858c8e8f358c99f4007805e0de43d6874717aa001c0824183810a30640c185b104de22cc261867e81d715442fe80eb0f053306664807e88bf117c5c64c83854a3b9a636c0c720c9312617e829c988306dc16e914a984752d4a37859e9823008c49d88bf27e212ca602cc052a2e3e72602cc051f1e10fc7bd4c059fea10ec7bb4bfd97fa4f9c7824bfd8872111479948939fda179c86447b9912604dc3dc4beba48a55fa5efce371aea09bc7a349b993724a4457b4bd98a8e08248414bd1aa1e157c31088d297972f2c229844d1e792f2e6e484451b952d7e5af830a91d74dcc53245b9a0960f9e04292f2811314fc46b88ea80a301cc6fc808900a10f961f285b907cd2f1629592da88eb11d437640f5991203d25b8c16908592d46018826f25de30625a7c073085a109c87082e725652d0e36c82cd1b152cd60d581b702912bce208957e954f26f41ca4a838466508a538c5a721f607f2529c0732b95291e03989c88a6301842984a4180aa01fa51fc55113ff08ac02483de910f1cc4417453d8a7a221a4c5c6751315164e60c87830eb614842c949fd860249ec853913493cb0b9c6c549d780ba45924a1d0690dd924f632490690c424572495c6fd0cf1245e023821d07bd23d6ad290c90c11239e5678ad1132e2b0400f8ad891cb14cc29592091191237e6c890b0918749440c948b7912249ea459c03125fa0fc2455c03100563362453d2f123e64b72451c66f172912ce23e84790db21b842598cf8911b00ec0a4486d9ca6385c5fe4865a3e219d43398e80903f04dc3bb465d8cba3f6c5c841b583ee2fac5a88cb481eb06d407a47d78a5a14a49d647cf848605e23b4c55f0dda23c49084767a0da4aa492746dfa46e45c2365ce2711663a12203c407205d1ad65f082a1003a0142351cf911369192e0fb923684eb07dc13a4643880e43d227ac6470d6e13d2308c48722cd17be14d829d003a275a16dd4c105b6188c2a345d3aaae22922dec8a522a24582129c27104a60ce22c6cf0d238a38f22bbc60325d5150e00a800d00ff01cc03f45318ae63f2a27dc4fb026e139227dc1372ac656145e58c6d2a4e301416480ed29e6002c02e818b02151396abe9562894f494409381331c1a3fa2241c639297e521a218c6ed059a344a202d57f090248e21f8c03103e90f7e0159062873307b44638398879b042408381ed004623d4901439984c609844188cd0869f272404c8a1e869b2b5c4cb83f715a90d2e5bf83f5137d0b9e007801700fd014602880c085973b8c68c822b1c4d09766a68cd9045635da0ffc1ff15e508be02e886e83ff478456441d78b7a09820ddd0471c7506e61b48766835b2b547538ac082cf479c3f786ec81f715dc83f40d78bfa2b5a069c639289503467f98aca816b535c28595aa8167154c2a58f4c8163152c4a1407d8ad607fa03ac9511ee21b0a039c1d100e601d4059807d016a02c409b813907fe31b44558647253655d205ac07d00ea0d2c1a680b324920d240588137190501f603e80b0816701d40dc81d70166051c03e9317029102ce0398075036624ac058814300fa12040dc81bb069202cc70a8fe50f72305427283ef0f1902ce03983330162050c03e8073002201d4240834b069a0d247f287b907de291a058c1ad00e902360c2861080eb074403a808d0b4d02be59a82e50912120a046c07d00ea01cc0e893eb015e02c40468bdf11b50236039807d27d602bca1580d907de50d40eb95a700ea07449948e4f12560b8ca26850b16e2541ca4c80799ac6030a03ac0b3011a01f40398075024a064406b8e6680eb01cc03a94151256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee4140912700e62cdc4ae813d026e5194a898777043e15ac0f28e09061a38f4719854d06d2185489184c3262609949448e2f0b5614ec3aa86b50e3e4d221fcc03d14a50a0614090ab0f7219448918267166e181c10c912712ba12bc29f8a8107f2343c46290911a7215242b1800713090fe63dc8651224612bc5408177224e2cdc4ae9267025604f409b86bd06520ccc375860908620fe492e46518f722cdc893895d05024824130436d8d820cfc126930e8503130c1409123095e00bc10c9127166e050cac481370c0e497449f92891c4e152c07190ab150205dc1b681051c561cf401e8a530ac61f6c90293c68c0f12bc8938b370286562422490ab15010a063dc9127166e04f4311830d053a2f84166828121de191a261c219224e2cdc0a19589025604dc03982e7098625cc704847b16925194a89821f1c7a38b4719866f2739130e893881f166d12be8938b37026e4c246e643e59fa204121e5c0f50601001e0bb8006869749b449883e4868f1794936945881d703ac8f18c1885db19bc6e8408188a23742025c7b91fd100861f792a3172e00848ff81db07de00848ec84d7171e0d1c17681db07de00848ec84b70822124c38580730796012c1a586f701010d2e1768b628103055430d8ace80971a24025808107de27544d489cf133626dc3788653038a477c63791d30f3a1e5413687930eda20748bd91e90baa0e6c4e6834b0c0d0f2e1f782ed00960d1c0ed802123b212dc20884930bea01cc04082671962175425789d5136e07141e544af8102070c5b18b9507971bc434491df23a61e743ca87970f262074423917b2aaa194c32885ff12823d7a1a5c7472a3d0d1e0088a1485db03d4010c07307de0bb495a80211726316c1a542ed802228541f792a3172e0bb48ef8b6285db317c0108347172612bc17643478f2e211c3ce87930e9e1e541f780730102055434484c322f255547ad839b07d22efc37882ed12922dcc5de83410bfe0f2c929881d0ca23d7a176c073069500860108c5e80970d041a38b0c80430fbc951801100e62e5c58a8a15172a244c5c98347014e17740e186f106960fd480282ed171e05543448b8d16c600848b48c6f23a222e43ce8795012e03843c9876d22f221440258718971b0fbc5ca86f101024ad45c68653103a21648614c5f80e626fa62dcb491c8d26ee6b18f2f1ae238c475f882f8062155c453434f9eae191404c89bb105e0d3a3f3c073258d1d463a887e698af155c2a88f4a88cf00ac10e8466982b4b6c29692e48e330d9c04287188f731ee460a4c3d847a4a023dcc7b9187a31fa3dcd2ed0f7130f661e8c57262931660398412984f01dc03d80228f731ee460acc27182a316463f82b71879305662d82ab18791ee63dc8c15187a3dac62f4d3f8b6619fa698c62125c9047e2ba811e97ff18b49d74bd79af2031c7974b7d8c463f125a5cb4b22b91cfe014873e968f01cc4c14b43a83a041255ec6050c064852112c2251be52a3e9f48f30949b163c53f41759ee63ca46928f131ae63d040ba8f1e94930f141e18403270d28e60e28c68905f163c4e3406d818e009c395873300da000c4174365879216c41b24a0d859e46f24fad3c105c109ee2ee827a822b1b1408a497d9a363ba47758ef7282201242b49440913300f45204829802e003c03f46e78c4622620d9c1b31051060e2ab8182845f1b9c11741d783ae468208bc707022d101e385840692e71b945a1496580b23b0a3a6c1cd00e625ca2cad19f0e9907b60f68594928f3fbc4a3490b84323e0a252c4a5239d240635e90fe91f7158ca344829834e2df23bed5711a7d14e629c8b468edf179475b47478ae628e2350c8fb1be10d26039897c863f43d42f292ea84d7151c1d5896482cf224492341178d2e54d207ac0f517ae0c7c92d812b04d652548db85e525621c346db81d90692059c0ec80f50e1a36dc5eb831f24b604ac08b416782ce358c0e88ad1154a2b343a38ab1132e242c3b78c8c863f03d4305840b04d6125402f411786423622086ca4f090e2934547815714b5017e07a9495236e2f5c18f805f224e09ac3a3927f14ea55da02fc0f517ae178c0ec86a10bca051c02f8117021a52548db831f0baa1c346db925b05c617d43be8829224e292453e8a430caa2404122955d250a33548fa8e1092032f5c2f285f5257e42fc85d956f00e23a2c7368bfe9053449c3a3c74714651df67a58d2b1d5a3a546e78e8b044a1df486689008d4352548db80f524b607640938bd7063e1c341a491270d421d1e19783211d311a869588db702ce1d1a135d495236e03d45eb831f0c161c346db826b065a0cc419194e10d424c646b191272a351a8607a826b06460cc45eb94950bca4ac492d92450276191c281cb030eed09ae07a8bd72902046ca4a91b7063e4ac43868db703b20d2428183250642059c414924508fe3de483686a109d2449c51989f504d520a6281832503b203d45eb85e30c8e0d24a4a85e524b620a409d8c3113d753cc3bb482981ea182c5eb931903b24ac42f288288a0703d45eb81d92902182c1f79495236e0c7c2f285e32562496c0e894451052120409d8a0d065e449c53989bb13d6295453c84c70a052836a4a833d04ce191c6ea8a0d2aa2040c6e84829a48a4acc84f93f28b9f330c89044a784be098c2e78dda81eb34c430180f5064a) (ReplayFast.packedGroup 6 0x138438381c906b21e743e582db13de27cc4fc8697200a045c00f89ed0ac641a490289f101520fd41e986d085b7072438083590f2a1e2412286a502a6311c18286830d1e0a34361856320d226f4368827f25020b6c5288e291df219fc6b447918e020ccc52c898113ce070c1ac879d0e9e1f2c5318707003e1d4c52d8a5d0d2e401408b8a570ac6481405483f507a61e42530ca6109c21e3c54989f7822e158c90289bd12df1f447eb81a7076a46023c7c271048a0ccc8cd878f04e209148cd87890f2a1a44199896f05e6311c4fc496faa4222040e2896e8f1f1e243ca878f0f261d3c54d8a8713ee1bf4260885d038a0d5c8858a8d05c603f46fb48a98bca0e94201922a8f731ee44544c5b98b6086c1148eb48f731ee410d82291ac1316e73f82231c351ee66ac82231a950c7e3dc831e941b1ee450644a78f72129a55ec7b91579314e3dc903c98231ee460844758f7211d2044c7b9011130c63dc8f9898371ee4a634bfb8f72376a46fc7b911bd13d63dc84f492871ee44a144b38f7212ca3b4c7b90ed1275e3dc89d688631ee421843cd8f720f322bbc7b90aed16ee3dc85ba811b1ee404643198f720c620e0c7b903812fde3dc8fde97c71ee46aa4be18f72540a5dfc7b929852ef63dc930a931f1ee44c7418d8f7206325c6c7b9238512963dc84a496e71ee47f34a5f8f72297a5aac7b91f0d2d363dc8d9096931ee497549018f72240259bc7b9169907b63dc81ec91f71ee447d49038f72240a1c3c7b9070d2c363dc91ce95d31ee45f0418f8f72063a2dbc7b90b6d1e463dc879088e31ee423846b98f721ae22d1c7b90b452b463dc907695031ee48094a558f7244b250ac7b9237927563dc905c80bb1ee402e461f8f72187a4e7c7b9186124ee3dc893a8e471ee4391495d8f72257249ac7b9126924163dc8904939b1ee468949b78f7233e24d4c7b9193526163dc8cca93071ee460d49498f7232f24a0c7b9197524fe3dc8cb68f171ee43c549158f7232d2489c7b91965235e3dc8ca6904b1ee441248cb8f72329242ac7b9193d1e163dc8784903f1ee464440f38f7203ca3e2c7b911ad014e3dc80528eab1ee442a473d8f72232a376c7b918a503a63dc80e88da31ee437641bf8f7206fa357c3f72ab51996385840b09ae46122f5c7b90e0a1a5c64f43439cfa29fc53d875500e6260c1a18a550e7a42e43e24343868639f4039898303961d5453e8a7f0bd61b4453945eb8d1629f453d880d108e0cb47ab863b0bd50d0e0398fb913061d5453e8a7b14fe39f45f184ed0c8a4a2c8dd91db1016203442387c514aa0d0c34592c10d5e1994a3a47c5864228ca3aac0731cfa3ee43aa8d351a6d1d5653f873d898a29ca248c49106bd02b656680ad1549020622980808c4b1ee4a66862482cb0074904864902ca0eca248d295289a124238cc71915ad124624881e11bfa138494a870f02761b0c91887b9065e0c940f0870f233a0bec0978d132596358c6ed925689230cbc19281e11bfa4a54387813b0e7a158c808920924c600341318d63233a12423a3cd9b1b8237346748c5713fd1cf6197832503c237f4270929516aa0bfc387813b065e0c9417d92f51ac612467ab84908e6b06dca98471f8f72376c132471981322872375cacf15a24f8456946b59462219c51d46b19e8638d4a9382b70c9a3722328c00d274110968c484248aab00ec9d944c395d23f0212fd3ef14c902de3dc826304be488c05b8c5289231ee492e87770d6e4872231c7b91bb639da230c7b9039e403a206c72f25ea1ac21c5c38308c50dde08c801286eb1ee42b0901125d600342f39514813746ac172404d809a0364690809b09860a4e32395511a59026e02680211a4101361ba8b97013605bc695804d1722132469383bb076e13a468e8cd91a3e125c1bb80850b62562a026cd2b01360dd45cb83ef122a244c5fd8bf7081a102c20089bf17262dfc0e190f30b921bcc2e185c70bb602a439a87370e722b3c3c487c50f3621049ea91df0c022d8c2b4832116a6054c95092cd0e420a4c230804d0eaa1edc1c5437599b2026c35283751a4e124462f44c3972226fc68283f7172612be382902e86eb34ac04d816f02ee33a426183751a3a4bb401f8cf71a5a4ecca6f437586ee1e9c8208d2b0aaa0dd4122809b095e026462f44af972e2b3c28f85d1065e0ca42d78b63188e2d4a1bacd2b217e4b7468b409b942a00446958a1507de2e442578d2707760edc26e84e71a3a428466c8d1f171e2e5c1ba80850f46026c3d781cb2682455c94e46079a76491a257ca150c0e12bc5cb46079a56130e35286ab0c8e34b2257c3331a56336467b826f159d12461dd83b71a3a336468f8d2b00660264a104281895e035c71c82810922261410c9127166e050cac4844d026e497415b8f4d1e963b1403982e7270a4e8c89144918f72035c10c9127166e04f409b8073007a32cca3293ff24b90da61dc945481af035c8938b3700ca050cac484af0502448c30389851cbe00bc1bd87a720821ea43f987ad0e661e8c80b84c30106358c944800703ce319404e80a70b1e244424840d7895e448c01782810986449c06b8a8102ee358c944854b114e1aac96c836881af0eec14082712512358cad4860b01ad181e2579127166e050cac4844f089a0da496c898489873a0c10f8e1e86d338f49b68f4c8503)) (q (ReplayFast.packedGroup 6 0x774709915916de26d48ed8959101a0674906439d975e271450d8b6915aa1bdc49b819d0c350e4e1c98baf1436132c5c84393a63649dc5cb438d8af60e4a1c2cd050cb907566209021023d067e2af893f0a8d06660ec92b281ff00ac10e81f48013066443e83b700121fc443e40098012067c07f84530882331c65f838d194207541c28ccc83ab002407f8453088232fc97487d281ff067c07f8009186e30d421c8c33071a30b41c281d518710e362458198870b00242a78c1700660e141bc41d58fa603fc0048c3708724ba4619419f81fe00242268445186d06660cc800906e60f0a0ccc1d509ae06640ea887d09e613bc2008bb8833306640ea887d09e613bc20084e3144906660ea887d0fa61b3c27984ef033e066436486c10802552c5e441d589de13b45d181d509b6191c3e941d583aa13cc43e840307390756039887d00120dcc20983a5078503fe3e9864703aa03fc004837309b60f0a0eac4eb0fa613cc27784f103b607541c68bc1092637f4323438d8fa6076c1c6862121aa124c7028646871b03fc0ea80fd09ae00449a984ad071a1b8424990b483ab100443e40ff90fa075420080fe871b1f4c31886cf09e6067c0cc86c909e22edc5118863178d03fe0ea80ff0fa613cc278838d154e4ae45c0438d8022427a0eac1d50bd90d9e2bf927a83ab0e9427540ff876e21f2042d38f27660cac323406790aa1692004c82700ce30ac60b80ff0012021464c4009801213cc27781d50802135c5c141d581fe13b403388271856286c0818b9081ff301c004882709e613bc07f81d5032605841b340ff904e13bc27694851745019e00488270fa613cc27784f109da158c03380ff096e0ed41cf8ba3170a2e6c48f83fb02c20ec44748193071a4d1a1cfc06703aa064c0b084f309de0d9e2008b8281ff209c00483bb00ce05bc60b8c37189e00bc1da8ccf195a09bc1cf903325fd019e60b83bb01fe019c0bb8c7481ff0eec1da84f3186e30ec61780670fe2132c612855713d100264138c1710f621fc21e800910ea02160bb806789e613bc2768a131436401450c400990fe00bc3e984f3077221a44388367010a0e7c3e187330ec64b64439887903c609bc60c92ff16f203fc0338008887b05bc60b887f180e21d43e992d910f210f43ff88070e261d8c4b7885f10e221cc4c38c1910ee086489d443d8fa613bc27684d1099e1a9421e900b10c1209e63092ed0fa7305c43e87d30fe313cc2768b9108022dfa3e9cc7d190213cc4ee87d3104e260464c83b5189e1fc465648278fa631f464088270776279c1db8c9093cf13cc62187f18aa609bc3f848278aa6112c1db882719551f4e4f389ed1902142c27687d309b62f923e9c4ef09da1f4a4f6c9dd18e9279e31f8c8093bb320463e855309e61aac228843b08aa279c4ee8c95076a312c4f48ca893cf111c22886ab0aa613cc64b83b5189a27a465549dd98fa320435584b70aa613cc4f389dd13de30941da89ec93df13cc1da92db0a5a4b9462289e91939277664789dd0785279e355855318c20ed427989e7184a27b661789e984de40524f3d2f9187e13cc1379015195e04e460193b5130d277623483d507262f0c04785111275261e13790569303112c5f44385a0aa0e124b7c4f309e2542a1ffc3ff0c8d237e1cb83e31049231e8ad87b2911b2204a6c93d48fa30724af547918a7e20c4127873a88c314fc084812508c11e3e29f807b00ee118239dc8c7037d061e08d853f039e1ecc5fb81070212061c02d8925166e15ec29a90e08d1f12dc917467f83b637f22ddc11b039e1184446908481af160c06b451b80ba29521ffc3ff0a331c145a443758d6e1b4206cc6c101b20f042d1831f8d7a15da0acc30d086103660ac92d70ac202841da80d90d6e168c35e885520623f4c90294ab1da2375a0acc5a30e0a09c41948374814319fc05081591366138420591ff277e0f0216dc55722ea07d2050c67f2546100428c815905b61c1c05085ba82b31c1c27081590816146c0d3867f05b6475c1e0800d063e4814904873a8a3319fc38384e10816475c00683c10a36069c16d9293240a1f420acc67f05b6004427084910e0e4a8c0ed84010a324bb496c849302b226cc3249209127e188c29f868f24aa090c939946c8d1f04bc3f78d6313f61d1c0818ace8d0738d47a08d731e7a060c78f435993ba0d646e3843b1ba119fe16d84e10e0e4b6c80886c32462003c34c89410eed0f4e4fd81c5038626521bfcb3b172a2d8c5bf8b8f17262d4c32a86fd21510c165fd925685b7138438385630d860c14248869900220cd41bf852d0a560b6c132801d26b2042c3bb42db8cfe158418283d304fa0a042708707035614641bf8831036e06c42b186c309221a640088335291648c475489510926237c04f82db04be519233fc4e10e0e0f4c0d58519060a09f42b18ea906fe004424893b302763ebc912910687a70dfc00883d303b6235a1e9c4e10ac648c414587070d861ddc9e482c90c550d664ee843d08aa3cea182c49109c2158c38386c30d3200441388334814309c42b184e10e0e541435b9069014248144b785630e0e1adc324862320d21b4413f84e123fe0cbc19992d925da26cc893823d05b627a4533825f14d2130470342db89c247fc1978ca304e2094419483330a7e29843c8878f05b627dc4c342db8e02) (q (ReplayFast.packedGroup 6 0x596194830d0ac61af435b862303de059442a87230cbe160446988e903760a046b186a5014226646b88f2f1c6234fc75f41658c46158c36081ef0a8e05940fcc3af078105960f786230d6e158c18681650a8e0ebc2e088e9037702842094165a876151a0b0c1611c563c2c01582da82c300b47b581ba82b71e1c85f92ab0b69034645782de81973dac71d40b1803a0ecc2958164811b188c0f783d727ee158c474408585aa15f410a8017129101d629f88d2809f02140e7804f066601d43188331002202340588cd1037e05840ad8e6101964e1404f87ef1ac63fdc0688abf15ca2b145738fef0f2a1e249258ab505c22bac3928c7315c5034603a8085011a073c05881bf02b633449c283330196027c198804f0fde358c7fb93b70d820584730844100224a0496c85792af642ca065c0750d8202140e783330196358c90488c2819701d40e7861d010a02340588cd115d2013c19986d90dca2d243048f5724b902c60d886c103250216199804f072e042408381cf00ea0214058832b01fa013c19980750c6201cc29f833100221af435b809f030a03442ea87ef037e0a141708d63124a3fdc065828f15462aec0fc8aae851f0a3c4cf93071ec22aa2147cfef0f321dec15d82bd07320a3c5508e8f13250e667f787950eda1c0c5598991153e0fcc359821d10a1032e7fb8a3b146228b45178fef0ef24f7a058c10900ea0cac199804f072e041c0e780730a7e0cc400886a50db21b843728b490c1206140df80a51062249448189830502358c4878349146e28ec5188a3d145628d47fb86b50b7a12e452280cb24be498405883d0872f049c092812902f10dd609388ec86b33b9471d82ab1b9d0026004901a86330024390428d80121b52134c0091039027e35e8374811b1b049fd408382760692027c4e7039e0ccc03a804f2412020c4618d628107139c0278241028e050c0e7819302b601d435b86bd290a0ccc0088e612412230c041800b0082158c4a1906902861af4abd8d3b28be4fcc81885a28107013c273833300ea09040a384810d7a0b8c03983310022020c5a491ed069a4a92041c07309ce013c19981cf00ea0904a42819302b639840a3848105c60cc400880830986475c2204083890217948eb8fcd08825442027c1cf066601d429f8011020e042404182fd026e04ec0939209137a024c6b1809f0db602340c28831124a17cc1348915002a022c11e855f25d215dc18e91fb25c2013a134c09f00ea020c90489bd0212041c0e784e7011a20c429f89250be6061419986db024e024c6b1813b026e236c02c93f1047a137c2028577087a13ea04fc333020e0424041812700ea48240498d63027604dc00886bd169223ec8fd84e48127073c5fd83988107061403a86bd020e139c0e7853f01061b945a480930485020e0c280750d6e1af408484e7010a041c0e7853f23561b440418093a5b224d461883c28107090c5f1855f0bce40b446c40758666139c1468075065601cc04f831900221a940b7841307824314934826880eb062c0c2808300ea48c4754809f06b20f9c5f18239048615d420680b901262fec1d483ed02460e5a206c08300ea027c75483590a7e236a1f3c53f11b602e446543598316061460d93db17c50c66041853f0e0a3ecca658608813f01d404184e706560ccc04f85e70482041c0849311218a0c6204fc32b013e139c03a808300e614fc008923106b244fc1439021040606dc4768413258e10321acc08300ea139c19590c504820c660c28107021220c446583c325f2090a146c075010609060e7819327f606c43c790e2813f139c0418ea9013d01d603a808305fa139c2564147a7f6073c0a3819303621e3a03ac13b030a062c19583330482020c00882fd020e0424093808d026e20c44c180751ac64be411e945f122a491429a8e9d0d6109a64cc89ba80eb062c0838109011a01cc29f892509ce00441e183c5011601d4382841283cb47ecab140d1990a240a05dc18b0119020e199808301760cac0c580d11ac602340838109024e20c4a9440d181060644754818b01760ccc29f83310022034451b8ae7158a45843ca876d0f120a3404681070212049c4188925162a2b7474981f705c256ca068c08301760ccc039801101a2267c4d1813b0c7a12247a140d1810602ec09b8333030a062c19582e3066200441808e49020e042409d883122123a747a18f650c7a034205dc33306621a940b7832b01763fdc7148efb1df235a4018855b105e3aec8628eed03730f9c81240bb81060644754818503160cac199853f0662358c7e48a51023239245f980bb11d9020e04181b90e0a169a0dcc4e706660d6436193fb1ac6073c182408381060d6419986bf1ac6073c0c981b106321dda041c083089a0ccc0e78119060a122a041c4d1089a0d641958011223242ec1348083056a25a40a188a12aee181c884408386b209a488c82bf065633543bb84cf056e36bc8538d4d1c3e33dc0f2856b1c66020c02381b924b113462268281099f1ddc16493c8895b073c4f58192889b532c195844c8917139c361444d939a1dda1acc359066600442268ae686b30cac1ac90a70eed0d662738358889b0cc41998ac5066645843ca87890eee0a361958abf051a429c83884f715c91106a4693d70efd10f6808911307810fee039899e87633f340e895a2873f) (ReplayFast.packedGroup 6 0x12dc3188fb3092a14bc719845d02de185407283e488634e4c1f643d7887a0f5c25b92f90b3a166c29f840d2022360400786050c060fb2206c4b70b3a4044005800d081a10c47e98061091510c62ce9011001e002c29f84b707d218c47d992f90b360ed420584031fae3eac297957b048225cc3bb43e9887a0f5c25b92f90b3a4044005800f08d60fa4218448b8c1a3eac385957a88d712dc2ce859b043214fc2fa92791c7a2a3c30286030816100c1f684951f56046c6d885ab113e0a8a21ec1651a5617d40b2843d19b24be410c940b1a5a22f423588350b32339a235c5f502ca33640bb940b25f2335422a86ab0aa622f445388330e62201497f84d3056e340424b8cf5076a10ac9c3444d97da1cb497f443d896e484c1f4800b0863103408e442b875201821ebc3d70b3a4044005800d08561b64302870b00c23eacabd442b896e0f5c2ce9011001610342cd81d10a7e40c43068fab076a102c7eb849512d6297c3248fb2881b1b9436d86030bca4fcc8c2957a87af12dc97c859d0b3614fc1f490111f66003400783d7081a0fb430183c10ede461424a440d896e16742cd853f0c0a1c2c1e084950a5e0eac20f854687db129458689b71ec611ac25443e98b3a4044007853f265a2f4497d846b013d0f5e25b81d123aa52144b542a39b9e3d3c15b8e3a850b207c9ac4061a05e1c1420385e525f205942ce806125f61254234951f07d60e941dc81b11c9e54dc8e6852f2b61018681787050e1a4be40b284810b36160c1428061227e09c46b182a305fa0744817870d07ae265a151c2392202073c19f4061a05e1c14386840725f205942ce859b03a20a8c91b94db24da45cc1f48f8d00c251741dc872f0a7e186485b8f55090214bc87e897685474be40b2859d0b36571c7e983ed20221f5400781ab273e10341518776881b3acc3bb43ed9262439c2df90910c5d0f9e30c8ea682cb059411b83e182724f221ebcab115b23f8c56042e188fe0f7439a423585624e520c6c1bb215606342bf92f90b3a3e3411a821919e2481c16d82e107323474a058f6a8733012400d8e1107bd0b861598f1a85b738ac67b8bd31c5907b684f8216837706342bf805f236e4be42ce8f8d0b360f141f786050c06102c1e184810a7e125452f81ed0a8e09c46b183ab17de3efa0c6c05f25f216747c6859b073206ec09482e10362063416d42e1880e04d429f82e087330e640d88ec6873314fc2cd859d0d36101c2f2805f026a2b4402e80bf042e125433086d10c0a0e94a1742e195a2017405c80bf11b6085c24a82db17de237c1e142db880e40c438284e883cb0eac7eb405fa5f216747c682350432017c0f282711ac623dc90341e5846a017c2ce8f8d03ca49fc7e4840505b618620f2c2e1046a017c2ce8f8d1bf242bc97c8219240e2b6410c94391c92076c0f242e1846a017c97c859d1f1a0b8430c826725f216747c6821905b61014ab142e18432481a16dd0371c12410a16bc1db1c910b0e331936a8577100c3ea429780ba22fc4608023037e410c0778915017e15ea147d27f2ac50a1628a902e847f4afc4ef85cb06b106ee20183c482cb13e40dd8165047e102c7e9423f8e1614fc3b48603230906ee0b284e10c8d059632395b70b3614fc2af8705120a1da43108dd32af5047628c864681e31564acb40b19fee4442046c0ad0d821af431181ef011a0a7c3b3801d0c9223942b183c3224a0f5c08e84f4811b02b4311945b0d821af4058808d013e0b3416a92630abe10ac81480f10aba013c2aa8165238255fa0b2c42b24fe27ec56781030dd503c6311945b0d8202c4931842b2052158c046809f05ae0b34056826706660ca49c782a100e6052c0a482e703b60864abf80f12116225c35040f19f6e3dac73a40d18ad2262a046c07302ca02c4056862328b61b04215902901a20a8400e808d07850346194830d060610ac9e194af1e7a2ff43b540b18cc2027c0569247206e429c360862301f210b48b683e10afe43ac0f7832917a24f0c99f40ad80e602b400793430d8205941e180f10162188ca2d86bd0d6e04640dd81ab07b253dc11f80d10276050c020423f85aa32120ddcad115020102078c16521bd02c60398623053e003c056c1650c46516c36086bd0d6e013c1e183c524c614ac2af93b3015a4bd414f906d0ece0ca41868325003a005c1d983d91502261489f908f047e4f0c22082c2815b059436083c50786188ca2d80ad22ee10041ea95370d1902b6931855f0a56059436083c507de0f0c240862328b61af40588329064a0a5c0568bbf013e129416b82d520520ecc04581bf027e144411f8cf327861e32056c6c102ca0f0c05680b18d82188c15094ed016102b693181650d820f141f783c30736188ca2d8329064a06ec2f3954527861254078932703ee02b20ddc29729f2104c41885111c910596311816503760a820fcc62302ca158c35e86b703de234c04f829d0cbe0b540f788d3086218242d292d7047105960b281bb801e475a0b2c2850c46158c0f781f911d206ec0b241f982ca188c14f830d0ac607bc0fc428582ca188c14f830d0ac607bc46981f9813e0ed48fc41658d82188c14f83c102ca158ca2d81f9011a481481441f98d82188c14f85630d7a1adc0f788e522f905962b186230d821af435b81ef02ca31c416a8547013e1a7c47481bb03f1)))) (q (q (ReplayFast.packedGroup 6 0x465400683bb21563dcc65c927f132e3acc6ec40238b3a0104011923900ae073cabf92f907024aca02bc06100ae1c140208023247255fc7e9860d205e15bc922406180ae1c14020859d004648e429f86032afe0eec08d88e516a9015e020859d236e008c2cd853f00ae01843028603076a100c060839116aa095419f40618046015c03080410b3a48e42cd957f25f2404408d8ff1232a002c1ca86471fa63b1c23d84e90a5e41b4ad840618b3a0e0202bc0230b3a0e0401192f90082008c91c805707763f4c5f540578082015c0d490b30b3a008c20292450dca3f4c80883b5001e12ca02bc04124724accabf4023808248e48db859d0b36010429f85f52afe046c030823700ee01ec02b9329034e073c0118081072a15ec96292451a8a03e47e985ab01221a9411f864929ad024630f93c8810340c436c8705216a4bec9e440238a7e008c0488dd3010250a2048c53f248a3514aa686d90dc21b941d78257136e1704445825b0675020629f840320390186abf91b70b3a010429f821900ae3fc43dd806111e21c14818809101020cd48fd80b9a7861dda048d209070d0206194850280c3191c19f94d704ce163202fc33920de0cfa02bc05700c21014020805f047249fc97c84fa80c3015c020859d046e101471a8ef305660a947a192631dbd015e020805f0b3a086429f85f500c23d0471a855724fe015c44f85cd1a4a20d411b87631de6220c1598f0525da3d0a02bc5ab0b6216cc78f8ec10122015c11c92db09f5015e01d86811696015c47e406180c2020406980151f5602e415d415d8262118a069c08100c201042ce859b0a7e059407792db02ba034ca7a415d82ba3eaa069cb7711b6015c06941658b36018404080c10082167429f847b0db240c4a1983950016005c80894f516ee034e0c383c2818306bc0d481b70576273a040c11b0082018423c847d0cb2167496d821925d20f0c87084db2aa201be93c944a80c3010402f806f0dbe49a4030804100be1b7c2ce859b0a7e024487385bf113624c418e95070bca0f544ab92f9083e2b84892406f8082167429f806f0b7e3512037cd6300c309c48fd404180de0104030811d0c060f12037c04102ca2f7c2cd859d008201bc0b4818d0c0a180c29f8fb3018202043bb8235103e151c069853f03ca100c20581d1236e0e120c6c06100820f120b4c53f00823ecc0378e3b1c7a11443558b9682cb17d40b2806f02d2063467b8e3b1c7a00b445e904501e106360b480411c6d05a60378219238a030403080412b55034e29f80f9294e17841f6406f80c201bc78540c1808206ec912406f80c238ac0b28d1d0056155c0208f070b36086429f85f51c220f1444f81f50c0a180c2d5875d033e410445e8f0c80c700acab5404180c20864020870b080e142c83084e10c8e33b491d8271159e2b640698ada8083125403081650b3a166c29f80630bca100c818838f2b8e1c14037813b028203042748169074e0ea40208547203a1cf41f1842282d30184031815d88060efa060c4030bca0e9425884692a3d01be030806320621c1424a811b02ca07f40c690d71c9e3b1c2744063892a01842ce859b0a7e018c17e88b7208622445f7841f0942529c34d826b07562532031c06102ca01bc060861f00c607f40c693c880c701bc060861f076e180c3028495023601840b2859d0b3614fc119813b0082057434d83ab0da206c40b4846f00c50576274806102ca04ec67884950b3a086429f815d07ce1b841b28e7882bb11a4a9b8da119d62f4c5ee40c1863e01bc24a811b236e01842cd85831fa60f5c119813b02820f9427483e709d205040e8815d0a7617849fa801d002e03cc060894d050d05760ae92ad0b2905764c2815d09450f9e24a811b0b361cd40c743e58c8e3f4c25b84dd07ca11fc39a847102d60ce21f2c48103a241b47058a9907ce336a1ebc0611fa6125408d81650b3a07f40c6857f21ae55ec27492fb0842107c14f8ed4875714fc2cd859d0d36181430183b7096a1b42037c06f063f46dc30c406f809e46dc25b848103a2160c0378cdb1d4e2a62037c0610a7e23c438284950b3a08640378603076e0c7c3688e79240e04ec1b2c1590eed01be03082191ffe52cc77786c10276524a030c59d00de100ca07806080df0eac0b282190bea0f5c0378365076a0f946838ce31f4e34f21f2cbdf043217d479085b1113e38da1b2c06f075605946938165075601bc1eb859d1f2e2f7c7cd82191c6e3c542ab804920c901be1eb92f902ca167410c85f507760ee4808800b1f5601bc1f28d8107d23ffc0638d6f1a9a35b41e481e30aae01241588b7f1712515c11990ab1aba2a3c2b6863306c90fa61f480c71e3a2a7471843e99ade2a746a643e59a3e16c466c878319ed01be0b28cd5043217d4037940b07d216c41f28cff0f06337a1f4c1651a3d0f967e18cd71da6340a037c16519aa08642fa806f1c5a35b4787826f0aae241a037c04900de38bc6b7826f221901be2d8806f1ae21e0c71843d787564be40b2859d043217d41f283e907760ee48088cd500163eac6958f1907ae3cba1f4c3ab1e8d0f967a383bb17ae34aa1ebc06f1e450eae29f84b70b3a166c1eb83c108561034808800d001e33bc1d586650a8e107c24a43d7887a0fa41eb840b0a7e166c2ce84b70c0a180c21883b51fae00a422a82b70a7e) (ReplayFast.packedGroup 6 0xee62418445077238c42358f00888b4f7409b941a877302b479483b91e0247bc22284331e5611fc79343b9815a3ca41dc8f2b088e12a21dcc48d1e4e120c245941b077112360568f29086a12a2245c48b026e3482245c4831e5a38c40568f2904564bb47988447086a3cac79383b987723c7471884831e5a15446ba8d711ffe05bc4594483815a3ca42418f27091a10cc245448d9c62123479584a51dde0acc1528f311db6157c37344a5894a12b62af89bd04f1129609b92f91e023484718894f27023a3411982c903761f5c44990ec891b12b471884a51e02120c793928f0f461f6c2af80ad1e5210f476d93bb091912b67188f311a3204dc79884831e4e02b479484a51e023484a0687a9106e1e9c82086150b06319c7978fff0d564e94a2388bd0cce19b42d785ad0011129625284a9a5da3cc2252ce311e5e155c31892d71a420acc77784a50ec2253c2548e8d1ffe03fa254c0ed007e15d411982c90376508c46a9141042112963db8e311e5e4b5c69082b31dde00ac2b084a50bea3ffc5bd8f8d210112962418f271c6202b41598eef0ac23ca45418e8d167a12362188f10890738c424192e91e624be47958f2f0d5602b479484471e024a3c3d39041055a2f3476d8e091d7d120e23f848325f204dc7ff894f17fe23fa245d2f91e01120e697847f891a4b52238c46926d21284971805b15a1118e12180230abe460a056c4711e6238c42318dc50556191c0568eda88f7158c902447186e2118e23192f9027611c2231ce3102763bbc2318f01007e0acc8eb8f3088e33bbc718847105663cc2226ce3101fa11349a544798fae43b2238c13b08e204ec777920f0c463b6c1528e3088e3118c780446f8556498c76d442b88563482235cfff2389118ea0d8e311ffe3daa228cfd51ddd113671882ab1db610f6046895a886315cc13c442ba0be3c42212c5dd1545108e3a681dd14210e061528ee4852f38ec1568ee480a301541c0852903720eec01e8ef31f920494098805104e247eca5784010afe4ae2028c1eb17f6118c0d8827d00a2100414b957e8843004c8c5441f9bce14146ca41c1836e06a4323804f0381105e2af840d8aea09e2202c185031606fa1f8c03929050fb601b8035287d0fa6299852b04f10f9e9fd90d685170f9c2b0860507ca09c4145940f24cd0a2e1f385610c0618141f28271062a4be496b8023198643ec370828b035606dc0a290e5001e46641e543e78046330c9b1856121f6180c30283e507ce479c18a842487cf15848088561004643ec66188cd227609e4301860507ca1b84205840303a2003ca7b84952af610b40d980f513aa17ac19f43e590aa09e21eec3bb1dc10f5e22e931c871b0f741c643af8bca575a188c6d1062225021bbc70b0c850a1e137828686370acc64142d39372274457342798b4a008c2cf41698e621d140bb8b4282cb1c2c285906081ab416c34b8a488027008c06a86050e16004c0b4817880270354382870d0db2179c29f8013041646ac1bb82d302ca2cd413c4013804603543868a5101aa1c1438680230bce0c6c0098df9215e40ac8d289d7039e0ce2009c0d50e0a1c342f3853f1992150414590ad036e093400983388637035436c85e7041646ac1698165166a450418d800f2686425218dc5e7004633020b2c03b02c90b4e2f3820b0a7e0ddc06a87050e1a37e413cd1a50671035601185e701aa09e401d8cc084f3008c06a82791bf240ac2ba913d029a073c0ed89db0bce05e48d280f519860b4ca00833912a2438423b957e85a7008c0bc8267268909e62af92ed14e1035613c82d30296069c59a902b0a82410c72481db01a90b4e01185e70abe43ec59a828a84f3008c2f3881f04f20b4c0bc8df90296469499142d38046179c0e889e484f3179c01181d105a6330408c82e7007605240d5827922820b54368831b12810b4e01185e70a7e4d8c169828b03fa06dc2b093fc85a7179c16982d50da2458c5b9814a8757383c71987b51c590e9e38d8c648723155c13788b2837306e496c8efa837318c47e483b51df636f40dc82b71cad06e61dd8efb0aa636f46b48ef51dda00bc0bb86ab03710e3e017817708990e1e44c8280870b01cc4cb4365845603aa19dc5170046455218fc48909050c7672792f903f90c5e31594f30a350bae1088a15062e4aba08fc11f002e0a8215dc211050100b6019802d0072335a143c0c70aae0fc483287610006221a135cf4f0ce23d2a12dc0230c15069e0d388e284af4e6c82642559d3e3e8211fc2231c39079638391c0837703b49aa419f864614e20c6c1d902324ee20c3c023047905a603982e7081214fc661936302d209840ba93c9026204e401d87c52b96516c7e9874a82eb44842af87051f3d05a666185e7198200ec9e491fd2241059607688e081b301cc7dc40d383b241f438482ea8183559c048cac70ba62aa2040c023048501865e58dbf08923c1202bd3f31f561822020cda708ae39ea011c0410046018497c8dc9008246dc011805700c216741c090110122020493f800b0b3614fc06088f10e0a416c81883bb072a05d2060c041236e008c02b806125f2020402f8dd881234be40a5808105c607441da83b90822571c7b9905b082e25da040c0d90c8d015e02b80618046010410c828e80af073c011859d0082074497c838120221b747f8814b2166)) (q (ReplayFast.packedGroup 6 0x191c0d188310175068e02781a31ac648f48fd8f4283470c8c4c14093812606d4039853f020e04241cb81cf0022061420981be8127013c32385f500e614fc0838109036a0e5c0e78011030a06fc4928831026e04ec0ff8d6324fe024c5fd893112ca14cc295853b18220b0cabb94a11d5e07c42238e0f034607ec58a41ff820e04240da8397039e00440c281bf1062013c09b816f066e48f47a48e3d1e9e35ec1698557115645b41d389311d91067e0c281b5039e4cac0cf8bbc836b041c0848461017620c40c28127026e0bf409d81ff0022073c027823d09a6191c0da8535296248fc5374461898611848db81ff020e042400881cf032206140448243119630c472183c082cb059416f44cd975e2ea425c8b96898707fc04144a787aa0f0a230c46103fe090a230c1390022013c03b853f08c2041c0848925094e2244923957f1de6191ca018f42894f191caa886191df5104e492814c83ff06440c2810921ca008c0838011039e01cc29f83c50786104c49283a90e75056e7548c92818313344d980732b7e169c2c1848102b6013c25384c3009e0fbc1718413246e0bfc1e981ff01821774a8c44c38a1613a2253c15b099a01ccadf83e9094e15841da80a11ac6104c91b94991845129e0ad84c3094e358a274c50f09cb12444f044a7899a26cc91880732b7e0fa427285110a1e129c18a86c289cb104c91b8dec8987133403995bf07d2142c6b1841324a248dc272415b899a26cc03995bf07d2130c0ad813b0a16358c209923729221dda0adc4e9098613344d980730b4e0864adf83e9028604ec0a082ff025e56ac388844d0022104c91b804b02b513a626689b30b4e0eec27444c3899a26cc2d384c309d30bfc388833723d61132261c4cd0b4e0fbc240850b05fe130a266c023099a240455e44cd804613a41f782e309021332274c3e909d2358c92884eb07d213a4a09813b017113ae13e898489d3358c1f4925109cb52644c244cd9ea603d495244c385c64a92117c22f0999021636c8084868f008c1a341af835e2832031c955098500e601c8062877307441dc44e3a93e49ca26fc137258512f627e84bc89a7517c12144d186a2251a266d3751205130e17e8bd8894b0c6c6bf431198b619aa16cc48115e50aa608c82d884ab00f4860423f9b160b54188422985520ad46ce422384aa1294114823e843736f410d82290446366210dcda9043636d225acdd11dce0a9c76a442988523002259d303243607f2241c9530636120c6ad42eb96660baa252cd511d01122e4d182e91321116680f9236880f1d4422c4343809e0d0a1ffc1f7030d06d60e781b487333dfc3378f8085b70cdc027833483672ff479a8f3d08663c1a0b2d0f70cb64e320b0c16105e62bfa0b0caf905d22c42012c165027600920a6c41307fd00960078165004a053410c8cc326b2169c1e58267007e002c084813301ea13ec0b092472afe102c579416184e24b847d5890d226a40dc33085e5017e4d84167870503650536012803f073233c40b282670076002c27d82db1f56053491b82330b4e101caba414d804a00fc133839907d200345ea948e804b059401f839904ce00ec0848475007600fc01281332aa21a9427d81610432449ca39814d089652a45ca4161891638ac68e8f0902c219bc29091e48917148c9e544759c7a3d3c7868d7b1b56303a210c75517a90ffe96380048733059409d8267007600fc012800f001a042409989bd2412191c19d8bd5065e397c138916b06da093435b86bd2382129427d8fbb0dca55fc3308301043208f416d827d08e611d45fe816d092e0e620b2c03b02ca020412189b3091a00ec0b28239001e0034837829b26b208042454165807612cc9398743007612cc939800b0226459413887e32316003c08483ff26c212d48d5904308423aa40b285a6896b0a149ac87050b4112ce01d803f240e39ac69a8109065e0c84839835f2aa212046d94421801600fc01d85a7084207f2258d27311e512a636582ad29410e6672f94b9095238ac76b8f030fc24e6216dc3991ed60b6a1ccce2b1a3a3c2c77e8557073112a61bc8f6b0f46389c9148e32894b027c6be8c3c891b252c18d8d471c790b3e167827d037d122e29d909082cb059424a44838552353a23fc0f5289911be370916316e60b72235c00d07d2098a0a6d09f01da1554425933b029908d65ee8ed5046a3694177402d805a337467e80271aa5114631091a6889b278419f4445975e3a9c5b7442d83920d32215c62508590f7ea3380f28773179c2f2946686eb357c7be43718dfa1be4564434d8dee13344564231855633a20f7c4cf2a2507ae039834c8087155c2c940059c6207bc79880050ac6010c2378dc4815b02345be4005800a010c2268dc4800b010c6e28e312722010c2288e311e0202b47a8800503de3cc431181eb050211aa0f5c23110524cd2002c0431b8a3c0401b80ad1ea207bc7988f291a4207ac79688570a9e38c49ee84510f5a00149c082ab238a1cac0b78e8d1db60234133842b05920cf41868a9683d702b40218dc51a423d4478081ef1e6238c49c082ab1d1a3b6c228862303d6157c119817521d907be1b8804388fe253c718848308fe122c0f780ad1e523cb4798866f077200fc2228551276604dc7ff8d21032a119c1ef8f111d1a010c1ba902689173464798447fa5da) (q (ReplayFast.packedGroup 6 0x81c104cb0b05e62c72103c023243e36da079cd350b32081c09f86fb0c3203cc69a802305c608245b68b6516d2121c0e585092562202c7d7876d03ee3a4c2c08b608413081c09f86fb1a6a0b8c0e480a72b861e7439c80cd00ca0202103c1d11989059e0118db6827f34d407cc023291503ce69a861905c64c9c10486612262008c0e880f901e62db45858b690b02048e4da932703ee3da45b081671d2612043b8881322cd03e61bb94ac81e7166c07982e3010234d2079c2e30c3234d400280f30806059a079d327000a01ec29f8209040e410c09f80f901e6100c45b40f989020014091866105c203e420382711ac64b222cec5a708060d1a2cdcd3500e6166c2cc82f324d5166ea75807300220bcc4e48bb5143e07248ef879d0e9e004450f80210b3616a45d3459b80e6199480292708b330fbc12d4595812e43422c9c02322851636383840123091606201825a8af74a8c0a643e780ba0f9a2b9c05d290900ce6b48ee9006615ca2bcc1c30392283a2bbc403000908fe9e4848d01da08fa0b1c163150115ce7758ef720a23ba22b7c62b0d8515b614d93890539156e01f82d6872f156c1cb456b8776001206ac5e723da43ec25680d48ad3400495892448abb2ec40ab82fb1681156625b846d8902051a185ca4904e10876abf90ce829f01cc9cb40418082053c74894d7043a050c68e414f808208740fb8e9129ae050c89c94a0808311b40208143061607dc0a78e3d0082050c18581f708ae4232236d11d1b79010623680411cb90c2e1858cfc8aab468c35643718e020dc4565440d8ac210322a7c1b1106228522a3c24314f914e601f8bf88a5f2eec11d40e7a7c6039a295d361067d14a601288c088db56d46cf844f1cc503ce236862d01e5090602e82408a471ba472b451b85620a946ee451983062a2228bd3c90c9a123228ac92b18f231a221ec43d01ea008c18081190abe1642287c003013914169558e0e883f107c6de43ed839207144bd438f87da367a0eacfd303a90a3e2ee86f90c0100c60188fc684f303941c7411f8aea09e41998329010a08cc3eb80d5046615d42d3870512a2263c099877681ab09c4042811f05a2158413f86b901aa56fc042411f810a08cc1978300810b02142b0828f04324122042c5a7065215842968271023e180c06a86b9010a123208fd1fd1fa6047c8c5428f86521584296852b04e21414287821904022f54989801d26b2410c1e184e12afe1254147450f865e34d2282c32f0c31140e2b0827889ef138427b44f98e0a0f7c4a8840b0516180c01180c1079609c452484f7a59e1ae2279d3d322da124c49892ba89e32fec13841078926046c03d81b5020e03bc21588bb216913be02e90d689db1b14366860089d7027c19c44e9a2da45fc19a44d380ba35d2261cb0b23c22c6a25ac13b03c9126e6cd822b1b99119649f86488863158421841e183c241f2231c3f521e5118602e86dc851b17e4353828c873f076c24992b2873b0e4c1ce95a1073e219c507442d9276237a215d09f11ae042c077838c882701cc0a64061979601847834407827e2fec613414780ba051a0dac05d17e9065eac98d2882f7065c347817a832f06d40cb8ba116de2ed4039801f1395065e0da8073097e065ca7f926f080e27045cf86390859101e8a487270ff9065e039819712ea283c50f9541142d065e0cb914922561fd45b688590c7e17fa0dac49328861b64a95419782aa1a245b286f7038a552a0bdc07301be4ad4240817b0d12065c4e08b9f142e070c378819b82aa552a0cbc415032e066c0aa8a1f0ca611943f481b5109a126c5054197882a44cc3fc87ed032e101c0da8a0a880f105489987f90fca485a0bdc48100e6272c5d08b5d144210540e181552aa2040c0bd809906422b6a202c05d0f650f7e382855f0d6e0f921e6d2d908c50aa615492d0821b043453e40f3837e03cc5b843af87de3ee41d78f6c82bb00ec092815c874f0f1c99743978aae33ea185cce708ae343216bc0ed00ba042a169c68b06150b0e8538c2084533b5425a82b3045108861ef842a83ff4b4411f82a8836b0bec1af41a3a15e37e416b419fa3be40fc8bd4185812e0d820bdc40702f5056e0088b6882130cd40ad833e820f00747d440bb850229b2049c58f0b7102266438be080bb024c19681cf0212041c0da819f03fe017404481b11062235429c8a148113017404981ff036a041c08481cf04e206144d481a3011101760ff81b5020e042402e90110a52235405d405d824e07fc0c881cf0a7e0f0c110805d19161bb2110c1b1080907fe0ff8271012507fe04981070212073c0ff81850f2107fe0c881ff033e04240e790e5050208840938bc50e3d08860498221178a541a110c1b50022073c00a8bfb079a08820ffc19f27b1068e3c88bfb023228520cfc327012706d40838109039e01cc29f83970126013c0cf815f19a2191c49283230346358c5fd89650f8a044c53e8a8b24f1068e323923d1fee3bea0cfc1b5072e041c08481cf030a06fc41889831ac6041c0da8397012604240e78185037e20c40278337033e07ec0c88983002205bc0d18647247a2bb47668fa31d4a3e746c38e59260e131441741fba49a3eba0d1c107021206d41cb81cf030a06fc4188093009e0cdc0cf910512c62ae2049c191009e04ec0da8397020e042400881cf0126) (ReplayFast.packedGroup 6 0xfbc2c980cd00ca02049fc823d048e096c03c81670e16008c30583ef0b2603e41a880f3254a4784193911e848f0d441338d63066e096c13e8313130a49fa104cf6f163501e62cc8078830f1a9425f4079800a102c03c80f906a203cc0e88187138a47842ac8866830f03e41a880f3030e2c7458d82750985061e0e880f906a203cc03c8187041200140eb8797108e1e543b6879d0e721e6442791dd05a647845d68403170a47a4123826d16ae20841958bae85a7074407c835101e6075c3ce87390f42019403c825b890201743dd957e84130d4410484b708da4a920c3c07903a203e41a880f303ae0ccc12d91e105a6061c25f42d3963a09d62448b14830f1e543b6879d0e72061a12dc0f906a2074407981d70f2a1db43ce8739138a2c6c0c3c0a70f4209c4032824504ea061a104c35122b256845d6832706662d5c1698bae80f3074407c835101e6075c3ca876d04b60fbc201840b00f245644e28b1b170a2eb42938e9300ca0ffa03cc4b704b6102c03c9269076a0e4c12d840b07de03e41a880f3113a030a03cc0232562572425b825b08160fbc07c835101e60f0c10491ed20b6475c96c800d047a1084a778078841312dc40d41f983a2017c0fc905a83af3e541a981c9139104560e5815b0af103e607c811482ff2dbc5b681d1136a03cc0bf411583a204548db89b516d2072c8e58b6f16da03cc5b1864728c23bec17e8b308303100c5b0417f96d244a45b14115a36e096c205802323da17945b085d503a226d40278579141e096c1f785931616029c5b680f3043217d45b486fb23662d8c31e93010206131c22d850720721f22083c29f045103265c98bb103ae287408a8b6b01921f1c5d540c983ae287408a8b6b00e6271c0ed8bb101922e4c29f810305e6007c6de88b1173a2e948e484d70076041c52992b8822b05fc2488bb105ce0ba45a082f514f6489c5c9863d03ae28740bf820900e6271c38c81c301920d445d9833d022a1aec5d284d709e505fe5d58073138e2e4c5d881d7143a257c4069089098e040c0bf8b5903020c8438c42e783ae28745d88b9306622ecc1738bab12be2034844832502fe2d62173c2e7066303241af8bb11726075c50e8bab091252f20ebcbb103ae2e4c0088bab00e6271c894836683af2e4c5d88011175612240eb8bb306622dac2cd953a83af2e4c5d880111756122403989c7098a248c874868b16d60c8c5ac40c981920dac50e40c985c603245d581d716d63fbc3ce88131726257c5d841d786d6075c50e436b80e6271c0648bab05c62e4c0278bb322522ec20ebc0c917560b8c5c9816f02062ec4244910303ae10ba064cb93176218f4064864706d6004403989c70e3235ea1b5c0110192191c5d98bb1172618f41718a1d099608245b588b1174a135c7a440c997622e4c31e82e30022287408180c904ce0cbc1948b6b16b254047ca88b1038a1a743cc879d174a12dc3bd87cb022e0af42d1914f014240144e38e5f07860f145c3839b07de02a435983cf07a227fc0fdc6d30a2903260088a1d05c62e4c56b849116d622c45d284d9096a07ec5d882e316d63e543ce87390e9e2e4c081801f01922e74032839e86cf013c5d942e789222eca0fdc073138d075e0a9832516b106d67a58f4d0d563d120aed2d9077d02c68b681d71a1648ca044c0ef0369014e29f815c806700cc2cb80528067014c011860b00a601dc29f807b039e017420181b907de36f42a291b7004605bc214893309ce00cc44893670c8e046c5ed8149090211a46009511064e2c0c778836f06e900ce029805d0372008c10c85f50065014e02981cf00ba10a404480f514a204648218c1e8113014c2a281d101620b9c1508cc3011102c619183271fed02260e882e7039e017421490a7053604640fd81490c16100c1b3849480a7014c1b584e709ba02c409681d105ce073c02e84290c8e08741149537116e0a7c04485350c4e1cd2058c1d109ba139c029812d05ce151402e84290bca100caeb803d077e191c11483bd061a54dc18183270646300405843bd8bca08a40c78941214e0f8c1de436b83a216ac2d2800503a20b9c204854508523f347b683330b523d9c96b836b25b2088c31d92648b5707441738409080601740dc81cf0a7e24d42b983c302be0ecc29d82a1276d16a602e8327066615cc1e183b30a760a8468782288b4b0f142f2803d2bad014e02e81cf085214fc0d38b351de6014c2dd957e85a718ec169459f9d4e2d7a2cbd1b701e5162607a80f28a8b3f2492d80f2885316242a2840b000a0744a45802305ce104409c84ad0851162607c840b08221c2c096835f14a21404306455d9bbe4cb420f4545807a40442b0948a8a4f1bf42cb86b3014e2c4a214c665004237dc21445098026304a235c5f107290ae622e8822852b15842359010841312445d9835f064215745ac4115822a1bc41af8b6c822b0d7c5b741018c7a07241718c690f2e211c3cc884f0ef60bf415f8921123a29e410490c30a8a0b4c08a86870d0a152c2c4858f0a4e20643ba882b020207c42e64101857a0ae4080829484130b8c25b83930ae6082225fc9c9138a272c4df81cd09121314a5d437780e626d4170d12916dd08261048b91097e2e8a104c63b22524dbc5c742078412186407984fd00e6081a0a6d2370299081ea6d814c81e718641718d3501e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c09c92f9027604d40fe8575001e02f41a3842d09664004661945b2085003e02e909f004604e497c813b03fa15d425681350216084c9f681d5001e05ac0d883bf270e4502007c4ad00464be409c813b03fa017409a810b27da0754007800d077e426c1e241d582762b441e88d63004a3fdc5f3410b8aea008c84f810b11ae0b5c10980bf07720f440ea43f1a60a00121c7c27d11b9082e0e4820a80730fc401c838e897f17d400c812307950bb66e682ed1b9112f695f80cb13be3dac9d8904689733dac71290468197032c7854071aade01c2039c0730d45122e039857a81f301cc07c41d780e6075a242c0731ecd0536039814c87db01cc1f6446d80e649aa203c53f080d08860398220875f01cc1d7446980e6499222dc0730915108e0398422887b01cc51441758a7e05d21e9c07307a510be0398a26869f01cc1a7440980e6336a1ffc53f12790ff603988e687e714fc46443e38a7e137a1e8c07312c90f3e039897e877b14fc69c439f80e63f721cec07317190e4e0398f6c810f14fc043438b8a7e45f21bec53f21f1077603981dc86eb01ccaed436f80e6244a1b5c0732bad0d9e039899a86a301cc4d2433d80e6265219dc07313450cde0398970866301cc4d7432b80e626aa173c07313690b8603989ca85bf01cc4e142d380e6269a161c073138109b603989d884b701cc4c4424780e62672106c0731359082e0398978841301cc4ba41d19bd6146c2914187a5da06e20c0c3c30b6e10041d9417f806e041481a87a9222e0df47a54167a1560f0a091c079019104062fe80c881ab182c53d402b8056031c2878c6c81473e8c1568f588133528495382b72119015e1788d1480830fbc00cc0050816162400c80f50082013c0bf404181ea00645b48a0f00821cdc40886fb02cd01062bb80570032283c03989b516d22d8490080991582108c02080790df62db4051932702462d8c58580d505c1028e00c8a0f02ce202c3b6880f109e2db403c8a6529f62d943299431014630a42c18e931616450c8e540578032283c03989b516d215dc5b0920101322b0421186fb00322d845078073136a01e4532800500ae2c2c2ef81010c060a040fb88510ee2204c0b3d1b313c5040600c8b6d00f2001408091ed0b06028c1948b6509f24422080c10116d9015e00c8b6d0bce082c02b810186ee2d8a02bc5e716da01e438291ed0652015c2c1843d0146047c4fe8b64808301cc4da800521e6060200cc0050816059c00c8073138a2eb40208101175d010600c8b910e0a00640c38073138a07245d6816705c6286c51c879d0e7208243cc877b06a21bec03c8a79003e18f4458810317362e8c15e86610d2e08ac368867d0bca12040208b84830f01cc00c8011138a059c5d681870d4a04060808b90830f00440278bae82cf033403c835103a234d437e8167003200140398faf030e07dc0e48c690f3a1e5439c876d081629e450d82090aee2e140548e93126e2c6c106889515aa01e419d80d51df618ec5d74209a1e600142018b8483a30064002840b1759061e20589c4819b0464066416780f20d4469a8661000a102c10e407584560af200cc16723c2120443384b700ea01e400c804f030e179c918808d121a39c20c3c4810e0a001464986d10d2e12f481b840305850066381816723c201d435284fd00e6198400c89d882cf0d44079407582ce046403a82e3019b00cc27740758232059c0398703039a13f4002835723c21e742408813080a019403a89d90d66100c066407582ce4784039870301f2219c25d84b700ba13f403c800500ea52142018b8282cf13f41a880791a6a0e4c43340f981f2272a03ac11b0e0612041a88d3510ce01d43598065080a0e4a03ac0732935010603c83511a6a07241ab870514f2010458d8db722e2004c92383ca80831e543b6879d0f9646fc6468383248e2cfa00cc0f900320fbc0208074819b2e245c28611170101d603c83511a6a55fc8f08bad1736007c5c840418816006630584af039201e41a88d3506ae1e644278167019a01e41a88d35095e160c002870503a249947b68d0500322e1424483fd097219f45c1863112a1006625781d1000a072403c83511a6a0d5c3ca8799109e059c6828f6d0236330c3b6870507e6255c37285e70bc601d4104833b0a0632347498951167e07dc020801902760b7a0b3c583000a07448c392651a0a3b3c9bd40f983920d4403c8d35176a0d5c3ce881301f2059c201840b17162ebca4e94d282cf061c0b38a20830f00140e891d509ba3d9c916903082cf2ed43328baf12be2e5a07cc1c900f20d4469a83570f3a204c5da8ba901f22ebc0b3886b172d059e5d484cd01f31c2c20580f9096e461207cd1d5081600140e4807906a234d41ab879d0f261e643f68bb50042104424084931742217420a838b02f503362498410810318e4329848524e901e607c835101e6008c0e880790b26182c0b383ef0e1602049b0839c810301e40b3870b0046182c1f7859301f20d440798081176a2ebca4e91e0810301e40b3870b0dae008c30583ef01f20d4407981d1019a27245d6808110ce12ec05484b7174e22a45c440cd80f2059c38586ef01f20d4407981d1030e07241ab87990f02020405281a1015240ac44781f7250e160459c408181f201e40b386ef06a203cc0e483570f3a1ce438580230c16) (ReplayFast.packedGroup 6 0xed41dd811301b61a0a081c193019a01e40fe81030a06178c2b088091aca1862081c1fd02260dcc0c385030ae210c40408079168e036c7798d690516085206dc4811c9503360c9808100f20194414810301b6330c066811d02f600140ba9577075e4c9c01d8106819b033403c80f51052064c10d40db81ea03cc0818193010201e40ef8193037204e406d41b980ca061c1b98079078a06e41e141038502040c066807901ea20a40c9817b0437294408c8faf21ee140436c828482f74b5c03c8cc3010203d4414806503263bcc08e84ad02720efc1e28495264e0a7c7d28234820701e403281930206061c1b98281198604740ba817b0bca0dac01d909482f70f141df807919861204414943305b23e94aa6410381ea574a066c193010203342a2810302f647ec38a417b80f228ca081c079032603340bd8545006627ec0328139146617d43dc8311043600bc0bb810310da42ac1118229056a0adc0c3821f18c64d5c710417b819a064c0fe807902f208240bd821d8ab61232104c0810c8e47dc8eb847b0e0a14d430e957b0016183c1ca417b83264f22066c193010201e40bd8209043a4cc4066854515b228cc56a8adb13f63a7417a94bc843b01e4661817b2242064c0ee420982f6064c04080f3067e00cc525831d13aa08720eec0791986145a0bdc079032603d407981dd02f607f41048065023905ee96b850308620c742f18571192605ea104c3df00f2064c66181fd22de20a45fa810683bb03d40798081264e08720c9c08100f20f2c1dc81dd00320fbc07a819304ae0cd410484af25024f0c1d8425781ea064c19f41dd81ea0ee403c8cc3079600641f781dd065247f41049199003a1082104c705077212b44a88079079600641f7808103260fa417186e50ae219841668ea906fa140c27b8549169a0b646ec8d571eba396c09b909f0efa4b84755841c83bb01e41e5801907de3f4c03c83cb00320fbc10483bf077207741d4923707d24244940420980f20f2c08c83b90326140c02f929e83bb001403c80810772064c0ee858305c6102423483d10dfa0d5c3cc884f0cf2193c02f928083af023432340418082182a0bdc07902f207f4145800501020a541f58393116a0ec209fc03304ad03e61dd8e3681031c2c818870b0816461425b866500f2522c66184110926109c4168371230e173c002802101ea475409f80f9041202040eb863916da05ec5d341d79a82031c6c740f9976a2dbc37e80f882f705ec36387fd0f3e075a040c08116ce10545b24081841215e41618ba7173202045d442c382f610543488b9f25322e82104c2e704120b8416f891905850a760ed814482bf11a41c982f7081100ce0af80328537450c9b0425780460f9a10ac0c7000906e67e483b71dea346c0dc8187076a397c12b805500fe00ec6de800708a64c346c241b9876e061c1f784030372346c02a807f0076150c00c82150a660ecc3b393b6843f17d410f8e5726ca393210fc5f5238a0c449b2821e84af061c0dcc28111f104762d384ad1f92061c95e811d030e0dcc68d8efb1d22112c09c8ef2823b3be430185f526ca401c776811d076e54720c3c0511dd1057656b8acd07ea0e12028cd1b1df201440dc80050536057496b8fb5024505760c3815d07f23bcc01e83692afe046c23e86e506d61f9a0aec3f902ba3bcc96b80b30732219414e8a89079209bca2982568537346c77c829b070f086496b8386853729f496b838d1ded00c62ab80308373001414d92d7073a06e472a439da5ae17f430580c8871b17f4091429ba5b24b5c7d08f8b0bfa4b6401e92d70246032444c842904460eba12bc5b125ae3e842fe826f0f06095c10c83f91f0106e609c838c830f4b5c30540519a3606e409c8d1b1df2014496b823b25ae061c77983bb076a0e7453e8865053a146414d439da5ae0144140421f9d36393410f8f84871b0adc6de40d58bfa090c93980d486ef118c9bc8a3f111904fe07a813e86e3050c214436f8926470206ecc0b28fa1b4c06e4343814a0cc2193c13507390c2e36981d284b7073c00894c4835706ac2a742258bea0dc2096c12d080d02162af808483f719bc11241b78dae07ea02dc1b700b504560e48114835f13842c641a9835206ba0b4c02f02d1095602e88c6800f114c00341fb8dc611ba02dc05b071905d60ba860a835b10cc22f4193895a013c0c98237046655446968f4f1d2e38f42ab8ffd122d064e01185a68313216c764415b80460b8c02780110686036453d815b1a6e29fc25b84bb0ae629da0adca7d0022056c4b0825b127207240fd40238046139c32384dd02be12dc02e80f505c6004403c9551118e1204222890903120c9c2cf815b06ee2db20c4c2e324f206b20afc5f50246073c011818906de314c0958143096e03d417180110796139c26e815f0cc211f481b8bcf2a6e27d20afc6472afe095448440238772008c0af80f505b60f2c02e81cf27f615cc0118cc329d216442b0830a82bf01740e7815f03250f46234863b09090ee6305834787de12fa105c05d029507760ee874d0416108a19bcddf21aa30120b6c24302d90cc61fb896707590a766c18d971b250a6e7c990dd1fd619cc7f041d585ae12320d8c02505ad05b63fb927314f902c649880b082d70fc46e6410b82da12846d6401785360a7400b9350817b0cc40278336801f)) (q (ReplayFast.packedGroup 6 0x16e007805b000a040c71c405b81f238e47148e3d0ce201bc04980811c66016c71a4093a4e6151a02dc4351c5219c430a8023274a211438b86ab0a9a0e1c53e933704763534716907500b638ba040c4d3279101be71c8e291c7a19c42a6806f1c664f2471492db182a04e42968e2d19ee0ae486a406f801e38e41dd8e371c7a10ec9e481a5261901ae69686ab1a4d016e30a85b1093230343df88370fbe200c3208419090e54fa01ac00f289e4f2200bc05b002e4f2401a806f028636aa01ac01700b611d400b805b279200d43bb882900d60a0402a933a80d7535c53940359c7a005c01a8f0c80b7005c7868e3d01b600d610c8023181e35ea00cc00f08f1005e01a92d7279238f400c805b000a35ec71e87771a5a031c03582190132133c00b8303061a0622035cc1916a21d84001872900d5016e0078e3d25ae2a0c1dd83b5294202046bd40359e9a1ddc9e48e3d004649e46bd80eb000a041c9e480231e9a35ec0498e3d1a121ddc01a8d2d070e30643ad8717266e4ddc1fc82fd027a04ac83694f300b606fa01ac1071e9a35ec93c80931ba238f401a822b20ae0654233875923ca4ddca8987af0a420ed42bf83a71e49041e9e480231c7a37440838005077635ec7a48177028636ac1c883b51e49041e007802302023d32081c1010045024e3fb8d7b24f2374471e87771e9a008c0758005006a3d3405983b507763c947a4818302ee024a075c00f0bfa03ac56b8219050203fe83780ca81eb133c3bb830106ba0c5a079d2bf13be411c2d98e1f1b720aac75c40db801e169a065c2c9002d02c60078c58815f003c20940858046001497c84ad19e200cc6a68cf71c7a38ac06388150f461eb41e283bf0e261ccc28e8c5f1c3e10fc71980ef08e2127c88a8e2d08ba0f1ca85407980ba0c9a023c521231d00ce02386310066156c09d848c806701e40238033056604ec2584079801e011c01982b3027602bc97c88f2808f008c03c80471a5a02147868c0f044e04ec77d40af8432169a042cd2d25f23d346c68365000a0ed41dd80819e4a01f60c18f48808f04ec976800f095a49cc1218a7b0046011c0028287032d011e01184ad24e6011c6078d1c808f008c2569273006622ac607802318321d7482087610e521d643d78557008e3bfc2d8839103060e8c2e8816f1e0e125c352941e808f12b47848ee90eca417c77e907507aa22447448ff9008e01f41608ed680f300cc45580230aae33646bd84ad04ba07d43b087ab25da20546b54033804609bc0199279027603346b482a51acd00ce011826f02760acc6b44023802634ac01181391c76008c0098d2b006601e47a740339e8200cc0428f0a8067004c6958023006610cc0448f38806702bc77c80811e9e00cc2af8e3b054a498c7724033815e3be40408f4f1c76008c9468033238902be0098d2b026e008a040ce3b0046004c6958079826e0acc77c4015881e02ba009c01500263be404080652b3a008c13592ed1c76008c0658033819a0e0200ac0650102004c121959d14f9004e00a8f4f0046004c01f80791c750056042801381020194ace80231e16032c1338d63002a3d3c0098e9501b60c4c07980f5016200ca07ac31302660b3a058c4b7004603347728d6304ce38ec058926925aa3c8c4448f3881e7317437640db81020194ace80cb002a3d3c6b18267218a059a009c08100ca56740098f4a819b4f0c9c740159c763c2c9d487a50e2e0204032959d0196358c0668f411e96008c14b81fb0029033609d8022810b4bb4011408181023be471d82b3095a3d3a040c023095a3d3c0408297001e358c13393c305b617bc9c682f90b41020600780811e1638ec9d487ad0ec612b46788f4f110603fc10c829708f23a52040d2f9004501e615682d71dc901066e78e3b056e0d640568f4e806742ac7a340198032373a011c0230545006625680188047075c1ac4019856e3d3a00ac1bb1d29004e0238e8b00363c2a007c00f019a004c256802301ea01e41e582d1002a179c2958c93023e0b6a00ac00f019a004c20684ad07d201e41e5946b2316167400a80590032128c37684ce80330d1c00740138772003e07a8013019a020403c8033003223d481880850082036c002800f02be425206dc07900820064066803311ea0214301823e808301e400c80cd0066010447a4085895a010200cc5e70066006406d8013019a01e46db90fb095a14ac042810909ee0772019c01901b61c1419f9361003200cc06dc13f0322096a019c70506720cfc03c80cd0db2004c02f82711f9e46ac107821115a230741144019819a01e4019882900aa03d400c8705067e0ce429582a905324d6200cc0cd00f220a473981ff0c1a36dc1f780190a81004e07a80cd010201e40098179006639cc2a2833f066a3fdc382869919263bcc63586611d39004e0668079002600cc41480550a120a6c10982a90a6a4d62009c20b0296004c14d820b0296004c06680790242036c040957f0459004e06680790aea004c84f821281b7033406d80f31de5036e03c80812aee0484009860b256215a4201889101b50336081860b0206064c06681fd020e08241dd95c901ea04fc0fc848c820f041c0c980cd03fa0ed41dd810319e61a0a083c193019a07f403c810319e629f4240814b25da1fda081c079032603340fe80810a0610c42b881030516) (q (ReplayFast.packedGroup 6 0x20dc04086410c2e02a49c1802f0fb1020600a927924fe112c95e80230aa60dec3d187db06e60d8c33f8d63009e099c339866f250650640d685c50c6a00bc0548777017e56540f481370ca210bc40c940b090e159c96f8e3301de020406690c5016e042c445853b21c103361338313064a1bb41808c5d04321412040c133024e0c1409b82fd20e6330c85282db21aa0e2489a402f9ac6013c13393c327060bec2f74015a4fe0054256804d005e191a025c27d009500be6d180230d4a1b040468bdf01521124071802f1c2205fc1558e18805f038c224847b010209bc01781771c66041407387410932200471784d509fe0ed4002401584ce49fc7e4810f019a0174088833f0d8207940908563007e0704904865107fe0052090c2671ac6043c088805d214a0cfc360812107860f1476883d9023a232c3e7412181124ba43e741118fb2191a087cfc91b4604443ec810e8223008c13382db27860a9c054410f80ee008a067cda308ae384205fc26f055a359a054ce2704de359a03bc0210b920322029c70709c9009e15382b1011a389a010c05316de00841798bb48043014c5b78027175e004451082e1019222043ce874f0042014c5b782e1019222043cd883d0f3a1e4c0138baf0022288403b9379114a13b45c58b1f200a579c5d4839b172e0554260849c80ef2ed4064858f00a62dbc17088810f321dec03b8701004e2ebc0088a21017e02a45d040bf892647246fb8ef300ca03f43378187019e3dac15e40a9803e2e5a03bc0c900a62dbc3808027175e0044510892f05c224b417188810f321e045da8077000a02fc054858f168a19540878401171622343598c55009202540c240bf80ee00140298b6f05c203241718027175e4de42008b8a80ef014c5b782e101920b8c440879d0e9e009c5d780111442008603b900500421d4c5d440a981920bf45268bb480a703240548a7f00a611fc5da858f0c8e0962054c02723522eba029c02706be2eba013cbb5004e52740a84027976a2d141748b45176a0b8406483f70396009c2c7949d01b9009e5da865501921bfc17083f709fa29fc0ff8b1f004e2dbc057814d227e02fc10181d905fe014c8b3880f109e554433d405389022bc484280532811009e0ff8b1f176a195406482e107ee072c27e812123c21e643ca8af10f02046c01381a101520b1c3258b8a804f0b8406483f723c2120443383450dfe072c497892d058a1f440328027080a288404a8173021e0c64088836083ff2ed4a4e80c90bba19541a286ff05c20fdc0e5892f125a459c06e896d1bf6203c40585850b16213c134867b0b5e184c827415185c203241fb8bb522ce205c3cf880b0eda072c0ff8fef01ba2dbc2c1858f14fe0be49138b1f014e054413d41ff976a0bd417182e101920fdc5da9167102220f4405876d14fe07fc053827b03fa0a3a0ffcb1f244e081a0fec58302a307dc11d4091867e358c1e989fb0326160c17180fd03fa07fc048935f0a6e2b7475e8ade8123064c0ff95210f3a1d3c89f8091159e22c40a88aef09b61a5c1d284e882a3064c1fb84c7278a054412340918326174c0488ebd162907fe0c98ac7067a2b149bf83f7098e2b0c9be913f084907f6099813b1bf907ee121802b80460014015813b036b49740eb9464801306d400441f98432036a0f5d2ed043905260e7805d0291077e03780c882bb05ec002400f801e05720eec00f091d06fe007848a80e7003c03940c9801e03220a6c00f029906ee00783ec8373003c23641ad801e2e4a0d5c00f14f5065e0078d10832b003c1104193801e2b5a0c8c00f16d50626007837e82f7003c0f54175801e0d3a0b7c00f205905b6007828882cf003c3224163801e4c320afc00f04bd052e0078f56827f003c48540fb801e03ea098c00f1509036600780d88243003c268411d801e168a084c00f0bd1041e00783748207003ca164101801e0f6a07cc00f165503ae0078b048197003c59240b3801e2bf2038c00f16590136976813700e212b401680f9009a353412e80b2809b12b472f805d026e04ec0658023213e56e43d187ad09f61c4c3b1810101d6013467b84332732348c10c828128f24c72075c9871c5a03ac1eb92e6820338e478b8f6b04320a04a3c931d035a3cda07cc4ad1cbe04dc038802301f200140158d771a520c2478440f9895a04ec02e8137024e04cc038842b004a4cfc83a816681d727fc1838e3281973c247158d1d13fe3bf2038c05d00e204dca0540719ac612b4a0c826700ca049c06586d90dc21b9409988fb21562fec0168e1128221eb4395920904c249441e183c5037e0f6413e8ed1050201c423990928197049c099809881673dac6b5409984ce358c5fd87ef013e2a5419f40818ac6353493182ab1acd00ae0078100801334a46bb8f4d00a2008c0598e39250a020479f9465007e0ab42698ee31e6e03b429c8615086a3d140048c1904320a0406582c9061e06ac376400998ee008c3b0875f0eba1cc441b9041274a4b742e8851f0cda199c76285af0b5a06ec00482810055020671c803328c901de007839e80b70adc00b405181020194028900901321fdc040803d070e29f403b805b024a04c40758bfb1ac609c456c40eb9182123202dc08100ca01449ca805a81330f84040401d803a0984131827d02c5020602d816d00664f22037c5fd0045) (ReplayFast.packedGroup 6 0xd74098850d0a261ddca74805e80af12b403580150182021400e92f900ad021600a815c80d712b497c93c8808f0e5c0fa403382ca4922016c459016100ae09c8033008e00b409d8e29005638f43388092805700b409d9273048600ac71b8cf7008e4bb4715941114e61e8c21c87131c6603bc698932d28fe38b2023c139008d00ae09c802b008f00b4023402b8056142c0ef8004808f00cc71c402b805a04e405783c7008e00ac0fd800524e60362023c13900460edc1dd80331c5e33dc715853d1a9900b697c84ad008e04e404d8085015e0edc01183c7006633c40168e2f1c5635343ee9340808f4be40118099095a005405783c7027201ac03b8033005a38b467b8e371c5638f402480f1008e511a035d2f9004612b4035911b0276023ca8e409b8a1604e404240998272008c25692f9003a04ec010951d00d6446c047c227002a512c35592f681170c2c28a4087802a004469a817b018502060d68c5f090201cc0408e7107ee046c0a482e310ce2e3c25b857280ef01dc1e24081892e0fdc24084fd002a39c48fd811b02920b8c199865c80e701cc5b482e701020fdc0c8408196da0b9c0e58a6505ea057c06491b301b901ce0af80db003a00845b18011141e132c06486f305ce04540408073010e2d9a039c4d7200a01cc7ec4081803a00845b18b6d0c72057c06486f305ce29941f7840116c202048a38383107601ec4278b6529fe194c33b40878d12066a041c0db1a5102062ed93d520321f02022c0c506320384022407b8926076c08d847d2572553432c84d7169d002e005864680f3350c2528e3e80ef129c058400b803a1af48eb856308f641a44de800b08ca11acabd40758636028a038c01d0c8d019e07c807101d6055c0594063802a28ca02bd23d002d014e00e8020806f17743b8884110a207f4300401f8236052200ec4e10e0e470400f801d0e0e0dbc09d8491035e028401b821905fa014c361811700ce1a640c44053802a1a9404684f5020612f201bd2a3003a007c24881af0276144495180a10e0e0dbc1718037020e18a405a822f011e114201bc441020d007e24887072382007400f86c3022e06bc05083c31ee212ac0458984803f1c1c8e0801d06de076c25a84ad0c6212040a182e30502007c04f84f50c9e4e7c53e81ab0df219ec429879f11d606aa00fc4ad011a050c3728c3c803b4a8c383801d06de470405080370922100402986b7095a1e2c11d828114a229cc53e805712fa2d1c00f8a6480af04e4414855c80a74a8c00e803708021244050870723820dbc36181170ade0f0c7b884ab01162b4403382e51da900de87b8faf011a3aa200ec05725461c1c0088075003a1b0c08b8699014212442008053023e018c102870703b64704aa9819500f2378c0c4401d814201d408e80830e0e1adc638801d00aa080c0ed9100803b1c1c03a80570d6e31c410b81e1023a020c03b8dbd011a086435281db06de470400e92090be209fc1418785002a107c040806500f62a040c381d1010e00dc25c4081a1c64884758818880ef015c38381e10c3101d602b8707002201d435b8c7114aa31ac720909f053901d638381e100ae4a8c20087070d861a4c050836f14a20cdc08340578232015a031c7070aca0fca02bc05705ba023438386c3036e1c1c36186930d2a076c0a2810900ea018c050856480eb045c95187070a8622640c040578e0e193c754865f00ee470424891550c62004402b8d351ded015e24081dd02be059c0e280571b7a0d4c93a81390f3229f468d877b00e901de10080771d52158c04c8081002a227447b40998e0e0782040cea900ee157c04080838e0e06948e0408185aa4eda03bcea90cb61922033c6c30c52378a025c01500de064a017c0150325007635e84f4802b00540178267003a008c6b18da3009649e4067845517be0eec0338431069606fc03b406780560142025c647002a12b4a0c802f1b46008c00e804f0d822f7c2298e110ac64b64050804b07de125408d8067028241a404c4067a5b2158c24087d9079a04fc63d404b800a00ac06a401d805e012c9e4801d0222012e011802f1b46358c00e81d9002a099c097835d0fde2fec182815901520abc93c920926e2191a00ec02f04ce0b6c00e84ad017100766b1804b04ce0b6c186802f00ce007404089bd0afa026c76a401d802a00bc1338243025a00749048fc91b460ad493c4081805e099c16d830d00ce0c54189913d0712073c19f8fc91b46009c9d34067847643dc17793b68097099c16d8313061a00540178141025e050c4c280231b46506405482af24f24824025823d02c500be00a81350252099c6b1806701b60fa4017922480cf005409c80331a9a008c02e8267250a020c0ba402fa4a2012c5684015804601dc00a802324fe49e40408e11016e02fc33794190ac210c47c6802f01520abc6d184d300ce1afc5ef8447055a0eaa033c0b704ce00540408e1124f249fc05f866f283215846b1802325ae502c01780a9055e368c0998127060a019c21884d32a9a19fc027844d077609b4a92800480cf0bfc3848066805f00bc05b40bf817e02dc00a802f0eed02fe05b80811c22005493c927f0046013c269802f2b2a09bc21e84351c6502de0408e11002a099c02892d70ac2065c0bc40818046005493c85531ac649fc02786a504ce112c95e837b0f52)))) (q (q (ReplayFast.packedGroup 6 0x10e00c803329e619347fc802b006a017c5f1818b0085017e29a8211198602ea021c0190066193429a803503da08e2019c01900ba00cc02182c9003200ac01a907300a64e0c048828100c5014e0d88018808700cc00c802b006a00f60d881788067006402e803505fa08e4100801f002a00640158035048608e42c181f705ae009483981a3032608941e985dd006605ec300401983ae4f2400a8035107e4a9c02d8f6b0936086400c803d00b6423201ec035254d00eea688f4c806b00ec01a803d06e6019497681370636061a01ec03d05ad00d601d92d90076017c00780350046005ca32805b26ba19bc6a4804302d60ed41dd80530306372a02fc14300bd00ee03d803b026e019c4ef407b8076050c09b8015006a008c95f855703ea1d843d581d7257e20fca6b837a8077017c015803b002a00d42468089215606cc8e294e31235017e02a803b80be00ec16b4067802a00d47b5405f83ae4f2202ad3b7054a0ac46dd40539b860adc79240358432014c02f8055006a019c039882900fe00ec17893c926864eda02fc0350432019c039801504e207e402f82f11ded014e0fc8280806b00d4029807b00ce0e1c011855700c304f40958219152201544378137257e050c07f877713be1ef404284ad013e49741bc87a90fe6021c0c7806101920204a674087841e44bc60e9190810b1ddc275809f1f9e0c5460e838880a7015410c807b12ba019c9a7805304fa4294629407b826e08640338015070e09c40118087006a01ec19f86a5011a03ca03dc137027a03d201ac137050212b401a406783e2086403380d700d701540a5807f004a015c0694067843220a406d828100aa01fc01d80d32676497202fc2190295014e027813d026e021c17d805280af04f409b82fb065e014e9d58c1d01e901161a99373037501062e19404806f03644c640338bba20e4421876d0f3e214419e833b05e65482018c3f7075a204c01b402f83b2015c9cf401f8066290c01791a9003e2c2a017c02f0062007c588808500f60ccc500832900d62c02018c02f00ce023a017c05f003e2c3c190802e803f007c50181c50126014c00f809300620b4c064870105e60d543cb88470c7617fc020879d0e721e643bd8795002a0d0401988cf11a22c4c1fa8c5521e60ddc04580448083401458c4031803a0324019820d140e2cbc0e48041164240140188b2280831c04ae1879b107a1e743e5873903920fd432b8c5527aa43cc2ca80408127024c047cb27011e01ea049cb1b05e6032416982750521011604a8097008a0af2045c19d0c760bcc4408797108e1e643bd87010aaa022c3e885c30b8e16140b9817121860af43428756803f004400f804f00f62ca200fc011003e2c6a017c015005e01ec552803314862c048ce86ef23520cb40178b29065628140e1871d162900c60188b14811f00bc588804f140e03e41698e45162901ee00f802080cf007c0178067065a28241908b0900d7509c58a4067805e007c00a8aac805f1c24019919d1485007e1698067003e01ac196802e80d7007c07c80670066290c58891ad0ab21aba017c0151555007e0178067039600cc521805d01920fdc035801f01060eb440b879f00f6023c0b08c68811f00cc521807b003e399457c4085802a2a8a03dc05d039e04643c795e880d703241718b0b0c760fdc0e586f5068231a414888670aaa022c3ca86a90cd201aa017c067065a00bc0198a4305fe007c0e586f507ee01ec1d6914d101a1b3442381bd0481007e240801f29f9020e0528b351c9e1204032833080f700cc521807b065a0c8c2e48aa102ae2a7a03dc05d023222140c680650f1e12041a1406780ce280a035c5f704d1019e0198a430246019c8dc8b0a80cf032490c91bb16020c845524033843200ca02fc0151551015e01590728067290c019805701b6225202bc06b00ae0cbc0ec8a4305f60214033807b0502330c17d81d9118a09c402f812717f501ee0d484f11189019e2999363057500ce0358057065a0c84197807b148600cc04782f51a360bec033858f0105023e07c820d140e2c1c90c8b2e8067015c190832f1486023c06983e3024a00cc14085cf0919023e02b832f14860bec09b808525a2017c6618280810b12b460e82ba80f7015c197832100f60a4c02b835f0e1e334c09b80df14ea2c5432380b480f7015c52180cb164e2bec2c782f505f6036c77b406b802a2a9202bc2d300e6015c58d801d163e290c0088a0323be1e7c0e480c90e020d0406d8b1d0502163c17b946b26f201ec5898b170802008c3298005051a145202bc0c900e6290c58a805705e23af41fb82d280af290c0398b1500ae281c027806b1fde1e741698b1f1026131484e406b80e60bc45214057839a163c17b8489063e0a447fd80bc8083176c3e04031a3be1e743c9874f09961a241a6817d08861faa007c0db0432021400e806b002a015c97c92d70082023c06f8005001e0e140108ac114d640144fd8ad3252e067c063803119ed023e03580db010a007402b83bb27a6051c19f408580d600540bd800500d6005402b83b50776036c2188503043215c45f8868280d712b40b792f90ac201ac3bb9393054101ae97c906f0eed017ea24877680af01ac02b84ad25f2158406d827102de023c02f83e5062a0212047c16f00ae036c25692f906520216624877680bf) (ReplayFast.packedGroup 6 0x1e003805523ee191c8eb82710a760ca400680330015001e02880230a96099c01f90ab000e012a014c02725b2016401380230a960154028821904ce00fc00390ab25ed009e01380510432005c3bb8079008e08f42678df5005a00a40338054805300a481d87a30f5a1f6c395841b08ba486c82f803a80f3016400b802700a2050c029844f1145009e02893c9008a009c3234075a08e1494424403d80aa011c5ba803c80e30164029805501a200ea00fc025003e08f202dc0710001007e02d801e8017002c00f400180023862038c36d003d01b6000843680c7489c00f4059800238e202ac0011c55014e0008e3480a300046cd404b800238da023c00119ed01160008e288087000471e403f8002353201ec0011c1d00ee0008e2c807300047174035a042007a019c27304c900b60008e32803300540bd92c8801300cc064816d0b1e06e2000c0010032002401a802d24e6044ca03848c805b005401680011ed600e2016c00103d600040048054800300640168015007a064c011803f0086003c2c1804d05c600240f9959500761ec4adc87a30f5a405c399804507de011c000807306ba0d6c00c800900ba1d249b182eb13ae09cc92881e70ee63b22000d15303a607240004047801e00243d88035128a56e43d187af0e260d8c2ab801503c6176c2eb85d913424d04823933d1db218dc2988f1a808b008c00a803d007e010c007804d00121ec4aca8035128a56e43d6806d0009010e0268009006a0b2c1568daa807f00f4026803f001e014a01fc03d009a014c01e802d009a006453e8015069200ac0048035128a549ca54803f151d00f600a8019005a052c025403b801200d4254402d807a0064026802d001200d44a2822b01b600ea01ec02d00a212b4004803500960b2c1158230805b00b401e804d00a500f6016801500124ef2016c271003206ac004803d009a00ac2698a7d00860934022832f0e9229d452783cf07ee00141da802c808b09c401e8019009a00ac2698043049a04cc0938bfb00ba00949b08301008a35f413e80e9256d011600e8019009a002491b9281072615ac7544043803229f40078397002a002401a803b128a549c48b8a3f2952018c74b403d806a00f402890ab0ac6002c23080f704e20944127824d003200249b086b70d7a0c041de8d7d071500f601a8cd504e20914007801903560b8c004801f0046315c02587770bfa42ac00283b5008e11843de803d00e60cbc3a4832114ea0664086403d802a07d43b087310eb21ebc00c81ab0bba00d493080450f2a1db4124827723d2010c055935b0079011e17184810c8e01c4197816c803300d400c8243001e08e410c8417008d00e60048ed7054a3ba200cc0390032013410c8053802a00247b587b080330064025c0090eee12b492e40398032003c01c804d0077002401d4039801e06d400cc2ff006a005410c8009003200e402681c7009a005400490570ec21eaca0887b08073006400a821900710066029804d006a01641568d2d00b20ab4029804d043200640258005007f00240119595076a0eec03e8ed88033014c2a8801500b20ab44ff84d3007e013400c80350b0608f402d8063a8e23c6a02cc05309a6013400c8059001200d43e6405b84e209f44e9813301d1016600a90570ebe20dc0048ee70b06008caca94e71dbe3b74a548365086a00149d283dc80a7016410c801900a200d400a8cd527321d643b0875d0f5e410402982ab0b0600540c9816b0aa2008c6a483b500e2053c6e140538096002400283bb00a5016600c80510ac600d42c1823d04e2016413f824d071e1874855846109d5016600c805100b20aac01a801900a211ec2c1823d0b06005401a94710e8d01668558015043200d466a93990ec20024029c0151dbe359c6dd8ee1089205a200cc219003200540158039806a00e49cc87610f5600244ef9411292d006601580510c8e42ac23d91f7003a1af44d8861d003224fa028c0090eed011e004848300ea303c03c4019a156002cabd810101f60f02004c019001e00240568050801300640568053002a00640078035008e14e40d8814b0011011e023805306b60d7400a8019001e00d4953946520ae1d8417d8729062e3024a894053808e0064007803521b1011e00c80ad0032003c02880190ab6011c0298019001e00d4953946500b608ac1768a7c808f014c00a8019001e00d4015830119aa138c02387590eca0afc00c800f006a4a9ca32933903dd014e00c8053015a018a029c019001e00d4121823d059253cc01f80ed00a60162031c019001e00d4121823d0592086400a8cd5008e1d6480b80630032003c01a8243047a0b24033d06f0ad9018e16d805f0606008c02d8db90496352202fc30d0bdd010e05380ab013900f667283a119c100ce06c90da803300f4021801900664924326862729e641b47fc801501da00d4029802500be0c041928cc3247a11d202fc02b002a0bfc85a83fc80a720c4376403d8032017400c802b006a00f4021801900664924186906d1ff2005401580350432014c6fc90210db64674a2888ef2a65014e02180350472080c00c803324920c8419482530a51010e00c805d003200cc02180590c9a017c0298cc3002a00d499f40598c9a14d4a79821700b21bb202fc0430032014c0199249061a1934296862b006a08f4048835d07c9)) (q (ReplayFast.packedGroup 5 0x1e00080150006002c17f8007005e00cc022400780020054001919d0e12004c005863b00560092001c01500060062002c63b000a013402140058d4a18ec00b85cf00b1000e0648015000e002400183f7000a00dc0084003802a000a004c0010056034a003c001233a1c2401080c9000200548ce800d000e014c004805d005203f41fb86ef05fe13243fd819d1222019484380228013000400a82ff03b22cd40d388250045001e0008015001a0bfc003802f00120ba4022402f80020bfc029919d0db200bc7d78045021219d402c400d819200048ce87090db61bbc17f848100560034018808300c600d401d86470451003600a802b001a001c31d80258c8e005a008c02700b10006000801d002200e2000c001002a006601280528003120400080188077000402f403980020cfa01bc001018100ce000845a805b000491e4029800227ea013c0010295009600091fa8047000474e401f80020d2200dc00106cd004e0008350801f00041fd400d80022bda005c001067500260008ab6800f000457a400395aa000600180f70002002c06d8059000e0b8c006825500221204004400d800e000406d8059000601340ee80508017001c011800101b601642a5800b05020e1c02b806104e1002e000800700160c8419782fb1d31002e0008b4700ca036c02c8023019217ec0378003000e0134171807302b60b140b380a700b609c2003c001008a34d4003832f06be00dc0008d3501b60164133828100d63142003c001065a34d2001c0c90002036c133804300b2153400180250056014c3378a7d124e24a452382810b0e001c023801300d2002c02a84d31c0211dc016939d0075002e225941700ea01043d1400780022902001c00101b6016402180c904ce014403780050eee000c1dd83b504e200fc025934d1c12115413c802c800720fc00080db00b20144021845702c5000600384ad000e003c00180010432047c005813719e200f2005c001004a0752003c001000e0134976800304321b040058243009a00ac0448045036601c2005c003003a001c360800125da01da003c001001604dc1718003065e008c064802b000e014c02c804303ee19bc2fb8a4716da3d8400f400b8006007419786fb0652013c000802b01fa1fdc5238a1f16da2eb45ad81531172131c5ca40078a5e0002001c6472aa2010a000c001095a000410c93c9046e08cc007805100aa005ca898d33254d000610c826700a201640118027019201bc0028029008e08f4003800300aa11ec1dd802d00da012c01f800101ca09e439f8039009241d401d40038a96504400d87a3000601243d7803b0afe41d41e383a10071) (q (ReplayFast.packedGroup 1 0x3d32000c00323520002002c01d0007000c00a80c9001e002c003801f0b1e0bd400480050026013c01493010035002600a8003000e007c00582f50089) (ReplayFast.packedGroup 0 0x8005002a036c0138647005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33884 : (runProg 6 (evenMask 217) (s33884,get4 s33884 0) p33884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h94 h100 h102 h106 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,Z5091,Z948,Z948⟩,⟨(R u102 Z2058 102),Z5995,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2884 u24 24),Z7163,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z194,Z4124,Z194,Z194⟩,⟨Z1171,Z5288,Z1171,Z1171⟩,⟨Z2242,(R (R Z6399 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3097,(R Z7291 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u26 Z469 26),Z4504,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5444 u36 36) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2475,(R Z6756 u82 82),Z2475,Z2475⟩,⟨(R u63 Z3273 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4772,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5762 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,(R Z6972 u70 70),Z2645,Z2645⟩,⟨Z3575,Z7659,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,(R (R Z5156 u36 36) u100 100),Z978,Z978⟩,⟨Z2122,(R Z6083 u70 70),Z2122,Z2122⟩,⟨(R u113 Z2946 113),(R Z7190 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4208,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1286 u90 90),Z5315,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,Z6587,Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7340,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4575 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1528 94),(R Z5486 u124 124),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2514 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R (R Z7542 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4796,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R (R Z5778 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2695 u124 124),(R Z7044 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3620,Z7686,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3831,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1021 u88 88),Z5207,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2145,(R Z6186 u82 82),Z2145,Z2145⟩,⟨Z2986,(R Z7218 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4298,Z349,Z349⟩,⟨Z1343,(R (R Z5363 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2355,Z6663,Z2355,Z2355⟩,⟨(R u94 Z3222 94),(R (R Z7406 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4649 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5614 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6873,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,(R (R (R Z7559 u24 24) u88 88) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4862 u36 36) u100 100),Z758,Z758⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5823,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R Z2750 u118 118),(R (R Z7086 u24 24) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3668,(R Z7768 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,Z5255,Z1072,Z1072⟩,⟨Z2209,(R (R Z6363 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4424,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5394,Z1393,Z1393⟩,⟨(R u102 Z2388 102),(R Z6723 u70 70),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R (R Z5709 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6929 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z794 79),(R Z4899 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,(R Z5869 u124 124),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z7111,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,Z7843,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,Z5101,Z952,Z952⟩,⟨Z2066,Z6015,Z2066,Z2066⟩,⟨(R (R Z2907 u88 88) u118 118),Z7169,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R (R Z5296 u106 106) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2254,Z6483,Z2254,Z2254⟩,⟨(R u63 Z3127 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4528 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1470 u30 30),Z5453,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2479,(R Z6761 u82 82),Z2479,Z2479⟩,⟨(R u127 Z3294 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4780,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R (R Z6999 u70 70) u118 118),Z2656,Z2656⟩,⟨Z3589,Z7667,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z5176 u106 106) u124 124),Z985,Z985⟩,⟨(R Z2131 u106 106),(R (R Z6115 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4228 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),Z5323,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2340,Z6607,Z2340,Z2340⟩,⟨Z3185,Z7361,Z3185,Z3185⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 Z1535 94),Z5505,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2525 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R (R Z7547 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4806 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1901 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7050 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3637,Z7740,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R (R Z5237 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2149,(R Z6207 u82 82),Z2149,Z2149⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z7225 u82 82) u118 118),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z374 u24 24),Z4312,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,Z5370,Z1369,Z1369⟩,⟨Z2364,Z6679,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4661 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5640,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2541,Z2541⟩,⟨Z3451,(R (R Z7563 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,Z5831,Z1978,Z1978⟩,⟨Z2768,(R (R Z7090 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3684,Z7786,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z153,Z3882,Z153,Z153⟩,⟨Z1082,Z5263,Z1082,Z1082⟩,⟨Z2217,(R (R Z6374 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3079,(R Z7275 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z434 65),Z4448,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),(R Z5400 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2397 u106 106),(R (R Z6734 u24 24) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4724 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5713 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,Z7623,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5062,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R Z5947 u118 118),Z2027,Z2027⟩,⟨(R u127 Z2846 127),Z7115,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7848 u118 118),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z965,Z5144,Z965,Z965⟩,⟨Z2076,(R Z6031 u70 70),Z2076,Z2076⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7175 u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1238 26),Z5303,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6539,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4560 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 Z1480 94),(R Z5462 u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2498,Z6767,Z2498,Z2498⟩,⟨(R Z3316 u124 124),(R (R Z7532 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u94 Z716 94),Z4786,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1812 u100 100),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2668 u36 36),(R Z7027 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,Z7677,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z5197,Z1004,Z1004⟩,⟨Z2137,Z6143,Z2137,Z2137⟩,⟨Z2965,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4252,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1302 26),(R (R Z5342 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2344,(R Z6623 u118 118),Z2344,Z2344⟩,⟨(R Z3201 u30 30),Z7389,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4588 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 Z1542 94),(R (R Z5598 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2529 113),Z6817,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R (R Z7551 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4828 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z7058,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1053,(R Z5245 u124 124),Z1053,Z1053⟩,⟨Z2153,(R Z6222 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R Z7233 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z386,(R (R Z4331 u36 36) u100 100),Z386,Z386⟩,⟨Z1376,(R (R Z5376 u36 36) u100 100),Z1376,Z1376⟩,⟨(R Z2372 u38 38),Z6697,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3240 63),(R Z7459 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1606,(R Z5661 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7568,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),(R Z4884 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,(R Z5838 u106 106),Z2001,Z2001⟩,⟨(R Z2778 u38 38),(R (R Z7094 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3690,Z7807,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3950,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5269 u36 36) u100 100),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2224,(R (R Z6384 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3086,(R (R Z7281 u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4468,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1405 26),Z5411,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4753,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,Z7629,Z3542,Z3542⟩⟩,⟨⟨(R u26 Z875 26),Z5067,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2038,(R Z5962 u82 82),Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z7132,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R (R Z5152 u36 36) u100 100),Z970,Z970⟩,⟨Z2104,(R Z6054 u70 70),Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R Z7185 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z261,(R Z4184 u124 124),Z261,Z261⟩,⟨Z1274,Z5309,Z1274,Z1274⟩,⟨Z2300,Z6555,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7331,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4568 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,(R (R Z5468 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2503,(R (R Z6793 u24 24) u88 88),Z2503,Z2503⟩,⟨Z3321,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4791,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5774 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2673 u36 36),(R Z7037 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,Z7681,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5202,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2141,Z6159,Z2141,Z2141⟩,⟨Z2977,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4276 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5350 u124 124),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2349,(R Z6647 u118 118),Z2349,Z2349⟩,⟨(R u94 Z3213 94),(R (R Z7398 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u76 Z606 76),Z4636,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5609 u36 36) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2533 113),Z6842,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R (R Z7555 u24 24) u88 88) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),Z4855,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1955 102),(R Z5818 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2739 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7762,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5251 u106 106),Z1063,Z1063⟩,⟨Z2159,(R (R Z6294 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u127 Z3056 127),(R Z7237 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4348,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1388,(R (R (R Z5380 u36 36) u100 100) u124 124),Z1388,Z1388⟩,⟨Z2377,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5669 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R (R Z6914 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7576 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4890,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2007,(R Z5855 u124 124),Z2007,Z2007⟩,⟨(R u63 Z2811 63),Z7102,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3696,Z7827,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4020,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1153 u24 24),(R (R Z5273 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2237,(R (R Z6390 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3093,(R (R Z7285 u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R Z4488 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4764,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5745 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,Z7647,Z3564,Z3564⟩⟩,⟨⟨Z922,(R Z5071 u124 124),Z922,Z922⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5974 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2862,Z7157,Z2862,Z2862⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z949,(R (R Z5092 u36 36) u100 100),Z949,Z949⟩,⟨(R u102 Z2059 102),Z5999,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2891,Z7164,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,Z5289,Z1174,Z1174⟩,⟨Z2243,Z6402,Z2243,Z2243⟩,⟨Z3124,(R (R Z7293 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z478 26),(R Z4508 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨Z2476,(R Z6757 u82 82),Z2476,Z2476⟩,⟨(R u63 Z3274 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4774 u36 36) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1765,(R (R Z5763 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2647,(R Z6977 u70 70),Z2647,Z2647⟩,⟨Z3577,Z7662,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z5166,Z979,Z979⟩,⟨Z2125,(R Z6091 u70 70),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R Z7193 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4214 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1287,Z5316,Z1287,Z1287⟩,⟨Z2330,Z6591,Z2330,Z2330⟩,⟨Z3175,(R Z7341 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4576 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1529 94),(R Z5501 u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R (R (R Z7544 u24 24) u88 88) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R Z4797 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),(R (R Z5779 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2696 u100 100),(R Z7046 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,(R Z7687 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5212 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2146,(R Z6195 u82 82),Z2146,Z2146⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7220 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z353,Z4300,Z353,Z353⟩,⟨Z1363,Z5365,Z1363,Z1363⟩,⟨Z2358,(R Z6667 u118 118),Z2358,Z2358⟩,⟨(R Z3224 u118 118),(R (R Z7407 u24 24) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4652 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6875,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7560 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4863 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5824,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2755,(R (R Z7087 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3670,Z7781,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1074,(R Z5256 u124 124),Z1074,Z1074⟩,⟨Z2210,(R (R Z6366 u24 24) u88 88),Z2210,Z2210⟩,⟨(R Z3068 u124 124),(R Z7256 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4432 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5397 u106 106),Z1394,Z1394⟩,⟨(R u102 Z2389 102),(R Z6727 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4716 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,Z7607,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4900,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z5870,Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z7112,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3708,(R Z7844 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z5117 u36 36) u100 100),Z960,Z960⟩,⟨(R u102 Z2070 102),Z6019,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7171,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4152 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R Z5297 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2263 u36 36),Z6490,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3128 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4536,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5454 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2491,(R (R Z6762 u82 82) u118 118),Z2491,Z2491⟩,⟨(R u127 Z3298 127),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4781,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1789 u36 36),(R (R Z5767 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,(R (R Z7007 u70 70) u118 118),Z2658,Z2658⟩,⟨Z3591,Z7672,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z5193,Z986,Z986⟩,⟨(R Z2133 u106 106),Z6131,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4236,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1296 26),(R Z5325 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2341,Z6611,Z2341,Z2341⟩,⟨Z3194,Z7365,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 Z1536 94),(R Z5506 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7548 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z4809,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1905 102),(R (R Z5783 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2700,(R (R Z7051 u82 82) u118 118),Z2700,Z2700⟩,⟨Z3639,Z7747,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1048,(R Z5240 u106 106),Z1048,Z1048⟩,⟨Z2150,(R Z6211 u82 82),Z2150,Z2150⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7228 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4320,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,(R Z5371 u124 124),Z1370,Z1370⟩,⟨Z2367,Z6685,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7429,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4664 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5641 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R (R Z7564 u24 24) u88 88) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4867 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,(R Z5833 u124 124),Z1980,Z1980⟩,⟨(R Z2774 u38 38),(R (R Z7091 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,Z7790,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1083,Z5264,Z1083,Z1083⟩,⟨Z2218,(R (R Z6375 u24 24) u88 88),Z2218,Z2218⟩,⟨Z3080,(R (R Z7276 u82 82) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z437 65),Z4452,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R Z5401 u106 106) u124 124),Z1399,Z1399⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7624,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5063 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2028,(R Z5954 u70 70),Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R Z7116 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,Z7850,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R Z5149 u36 36) u100 100),Z966,Z966⟩,⟨(R Z2081 u100 100),(R (R Z6035 u70 70) u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2917 49),(R Z7176 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4172,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1242 26),Z5304,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u76 Z2275 76),Z6543,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3151 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1481 94),(R (R Z5465 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2499,Z6776,Z2499,Z2499⟩,⟨Z3318,(R (R Z7534 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),Z4787,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1813 u100 100),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,(R Z7028 u70 70),Z2669,Z2669⟩,⟨Z3613,Z7678,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R Z5198 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2138,Z6147,Z2138,Z2138⟩,⟨Z2968,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),Z4264,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1303 26),Z5344,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2345,Z6631,Z2345,Z2345⟩,⟨(R Z3202 u30 30),Z7392,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4624 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 Z1546 94),(R Z5601 u106 106),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2530 113),Z6824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7552 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4839 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5787 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z7062,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1057,Z5247,Z1057,Z1057⟩,⟨Z2154,(R Z6223 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z7234 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z397,(R (R Z4332 u36 36) u100 100),Z397,Z397⟩,⟨Z1381,(R (R Z5377 u36 36) u100 100),Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z6703 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3241 63),Z7482,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7571,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R Z4885 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,(R Z5839 u106 106),Z2002,Z2002⟩,⟨(R Z2779 u38 38),Z7097,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3691,Z7811,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3954,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1129,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1129,Z1129⟩,⟨Z2229,(R (R Z6386 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3087,(R Z7282 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1407 26),Z5412,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6748 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7507 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,Z4757,Z680,Z680⟩,⟨Z1712,(R Z5735 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7631,Z3543,Z3543⟩⟩,⟨⟨(R u26 Z878 26),Z5068,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2039,(R Z5963 u82 82),Z2039,Z2039⟩,⟨Z2855,Z7133,Z2855,Z2855⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R (R Z5153 u36 36) u100 100),Z972,Z972⟩,⟨Z2107,(R Z6067 u70 70),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4188,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1282 u90 90),(R Z5310 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6559,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7335,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4572 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,(R (R Z5469 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2504,(R (R Z6794 u24 24) u88 88),Z2504,Z2504⟩,⟨Z3322,(R (R Z7538 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),(R Z4792 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5775 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2680,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2680,Z2680⟩,⟨Z3617,Z7682,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5204,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,(R Z6163 u118 118),Z2142,Z2142⟩,⟨(R u26 Z2978 26),(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4284,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5352,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2351,Z6649,Z2351,Z2351⟩,⟨Z3215,(R (R Z7399 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z607 76),Z4640,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 Z1550 94),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2534 113),Z6847,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7556 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),Z4856,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1961 102),(R Z5819 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2743 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,Z7765,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,Z5252,Z1069,Z1069⟩,⟨Z2162,(R (R Z6350 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u127 Z3057 127),(R Z7251 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4352,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1389,(R (R Z5381 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u102 Z2382 102),(R Z6719 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1644 94),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2550 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7577,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4892 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z7104,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7833,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4024 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1154 u24 24),(R (R Z5274 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2238,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2238,Z2238⟩,⟨Z3094,(R Z7286 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨(R u76 Z1426 76),Z5439,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,Z4765,Z693,Z693⟩,⟨(R Z1736 u36 36),Z5747,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7648,Z3566,Z3566⟩⟩,⟨⟨Z924,(R (R Z5078 u36 36) u100 100),Z924,Z924⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5975 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2870,Z7158,Z2870,Z2870⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,Z5098,Z950,Z950⟩,⟨(R u102 Z2060 102),Z6003,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2902,Z7166,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z201 1),Z4140,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5294 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2245,Z6411,Z2245,Z2245⟩,⟨(R u63 Z3125 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4512,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1468 u30 30),Z5451,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2477,(R Z6759 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4776,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1786 u36 36),(R (R Z5764 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2652,(R Z6979 u70 70),Z2652,Z2652⟩,⟨Z3578,Z7664,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z980,Z5167,Z980,Z980⟩,⟨Z2128,(R Z6103 u82 82),Z2128,Z2128⟩,⟨(R u113 Z2952 113),(R Z7194 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R (R Z4216 u36 36) u100 100),Z300,Z300⟩,⟨(R u26 Z1290 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2338,(R Z6595 u118 118),Z2338,Z2338⟩,⟨Z3177,Z7342,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4580 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1530 94),Z5503,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R (R Z7545 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),Z4798,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1899 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7047 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3633,Z7736,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z2147,(R Z6199 u82 82),Z2147,Z2147⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7222 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z354,Z4304,Z354,Z354⟩,⟨Z1364,(R Z5366 u106 106),Z1364,Z1364⟩,⟨Z2360,Z6669,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4656 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5616 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6877,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R (R Z7561 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4864 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z5826 u124 124),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨Z2757,(R (R Z7088 u24 24) u88 88),Z2757,Z2757⟩,⟨Z3680,Z7782,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1075,(R (R Z5258 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2212,(R (R Z6370 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3073,(R (R Z7263 u82 82) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),Z4440,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),(R Z5398 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2390,(R (R Z6729 u70 70) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4718,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6937 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3498,Z7617,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5057,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,(R Z5871 u124 124),Z2024,Z2024⟩,⟨(R u127 Z2840 127),Z7113,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3710,Z7845,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R Z5128 u36 36) u100 100),Z961,Z961⟩,⟨(R u102 Z2071 102),(R Z6022 u118 118),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7173 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5300,Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u36 36),Z6534,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3137 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4540,Z512,Z512⟩,⟨(R u94 Z1478 94),(R Z5457 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2492,(R Z6763 u82 82),Z2492,Z2492⟩,⟨(R u127 Z3299 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z4782 u124 124),Z710,Z710⟩,⟨Z1808,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1808,Z1808⟩,⟨Z2660,(R Z7023 u70 70),Z2660,Z2660⟩,⟨Z3593,Z7673,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5195,Z990,Z990⟩,⟨(R Z2134 u106 106),Z6135,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4240,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1297 26),Z5326,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2342,Z6615,Z2342,Z2342⟩,⟨(R Z3199 u30 30),(R Z7368 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4585 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 Z1540 94),Z5507,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2527 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R Z7549 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z4811 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2701 49),(R Z7052 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1051,Z5241,Z1051,Z1051⟩,⟨Z2151,(R Z6215 u82 82),Z2151,Z2151⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7230 u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z378 u24 24),Z4324,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,(R (R Z5374 u36 36) u100 100),Z1371,Z1371⟩,⟨(R Z2369 u38 38),Z6691,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),Z7433,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4668 u106 106) u124 124),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5648 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R (R Z7565 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z768 15),(R Z4876 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,Z5834,Z1989,Z1989⟩,⟨(R Z2776 u38 38),(R (R Z7092 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3688,Z7793,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3886,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1086,(R Z5266 u124 124),Z1086,Z1086⟩,⟨Z2219,(R (R Z6382 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3083,(R Z7277 u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),Z4456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5402 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6738,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4732 u124 124),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z7626,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5065,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z5955 u70 70),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7852 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R (R Z5150 u36 36) u100 100) u106 106),Z967,Z967⟩,⟨Z2084,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z7183 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,Z4176,Z249,Z249⟩,⟨Z1261,Z5307,Z1261,Z1261⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6547,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3152 127),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1482 94),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2501,(R Z6777 u118 118),Z2501,Z2501⟩,⟨Z3319,(R (R Z7535 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),Z4788,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),(R Z7030 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3614,Z7679,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,Z5200,Z1006,Z1006⟩,⟨Z2139,Z6151,Z2139,Z2139⟩,⟨(R u26 Z2969 26),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4268,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1304 26),(R Z5345 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2347,Z6639,Z2347,Z2347⟩,⟨(R Z3203 u30 30),(R Z7395 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u76 Z604 76),Z4628,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5604,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7553 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4849 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2719 49),Z7065,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7758,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1058,(R (R Z5248 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2155,(R (R Z6227 u82 82) u118 118),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7235 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4340,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1382,(R (R Z5378 u36 36) u100 100),Z1382,Z1382⟩,⟨(R Z2374 u38 38),(R Z6713 u70 70),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5666 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7573,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4887 u106 106) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,(R (R Z5850 u106 106) u124 124),Z2004,Z2004⟩,⟨Z2806,Z7098,Z2806,Z2806⟩,⟨Z3692,Z7814,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4004,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1150 u24 24),(R (R Z5271 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,(R (R Z6387 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3091,(R Z7283 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4476 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1409 26),(R Z5413 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R (R Z4758 u36 36) u100 100),Z682,Z682⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5736 u106 106) u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,Z7645,Z3559,Z3559⟩⟩,⟨⟨Z887,Z5069,Z887,Z887⟩,⟨Z2040,Z5970,Z2040,Z2040⟩,⟨Z2859,Z7136,Z2859,Z2859⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5154 u36 36) u100 100),Z973,Z973⟩,⟨Z2108,(R Z6071 u70 70),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z7187 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4190,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),(R Z5312 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z6571,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7338,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4573 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1492,Z1492⟩,⟨Z2505,(R (R Z6796 u24 24) u88 88),Z2505,Z2505⟩,⟨Z3324,(R (R Z7539 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4794,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),(R (R Z5776 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,(R Z7040 u82 82),Z2686,Z2686⟩,⟨Z3618,Z7684,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5205,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2143,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2143,Z2143⟩,⟨(R u26 Z2981 26),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4288 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z5353 u36 36) u100 100),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2352,Z6655,Z2352,Z2352⟩,⟨(R u94 Z3216 94),(R (R Z7401 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4644 u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R Z5611 u36 36) u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2535 113),Z6859,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R (R Z7557 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4860 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5820 u106 106),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2744 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z7766 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,Z5253,Z1070,Z1070⟩,⟨Z2189,(R (R Z6354 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7252 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4356,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R Z5390 u106 106),Z1390,Z1390⟩,⟨(R u102 Z2383 102),(R Z6721 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4700,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1645 94),(R (R Z5671 u36 36) u100 100),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2551 49),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7592,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z792 79),Z4894,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2010,Z5859,Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R Z7105 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7836,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4028,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1167,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1167,Z1167⟩,⟨Z2240,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2240,Z2240⟩,⟨Z3095,(R Z7287 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R u76 Z1428 76),Z5440,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2454,(R Z6754 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4768,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1737 u38 38),(R Z5748 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6959 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩,⟨⟨Z935,Z5084,Z935,Z935⟩,⟨(R (R Z2053 u36 36) u38 38),Z5982,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,Z7159,Z2871,Z2871⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,(R Z5100 u124 124),Z951,Z951⟩,⟨Z2064,Z6007,Z2064,Z2064⟩,⟨(R Z2906 u118 118),Z7167,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5295 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z6482,Z2248,Z2248⟩,⟨(R u63 Z3126 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4516 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1469 u30 30),(R Z5452 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2478,(R Z6760 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z704,Z4779,Z704,Z704⟩,⟨(R Z1787 u36 36),(R (R Z5765 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2654,(R Z6981 u70 70),Z2654,Z2654⟩,⟨Z3579,Z7666,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R Z5174 u106 106),Z984,Z984⟩,⟨(R Z2130 u106 106),(R (R Z6114 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4226 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),(R Z5320 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2339,Z6603,Z2339,Z2339⟩,⟨Z3182,Z7356,Z3182,Z3182⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1534 94),(R Z5504 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2524 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z7546 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4803 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7048 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3635,Z7737,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5236,Z1025,Z1025⟩,⟨Z2148,(R Z6203 u82 82),Z2148,Z2148⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z7224 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z366,(R Z4308 u124 124),Z366,Z366⟩,⟨Z1366,Z5369,Z1366,Z1366⟩,⟨Z2361,Z6675,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4660 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5636 u106 106) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R (R (R Z7562 u24 24) u88 88) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4865 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5827,Z1977,Z1977⟩,⟨Z2764,(R (R Z7089 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3682,Z7783,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨Z1076,(R Z5261 u106 106),Z1076,Z1076⟩,⟨Z2214,(R (R Z6373 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3074,(R Z7264 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z426 1),(R Z4444 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z5399 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2394 102),(R Z6731 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4720,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5712 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2594,Z2594⟩,⟨Z3500,Z7618,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5061,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,(R Z5872 u124 124),Z2025,Z2025⟩,⟨(R u127 Z2841 127),Z7114,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3715,(R Z7846 u118 118),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R Z5138 u36 36) u100 100),Z964,Z964⟩,⟨(R u102 Z2072 102),(R Z6023 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2910 u88 88),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4164 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1236 26),Z5302,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6535,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3139 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4552,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1479 94),Z5460,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2497,(R (R Z6765 u24 24) u88 88),Z2497,Z2497⟩,⟨(R u127 Z3300 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4783,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1809,Z1809⟩,⟨Z2665,(R Z7026 u70 70),Z2665,Z2665⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),Z5196,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2135,Z6139,Z2135,Z2135⟩,⟨Z2961,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4244,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1298 26),Z5341,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2343,Z6619,Z2343,Z2343⟩,⟨(R Z3200 u30 30),Z7387,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4587 u36 36) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u94 Z1541 94),(R Z5508 u124 124),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R (R (R Z7550 u24 24) u88 88) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1907 102),(R (R Z5785 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2705 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3642,Z7753,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1052,Z5243,Z1052,Z1052⟩,⟨Z2152,(R Z6219 u82 82),Z2152,Z2152⟩,⟨Z3018,(R Z7231 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4329 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1375,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1375,Z1375⟩,⟨(R Z2370 u38 38),(R Z6695 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7451 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4672 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5653 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4883 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1999,(R Z5837 u124 124),Z1999,Z1999⟩,⟨(R Z2777 u38 38),(R (R (R Z7093 u24 24) u88 88) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3689,Z7802,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3910,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z2223,(R (R Z6383 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3085,(R Z7278 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),(R Z4464 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5408,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6742,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R (R Z7505 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7627,Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5066 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2030,Z5959,Z2030,Z2030⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5151 u36 36) u100 100),Z969,Z969⟩,⟨Z2089,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2089,Z2089⟩,⟨(R u49 Z2921 49),(R Z7184 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z4180,Z258,Z258⟩,⟨Z1273,(R Z5308 u124 124),Z1273,Z1273⟩,⟨Z2295,Z6551,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1483 94),(R (R Z5467 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2502,(R (R Z6779 u24 24) u88 88),Z2502,Z2502⟩,⟨Z3320,(R (R Z7536 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4789 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2671 u36 36),(R Z7035 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3615,(R Z7680 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R Z5201 u106 106),Z1016,Z1016⟩,⟨Z2140,Z6155,Z2140,Z2140⟩,⟨(R u26 Z2972 26),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4274 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1308 26),Z5348,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,Z6643,Z2348,Z2348⟩,⟨(R u94 Z3210 94),Z7396,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z605 76),Z4632,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5606 u124 124),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2532 113),(R Z6827 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7554 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1952 102),(R Z5817 u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2738 113),Z7067,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,Z7759,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1059,Z5250,Z1059,Z1059⟩,⟨Z2156,(R (R Z6238 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4344 u106 106),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1383,(R (R Z5379 u36 36) u100 100),Z1383,Z1383⟩,⟨(R u102 Z2376 102),(R (R Z6714 u70 70) u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3248 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4688 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1629 u30 30),(R (R Z5668 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6912 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7575,Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4888 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2006,Z5853,Z2006,Z2006⟩,⟨(R u63 Z2808 63),Z7100,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3694,Z7822,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4012 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1151 u24 24),(R (R Z5272 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2236,(R (R Z6389 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3092,(R Z7284 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z450 65),Z4484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z5414,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4761 u106 106),Z689,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5741 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,Z7646,Z3563,Z3563⟩⟩,⟨⟨Z917,Z5070,Z917,Z917⟩,⟨Z2050,(R (R Z5973 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2860,Z7144,Z2860,Z2860⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R (R (R Z5155 u36 36) u100 100) u124 124),Z974,Z974⟩,⟨Z2121,(R Z6079 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4192,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1285 u90 90),Z5314,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6575,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7339,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4574 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5472 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R (R Z7541 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),Z4795,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7043 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3619,(R Z7685 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1020 u82 82),(R Z5206 u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2144,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2144,Z2144⟩,⟨(R u26 Z2984 26),(R Z7217 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4296,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5356 u106 106),Z1341,Z1341⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,⟨(R u94 Z3219 94),(R (R Z7404 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u76 Z609 76),Z4648,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z5613 u36 36) u100 100),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2536 113),Z6869,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,(R (R Z7558 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R Z5821 u106 106) u124 124),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u113 Z2745 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,Z7767,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1071,Z5254,Z1071,Z1071⟩,⟨Z2191,(R (R Z6362 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z7254 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4360,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1392,Z5393,Z1392,Z1392⟩,⟨Z2384,(R Z6722 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3252 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4708,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1657 u88 88),Z5698,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2569 113),(R Z6920 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7596,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z793 79),Z4897,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2013,(R Z5864 u124 124),Z2013,Z2013⟩,⟨(R u63 Z2826 63),Z7108,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,Z7839,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4032,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1168,(R (R Z5276 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2241,(R (R Z6398 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3096,(R (R Z7290 u82 82) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u26 Z465 26),Z4500,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u76 Z1437 76),(R Z5441 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2465,(R Z6755 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3272 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4771,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1757 102),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2636 113),(R Z6966 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3574,Z7657,Z3574,Z3574⟩⟩,⟨⟨Z941,Z5087,Z941,Z941⟩,⟨(R (R Z2056 u36 36) u38 38),Z5990,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),Z7162,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33884 ok33884)
