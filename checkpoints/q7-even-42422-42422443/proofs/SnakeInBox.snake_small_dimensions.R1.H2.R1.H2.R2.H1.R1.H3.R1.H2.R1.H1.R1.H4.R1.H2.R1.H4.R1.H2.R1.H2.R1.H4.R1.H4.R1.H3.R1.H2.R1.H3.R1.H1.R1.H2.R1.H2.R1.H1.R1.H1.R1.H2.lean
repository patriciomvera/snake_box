import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 126456052375686) (lf 783712102706954268) (lf 126456052375686) (lf 126456052375686)) (node (lf 8043708269824413548682) (lf 864791188845625398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 107761267212296) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177462849682) (lf 119852807585832) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393817) (lf 990899680093896724) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10403094675) (lf 98960543219752) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043788) (lf 9298239990318203011150) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139104664395965) (lf 945863685833375794) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 864770298930003984) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 117653516222508) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 13154222175) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 111063828627530) (lf 3260685) (lf 3260685)))) (node (node (node (lf 873778601320824964) (lf 3260743) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 129205167055019) (lf 837755298235498524) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849541) (lf 1116992771199762486) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 8560054939110678544396) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622771) (lf 1116991671687872552) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215052822) (lf 963883575726948424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 882803394639970342) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 7526974222785304559632) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393267) (lf 98961684070444) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 9298239994716249522262) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 107764488208440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 927820693713305616) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 837765193840148526) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1044956066809110620) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 1098997069488488536) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 1543577607) (lf 1543577607)) (node (lf 11745452199) (lf 1116978477548503068) (lf 11745452199) (lf 11745452199)) (node (lf 113813011087502) (lf 1116994970222919738) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434676557187077582389300) (lf 909834886264209420) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 16443220149) (lf 105557948629032) (lf 16443220149) (lf 16443220149)) (node (lf 66526426865737) (lf 1135026961187029064) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854496202495295672) (lf 1098986072358944806) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 927843783054671916) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 74774039224328) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 945863686504464444) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 9150666003643397701648) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 864790089333997620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 8560036922513145774088) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 127550597431376) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 131954281660560) (lf 8043744272225569259548) (lf 131954281660560) (lf 131954281660560)) (node (lf 101553901283135817486237712) (lf 1080969471201968192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 3219847) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 963882476215304232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 9150548943038434689100) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 972885283060777002) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118759605059720) (lf 810727103401459728) (lf 118759605059720) (lf 118759605059720)) (node (lf 95509714830349899516968988) (lf 5637734444) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2007269) (lf 93465736896554) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 1044938474891575356) (lf 3219847) (lf 3219847))) (node (node (lf 15369412741) (lf 783712100156801052) (lf 15369412741) (lf 15369412741)) (node (lf 99135754527527676485877768) (lf 918833285667848244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584211023) (lf 828737105475076104) (lf 7584211023) (lf 7584211023)) (lf 3195187)))) (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 810733700471226396) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 74774039101448) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3293533) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 810743593928343592) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 9150548936441364922432) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305946681) (lf 909808493958610964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 138546786959395) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 864786790262095916) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353243) (lf 1117010363385823316) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 107764085784626) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569869) (lf 927820693310603280) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 138546787287084) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 108858899685446) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 120959433146448) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099466) (lf 864776895194464284) (lf 128655344099466) (lf 128655344099466)) (node (lf 120960038027460) (lf 9298122883533751631926) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 882806691430072332) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093899) (lf 3195245) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996995733) (lf 918834384642424872) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 1135020364117164104) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283577) (lf 828753598149492774) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147990677) (lf 79167790317584) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 1135006070465789996) (lf 102816351084699) (lf 102816351084699)) (node (lf 2097372) (lf 9298276025712291807322) (lf 2097372) (lf 2097372)) (node (lf 2105535) (lf 1044942878038360120) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 9298086833846011674640) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 95663149350958) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 6272523563778688778248) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359007) (lf 127556503044200) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 7896125283639350624284) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 981886979388637242) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641320629) (lf 990899679557025804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956875) (lf 3277173) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 927853679062138956) (lf 1777879) (lf 1777879)) (node (lf 8255135803) (lf 882803394908405802) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376981) (lf 927820693310373904) (lf 12416376981) (lf 12416376981)) (node (lf 68723570860061) (lf 1135009369000722476) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 107764756873276) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 810733698323644444) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 7896071253637961613364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 882798994580127752) (lf 68727060930605) (lf 68727060930605)) (lf 3162411))) (node (node (node (lf 9740205152082650513412) (lf 3408215) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 32439284441139) (lf 9150666010240467468316) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 801722102901522452) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728588) (lf 3441021) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136309) (lf 113255335444520) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 963883575726997582) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 1098986072627380266) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 9150395787665754980368) (lf 6107144219) (lf 6107144219)) (node (lf 103916399665309) (lf 136347495497772) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986815079) (lf 107764756766780) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 108864805142598) (lf 3293443) (lf 3293443))) (node (node (lf 15302295684) (lf 864776894657429532) (lf 15302295684) (lf 15302295684)) (node (lf 58829174300683) (lf 8855364995867386429492) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449927727) (lf 846751502105542664) (lf 7449927727) (lf 7449927727)) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1333122668064743432) (lf 819740898920677404) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 51132458688525) (lf 963870381587365942) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132188991568) (lf 882786900220477452) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559941) (lf 3195235) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 1135002771930857512) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 927853678659469384) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 990873288056635412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 113254932742179) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 95663149137964) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1135026961187029076) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 945853783786258482) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 1080943082922901520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 1135024762163740716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 111057922941002) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 972892981387001938) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479093893) (lf 3342701) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 1135007169977434152) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108004270019068102) (lf 136347495596104) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303956185273) (lf 8117414160427787976742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 864770297587630096) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 100061195714604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 105015977697340) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 1044936275599687736) (lf 2023663) (lf 2023663))) (node (node (lf 990895282651873420) (lf 1116971880478834704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026932878448541828) (lf 981880382318870574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 7748542346939895201862) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 927827290783072284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523123217) (lf 9298122885732774887482) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205941) (lf 8560181039900245147660) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 5637734440) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 9298086866831360507980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 882808892466626602) (lf 16980598971) (lf 16980598971))) (node (node (lf 14564139159) (lf 1116971880478507024) (lf 14564139159) (lf 14564139159)) (node (lf 35738221912093) (lf 105558753935404) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069)) (node (lf 2105593) (lf 972880879511273532) (lf 2105593) (lf 2105593))) (node (node (lf 1564815) (lf 85766739132444) (lf 1564815) (lf 1564815)) (node (lf 57730333745223) (lf 918833285130944564) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630956) (lf 8560054936911655288840) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3326251))) (node (node (node (lf 9731907717) (lf 3178841) (lf 9731907717) (lf 9731907717)) (node (lf 100617462112403) (lf 100059182366760) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 9298077853035035983936) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 882806691966943252) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 3359103) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542185) (lf 136347495596072) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294557) (lf 1135020364117213262) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 1044928579018293290) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550643867) (lf 7527091316375616405520) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472885) (lf 1080976068271767596) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118569510) (lf 108864805265478) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178761) (lf 1044943978355294278) (lf 3178761) (lf 3178761))) (node (node (lf 30239321546759) (lf 85767544471580) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233317385788735498) (lf 1116991671688134708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 846751503984590856) (lf 16175194319) (lf 16175194319)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 7896125297933001785398) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771))) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299797) (lf 98960878764072) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1080976068271767624) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 6789167522324991524902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645553156114) (lf 702640709660016656) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124558541550665754) (lf 819754091852234796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053652125) (lf 8855419057754612645974) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007711) (lf 846777892263657528) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186389) (lf 918813494458548240) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559225) (lf 1135039055815114796) (lf 12953559225) (lf 12953559225)) (node (lf 108807751488355205487820872) (lf 1044950569250971730) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 1098993770953605202) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3342667) (lf 1220741) (lf 1220741)) (node (lf 1351139265865949196) (lf 85767544700956) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 100949364644900102929432590) (lf 102260219117626) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 8560136003903971360780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918820095555379338) (lf 3441009) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622741) (lf 102260219002920) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 1117010363385823304) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 107763280248870) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237139) (lf 1080943082922639376) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 1135007169977434156) (lf 1548349) (lf 1548349)) (node (lf 876611) (lf 127556167467103) (lf 876611) (lf 876611)) (node (lf 2105473) (lf 9003056044246666379320) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 9150548910053085855760) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 6272640657369000624136) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 1044946171204337738) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 16174817425) (lf 981870486714220572) (lf 16174817425) (lf 16174817425)) (node (lf 62127843418129) (lf 927847081589669952) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982863540) (lf 9003001976861882023948) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892968591) (lf 3473785) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 136347495497768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1117004865827668044) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 891820489767960618) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14564139145) (lf 7084360451406527102992) (lf 14564139145) (lf 14564139145)) (node (lf 68723570810925) (lf 1116998268757737516) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 81371108990996) (lf 16443580645) (lf 16443580645)) (node (lf 2105537) (lf 8560262131081817030716) (lf 2105537) (lf 2105537))) (node (node (lf 4362346513) (lf 963856087935942684) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852041) (lf 981883680853655604) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623227781164) (lf 882806691161636872) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3440943))) (node (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 112155286667304) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 9298086860234290741312) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 909834886801080340) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 11511308769138242388008) (lf 1117010363385823272) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 68725718556749) (lf 9298122896727891165262) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067049149) (lf 8560136024794692288562) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 7527109330774125920272) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 963883575726948396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257831) (lf 118760409915480) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 945866985576218698) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 1116978477548273692) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221707) (lf 9150566944242804670516) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 945863683014803464) (lf 16040911055) (lf 16040911055)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 7084360458003596869660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634004080183119200394) (lf 7527136373262611120182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 1098986070345678856) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624254603) (lf 3539291) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376486105234) (lf 131948911886376) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48933972369429) (lf 1135012667535818816) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122665) (lf 1044942875622440980) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 4832198691) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1135039055815114792) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839352759550854397980) (lf 9298276019115222040654) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153060609606975708) (lf 972885283597647922) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 9150449830861283524624) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 119852807913516) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 134153572876383) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 1098989372907094090) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 102266259726474) (lf 7896044218846057807900) (lf 102266259726474) (lf 102266259726474)) (node (lf 112713566560397) (lf 1135007169977679926) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 9002776796880513089548) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017453136398098436) (lf 3309929) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973740181) (lf 1135006070465789992) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 981897974504865864) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 8560090982201348735014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12147925139) (lf 702640712344371216) (lf 12147925139) (lf 12147925139)) (node (lf 103916399583387) (lf 963869282075574316) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248788697) (lf 9298276023513268551766) (lf 17248788697) (lf 17248788697)) (node (lf 2105595) (lf 945863686236028984) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 7896134284241535614992) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 864786790799114286) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 120953527591004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 1044956072983199836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 1134992876326420508) (lf 11745452175) (lf 11745452175)) (node (lf 130855776895118) (lf 1135009369000837178) (lf 130855776895118) (lf 130855776895118)) (node (lf 112434528969722038816768052) (lf 107761535418380) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 918839882200645672) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900403601495457864) (lf 1117024657037197384) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056315) (lf 1044926379995037734) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 837748699420786704) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 102260219002924) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 107761535541260) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 972885284268736572) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 9298239956233342550032) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 7527136372163099492404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722712141) (lf 747672312182259720) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457321) (lf 1099005860212703312) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 8855401011470265925660) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716465226540220432) (lf 1116998268757803072) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 7748398204264028389396) (lf 8121147495) (lf 8121147495))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1080976068271767592) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 9298122895628379537484) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 990899681570291754) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118759605043336) (lf 7896017190651223769104) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115557187765) (lf 117653516124204) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876165) (lf 107764085678130) (lf 1876165) (lf 1876165)) (node (lf 3227907) (lf 9003056046445689634876) (lf 3227907) (lf 3227907))) (node (node (lf 1474692) (lf 810733698323677212) (lf 1474692) (lf 1474692)) (node (lf 12101532535098593320968) (lf 8855355988668131672116) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7584210991) (lf 9002839845076273135624) (lf 7584210991) (lf 7584210991)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 8855247889082935050268) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 918834384642572342) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510992464) (lf 9002956938666584981512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 837765192095219752) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 9298122889031309770816) (lf 64327672078421) (lf 64327672078421)) (node (lf 66527500640313) (lf 7748542319452104507412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 138546787147820) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 95662343831596) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 1135024762163740756) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204125884) (lf 1098986073164251186) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85835946946058649289785356) (lf 79170474934288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 981902372551442476) (lf 1564847) (lf 1564847)) (node (lf 62129454243881) (lf 945866978798223434) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440913) (lf 127556503011408) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422538) (lf 7527136358968959959068) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 112713499443340) (lf 864793387868880954) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880243) (lf 828739302619283468) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 100061195714600) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441649815) (lf 117653516222536) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 9002839861568947552294) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147925125) (lf 783705503087001616) (lf 12147925125) (lf 12147925125)) (node (lf 138001260109979) (lf 864791188308672556) (lf 138001260109979) (lf 138001260109979)) (node (lf 2097368) (lf 9298276037806919712880) (lf 2097368) (lf 2097368)) (node (lf 2056439) (lf 107764488437816) (lf 2056439) (lf 2056439))) (node (node (lf 846763051944411276) (lf 963849490866536464) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 918829987132964910) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 6789032397843495747592) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408159) (lf 1099005865581510760) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 8855355975473992138780) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1080966172667183162) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104664576181) (lf 1044942875085570060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 3309941) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 1135012667535654952) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 7896134317226884448332) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 7748434245155675324458) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563860629) (lf 79170474704912) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977645) (lf 105557948629036) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 76973062479884) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 1098986073835339836) (lf 2105597) (lf 2105597))) (node (node (lf 1564827) (lf 819740897712603164) (lf 1564827) (lf 1564827)) (node (lf 48933703852103) (lf 8043645206227906461748) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 7305676339897124077576) (lf 62129722466349) (lf 62129722466349)) (lf 3244331))) (node (node (node (lf 9740205152083120300038) (lf 3424599) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92487031301390908245950482) (lf 9298275991627431346204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 8043699256020504772672) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 8117369114535909539860) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728584) (lf 3473789) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 1135020364117164072) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 981897974504915022) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 7748524317148222898218) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 9297969740255699828752) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 138546787188780) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 891816086688284732) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 945864786552963142) (lf 3318163) (lf 3318163))) (node (node (lf 15302295684) (lf 85766739165212) (lf 15302295684) (lf 15302295684)) (node (lf 99740291233317385855918146) (lf 9150512901047276126260) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 7969840191345168711688) (lf 7449731119) (lf 7449731119)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1080963973643829302) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 666609716033650700) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 3260771) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286613) (lf 819754091852234792) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262711230546) (lf 112155823800392) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643491687329514818043960) (lf 8560235087493820203028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29139004465171) (lf 1117004865827602499) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 963865983540641836) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353229) (lf 1117024657037197396) (lf 16980353229) (lf 16980353229)) (node (lf 1056863) (lf 882808893406150712) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 1116971880478736400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 1080983764853276716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 127550328922192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 990907379896516690) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 9298023790048298139676) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139655) (lf 9298023806540972556346) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 882808890453360652) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685090997) (lf 864793387331960872) (lf 12685090997) (lf 12685090997)) (node (lf 1108004270019068054) (lf 138546787287112) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956054201) (lf 8560136018197622521894) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838659603) (lf 79169669365776) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 963870381587218476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 13154902111) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8560262128882793775160) (lf 2023615) (lf 2023615))) (node (node (lf 990895282651824268) (lf 1134986279256752144) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 108858899562566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (node (lf 12953444497) (lf 7896134290838605381660) (lf 12953444497) (lf 12953444497)) (node (lf 62127843434513) (lf 9150566947541339553850) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461493) (lf 990868890010124300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 3408249) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 117653516124200) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 963882476215369804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 846770193803214890) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416360585) (lf 1134986279256424464) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311917) (lf 963875879145439276) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 972858889748545556) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 990895278289190972) (lf 17249018049) (lf 17249018049))) (node (node (lf 104463940632718) (lf 918820090991149084) (lf 104463940632718) (lf 104463940632718)) (node (lf 48933166964745) (lf 927840484519903284) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016382146554406048989228) (lf 882803392626704392) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391789))) (node (node (node (lf 79174032212100) (lf 3211609) (lf 79174032212100) (lf 79174032212100)) (node (lf 133602945179827) (lf 102258474057768) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 927847081992372288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 882808890990231572) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 138546787287080) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 8043744299713359953998) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 9002956957358282653738) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 819734302656217104) (lf 14698127515) (lf 14698127515)) (node (lf 139100905971869) (lf 1117004865827602476) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040927463) (lf 111063828521034) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 108864805371974) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 963856087935975452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 8855401024664405458996) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 891820487486259208) (lf 16175194287) (lf 16175194287)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 7084387479601361141788) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468941) (lf 9150503894947532996662) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 882796795825274892) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950966136882) (lf 918833285130780712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003799) (lf 1117004865827602504) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 6936741474914936373286) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182981059645083369476) (lf 6641530507245635469328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550600218) (lf 837768490630152236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 9150566962934502342742) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974959) (lf 9002857885863061717048) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 8855355968876922372112) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 1135043453861691436) (lf 17248559289) (lf 17248559289)) (node (lf 108807456308923179341512744) (lf 115455969452114) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293461) (lf 990910678431400024) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 963856087936204828) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 963872580610621498) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 846753703007846412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095354028164) (lf 3457393) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443187381) (lf 1080966172666970152) (lf 16443187381) (lf 16443187381)) (node (lf 48934106603593) (lf 1135024762163740744) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 945863685028069414) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237127) (lf 1116971880478474256) (lf 1237127) (lf 1237127)) (node (lf 35738222026805) (lf 864793387331960876) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 107761267105800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 891820490975920188) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 9298122862643030704144) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 9150404814656219037748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 6936723444023752441864) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 9002956974950468698186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 1080949679992766492) (lf 12886327440) (lf 12886327440)) (node (lf 62127843385361) (lf 105558754000960) (lf 62127843385361) (lf 62127843385361)) (node (lf 1117027414004498612) (lf 1098955282677858316) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 138546787188776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1135019264605585484) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 909834888277475370) (lf 2072701) (lf 2072701))) (node (node (lf 101165137297544) (lf 810727102596153360) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570810909) (lf 1135012667535654956) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241477) (lf 107764958674982) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 9002983988851651575868) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1080949679992406044) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 1080962874132201524) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 828737103596027912) (lf 1957999) (lf 1957999)) (lf 3457327))) (node (node (node (lf 5033517067) (lf 3391835) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 113254932512808) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 963875879145603136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 107762072289300) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 1135024762163740712) (lf 106115288719541) (lf 106115288719541)) (node (lf 51132995575837) (lf 9150566958536455831630) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719069) (lf 891820490304831538) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 837748701165731856) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898681500) (lf 1080977167783411756) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16040911047) (lf 120959433171036) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 972888583340490826) (lf 3178765) (lf 3178765))) (node (node (lf 100067236438150) (lf 1134992876326191132) (lf 100067236438150) (lf 100067236438150)) (node (lf 129207314800843) (lf 9150666023434607001652) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 972885280779075592) (lf 16040911023) (lf 16040911023)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 810733699665920028) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058123378647646346) (lf 864791189650931766) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722695761) (lf 891787500258377736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 3244381) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322962) (lf 136347495268392) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045651) (lf 8043744292016778559552) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 107762072518676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 5637505059) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1135043453861691432) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788972978204) (lf 981902372551442516) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153060609606975676) (lf 990899682107162674) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237020685) (lf 9298023783451228373008) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 131948912214060) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 909835982755938374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 115461874925648) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 128655344124075) (lf 9150422815860589019164) (lf 128655344124075) (lf 128655344124075)) (node (lf 121509793849485) (lf 8043744286519220420662) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 882803392895139852) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025331) (lf 864791188308672552) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 1080977167783411784) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 882806693174902822) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516339626131) (lf 9150287701274697891856) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393259) (lf 1080962874132037676) (lf 138001394393259) (lf 138001394393259)) (node (lf 17181671640) (lf 9150666044325327929434) (lf 17181671640) (lf 17181671640)) (node (lf 2105591) (lf 972885284000301112) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 8855364976076177129488) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 864786791604420654) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 127550597431391) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 120959433277532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 7600977378459460927516) (lf 16040452267) (lf 16040452267)) (node (lf 130855776862350) (lf 918836584202731578) (lf 130855776862350) (lf 130855776862350)) (node (lf 112434676543674628493180980) (lf 945863683283238924) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301739535) (lf 3195253) (lf 5301739535) (lf 5301739535)) (node (lf 16443154581) (lf 105558753935400) (lf 16443154581) (lf 16443154581)) (node (lf 1549304248486510664) (lf 1135039055815114824) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389615707) (lf 1044926380263669798) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 79169669398544) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 1080966172666970156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 891789698409218060) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 990899682778251324) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 85764860084252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 7600923348458071916596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722712109) (lf 6789167505832317108232) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506473) (lf 1098999263142969436) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16107700368) (lf 9298122869240100470812) (lf 16107700368) (lf 16107700368)) (node (lf 12396716465226540187664) (lf 1135012667535720512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 8560054943508725055508) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 1117004865827602472) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 9150666036628746534988) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 1044942877098836010) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 8043591143241168617488) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 119852807815212) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 1044932977064927282) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 1098981670956924988) (lf 3260675) (lf 3260675))) (node (node (lf 1867956) (lf 819740897712635932) (lf 1867956) (lf 1867956)) (node (lf 1663051) (lf 9150503893848021368884) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 882808890184925192) (lf 7449960495) (lf 7449960495)) (lf 3277107)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 1333096278779019272) (lf 9150395794262824747036) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 44535388921869) (lf 927841584031531062) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323242064) (lf 1044909887589253128) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 95663149137960) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076821) (lf 9150666030031676768320) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943320) (lf 8560199058696801173524) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161240211) (lf 95663149137955) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 918829986595848236) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766861) (lf 1080983764853276756) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056891) (lf 7748524321546269409330) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 963849490866438160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 1080981565829988396) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 972888576562495562) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457297) (lf 13154222160) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 864776895999770652) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960038027404) (lf 7527136375461634375738) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315731) (lf 8117396131735627300876) (lf 16846315731) (lf 16846315731))) (node (node (lf 112709673787525) (lf 3260781) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170901) (lf 1080963973643681832) (lf 12148170901) (lf 12148170901)) (node (lf 118211661586583) (lf 119852807913544) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 882808892198191142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516339626117) (lf 819734300642836496) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260044443) (lf 100060390408236) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 105015306608690) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1098986073566904376) (lf 2056431) (lf 2056431))) (node (node (lf 990878240020267148) (lf 981863889644453904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358017388738) (lf 927837186387722286) (lf 125358017388738) (lf 125358017388738)) (node (lf 136355549880548) (lf 6936606350433440595976) (lf 136355549880548) (lf 136355549880548)) (node (lf 3473695) (lf 134153572876396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 9150503880653881835548) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523155985) (lf 1135009369000935482) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028069) (lf 107761535647756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 3342709) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 112155286896680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040025) (lf 8855365009061525962828) (lf 2040025) (lf 2040025)) (node (lf 16980599019) (lf 882806693443338282) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416376969) (lf 963849490866208784) (lf 12416376969) (lf 12416376969)) (node (lf 35738221977629) (lf 918839882200645676) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 107762072412180) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 891816085681651772) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 837755296490520604) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 9150449850652492824628) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 7453250292487068925960) (lf 68726792233005) (lf 68726792233005)) (lf 3260715))) (node (node (node (lf 9740205152083120300036) (lf 3473751) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92487031319405306755432466) (lf 95660598984744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 8855355995265201438784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8560090972305744085012) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512712200) (lf 3506557) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023607) (lf 119852807913512) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 1080977167783460942) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 8560181056392919564330) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 7084369458605781860368) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 927853678659469356) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 972880879981101116) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 972886384317235270) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 918820090991181852) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 981883680853753908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 8117414143935113560072) (lf 16175194347) (lf 16175194347)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 819740899725983772) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625501773) (lf 1116992771199664182) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248952553) (lf 6272640659568023879692) (lf 17248952553) (lf 17248952553))) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524332597) (lf 837768490630152232) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 963882476215304264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 945837292856688660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 131948912214051) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232307) (lf 1116988373152940076) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832738461) (lf 1135039055815114836) (lf 14832738461) (lf 14832738461)) (node (lf 1007735) (lf 7969840217733447778360) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 1134986279256653840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 1117012562409111596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129453998121) (lf 972892974609006674) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195157) (lf 1044950575425060946) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3244363) (lf 1155205) (lf 1155205)) (node (lf 1351139265865949226) (lf 918820090991411228) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 61028331806795) (lf 918836583665827898) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867123) (lf 846753701128798220) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447573) (lf 102259413696552) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 981902372551442504) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136904835801273) (lf 846767996659007526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838659591) (lf 918813493921382416) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 1080963973643681836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843843) (lf 111063492976714) (lf 843843) (lf 843843)) (node (lf 1958079) (lf 9003002001051137835064) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 8043744265628499492880) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 1116988373153251374) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 6567707497755597504520) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 9002956972751445442630) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 16174817455) (lf 9150512887853136592924) (lf 16174817455) (lf 16174817455)) (node (lf 62127843418185) (lf 9298276008120105762874) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135043461982863588) (lf 1044912086343876620) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 3424633) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 119852807815208) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 981896874993287244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 8560136020396645777450) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563844233) (lf 7527055287578597376016) (lf 14563844233) (lf 14563844233)) (node (lf 68723839311901) (lf 981890277923356716) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 2105585) (lf 1044938474622943292) (lf 2105585) (lf 2105585))) (node (node (lf 2214830097) (lf 927827290380107804) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 98961684234292) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630434348) (lf 7748434226463977652232) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3522861))) (node (node (node (lf 1138699) (lf 3227993) (lf 1138699) (lf 1138699)) (node (lf 102816485367955) (lf 105557411594280) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 7896134310629814681664) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 846758099175309332) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724123619464) (lf 3408255) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279119913) (lf 981902372551442472) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 8855401038958056620110) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 1098971775352274986) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 9150404794865009737744) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787683484) (lf 1135019264605519916) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16577798375) (lf 13154115664) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 1098987173883838534) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 981870486713892892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 9150548929844295155764) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 909834885995773960) (lf 16040943823) (lf 16040943823)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 837755297430192156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 7896134305132256542774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 8560036924712169029644) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337364) (lf 98961684070440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1135019264605519944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554745) (lf 882798996593393702) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 7084252365015470014480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 864790088797028396) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 974943) (lf 891820490707484728) (lf 974943) (lf 974943))) (node (node (lf 103914386186381) (lf 9150503874056812068880) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 810743596075876398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751456828358694338600) (lf 990910671653404760) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326229) (lf 1044953873959944280) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3490125) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852366) (lf 981870486714122268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 981886979388538938) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 9002857861673805905932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025301) (lf 1116994970222805032) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 1080983764853276744) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 1044942876830400550) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1499287) (lf 1134986279256391696) (lf 1499287) (lf 1499287)) (node (lf 35738222026797) (lf 102259413696556) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 891787499385962504) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 909834889485434940) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 9150566924451595370512) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 837768492375031860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 882796795556839432) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 1098993765584617552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 16107700398) (lf 1116978477548601372) (lf 16107700398) (lf 16107700398)) (node (lf 12396716465226540220488) (lf 963875879145504832) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135041812513980596) (lf 882796796362145812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 927853678659469352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 8043744298613848326220) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 107763548684330) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118757323341960) (lf 7527082309176361648144) (lf 118757323341960) (lf 118757323341960)) (node (lf 68723570745373) (lf 112155286896684) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 107763280371750) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 8560280145480326545468) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1116978477548240924) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 1116991671688036404) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211051) (lf 7969822176946659196936) (lf 7584211051) (lf 7584211051)) (lf 3522863))) (node (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 837769598330101906) (lf 5637505064) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 945863683820109844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 1080983764853276712) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 9298140911126400680014) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 909834888814346290) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 864770298124697616) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1117005965339246636) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 127556503011391) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 990902981850005578) (lf 3195149) (lf 3195149))) (node (node (lf 126456052433063) (lf 783712101901647900) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416439435) (lf 9298239976024551850036) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 990899679288590344) (lf 16040714415) (lf 16040714415)) (lf 3440955))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 7527082315773431414812) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 9150449851752004452406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 1044909887320621064) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13624270987) (lf 3277149) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 138546786959400) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 8855401031261475225664) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 1098986071150985236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 5637693484) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 810743593928343596) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1080981565829988436) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606779068) (lf 1044942877635706930) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 918813493921644560) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 136347495596076) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 118760409858128) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 128654538793098) (lf 9297996768450533867548) (lf 128654538793098) (lf 128654538793098)) (node (lf 121509793800333) (lf 8855401025763917086774) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 7748434228663000907788) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787531) (lf 3178861) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685058227) (lf 100060390408232) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748119) (lf 1117005965339246664) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 828753596270444582) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312389) (lf 9297861653864642740240) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393243) (lf 1116991671687872556) (lf 138001394393243) (lf 138001394393243)) (node (lf 1802456) (lf 9298239996915272777818) (lf 1802456) (lf 1802456)) (node (lf 2105583) (lf 990899682509815864) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 9150512881256066826256) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 918829986596061230) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 6124949611188743929864) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522845) (lf 1098999268511744092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 918820091528314908) (lf 11745419407) (lf 11745419407)) (node (lf 1071970524325265550) (lf 9298077849736501100602) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104933028083) (lf 972885281047511052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 3228021) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 1080969471201902632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 1135043453861691464) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 6936777505910978658346) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659209) (lf 918813493921415184) (lf 10134659209) (lf 10134659209)) (node (lf 68723570860077) (lf 1116994970222805036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 972854491702034444) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 1044942878306795580) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 783712100156768284) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 864790090139303988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 6936741458422261956616) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 1099005860212736104) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 918839882737614912) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147447) (lf 882803393432010772) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389073414974177288) (lf 3416479) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772813353) (lf 1135019264605519912) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820175514) (lf 9298276018015710412876) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 107763548913706) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 8855247882485865283600) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 131948912115756) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 107764488331320) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 909835989533933638) (lf 3285391) (lf 3285391))) (node (node (lf 1867908) (lf 837755296490553372) (lf 1867908) (lf 1867908)) (node (lf 50033081294923) (lf 9298077846437966217268) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927759) (lf 7305757404690416893960) (lf 7449927759) (lf 7449927759)) (lf 3309875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122668064743462) (lf 7084369465202851627036) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59929625469003) (lf 100061195862070) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323209296) (lf 6567707499954620760076) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 1116988373152940072) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610133) (lf 9298276011418640646208) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943288) (lf 945837291111841812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 1116999922052169780) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 927837185984806956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733389981) (lf 1117012562409111636) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 7748542335944778924082) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 981863889644355600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1117010363385823276) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500754985) (lf 1044946171204460618) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490065) (lf 134153572876368) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122437) (lf 3539273) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 7896071240443822080028) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960037978252) (lf 864793388674187322) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 8560117989505461846028) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 1116992771199516712) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 131948912214088) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 7305757421183091310630) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 810733704834072708) (lf 837748699420753936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010609527555859234970) (lf 918834384642424876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 105015709261880) (lf 827459) (lf 827459)) (node (lf 2056383) (lf 972878680488017976) (lf 2056383) (lf 2056383))) (node (node (lf 990895282651873428) (lf 1080943082922999824) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125357547602052) (lf 963865983540953134) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 882782501905465352) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 909835981749305414) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 8043744288718243676218) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028021) (lf 1098986070614114316) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892722831) (lf 3252619) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 113254932742184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 9150512914241415659596) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7453313361573549899818) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563860617) (lf 1080943082922672144) (lf 14563860617) (lf 14563860617)) (node (lf 68723839311925) (lf 927847081589604396) (lf 68723839311925) (lf 68723839311925)) (node (lf 1089999768121016514) (lf 891794096455729172) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018097) (lf 8560181066288524214332) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 864776894657396764) (lf 1564823) (lf 1564823)) (node (lf 44535120453641) (lf 9298023803242437673012) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623630630988) (lf 765686708812726280) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309867))) (node (node (node (lf 9731907719) (lf 3490135) (lf 9731907719) (lf 9731907719)) (node (lf 102816619602099) (lf 98959536521256) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 9150503900445091135552) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 801722104780570644) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 131948912214056) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 1117005965339295822) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 7748542331546732412970) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 819734301850910736) (lf 10537361547) (lf 10537361547)) (node (lf 106115557138589) (lf 112155823800364) (lf 106115557138589) (lf 106115557138589)) (node (lf 6912794663) (lf 990895278490615868) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 990900782826750022) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 927827290380140572) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 1080962874132299828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 8560136001704948105224) (lf 16175194343) (lf 16175194343)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 32438613270539) (lf 7896026204447548293148) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140365) (lf 918834385179476022) (lf 51132727140365) (lf 51132727140365)) (node (lf 140753663541480) (lf 6789149493632830849036) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 42334217707533) (lf 3342691) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 864790088797028392) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262711230484) (lf 981896874993221704) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955257345633878072) (lf 1044916484659019796) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182836931262867980292) (lf 702640709391581200) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064422427) (lf 1135002771930857516) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353181) (lf 1135043453861691476) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 8560136028093227171896) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 7600977371862391160848) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 1117024657037197356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 990907373118521426) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227925) (lf 115461875138642) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 927827290380369948) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465358) (lf 927843783054786618) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 8117414146134136815628) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859493557) (lf 918836583665713192) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 1080981565829988424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812360920) (lf 909834888009039910) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 79170474672144) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 1116992771199516716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 115461539487826) (lf 942187) (lf 942187)) (node (lf 1153058960071049406) (lf 1044936275868319800) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270359) (lf 8855401004873196158992) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 1135002771931168814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 882786899952041992) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 1044943972449714246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 963856087936303132) (lf 16174669969) (lf 16174669969)) (node (lf 44535388905489) (lf 918839882200711232) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040563618513076) (lf 9002956940865608237068) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 131948912115752) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1080976068271833164) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 9002857878166480322602) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139157) (lf 783705505637187600) (lf 14564139157) (lf 14564139157)) (node (lf 33538661785629) (lf 1080969471201902636) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 103361341423676) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346525) (lf 85767544438812) (lf 4362346525) (lf 4362346525)) (node (lf 57730333810761) (lf 963869282075738164) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824868412175078228012) (lf 9002812823478508863496) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359023))) (node (node (node (lf 2885787659) (lf 3277145) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 4832198696) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 9150512907644345892928) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 891820488291565588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 1080981565829988392) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 9150548944137946316878) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 882808893003497522) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 837748700360425488) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730676) (lf 113255335444524) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15638257863) (lf 115461875032146) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 111063828398154) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 1080949679992438812) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 8855419039062914973748) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 107761266982920) (lf 16040943791) (lf 16040943791)) (lf 3178809)))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 7527109337371195686940) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285802504204) (lf 1080963973643927606) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7718199347) (lf 882798994848563212) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 1080962874132037672) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 113255335444552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 8560054953404329705510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981059645553156100) (lf 702640711539064848) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399648923) (lf 98960878764076) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 9150666042126304673878) (lf 778327) (lf 778327)) (node (lf 909407) (lf 909834889216999480) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 9298077826646756917264) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 9150395804158429397038) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 118754504335448) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 118760410021976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1080949679992668188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 1080966172667084858) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727329169461) (lf 891820487754694668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 12685058197) (lf 1135009369000722472) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882121) (lf 1117012562409111624) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302006923448) (lf 107763280478246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1761431) (lf 810727101253910544) (lf 1761431) (lf 1761431)) (node (lf 35738222026781) (lf 918836583665713196) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 972852292678778888) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 107764756643900) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 9298140877041540218896) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 9150422829054728552500) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 747672310303211528) (lf 16846250155) (lf 16846250155)) (node (lf 3408169) (lf 120953527566416) (lf 3408169) (lf 3408169)))) (node (node (node (lf 22541129293831) (lf 3375445) (lf 22541129293831) (lf 22541129293831)) (node (lf 16107552912) (lf 1134992876326518812) (lf 16107552912) (lf 16107552912)) (node (lf 12396576851988690042896) (lf 981890277923422272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1135043461982748852) (lf 882798995385434132) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 112155823800360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 8855401037858544992332) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 945863685296504874) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118759605059732) (lf 7600869285471334072336) (lf 118759605059732) (lf 118759605059732)) (node (lf 95509714816837451367415836) (lf 113254932742188) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443547845) (lf 107763548807210) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 9003002003250161090620) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1134992876326158364) (lf 417827) (lf 417827)) (node (lf 12101460473106039095304) (lf 1135006070465953844) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584211047) (lf 8560117987306438590472) (lf 7584211047) (lf 7584211047)) (lf 3162419))) (node (node (node (lf 10403029131) (lf 3473755) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620331187) (lf 117653515894824) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8929206034056095482002) (lf 1080969471202066496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 972885281584381972) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 4496654376) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 1117012562409111592) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 9150666037728258162766) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224522429) (lf 107764085555250) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618171440365453450) (lf 7527136352371890192400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 1135020364117164076) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 127556503011423) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 1044946177378549834) (lf 3244301) (lf 3244301))) (node (node (lf 126455515504774) (lf 7527055294175667142684) (lf 126455515504774) (lf 126455515504774)) (node (lf 8634058124478226456770) (lf 9298276004821570879540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 1044942874817134600) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p30718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc2197c387065d11fe1d5847e88f30eac23c43c7874e0f1a16cc38905b10b761c482dc87930e9c1e443c5874e0f121e0c3a707810f0e1d383c288070ea420144058752101223ec3ab08f90e761c2839c9fab0ea47ea5107874e441a881c305220541fe2b0907ea0430e248104837807620da88fc0f904d641dc08e511d80a207fa3d5c7ab03891e6e445879b0235195e2ac85a50a8e195a3e0c8d70f81446e2778bf0a2331fcc437c88d10dd1fc646b87f0a22f1b5c5fc511582e206aa0f4c1fb03fa004429e81e8a2270d4c5935101a2023b02888c25912d1443e121910d810a089a885d09d119544262c085790d71093e39b824f03a5441e02c85830791035606a80d10041441600b854303cd440e1c48671027a0b727c8cf910902123c73e4f919f22122473f447b875611ea880cebb0912397287fc02f21be14f40f350fd8af23fe40088200a1f7059c0c74f9389123e4a87cc4891f2943de0bd80c903a543d60b3851f21e611ac43c887b11e6239c3cf8869031e06dc24f47a790321e9a879c16b0d9211ac26950f18da20cc21d7c031075d43be2bc85a8a1db17bc2f6854ea1d70e2409e82d891ab235c46a50e98492184c12e50e78ac64242872ce871f42120c7cc447b8c6211ea86dd0db1462289419e89f888f7043c23d50dba1b62d6419f8b4686670e1c19950e3838e056a3e8c80b0fa10ec621083b0a1c3041423e50df809a080286ec5810afa1cda135c1df04d5436e1a28351186143665c7846b1729435e1d5810508f543563688332a1a71d341ce50d1875611ea2cec56b008a167403490cf91461dde4458776a19b04f416f50cb874e15dc1e250c99eea3e0c2198f8ea18f15e40fe5009870a0dc41ce47d7a0121f5a862c0c3047d0cd61c38334a1870e1c3688334a18305c40d850bf8b82023411450bd8e7618ec37650bb8ac20abc0f550b98b6a16dc7c045f78bf617dc2a750b783ba01dc10d50b58eaa14aa859c987146a024c5ae50b19c9242c4726476b846201dc209876aa163103c72050af9ffe1dea856c72b0e461afa855c73d0dd942a609f84b2a14f0e1c3118627066d1dae1d085b70ed6428a208c4111f4942960e3815ca147077403d821aa143071c0b0509f8ac600f40f4509d91161e6a84dc6150c261cda84cc03503c5425e01a81eaa12b1c0432c479d90161e72849c72d0e46157430b5091807a079a847c5450a8e1b627efc5831fbd423608a818ea117033c2215089870a1d641ce50878eb214a2842c8e511ce22da841c5e30b921832840c73f072541fe162906aa0fb01dc81b507b8aae1b8c2eb50798c3a123c07c811b04d641de3ef8792a0eb41643a38736a0e71d6429546b18d421ac439b5071891e046a837c251010e03642014ff18c3a123c07c86451fe209b23efc8df0fbd41b615c906b807207a2834c0cf01e9419e7c685571f1d0b361c082cca0cb09240ff506382e605bc2005061901a417e47987d6a0bb074407a47a191ce1e8282dc13f02c1416636686cb0a9d02f62dc85fe817302e400980bca0af020c20150559f1a41447bb4b13837e03a24a6c94d04a62c4a829c16909a941462098e42a09f178c0f7823e8e170364385504d81061012825cf8d0836390a824c55d208f00d40f35045806603fc0105043827a0c040b050418d9205ac18c503f870e1b542f68736a07b0e1c36b8736a06714ec81985d68ee723843b9503b8066068c09746c18da21cda35ec6c10e4a1af281cc6cf0e0540de012841901c6027a81ac53b2067229c46f888ea0631b842488644a05f16cc2e9502d805603cc05b502b8646074a455c8cf115540a6300825e9e4b158c79250278a7e089a812c6e30c89408e45385d2a04319ec0a282dca03f0c74141501d8032004c039501b828e074a80cc48901f6047280bc67b028a12ca3ccc8b30f3120c641888df0ef5405634c86a50e6d404e34a87ef11e62342808c55d03c9403604080b28bb31a7c35787368bab0ea480642d385a6015602a82008a5b176429685d4a01f05240e9500d8b82023420150018482089a07fc10101fe074a7f8c7df11be230a3d9d0010f651c2e2fe8442888f17f422347098e121c8c3854fdb85623f6a3dec13d05fa056a3b7c76f0f79208e44588228f933fc43e4500b8e42183c478900991e622d2803c8df106140161d283b0903715840f4475d8eba206a801c3a50ac60ec2800c8df113520ee3d188bd107520de1d288369fff237c3e44ffd827e074a44ec5b50b663b6a42dc2bf03c51d9e3b3885a8ec31d8444e47e58ece1f9240ec76110393fee15c81e29ff315740f34ff7874a0eba3b5c3ef0ed61f3a7fac5d71fe720c47f8c8df114d1ed647087b49fdf15742b18fa8906f157c1d8476b8ed620da7f6c8df0f653fae2ae85631efd3fa63f187cb919e1f2a7f3c56d0b393f962ae85631c951e3645e878c8283050c0a080209fc704ec09c80209fc3030c075441d8b9a025c20e4fdf80b208027eec7f911e6238a1cac37d0729301e042824304550a8e1518aaf82060a0232fc09301c9196632f85410cb12a9655282f305ca0bc45574aa5954a301c1738ac8954b0ba417a8aa49fb7040c7ecc62705013f5e09e81609fab05bc0b984049fa73c7c2098f2a9fa307240d84fcf8e521c8c0b883329f9b014402a81d29f9300dc7e44fcb806604ba7e4c4230761) (ReplayFast.packedGroup 6 0x8d43ac874b17f6149c5ee844f08b62fac4b480af20d205540d6817106ed45ee0e480f4a2f308d43ac874b06f545d68ba896922ef116c5ee5175941a2f348b08815105a2f742278beb21160f941f98bf922e705a427b916b8d8a13527dfcaa117f608d439c8be50e961d648b58bcd17fe171c19c917317ba165430588c1102e0e4417182eb177604f48ba8bf109f23efa8bac1a70a46057a8b9cbfb22e345a45f2516f89d6142c5fc8bf10d8a11ac37784d122db20b4476516b979a2ffc2e38339141a13fc8b0880f1026232445d86ef0e2e18348b4c45517b9459e1f9870aa29322d482f87f9229208f28b2c5150a51458e2e48b2691d71b1439e86ef11da23ac41688bb09aa18241f285db211518460be86d709cd182e30887110c1545860eb915f8e8a0e528aec50b0a51456e37787170c19456605f80cd173e178c10a823ca18b1e3c40a4235846a43148abc5170a5145562ac85a8a28f059c0c85141810602ea862ca0d218a08d45508339228225a48a38528a2a717841da8438a28f0754289850917ca2fe404a816903221e8c3c68bdd00c2115c07651418a5208d42898be517e22f742848bf902d22a8419c852b09922fd42358b27013245045e681d703221e7c3d08879101e134c3868394a2830d9c12c8253177e2fec5cf88d70b2a11542e585e310fe22ec3055139902e2302872c02f21c908d686282349f5f20a48a54235a27208d45ee8bcd06ee05c41c38b2717fe1cfc19c8faf12d207648a08395228e433440780731192049c0d6850b0a2a2fe45f286c50b9a1bba7d7d14f1f5e03c42959151829e074a8a7c1a90a513ebe7d78528a29b052c0e94faf8a1614545fc8be50a5603d483484c9019603245f5840107862fd422483e7076a3eba8a5c3b507c145260df831a846b44e41b28bbf164e2ffc19c823512d2412c8a05147833a45160159143a19a01ca8a0cbdd1542018489c909f1bfa14545f284571bed44e65ff8a0d226644e41bd513f82d21b1489ec46b09a544ee2f0860ea2732a845ff8a0d17ba0ce489c896900c22c9c049904b213e42646d7513984b2094c5fd8b27173e1cf42ca85c90bc6182445b87d3119208e437780990d8a2f945fc91378a0e421a89ac39906f544ce27e8bf0a26317ac11f512f8af2437a896c5770b5144ae07590790c1d44a63c687a2a24f1b142695085a10a1bba892c3e5111543d6435849ea1e707340b047d18fa21ec2872c55d03d54336024804b03a543162758528a1071da43d7423584b208d439e8bfa846b1b1c1298259173e2fec10a85c9046a1bbc3eac7d511dd42060e28896a0fb03a430690798f222302838c5f1088941be2f88616a0a71b144455051818a03aa825c02f03c540c6087863105053fc6008801b025d3f8637685570ddd093e1c5824e91fb13c487a48fb871243322cec3d50b3923e60ef8ff091ef077c83c48f5875241ba479cf9121c9239e013907091cb1cf484148e18aae40c246fd04b1f11197e0ea865e91af14748794411882610421d8c3a90761233e1c190c4917b0df4840488d846241f2445c51d20a522062059050872f0df41cb423d870608f210dc1dd043508760ee821c8433077410c43f187420fc240cc1d91fc10ede1cf83b687770e7c1dd42cf87020b3a0fac1db03e907ce0ed81f2847f0e0c11f43ef87420fba136c1df04d90e4e1be839287230df41c8438f86fa0e3a237c3a308dd0ee61cf83b8877b0e7c1de446d874611b2239c3a308e5135628e84d4886f148421b44d18a3a13423d4c8190f51205e40c88169007206440147f590321fd23eec8190fb91f5640c87d48f8f20643e3479190321e420e2c88d03891e9644687a4907b223441e4845911a2112416c88d11011e3e446878e90172234416400f9016003a3c2c80b0f091de640587788fd3202c3f4476991161da2444c88b1111214644588508f07222c3c14571917a15c245dc8bd1175210e45e8842905722f441547db917a1f6a3e1c8bd0f85218e46b88628fdb235c3f6486b91ae21aa414c8d71051232647388e490f7239c43d486191ce21823fdc8e70ff51f4e47387d2912723cc449476d91e61db243cc8f310f1219e47988668ff323cc3fc47ef91e61fba459c8b31191221e459888690ef22cc43b480991662022442c8cf11092136467884c906b233c41a4807919e201a3bfc8cf0efd21ce470887290972384425488f91be223a3adc8df0eb5215646f88548e4323e439048f191fa1c8244cc8f50e41225e47d8720912b23dc390489391e21c822b8c8990ae114ee449853a9123224429d488f911e14ea3d8c8970a751ebe44a853a838b1ebc0e247ad8f5a07123d4c7b103891db63d481c4801f1db400747698ed2003a3b2c765001d1d8e3b1800e8ebf1d7c007475b8eb6003a891c03b20090c661bf831886370dfc18d44d38a3a134a24ec51f0939127e28f849e8943147c25044398a4210e21f6c3a107d90fae1d083ea88e30e8c23850f1870e43c21d7c3a5075d434e1c290d2a1ab0e1c86a50e187564382804c3072011428e2db90a2a0c70ea4831504d87524132820c37f2081415e1d49056a243156c7fb4ffb80723fea128c38b04a13f261d48fc8875b0e941d644078752101a200c3a908010ffe1d483fe85b70e2416d42df87120b7a170c38905c111de1d58476866f0e1c19b4331870e)) (q (ReplayFast.packedGroup 6 0x13ac4878a0d083a2f340eb8bff06aa1cfc8c288150f4a2a845f28b9f17f623ac04791ed23ae05940b48bbf17e22fe26d8c5c108852fc61c3827917ba11245f58755019e17c429581d3088a40f402b84ab177715fc1e348eb941a10745e68355046a2c9c2e688ea973f2a845f2916904f12a86506841d179a075c5ff83552109243e550890f12d208d41f38bfb0e9247fa487caa104f225a4289890e954325a420e8bcd141a08d45ff835515422e7c5f2809509fe02e471b4b9f92d22a845cf91cb17f52e7e5508a0d083a2f340eb9185102a1e94416827908a62fac5cf808f22660d540eb90530322475c0b491c1222e2efa5cfca0d226609e42298beb1542283420e8bcd03ae461440a882d20a610b2550ca0d083a2f340eb9185101e232440a87a5105a1cfc1aa82792306243e5f288e588ae2f7220ed099083a09645fd8a0d04f223948dd917091cb08d4593825917f62ffc1ae85c911ca2f94475c0991c752396593825917f62ffc2e4835d15421d6413c852909d6141c5fc8bdd02d2113c2ca88eb17d520f63d08190883b25a4506883d17fe426420e483d84f20f9c5fd87570a52144c8888be4883b0f9c5fd82350eae2c9c1ae809315420e7483991f502b236b21f3d17704f342641f3915704f22f34593841d07ce08d45ff873f06a638d441e8bf90d8a23945fd82570eaa409c294852b09d6471c3778bf1036a23b441684c909a611ac5fa48e597fe09e45e68b2706a608d48fb4279a1320f9c8ab841d17fe09e482580f4916b04f40af4279883a09645fd8253173e2c9c47288b520be172439e838315420f9c11a890f017e072406480cb22b2463c82781ab177e084c5dd832f04f200e4010483d82e6142c0d843e7941a08d488d8b2707ce20f45e68351237a3cfa41eca0d22362f945938db10e96107429484eb013209645fd8aa10b9620f4305859517b920f645f883d083d0f9e593911b17ca283404c8db1083a08d471a8351068a2f345df874d21a6094c3688b9f20e614a42848bf902b2107411a80f520d202fc0e48beb066a0f9c10988470fba463a8d3c53f0a96196a8cec56103c9446e8dd8db0a1eb089c11185c12339409e1188ed31eaf078c0f28013204d36c65068bff1b622f945ff8235164e0d742e68f569b6336c45068235164e0d748f24db1941a36c4275823503ae2f34283908920e62fe487a8bf09b6313ac506841d0a0e2fe43628b2706ba42145e6825304b22e7c6d88bfaa10b461439f8815101e20b43d288c9230536c62e4873d210a239220ecdb122ae2c9c11a8bff23ce2f341a9841d0a521d548fb8bfa883b2ffc8f38bcd12d2076459383530e7e446c04791a3018a2fac8d38b9f0e160f941ca8815107a36c42758515083a2f9288dcb2717fe479c5e6835312d236c411a8e35012e446c5f251e7a13236c45ff8b2712d208d4844875920e614a428a8be5012e38d41a38bbf02e2055c0d54db1964e25a411a8a0d0126479c5ff91fb17f61d246d88bcd06a238d405c851323ff1c1c384872d0d96185c8fec5590cb547ee8f38bff164e25a4506809303aa36c45e683510e8a468c0df91ed09d647e63a585289b6342645938969141a024c11a8aa1211241cc8fa81591b61479e5938969141a024c11a91e706ba2f34550908920e647d40ac8de8a3ef17247ab51f580c22f728f9c515239547c623584d0a23708d428a81b1218205cc5df8bf90682446c7a951ef860242228f6c395032247ae3d28814a3d3031407451e792d207548c288150f4a1e3c1aa91d301d22c4c5cf80c509fe13dc5f58be522ce2fe28f2d1331ea5455e3a59156a3c715742d451cd82ce4732827c5e3209e1f5c30651e182da05bc01051cd869247328e0c16502d2470241fc0e90f2220fa417c791105d477e31290d6a0f31654030860b20f203b23d6c78d0f5947762ca80612255430e0b890c28ce71e1445844378ce61cda1f3c3e70bd610da8edc62b0e6d08f62f5823ca3b31b3c2848706a3af059c19f8190a30b0d548c251d586a22c9a8e9c0c301d1474601c815aa39f059c8e6c6c70635472e3aa8528a3931cfc8e3c3950dde4716464880ea327049c8c951c390d612828e0c4e717f146fe264905aa37b00dc80151bb8e96144c29451b9a0be1e1a8dbc1cd02b546d636483e709a946ce0a082dea363031c21c51afa0f203a28d6c6d709d146ae09e82dca353031421c83d50c1d469e06191a2a34b00cc05a51a3872a431407451a1a27218328cfc8790f3d46760be84e6a3371bbc8ccc7a711dd465e0b586c9063544a60c8912901d146560b584d4a3270484010505387ca0fcc8298bf8a32307340ae518f817e033c11e85eb17d546362bc8fbf809a07fa589cb13032108d67df87550469462e2f98616a31315e40ff5187a18a0e528c2c73f0729460e275850717f22fc40b486c509a6063c24486eca30344a407250f5897206dc264830117ea2eec235913f0cd243d443e511197ba115c888517d82e6139a8bcc06101d5458e2448f849f7f3efc11a87270e4a1ce45fd8aa106721d2c3ac8bff179a45e428a917d17ba165429384b922c625a40ec8061072a204441483e2a2c714545ee85270b2a02bc8b188bf1182211440b915f072206e417182eb1776132409e82df17ea454c5f580cf088a41a4027917f8b060f1a8b1d1630c1545f67df91790a2a) (ReplayFast.packedGroup 6 0x4aa62b092a8a5c3158496c52df857607aa96ed09d022d4b6e0d183e6a5b300bc0f352d78912190a944c7df03be223c13685af25114b5601580f300e549c61688281003649c2969c287213d4b4600d8200a59f020411352cd806e3fda684c4811a114b2e2d9888ea5930a0419b52c78566078a962c03524054b0e01c81e6a58318f468a52bf8072078a95ec0fd04d94a9e21992a68b17162c44752bb8ada010c10481f2a5730b1415f8704a56f00e442d52b587320ad41bd52b387320992958c02f04ca0dbc0f152af82060a0a956c561058207aa158c62702060ac414152ab91aa2252954c2bb03c94a9e023856f07714a9630d929b20314a8e29f8228a54302342e08406a53f189c141529d803202ca84bc561212d4a6e8858644847b031c11e47638efe1d8a94cd1c50dd94a5e0828478a52b0acc0f2506b857e41aa949c04f0785471e39f86c5238d45fe02c917ea5230dac86a46c18e921b02947c0f90c3a0a4408d9077a0ee09b2946c10921a14a2e3a88528a41315549045289862208a2943c6b50b514a162a58228a5071d3c35b92818e62185a93fc685098549f614c8183203149ee2e084048147106407180a2a4f301e4209809ea4ef05440e952238b661814911526b80f216cc93552758ad60f5402283b8a38315ac1ea91c0a4e70a6481281831196427480c527185a20802937c6d10e092fc62b68bf0a4db0f6c302859a8ebf1ed43af526b88260fba934c6530e09499e00c84029feb01e42d984131fea0fba932c4d721c1498e3a192618726495c348525f856e196292ed1850eda20328f6c1d723d9496e07e861f08e14966005826ca4af205c46e5255916622b290ac4252429494e13687e90f6149463ef8804a49f1d0c34888dd102e0e5a926c743072d1e6e322879b1195492e29f854b0ca949261a48c2ea48f1e6408d52458eb61e4a921c015003a02da2e9c5b50ba5490600c80b6a47f151c2a085a8a47b16d42eb834921454096244861b204948de3438642a383011491b4d5b8e6a1ca46ad91c0a477019c91cd0cf0b3548de21983b8a46b158c82352338ad6166a918c61704c548be31290d0a45b037405a522b90461eba3e8c5b70fa2428a914c01103cd30861758c20a44f135c23b52258d0e08d2115c5c1011a08aa911c40b0ba548663428c9a9ab748646ad52218b6e0fba90fd21b2216239a90dc5550522486a90ec81d0ebd486e30e9208a4330e241c590c6a42f006405a51eba3d6063a1dbc56b076d485626b904ca427128c908c04f078d483e03c9036a41b01e40504c4d867e0d54626520b873e15ac44752098d0a123c32151c187160e148e05207839e056a902c55b07594486018900491e300ec89047dd8fba23c2901c56103cd48061c3838b23cd47fe11282230a7e004c0f34d5ba1ce356a8fdd0492381473e30e80f9239e0bbc8fbc11b2216190a8fac077014142de18985b5216d3f2e0d28fcaa233446488b51e78102088a1ddc3d50ad601141dd51e58946435a8edc577078d47562af83aea39f09ac3cd87e6a387187432151c18c2e097240dc02f1035468e13f827d0a8200540f5519b83b2468a8cbc62f23b5465604a81d50321463e33284bf0d19460e8278406a2ef071c2745175827e05728b8c08700fa10aa8b7c17d0dae13928b4c7510d75456606480cb004144ee0b7816d226701c40378020a18b43141cb511b82ce1b1c18c51178cd204dc167511386ba08548e747fd8fe21ff2888c4ff09ab0d2426a50f58282008413882dca08b020482250c38b2644ea7bec6650d21043685884111ef90426086810903a542362e585c7173542160b88369035513ce39f86c509e6471a840c38702e2074a829c1710669269e4d390531986114c653505388a2116c67f49a79382269c22789929b63089c2fa8db0a09f17f406c844489cf04dc2735027867a38de10a919697ff0db48614bfb8d9246525fcc17121a916b60b484f121190fe61fc817d21ea0cd22d5c5ab0a7a16b2589c1d50f1e1e9458941c5826e19a40e287f305991eb63d680e897eb00ac0594bf1808607d25f5c5bf04512f9636286ee97bb09a48204bcd828a12d25dfc13f09691fd63fa88f0964f05c40d744e78cd20b321fcc3f902f6139a550c3f311c928368e1884092d304dc3349080921f05dc0e948eb82b6017407548e58e461c9c27381c9088520068cc81908f9f1e9440044d582ce1b1c8cd8190883b010c2b6908287cf00cc059431b86361354416880084f31da43e7423591ca472c5fd83e712d209e44758beb083a2394293823517ba11545f280af20d205540d948eb84f2113c5ee48e5883a23944b48a0d121e23ac550490f883a243c550d15717fd243e4728969083a243c5f28a0d04b22f3439f8b270b9a2a845f580cf0be2110c1f2875522de14ac2648bf4954309e42248bdc941b243c5f2827922d22fea472c90f17ca239413c490f8a2a1072475c25922262f32445c02d219a008220ec279111614a43aa8bfb22e2283420e8bcd04f2222c294874b17fe0d543aa8bfb0e4e45d2445c41d179a28348ea8a0d083a2f3448788eb15422fec5df808f0a122fe40b491bb17ca13ac0eb827923da06445ee870d0f3e112443c8beb111617c41f2908a977f47548dd8be504f208d45ee844917d641a459380991c662e7e0189002954309e48b8851311d7))) (q (q (ReplayFast.packedGroup 6 0x436858810d0822106c7c054238a2610baa10d2570d2526164c2835b12b145f6285917c9efb495c7be53b38992057a9afd3b326bd507e46486e8a83b043c23e541b8a121c0aa0cc12902b54fd613793f50665505e33382ed26d1505631d863d1365249e493834f06aa246a493c927069a25aa90bc011242d4af630e92bc8a93075c9b443938e860e4a1d3c3a70a91504e1a08a1ca82315ec1e44549875215240678440a6d31d0c9b4405b8196016aa07c6650cce309aa06cf4707ba3792987d30f1f0d4f3e2ac93cea817007414154098af60f022ffc53d0bfd4fee0bf92fa99131d0c3a28cc298a732249fd84bf097a316a2ffc53f0bfd15360b4816718a515262a4854ca80f16e420153d18e864f42a02c735280701fc03e81d2a7df1cd49f7910d2055500602983c4a46719941da923309414ffe2dd8226a7fb02240e953fb98c612ec6404c89991231742608c7aa7bf3f8c9ef8020a7f30a9c19b53f7832e02ea820c26720814fd60e382dca7e7004400c80ba941318ec31c8a08a7e3145c8e553ef8b7608929f6c86f10294e8604c93a0a7d700d480653e98e5a1c9c382534786d209dc9a345ad869a16b29f3c4cd21694f960f7911686770cec53953e38ae6169a9f0c1d7069a0e4a9d3d3a71f1d4f7e091815a84e70bf413948bd83ae0d5445e9257003d4e3e04a938ea7bb145c1b98706a7b7151c2a585fea7a314848da86c927a14946928835e82870b7416d814303fd4c96198932506654f660bc8226a7af1cb4398827b27ae0b828ccc4fd233115362a685fea7af071c19b53d58b764b3a9e9c8e30dd94f4643d8898a79f15cc2d152f78bf24bda9e6c9f706aa2e6200fc73b0c721a4200bc017003e02ea9e5c6470e0528365068b6316d212f45b0532d85664cb21d5c3ab074e12c29e4c01100324f1e0cf80baa78b0bb49a5427384e646aa9e1c6c902d6134a506ca0d097e12ec5c34a0d970213045c7470f88a2031450646978b22165c54146938d2e1c3c34953c182e606b29dfc3410d8e4ef631c86eca777036c0e953b98c7e045424a53b78c7a18ec57953b583de44029d9c71521794ec686884e8a75f331c659863d17bd2f9e673863d17cd283609b8a0ca3331bb48cc818ea75b18fc11a53ab8c7618e454e53a989f218fc3794a0d876a19a450653a79f560f347ba53a58b2e0f8a9d1c5630ac23eb29d0c3570e7618ec2e684ff03264664379539f812a27aa9cec45108ae2db29cdc26f20414e660a282e0a72f0dc49345395826e127a9c9c3030d714e461b3837105051fd61c086690fea445a506ca0d08714e3e27d8e48a71b09bc9485147868a451a9c5d0e121514e2646488d2a70f0d5c0c95233838610e2867c045219e48ca9c2c0cf00fe020c97d936508814e0e2a192ea9f8305f40ba847c9f67051416f4e099c123f041ea8fb297d3259c2288be8a027404c88b538188b6113c4a4536382164d8a9bfc1d706aa22f29bec87b101d4dee084847c836b05a44008be4832b1ad42d54193832606d40ca52698e5a1c9c9344aad958e0bb4556501f8556407a9bcc30d0b554dde2139002a6bb01fc9ae5375809612da9b9c2b320954dc62e485cb19394dbe0be8336a6db01640ff536b8b92172c57347b38ada4aec3d9859aa6d30e4c9b3d2570d294b0631d92c0a6cb015c25583c6a6c70c7c14153618ee2019a9afc73b0c761a4294ec01125394d760ce80b2a6b701fc0ce80baa6b30aac16e4bbf89922efa9abc4a110ce209a9aac32304514d4e1da84a0a6a306a405c534f87aa3dca867d0cf00cd2c865908b890c762e1a9a6c01d01654d2e3338694a693013c865534782e20cca9a2c42520ad4d0e9558694a68329d4543834114e54cfe04080b6a48b491408e533d8c7e18f45cd533b866a414c0bc80baa6732a0c57185cd16054cde11d92baa66b013c1e25333a17e10aa998c61d01f209b2997cacb06ba273a996c2a106654cae07c92e6a6532a1c4e2835514e94c9e00c8226a64b022411351a988b646a2952c48925491f461d087d0a39f0a5c8e741c58a3e071291bc555246d49b62a9926ca04b0a6481252738aae49ca051c02501450fe636b83f891f30a4447c48f7852223da47ac38b11e94bfe08592fe8d830e1c360527d805249f2911c553244542de11790b6a36b05ac8da5153889e454a89fc4f1227d08661188218a2c30d448b04bf184122fc288dc349223546160eb9184a64700bc7fc5071819e41c2804c74d20114c861bb837b02e20cda98fc0370846450210cc0770b6a086298ec4d7080904be01c81a7057e04ba98dc0ff025d2f3633d8bcca63315cc2ba8736a62f156c89042cd8cce0b3298ac50b23954c4e0b984e4a623015c1e1530f9bf60f3c7b6530d838e06b2985c5b9080d143e287847ca61315ec1e2530780a6074a982c0cb03a54c06982930707aa4c02983d3051bee0f346ff53059be64c041ed8f68a6034c047c553038ada07ca980c3db079e3dc297fc1cb25fb465c14152fb819e074a97cc88510b146a62f080c5102a204c3c78845117646a407552f78bea153a550c507154214a297ac0c508a6178421c52f38c4e1952978c08b09be1012977c08104514bb63a386b6921f43dc4879132a5d73f8c0ad51d783ae475a974c56307594b9e30e826a854b0a9414052e591aa1a42971c5610582079296fc56125bd) (ReplayFast.packedGroup 6 0x425e1609096a8d70da482954698c7a18e45ef546796960bdc5b45445a88a2b42a32c3c1281251762bf8736a76f4c642d14be9a76e2fa28c3c4bf230d51360938121071603540e9816f23252fa611a8af10c7e2c121d2d44d0a2a51745f480cd01ea0e942938155227606b25f4c515210e47cc132495f97d22f4c4ad844f12bd2f4e22d845317a52fa65f48bdaa8c742fc12854618a2a149aa2fc0530785517628a91f3210e0972a2dc1d907291f5e0ec874523520e5211fc5e3047e1f5c9eec74127b91f7629083830bd61f7411f51878bc21d042c8860f117222fc4359186a8b343140745233827a056a8c3c84524650ea60ec918701c90e961d483a50851515e3128476a8ab164434a54538cca12fc9a95451a30e03b208fc5e1023d513e0398049009e1112a26d1f3015e14548438264a89717843875449878e014c2215447809e01caa22caf10b222bba13bc2f704ed510e3329367a6ce0e5a0dac1d506ba024c0da54418076400aa1fc5bd07fd50de1b79435860e0e72a16c72d0e46185aa13c5870c2d41662d0859f20b1509626691a18ea214aa08fc74523420e4208cc11f00060462a0bc5770b4d4dd607d80f91e0127361a089cca6db2ad44e8833f15812ace4e78acb06922aca9a3c5950c1549ce5548c14a4d33f8c4875253825244ec0d550258aae409291ec02924e546c62f591b084e719d413951dd8da64d1a7d9c67b1f652fe62c1936c86db0db45fc4dd583be494a6dcc22f2479306e22d91dc8fff013c9ba40178e4e14ac00b8613074d005e39380170a5214248dd8b9f01e203cca168dd50db6037439a8731284a053c038806f0992074c60688fb03ce14f42a8853f24d248441b58c1b011602243ff4c1b880a08a43ffc40d0ffe2aa65548c1b284e31ba60dc2eb05ee306a3ffc40d1e423cac7948db90ffe1814a0b542785de300a857c5af04514156857888191020bbc17b8c00982b1ffc7944881982a0bac631440da0aa220420654219e563c8420c8e28a82f119c2e7884b11513c7e2058f1ea81b2cc40f78b10a7a310948a053c98b720ffa9dacb4d286227b2206ce4d081a3e029cbcf6907a23e2a9c1c14d03a54da62bd843b26694ae60268c54a44312247224017802e50b4a0292b902b5475e3c288b10a592aae1768aaaa2c315f40fe50b1a16250a2857cac115b20bb45534ecf8ae637462ae85a69b7316cc2da8ece9b6737441038db89b4f36cc1038da69e6729d454282ed14e12aa65728ac305da2aa26e1cec51c1a081c6e14ec5841608147624881910210647204f2f911a42bc10c4ddd9e5e37741ed8f32a27350347a150b1a272509a841c0cd01e941962cb85951a253b0e03d92209d4f2d444f8833f168537561b890d2808f011c8414ca785ee0bbc5954c558afa07fa606c57d20c9302e79684891e452e8e30d861d1ba927f66db8e03091237e2460c00900c915360eb866505ee4da213bc5932841005e00b80a7015a411ca1692b92705005e460827704ae096439687310e6a426c07793f12396005c2758509155a1c042a682b32849153600b8aad06d60ce42f793f303fe46f42f88731011e302c82382b325720a9c2a08143204e27f42a68ba318b64ed4600454d83ae153417b82eb182927f651c89fd276a2842605cad915822744a1b8ab4955b1cb4393870524d2192c87648c184ee17c42f7872d0e621cd484d80ef216a472c9e491bd2601183619f94348bf72ab458042778e4e176c8eb852b0a5246f425c84eb0a1209dc85882530bfa092400b8c5506720dac30688c1099213342d58ca702b604f42fd8c0d1816112c6fb8ddb9bb6082c1028ec29bb73cc41048ea69817326c6058a3518ae164ca194ca785663152306cacd15ae29dc2e5860c98b33cc475382091bb5303662c8a37194e303461b81d70b260cfca0b45fba7a2318213bc7270a5214ac8de80ef04ee17ec2fe93c926020e9e26685aa84ef09dc2b985a7272e097213bc3a70e4e14a428491bd0a56475c07793010af609749cb8277279142c6804825c9183055c0a58129216118365608ad7159e2b3453b844b0c1a230440b916122ae27429e4c73526ca4c249e481d2a87b165c2ca8ce4974f302c64993b5174d50ee6e48edd07b63b92a0ecde51e8e0f6c79f540f9fc60582318c63128394ae6396872725714f461be8cc3281e329464c8cbd27a230fa62ac72d0e4e1c149348c54a87350e45148b4b068a30aaa1cd43906a20cfc59e543993d60cf450e54378e8650d60b391eca867075ca0b4c3d82d2059c61e47ff9e420f3478e47db8ffe1f6c11e5431867e0d4459f54218e8650841cb542f868a30b29fdc10908f12cce3328b32a7bb164430751d78e5a1c9c9ee42778bea09dc9fd50278e6a4dea2a6c38f102a20343d2854d0ff21d0c81391ed23ae05a461e53fb8e6a17d42fc904d270a110405d9365002a4feaa16c2b305764fa2a15c215175150a63a283968c1b1d143064277a5ee0dac13b90f0a84f1d1430454258e4e1cc49ecc64f0d71457e3a286092272457a878d0f127b24352a02c1cd01e942c60ad9405025602ea813ca3d143a27f481389ea94cf199424e4a258d8a05a427b84d28a9b20b43d2854d14aa289452691b514cd15362a6819098ab192c2fb4a6b94d60d041aa8a2494d729ac19f8c5488231c9c18cc4c90a550b3616681bd0631)) (q (ReplayFast.packedGroup 6 0x131609784c4898704bc26184c5879a0f6c6b883af1a79130e1f68605299e130c6b894ad1b09130e1f68605299e360c2aa8521073e15ac1db8821103e1d7440e88b30ece213444d845d08ca1664204841901ba130c9748d771ae6350c04194cc898715549748d731a86135c90a8631298216bc6b1863703be22420f5cd8307da1814290851f03d621cc32184c5082a14046ca83d70d0a122c22e94e5098521ce28f8d791aee0f5c34284812962130a321c1eb025e190c1ed83d71a7d190e1f68605025e360c29094cf0c8636546c684212246354c244846d10ae215442588c308ba1194812841901ba35b46a381a9006e020c05a464387da1814a67812f1b06190c24784811aa2362c21091228c87360c34283ed0c0a155493f887710e6228446285990a664b4c32144c59b3a365c1eb848129c507ae6c183ed0c0a22141eb852103d611744278877098907ae1f68605110a0f5ca678d830d0a15540978415083252cc6b98d7b1a86135c90a854b24ca438443b88731a9a2284462848f0b32486c2998d63006a48dc0f582a11acd34fe1d78d3e910b439c6bc48758a3a147c21284d719b90fb61f68d8090e300d40594427879a0eda1f8c51d0a3e128c94983f31a090fb62138d4b07da0fc46cf94dd081204bc6c185210a3e0ebc6a083db01c6117c424875d10aa0eec2368d89295e366a213c037025e3fda1f6c12f07da4b346a543ed825e0ebc6a083db29ba10246c1852101c6117c424900707da36442108ff71b4600ec2488d5887e35374204812f1b0614841eb83f10916368c21384211a9636441f688331096539c22f43f1a9ba0f5c204812f1b06148428e927f10e221d4803884d110a117c06e94e71a9600dc21184271b22368c1f885031ac2060480654e781c60ebc6a054e5909a21d2a71cd9d1b2e49fca58d4b108d935566aa848f1b39538624584911aa5537e426881ea9bb4ba46c043f18a42147403d85b707e1536e3a5852aa9b317c484554bd8aca52f291bc297246d3fce2d983eb1fe6173a097c563025d535e29885cea99f148420583eb08ba53264258832a97f1d3c30b44c58d0a147c262527f8a3e49fa916c7550c2d04be09794ce8a87353401993d0825f360ca64812f1b0210646a1853f081635cc90a8d770812020c9a2904d09be150c42a88c32972215c42594bf0a4218142328035245904bea648d83297e14846c0812f29ae212422e8605299d5336a5c846d016a1224a6654d78a7e401c42a83eb1ae6020c90a9345084a10146bb84df0a8504be6c094c91b0652fc2a085211a8604bc215855d1afe181422e884f10ee49946bc94bf1afe14846c0860508ba21243ae83b71ae2214c3c28fed0a7e14f4a5e8d3b111a357c04682270476090495d8d5ca9ab03740718d3b29a300bca23412f8aba36046c194bf0a42534422f8849200e0fac6b9884f10ee214c3c288550eba53242a0853f0a3a147c6bf8605076e35c49328d7929aa34ec44680251abe023498e8d770c3611b42398489001603dc6a6809f025e08cc6b454d599324da4a69c5230c2d499628f86850986123c2408d4d24ca35daa68cd81297e148406e80e31a7615746bf8605005e1174424875d076e511c6b854c9a992533e2ae8d7ea99b00cc6a654c99af6360ca6494cb882a36028f2c485092235dc8f28d4ca99335eca5f85412992360297cd2f91a75532629086050a0211746bb8849109e1d7444383b7296a35c4248848b1a9a47946bc54c790aa11b2a62c51f19a534d601980b5010601f403f8d3522990fb6290851d07d9530e1f58da4a983147465654b58a3a52d2236c51d0a3e186c23654bf8aba14f46bf83cd07b60f5c6b88d3b1af252f62649210a977413421e84df03a552e60d281a91a9a40946b445438c3634cc2a1851d0a3e11cc07b80fb1a9a00cc0d28021016a04ec97d52f982aa3532280c51d0a3e186c242850125f211b2280c51d0dc2121428054b780fe406aa5ac6e10a0152ce20492e8a96321544384d83a1ce360a1f5c5210a3a16cc1f543b78a42147c1db54af894632aa1f6c07907d952b621092e8820b041401054ab899233caa54c75520dd529e37185570ba15296017804d00e5528e2849086841f07bc9a5820f0f8e2372a50c6470c9a4bdaa4fc3890ce21cda93dc08d24f5524e02c9492a93b0dcc384549b8b42167c2a754998cde1ae2a4bcfcd0405525676c8ee507aa37229cfc097273d524e2c183c497d719dc25a4325864a2faa8e6c5450a7e16a28cad19704fd134e23484d28f9f059c8e687cf23294ebe9d793ad17aa18ec65853ad8c724eb2314c62d0c521cdaa48ccdb17c218ec66c548f992633241da8cd2a91b0acc808548b8af20802a44d38921793f7639d86c7239a3f7437654878c46188439b4f7d83b21d0c7be8396a90b07541ae80930321520e2b0865ca9031b4419b547f8d8a13bc374517983b211448bc547d824a04b406a5131818e44c2467c5eb03de233aa3dc7a1101e0e3aa3cc66d0cd6153aa3bc3b3209d45a609e867122060c140af82b122d151d618288faa8e707342224831a4f220c4935547186de0e72a37c7470e0551b638d860ea83f1d043ac946d0c121c6c38b868d0a52234c275941ea8db22e445b88d511921a4c34682e30e2a422419c86eaa5db4c8c07a406d8c8e4bb2035c057078d0006036800100d5) (q (ReplayFast.packedGroup 6 0x148428f8ce9076e2a84232851f19a614ac3aa89b59a0e115465548c588ca18de393852a890319fc31c863708b2348201dc3f3200a00eca708d5509ae120424784891b2912066a984811aa105de0bb8020910f35e424584811af6135c6bb48338616058a410d2f7087e11141fd81cd17d6153a274cd79079635c2262cd7907b234ea258d17709650fae0e4843d09d10ede28e851f076e140428f851d136a0edc68e88871b050ede4da83b708ca07ac0978d83096220cc8d083eb077e208485a85a2896326d42328d83137e46842958755096214746868cd508aa1312258c465076e12cc29587550e4e468429381cd096226d40978d83118a0efc22185a30842150a4dfc465137b1c9429549b588ca536a443c6391a0920ce8d0852b0e4a1c9c3a584b528e62312256c355012a47b21dbc51d076e360c23289bd095a221c29544ad8a561c9c39487510e96149c08488c50a3611e423e908b088a152c2568fd503a50ede4de846503d604bc6c188330a5642d48dd87270e521d442938109118a11f4845854708420eda419c4651b0614744198525110f1d443aa874b136a1312419c4650a56144c4de81eb025e360c28e87270e521d443aa84c5118a221c08484450886116c23c83bf1a1a168c41949bd88ca360c28e91a10a561d543a584c5118a033c4dac88708b6343469286391a4d2316290851d07d633aa443c9ad137a18e44df4833906610846bf48219b32122441044b7839a12da42bc17d2359207e699873688cb509423246438e96228a232c4c908ca04bc6c185210a3e190c291881f0a0e14241d68857118a33a42cc8887211523164da8d830c7223124dac5210a3e33dc65c888708ae422c4dc48c59b06148428f8cbb19f2115c443908b0c6d215e6708ce30c72334a40fc51d0a3e346c65a881f19ba144c68286391a39207e28f851d0a4233cc22a84571a3253644da46438992147428f88570c8632d466e8455103d215e232885711ca14a242bc4c91b06148428f8ce90a42147c67b863910ae33e21f5c5210a3a0faa451c5090a5122864cc845b19ad221e0f5812f0e5a1cd42f893b71afd21de2f8844288cb1324232484fa99635ea232c51f10ee32ac427846510ee531422a85290a3e1d546834877909e11946c1851f10ee221c9458ce0910f147c442d4250a5232e43aa84551a3d21de31c85290eaa1d2c43acce31976115469048738a42147c6658ca10a3e148422a91cb19e9213e290851f0992213c1f98465284a33dc6c1885719f218e467448578e9640e2427c4650992190a425c0cf088920ce6d08491104335fc6ab803b1fed207e8e58d188c87147c28e8d832516346c682851d0a3e18e48dd8d1c88cb360c28e851f0992119428385131a0a347431c8501a84a346a232c4c90a42147428f84650a0233746798cb508aa115c68c90711369140626b8465099204bc6c185210a3e0eb42808ce9194235c46bb83cf09124be2280c4c908ca04bc1d685431b06137429185090a02190c3b3c5f127c5190e28f844503a2033c39b869f0b3218dc22b8cbb0c7232e231bc9bb0c7226e22ccccab08ae26aa2a1c1eb1afd140628f8cd319c618e4a128ce088cb132428e851f08ca140466e446588ca140626f84dd099207ac0978523075a140421e843b0a864d9469981d28a8715dc2bf8d390e6d14061e094650aee34e2232c4c90a42147428f8cf3196a10ec22a8457136a14042a2921108ca412483445018a3e14742908cf303d604bc8269069224248442bb8d7e898b32b46608639197d11b6255845d887a074a213cd4307e310646c043ed99a218e466743eb99f618e467e43b78b4635fa0f5cd830b0e0fb430281eb076e0fc42138d3307d6102420584191ae6350c04184631aee117423684a9098a16f42dc85230e6d13162558d3329764d12236cd730106118c6bb846d268a413421d851f0a46142c69a86171a9a1224683446d8a8a16e423283fb0792142c90b44658a3a147ca698d1888c7128c26b931d0a9611da22ec60508ba0694a5c8d4d11861224a63445d81ba148422e8857109611941ed80f31a75117623684890a850fae21383f1076e07ac6c183ed0a3a147c2628d4307d635cc22e884910aa118c6bb861b08da11cc24480f701fa35347e582ad1ac5118e251887488bb0fac6b98083084a34cc302852108ba118c1ed80dd1a7600ac05a814f22ae06a40cf81d31ad210f43718cd087d734cc30285550a420faca678ff310660f6c371884b1a7635a4231802b03520374059814f2805131621383b707da181429084c51ae60fac419884b29aa118a262c427076e07ac6c183ed0c0a1484262845d10a621443c288a30a0234ec4468d5f0b8202342cc856d200235722ccd26d04123574282c24117f114062aa94bd02b216643438d66898b109c09783db25b234ea1f8c3f1084f04bc84843f1876e07ac6c183ed0c0a15542c3851f1af6105428086e11aee3fcc2518d73084e0f6c69d921326d2151c8f283f119c6337c261c74b0c2d109e6c183ed082a1814097852108ba213c44394b509224b0c6a643b787da181429084c3098a109c6bd8d71082a0edca6f845c884f0fb430284c5299e130c6c1812f0a42147431b845d1092213c3ae8887084e361c6c286e1296a12447e485051a9e35140c4909f057e35aa31bc409082a106480280371a91) (ReplayFast.packedGroup 6 0x34c7fe43eb81fa1d641f5846d00d6147428f83f105c611ca1f5c46d0a3e03f43aa851d07d634643ac8c85095a00ec24085591b4a164c57a43eb81fa1d5428e83eb197a03f43a5846d0cfe01ac01d865509920c621f5c4c901fa1d64236803b0a3a0fac62f84810abe3604256c03b0c661c740dd87130c0a221a240c0fd0e9611b433f806b0caa00ea1f5c0fd0e9611b433f806b07d600ea239c725099204fc9c5815e88db03f4239806b0076147426494250e9611b2239c51d0a3e1d4468d446d997e0fae18c865480d703f401d86330c4e01ac3a8874b0eb20fac25c84c90e4a1c7428e81bb0e26147c68e8c851a3611b4930851f0a3a11cc64243eb81fa1d643a5875100d600ec31387250c661c6428e81bb0e26147c1f58d1d190a346c29384eb08da0fb4239c2e305da46ac612446d8a3a147c19c8355068229847e78c4e87db1bb48e2839287d703f401d86250e4a42a2035c0fd0e461c9c01d862507d60fcc03593130ea21d2c3ac85270cb212e438f884f09921c7428f8cd319c633845248c69182209cc60c406b81fa148c03543eb887e0fac221406b87da03f401d86fb09d6189439381c10e26147c3aa87591542142c0358445019e11cc2368c8719be298c25689b688db00ec319871903761c4c28f846d149231a41aa8395238a42aa236c03b0a3e11642e3846d135511ce4dd8d2108b2338a035c0fd00760fb431285470e521c9c39183eb0886137c03581d288db36046cf8d9b106e120c6ac43ed81fa00ec31287270e461c941f683eb0886137c854872908d90fb625b8444863300ec2af8559076d03f618c80fd0a3a147c6828aa119a626d418c80fd0076147c2f888c507da26ac295907120de1aac89643ed8a3e03f418c851d1a0a2a8466980dd0b3103f629483ed0be203f418c851d0a3e14242898d1919ba115465a43ed81fa140418c803b0a3a147c1f682e30a521424380908907e3321417b8af487db03f4280831900761c740dd87130a3e0fc42af8ccf15421b3c28494a3109e1c1c1f68c6887e303f4280867f00760fc41c294872012196a1f8c0fd0632147428f83f10c8632121f8c71d0a021c4c01d863307e21a4446e881703760e5a1f8c4b90a550fb631983390e020e4c292881109724b9207ec5010cfe0c6401d851d0a3e196463c86550c46188407e8d1d22ba29941f68737207a0e141c48c51191630a419f82ed07e10fb628f80fd0632147468e8aa10be221d207ec03b0a0219fc63c86550c42188c18c851f103e457407e8beb09f20fb42f88a6308aa28ea1f6d15d0e3a1c4c28f8737207a0e141c48a23145e285c29593bf05da12e447488d5003d03f601d85010cfe31e432a86210c4a188c30c92f30cb20a1c28e851f07da1cdc6ad8d371a5a03f4239885d0fd209ac13682cb06920fc669782b71a610fb6295881f154217c463c84fd0076140433f86550cb20c64319871d0e3207040dd87130a3e12e41f6871f04e62e2c6088481060e422419c86ed11da1e941f8819098230bb445e4b8b98221154613448198ba115464343ed903e2a842f883190a3e337c39a803b0a0219fc63c86550c464edc38f8c9509020fb240fc03b0a0219fc63c865525e60c64319871d0e321474389851f103e10248b28beb09fa14ac25c8cd1290e17c468c8c77190a2bd45c585930b92507a668c71d0a3a147c1c283891ab634b46428c25059622f240fc03b0e3e0c6401d85010cfe31e432a86210c4633442f8881e99a3147428f8d1915d6337263cc52900761564837855f0a7a0c6428f8ccf154214ac43a8cd118f23252668c03b0ab2157c29f851f025e34cc66884190b8e32dc6a1885908ca053ca5d4cd18076157c6c04ccf863200ec2ac855f0a7a147428f8cb518f32164908846498ef0d5485588e9196a23542c8868c97d7147428f8a6115422922575c5c71b0129560be86d7066526fe186839c910b23bc40b8394885b10a4966842c8a030c6401d851f0a022a8438f89bf284a338444284551a66347c2f8906f290e15642848654937f147ca128cb8937315dc90845018632147428f8500918b156430b485990b235fa443c39724ae1a3a42cc3db1a7520d69c4868c9043158432a471f8abe0eb22a1c5590ca9120601d85f108764f3c232cd7f079a35c21f6c03b0c4a189c30c845507da18141ed8d8123aa35021f6c51d0a3e363c6b28d9901fa11cc42c883529850efe31290a8876f35e41eb8d7e83d736043028d7e825f00ec2af84811b0100ee232852b08ca149c23283b700761d2c3aa907303d61c7c29081bb0a0e142c1df8c7319e233b45288cc90b8e04ba1dfc3b70a0e00ec3a587550ea2360c29083ed0a860efc2e385cb16fd0efe2908d830ea21d2c01d87550a86119483981eb077e31e46818aeb0e3e06ec17b90b0877f14846c187510e9600ec1db850707da1d542a1850b08ca41cc0f583be8a87340431c8cfe8903102c6b943bf8e3e14840dd86390b8e31dc52a812f86aa457a01dc3b7025e2a841d6812f08ca0edc01d872507560efc3aa87510b46150a1dfc547077e208201dc3b708ca360c290851f0076120439387510eaa1d2c67b8d231a3e2a8467084590b8e26e4845852709ae366c6848d9e89031194295403b88ca14ac6c189bf0c7223141db8465025e148428f87550e9633e45508ce30902422c01d8886937f))))) (q (q (q (ReplayFast.packedGroup 6 0x382a023c56f008d0f4e1e98df3079637da1e9c3d307b23da2699ce351ea6061473a4d31a35250a2697c3d51e3934b6186826490e713344394cfb8cd233ea695c74727b1349e3a9874f04c1349623584949a430df40b4925c9a3f19c416f4d1d86ca0e7268dc63d05e63df23a6c3010e9a0d9c1ce4d198cce0ba400f4d0988d6340e24f81bd224d33fe7d68f830826393a097ccfb00d604ba67ec33f072909ae7f4826a99f711ac9ca4cf9812a390a593c75728e10da61b48b2699ef0d2487d4cf58e460e7238ec3550e3933ce0d58cf1838e057a675c3d71ee1338e1da91b099c347aca2d4cdf83ae05a40c74cdd8d8a1cfc3764cd1812647b2667c31304da3fa48514ccb82e20cba42bc8570a35328e7cf8f7b0826391a38fc26f05b60b64395871e99431cac39186ba99170e341324c878e561c12642c741018a114c2f08593225531e6183908898ef045431f919898eb17c421f444781b2111a628c6c5227e1cec31c887927a5313e8de94410359311e18288b49853194435e4c27a422309626490b4983b0b7c60cc57f0cf64842604d01b03592fae264907297d301c49344be78116101a337c57f0cde48425eed40327752ee63a386be974f06942934b8b8e621c9c35f4b3f8c8e19342a743038ea60c0a57acf431ce6123c7a540d18716034404581d295d71d34937448b9d0e122c7404aa3844e088c2df833294cb133c92d4a638832386a530d07f0d7912de25b8e4a94a7102c7bf49318c3a09b2496c93105da24b2517c31324b2086a511c5f12821285e1778bb88ffb04f402a46318cf64e62273c4d70c6109a61a1826917ba1ff427349bf8aba41b24ddc41929663bfa4dbd39f128926d62de84dd0809268e04685c1044d2396314847c8b47151c2a085a2918b1374a1f48bb850e2fa2410c27305fa440c41082c6910f19c4a3a487b897a1a5243ac1d906a2024ca284873a2d209bc881485d8cca12fca2a47c9845e175c3e490a290b31d4c4df484f88b641e241bc53f0a96197240fc799022d204e2a5847c9003186c07d91f68fd7091c0ff41b98106422c39387350bf24e142954105805a0412076c5b30816175a073c0e7037203b23afc7411022204c46a88bb28da1a5238fc1c706651c7639f816909ee47b238cc4eb210d08e604c85cd04711c4e29e85470cb91a460fe81fb0a8a4c9a312cf6504623b5a0bdc34302f5188e111808527f90c0e18186710d7d188626c84768c33302c738459b974e2b322ccc5f92421157e9d58aa2898b13147274501a9224eb45f344e9882e105472644c59f5a10647c744b79f5210647c544b19e8e3cfc1e68f3a895b18e479a44838c723022240c48116ea0d0459f448186a60cf46234475a87a2b942c88ae288e742345cb85cd1a5511c62a2853f0b4911b65e68bf91f651196179834f0c760a72213d1e1035507ce3af81f287fb1cd40e8872907160e1412e861720924bb412d43f1a0924bb2050c029030602821f5c56d0b350efe3559154876f00b498d819b20350eae09e83890e6e23ec17082fd06564bfa18cc5b50bad0b3601c8ff88537077403b875a808f076c02341c181f6122430d847082f70ba413486c70c7605ec3f5829a82f71fbc3fc82cc825f13bc46b406b90f621a201dc521007601ac28e817b0a3e52aa01dc17b099204bc283817b00d600eca1290870a3e148463a8ce909721c7467b91bb074a14a432c8cf914a61c941aa88bd182213f41718c1d1ade04f49ac41bb8aee0f02097c12f02f613240358872825f05ec035803b0a42147c38f812f098e1aac650846525262162097c17b0a161424264803b0a3e1c4c0dd85210e3201ac38f8ca114a6332c22a8457025e33d44d18655076e096463a417b8632149c283831907d607ac01d81c10abe41cc03587190a4206ec389851f075631d452983b702f50eae01d81c10abe0c64802801300d614ac0bd87250e46152c312840309610c660e0803b0abe149c28e852100d6147c6798319200a00c441b91748633144c29591a10e4a0efc32a41c180d6148428e81c119460c640e0806b0a42149c2838c91025f14fc035812f268a109a18cc3eb03d641cc035803b0e3214840dd87130a3e0c641d58c75076e294a1f5c50b0a4d0ede67c8ce90c6613f41aa94250cb233dc13983ed05da30721d5c03b0c420efa18cc17b007507ae3a585090a4905ee295852723421bec32a417782f605da0e0c06b098a0edc9a484e881fb2004376406b80d603f401d87510e96070429181eb109e157c32a41eb87d603f40e0852311ca0ff43a587550ea201ac39487230076132432a85591542147c6708cdf19a607ac5f581732626477c868928d035a005406780b683d7147c67184fd1b42164464a41c187d62a8407e874b0ea201ac01d851f0756070432a8319192907061d583eb01fa1d643a587550ea201ac01d851f0caa157c2ac8319025e213c28581c103d634820e0c03b109e135c3198719038206ec389851f07e236042e38a63190e35dc6bc8355090646621f8c51f19550eae1f58aa101fa1d2c3aa875100d600ec32a871f06320eac6618c9b15d6331a1d5c3ab007601ac07e874b0ea20fac392865506322a843ac86330e3206ec3898527215213ac28584d7025e28d462b8c9d06aa0fb21d5c0fd07d61c941d5872905c604fc29391bf2152057c23a84db1116) (ReplayFast.packedGroup 6 0x3dac7ba84851edd4c9e01a933ea62726cc4b089b112e605ec4bd530f967e299a36ac6d50a9d4bae2a292eaa60f135c95046ff8dfe1cda97fd04f25414be6191819d06f11236247848d1f4d4bde2bd83c4a5e73a0c6db83d51ced4bb633c86750a9d16f62de8736a5d7152c33e52e58a7e4bba969c4911f494a6e33e8736a53350544b0527f8d461acc39b526fa59e14fc8234f5b9e7e37941e78f3a9eab0e2c6c491f69e2b0734909815a895f015c257468b810a036a344cf150d163d8c3448f588d171a1c3458f5a87a33d1c1e88f3a9e374a6c08e4de99f524d3c7004de79e3637bc6f38de89e373c6c7a783cf1ea93c6e78d8de7879a0f6c6f34f4d8132025c48f4f1b87aa3d3278acf1b1e2e1a1478a525d8baa1032695d25d0e5634aa934c07f0165499629e8200a4c301fc9e3525d8c9e48ee3a38704828308047d9814103a53c367de8f0d14513ef61a9835114853eee0cf81d29f6b3ed41a9835114bd3ed6641835d14593ec621885d487731184424875d200e0ee44474f11a65e0d441a989de9e1f10cc93a94df08c135fe6bf92e69e1b0d7463244ab89560f0a779c0430ada48ea777d403016d3bae7d981d29d9703bc0e940fd82d21b1407e4e8b92de264c176897c88ff006c23f4e638b5e2242713c66720251dae7458e631e223c3c7138f0d0ed63b2a745cfbd1f763ed472b8ef30ed710cc3b54e638aae1874775839f1cc63a2c77785b51af5398e30e85570b661f446bd8e629dd73ec43e88eeaa32f465c140525b91f6221c2ba85a8a4b316f42035253910e485c2d4857507551f262da87c8a48f0b2c47b52418b660e842ab861b206a40ba91bc38717461cda915c30d0ea61aea8f2c3850eae4c625ddc17902ea0082335c6bb0cd60a02257c4af1775065e01981472806479405a81972199486e9cb8f86a02707bc1779012a42f0e2409e81d2a427048c09580d4a3ef03340e94be981e202345f492a0a3d70bf4a0c4cf586c633d28b6cbe522da449a8f2d4030066364405a51e18e96144c29251df89fa36c28ecc13f276546ce1b18c78a363035412850638392418c7ea85f5088946b68738f489fcf15547f351a985224caa8d2ce811cfa121474351998ce24e4a60dc0c50bc2306a8c9c17106ca06aa8bcd17716ce2d742e38b6aa2ef4dc464c85cd19892a5e5528a93046a0bb454b4db18e764ef2299c1670d8e03f21f7c1d7069a51ec2d6409f8e1636c2005c5990789000e0058003013d0ee629b853307de001c1dc501f8c4e407a8b4c5470a82169a8afc56f111d45661539010a2ab0acc89a51498566426289dc5470cb544ce00881fe85630ac40d6512d8b2216544ee4d499a92290a610c2f7184141f606285e10b9241f2895c0f504c9448e0089240a2430b7c17082fd0505447680183ad002214f41e2463f8c7e13f43764d49a82628a2684c8ed105a23a44358d0899eb0bec6a48cf527e944163a9839c823f112c08f465181124e0a324c6510c92153a87dcbf9179943d630e85570dc616d432288c31ffe1f7c5174801852e2002876c42526a143861e393009fe713dc7f944c78ea210fc29584c7078d1f6e10a87db222542c63ac9164a15736240ae508b8ab219722ccc057260d06d627b81b4819f033c834908b0b321102851c09516254246049919aa11b3ecc0d650798e461cb45d18616a0eb438c0d5506d81ae008245ac2fd1169416605581aaa08b0cdc0e9824b2239357e3638d5ea073071c0d59001814a02ac6c44ff382d2449c9be937e9fd32fe438594929fc748ac1dc4fcb8d9e1c127e4c07f27ed299e39887270d711bce09086f291a7029c07a457b8af65172430c693092a19a643088d289a319a467d406b94ce01ac2684be9a20a2fa259fd105167d0416882810482ef44140bb4427a20a109a7d9d10523c13d9688290589e6b4414a3c4ed7a20a51f273ad1052899375e88291b29b4b4414a504da3a20a526a6d0d105281d367e88292ea955b44145564d9da20a4f7a6cdd10525ed243e882890e9b3344148994d97a20a44ea6cad10522b1364e88290f49b2344148c94d8fa20a41122fbd1050bed222e882888a9b1b44148764d8ba20a41d20a0d105028136268828fe280434414010454fa20a153a6c3c591231d361614b92469b0713ac9454d8188263ada6bfc7e710a211826bdc0f90c3a37526bcc017098535de0e587369aa71cfc6a94d4f86aa353a42ec74110b918b606291788c4318b43104d75860248ca6b9c4c7234101b6335806c9ae300ec6ba4d6f8076364a06ad10501a935b62dd93ee8feb147c3fa4d6b8e7e4efa3e8c1dd0fa107161c081c48b5b075c2d64d678e864f126b2c9bb1c49358e3a591d89ac304f41704d5f82ce31da6aed48106e934c60ec87451a6135660ec94289aaf41cc1324d558a0e101a6a9c34128b535465cf840c8cd301ac46b412f8cd204ba6a7c4f719b91bae39e85c90dd5353618683070cb11bce88281272326456405280f48de31bcc38686f08c1308542f191490c11352e88290592135352639283630739351e882917b015647826a2d10501e6494a6a1c4a322fd3506199832f1a7f16fc9674d3d8482097269dc69b0d4e1cda60cd17f183223ea2c2c66d0b0934e639f929907210f4e1e9930e9a6f02d48d2802b22e934d610491009747441436986d52935187e5d18dd70c3e)) (q (ReplayFast.packedGroup 6 0x411c2a89099002e439c98087350e5a1cc406e83b91b9637341fc916127260bf416e43f9845e3cfc7878f3d01064d1482b930b07f23ab410494510f65373682385612132005c39a872d0e62452453382dc9b97037433b825704b21d5430b85ef00464f5487380f32602180483885ed17d20ee476e8f0f1db64d148e5491184123a6a1dcc56b208e15842a8909921ce4c049ea83b9045e24448a48de492231cc4533947c877303746e78dcd0772372c4884dcd802e020c82b930b015e4c947868dc697d3411c2b090e7260242649ea873117d23bb41178f4f028745240a18a671b992fa69ea90472132005c87380dd17d208bc704808320ae4c2c05793251e8d38267c590cf1fd52fa68738ee4944f15b41049238806f00dc9bb91ca804719dc3aa86170bda095c3008be900463814704917b0e6a037451390e71b8a39348738e991d9a15547738fad045a4b8c7a44ecd804a439c7798ebe9d33439c7004dc5a1ce3ea2011cbe90cee1d5430b85ed04b2095c30090e71f6e45ec39a8023144f3f3462a40239c1203740118e4b0aa6289c7fd8e1b1b5e3bcc0138e10944f501439882df1d3238a2011d40501ba08c477285531b8a289c0f180231b923bcc74e4a2784660acc5134dc58e62037416f8dc51d334154533907f02b537166e28e99004a3bca704d10d01e92fa69f390e7216a4cbc33b82570eaa185c2f787350e5a1cc4838825917d238240ac8ecc9c1342d433b80f10c2e17b439a82571c114dbe76882311c653b369b78ecca65f19dc3aa8617002e412a8d6d14928d93c767029099208e14f4a3993ab028646b26e6d0551e390ee61cf8dcd1b9616cc20583b8a19f102ca2a42dda1ce3edc93780dd28f24ecc76582dd219e524478950cfa08e14f401a909902864d6c0fe932e85bb411c2a8909920aa4eac16e826f055a4fe47398f47004e433a9d9c0352132071ca408d89014a4ecc19a94391e254ece15393b2a9233c340b893f8a90304f482a5479a8fa0ce4a3c547da1ce379484c82a7275641546ec4ef384123bca787c40b1e1d51ee15493b2a8f34fe48298f0ca8eb01bc6cb8bbb06f151ce82a8f2aa35b09bc9fc91aca8db0a8419893f91e91517650d8f48a26707940f1853d2265433e10590cea82b08c476c536f9f7e0b8c47d9054a64b0a9c9b783788cab14f42a386549c1b101c26f842e97d32fa470280f125b200bc29e853f1f7e38340378f8d282a4544939c08b02ee101a5f4cbe91f6f439c9804be9a1ce03c496c853d0a7e3efc7068be91f6e49cc76c82311c7d49ce1e68ee50462392a7dbd21b22a2053c4878be69c1b412c215840d1c1a0acc15084b1264a1202706c8fb24e53826a2e82269c0b38247068fb707b63812706c3cd079e3832a2ec08922a14f669ec8da09003009c4004dcb9b9a10cc6e5545588661184a648ec2a65f016c997544d815a5132a28c215156951360538d88a87f0dec1bc829f26dd50f61e383c127e6223621294d88cef412433b90e71ff2004c00880232022095c4464a339b12008407f815e8cef28cc30a861304ae40449918ff920ba00e441985a10b3e1a7c2ec86770b7e0892a0acf7307963e7a519c257282a439c8088ff90022004c011888da3122232513c2311da1286e6198a2714360d1c519488da646501406e90691b3a5234865888d1da73b4c7739429845a3932769c2331d5f08bc70f488da8523d24769943d1d5e01943ba877f1c6622347684eaf808a010c757543d9b8e08c46d64ed39c6a08c476954299eb650a4a1e83cf1ee608cc71f543d9b9238041188daea8533e341178edc9d9b3cac71482311d9937166e28de1046236aaa0fc7431c4d505612b8ff9002647341134047873e011a70ac5bf0e6d12ae2cc84ab03a536a6119822f1c4236a41048e14a827104c79e4e21846608bc710541187820f0c75ac53d245137c675a8df104123d829a4d349292a08c46f44a978c62524c5e64a17952e08d417b8a1682874524153814285bb0a9c15982dca81f15d433e4d9d9b3a056a513c33d06a6289a240c481185a0d1c6384c3386a20d741a28c32a7f34fe4632834718554ff63a48704a7f30d4c19e8c42a47348e400052dba8064b6a9fbc37927f20dea8b1cf8f22c639ea9fac9fd079e3dd473b84891ed54fbea46906aa6ab02249aa506b8aba4c8c8358162a54310bc28392a0a79f438c91993cea2130dec8848378a7c7022411453df91aa21f29ecc03302c54f4e3a086948dab02b40538d9e8da70cdc36986d4a79f15e4a4b4d9d825636727e4c0331f914f1e39887270d7519de1c38737207e19da815cf9f1c020f647c64623a056188a9e2cf210d0e3e3a9dfcf350d6d442614f83368407442435c86710405465e0839196a6df1b5c9b753bda72a527a9ddd40301754cbe05380af00420de40ba932ea76f16641e446298c5243429d9c33706f11176257845ca3331d4c8cc53aba08e14f40a1539f8b320f1a9cccfcd03f53046395832105c11bfe3338c108df31be437f5397a4261ef29cac72b06420b72822c26f20894e4e17f86490d714e2e1bc801706e94e162cc83c2a6ff0dc41b381e303ca004c9515371833a02ac7aa53698e8e527a932c1e303ca0044932535985fa46aa9a7d0dd04014d2671f8e4b07aa36ba7e2d2d31f894cbe13a83368cef1b4c2a74437886e19dc2a7532b87aa) (ReplayFast.packedGroup 6 0xfc68088ff907e204ac8db4dbba6462d7e5af89bf05c234e25afc9bf16bd2eee5dd8def040a3aca5ddc20b040e36ea5afc74f25c22eea4dfcb5f137e0bf48084acba39615dc565939f033e50f24dfcb5f0b0e3b349f3805704b2095c01190e7209226fc7fc940520d200440ae90cb09723d6c2648b6916962c2c596941f16c52d7e76693e705c6015c12c82570046372c0f68bf920e2379c5af4dcb9d9a015c6e54fb389123d0278ec74307213b360ac90b496bf2da45a58b0b16be1d0c89890610721382620c8e329b9f41a4a084d6d9ff638226aec1751b312ce625c90b494db008c12b8b3914d9329e0799317284102b690b936321d5015e02b80ad194e34e684c81e3280a4742653c057209530766ae837a9777299c30b4b3983da2fe4898907114f52c5e6538b5905d62cda324c3871775015e02b80ad0c924c8c02b454985ee1522324c649057e056a324c1cd07e10c9e5fc8c1c80af015c3248d7904b20ee409e91eb1a8d015e873802304b202b41938649162e42d412b91cb0eaa132497182bf00ae481c0ad90e3236e4c0409c940520024e645858b2d16c2411c01a91fb27a207bc88085412716373c8134b1794ea2a1453b8a7105da0b7202bc2bf02b65014823853d00ad192685a8729029e01c403780f104b2074c5dd94751b2e4e2c26143278c920c9c7b28613015a41ac552c3fd0bb1192612c83270e9e184c324869f246e0de405681292646285e0ad900128091926056906b064f02b4170c74f0c2e17b42f7864914cd02b685a84c927ce42d40a88159064e02b412c82b3061e5234011825906ea0e1c3a482570c2e41bc1dc85ef1ada50248dd88a3154a4f2417093d726c63b2c8738ecc911b356c86e47f596b227e45c383ef17291dae1fe8108864f4fc4056d0b502a209640118fb306f20e1c7db837b05fa0c2c12b91cb0eaa13242758fc90a36223482b90590ed63b2c0568327142e519402d90c71e391dae12c8fb306f20dec18582fd0eaa42d426490590046472c27581511f92415c1c38fb70a36223425c8311053e0adc14392b505c6095c8bd80f50192032c1e18feb1e3a089c2c3923f221210ac23b86c30ab616a42b290cf0ed62e445bf8b1717362ce45ad8a870bd607bc3a187f48ed71dac5a98b5916a22d543328d0923bd1dae39f839103ae34e440891c911aa1dac86c863926962cc286cd0d9170d433e4fc89fb13d227c4849c6391a7141662a2854b0cfa40fa82bcb6b16d227ac5b18b6118a22d927f5c9a324b24422446d1cb111a41a27e4c25906f20e1c12b943f21ee4ffc11391cd0c2d3ede078807128ea4e0a7d9d1f30046472c85a8755099245748a781a102b2054482e906901ea4c1406483c30802439ca468ecc9edb503c36c909a9e9f03c46cb93829e6b15ec9cf4f1d84b24c0401b917b01ea50b488791089e1f2dac5a589eb0e3a2d92766d3011d993bc630b906f26153bb63a786130d4248da766c40d16b918c687d8630942f05e450b4ea5956a2a9c56a8ad309a22b4274ec5551de537366e68de49d373a941048dd897772eec8a841b1836206cc0168fb28de71bcc0d54e99867a0d4450f4a1b94364532704d40502b9381608582849b9f1b5c9d847dd818e1f7250bca170041351e1bd837919d709bc9ac4c339f921ef2613c59720252a960ff8011154a3f32565d17b20d24eda552d35b22f5286e7e4917a8797486c1e58f6d079a3e721e5c3cb19d5285e7d9817506f119de2f992b889033cd491b4143870e074a031caa5142d008e0a180f304ae008c5fc90e7208e12040318e011c0a3afa031c0630902050c0798257208e008c2a890e717f2180406e8e011d7e309c7f740638902050c33b80f32132095c93790472126008c29e80571b9e00d490193fd0a8214fc14390e70e522fe412c80dd205650749b28a1b18663b2c8f580af0252351c0b68fd5050a3a1401f94d91c023afc013941109462b2c3ca877300c638161048fee95974dd408b4481828619dc079909904ae49bc8239093004614f402b8dcf006a480c9fe853f21ce1ca45fc82590c022b2c6e5822f143602bc094903909023b2c7ea8dc91d3a08245298ef09b9f00d4198933b05420ab436a4dcba1ce372c7a38dcd84123ab26e5d0e71bc92b2e82385512132439c06e8dcb1e2202bca3584810b9a2b2c19e8abe9b9736746f28f47184e3ab26ced41d045e50ea02bc03522920afc0ad8d9f00ae020ca6c4a278aa6289a613c56d24712fa6019931a8e6b27744e582ed139d068e0d1947b06f51ca639487350c2d015e02b813f07910b767908dd907b63ca20a1cbe90046050c16e940520ba45ec83480f50b3203241fc8ffb21ce008c33b82592612500430b853d0e9207940f3929505424164197945c97d30b74a02802322f641742cc80f501920fe47fd906921ce050c33b8259078a4c2429e86170e9207948bd82b3054206ac1978a1b26dd0fe60ad8d9d257d0ee639292808287095c4d194d905ba41740a1802285bb4b6429e8c270045050e8bd80f50016151488740238cee008c07981431c0a1d5430b825727aa1cb412c90e72132411c00b8561235a1cc45338f1c828719dc3aa861704ae008c07985ef04b2439c84c90472602158416e83b9045e3cec39881428773439c9ea8ed885bb180433b825704b241c43aa86170bda17bc01180f317d2))) (q (q (ReplayFast.packedGroup 6 0x1ade39587230d6d08ae93d8a550455011e03b85b5008d30ae2159307085d2aae555842e945b0d5461543419442297c1a08a2c94d344b4534859713b535166cd84449a732b3464d8593193134962ca8591159134867d584911f45346e5258593149934262838523211e2232670ccd915be164c66b4cd183aa3212653c74f246d32061a89090900312244004c7789fa4ee2628c13d224130ce14790f486870d0c6af4c27897a346a31fc35b0c7d30862778d089673075c59c4b5f80fa52da5adc1cf232d2d66052937091a703244694b558e82361a11cc35d04712d4e22791868f9f13fc3e742a58c4e0a921c5c38b23ed2d3e09e91ea96770a9c18e85410a7e502c114488d83da22324b4c51f12d107ce0ea8ce083b7076c0f9420f85de083a59cc51d1a412cce1ad8c7696471d048614b1586a23342584c4f118a12b2e1a48fdc8f9f0d243e747b384121eca562c70b17f12ace6378c710c72319a246c40924b9122e559848d09152ace7cd8fa1092239fa555cd5508552a6e6108c0505de3202328c0850ca129b617e88fa941f383421549cf881a2aa24e6cd910355228e45189cd05e636ec57249cd95860bd463748a3953636ec5e1487ba4aa1742243c4871f311ff62a2801903fd0fb639d83ec85bf4bb416f44179e4e105c71447f595e22aac56247f38216074a3f7d2790ce640ba3ecc9d115b60d54560471f803a05e496447078e9e1ae2379ca3105de283a19fc6f315660d5419f8abe8de7277c4e689ce84eb09d41974669867e310a28bcfa71f26469221bca0517820d545ef4109821223921f8cd8d0e6d0eae21b8736872b3d94358433b8ffa3f348fb81fe864f00e415681e284b307f475a81fa84af0bd46dd8b58825b022c20041259f9a07fa01bc1ef1631008e011825704b200dc19c812514ea0c9c0968a870e920cec4e2833f069a29cc53786d104de4e346e582fd21d605f42a28b39273629b47df8a8127fa1c1c53f87d90f7a18cc27588630222349453e433b87120ce46e786f314de05c419d4327804609640928a75006e29c40968a870e92472c85a93e71146145c25c84c9150a29f454089c514fe1d0c17681d719f64fb41cb412d86720d3c1aa834114de27145398129070e05c481c8b5e824b00dc19c802304b2095c8e590b50eaa4f9c27584b9099204945848b4b16b22d445a98597025a0eac4f4832716b6228c5aa846b072a2c7417a863d022a21821cac259004642d40928b5116960c9c5ad91bb169a13245a9875511462d5423593e70972095c5848b590b2e04b41398d7908ee48148e68f971f0a10642058e45209a3de2193c023024a096401b8339239642d43aa93e70972095c5848b5109922d4c5a58b590b2e04b41d589e90cca0d6c39d863906922c743468b3b05fa234438f905f072904b65ac8665162e2cac0f79013222e1cec3f98b5b10de228c67d8b54824b42d426484b9239613ac9f38755006e0ce40118259024a0eac09688a3064e36ec1f887ef0e86165c334834d03ae510c591466993e2278c4f989f50c7a11ac349866909251fbe3fa823487e327ac1a68b1e864f04b48dd87551146008c01b8339239642d409283ab09924f9c12c825704e635e423b9205239a372c753832705ee436a193c2fd027a0e2419394312842329c6198eca864f27cc4fa846b1e4504b601180370672472c85a81250756132425c93e7064e2d3c096805705ee19942cb869511b623744378817072e06dc0eb9353094221ec4f743ab87121bcc3f7819f22f5049685a84c909724f9c3aa80370046096412b8b1707564fc40928acb20220fc23f7c0f300de01c40aa842687e3008c9f390b50992096458b830f23e652a41f88d38824b008c12b80370eaa42d49f384b90992096458b83ab23960ce46a283fd02490eae1d588a30fde1d0c58a81d7072e204443588d5184e165c6b38b330d29309e5b08b2d16c633ec5b24b1593c227944f589f30cce309a3f7cb15170e2e3c59b8b9503de446467d43ab864e2d3c09680570cca165c34a88d111ba1fbc40b83ab1bcf075c1cb46f3827a485c9828ecb01e21bca6e7c13d1a8a47aa6e5c26f21e136ee17882f704692d7e7659084969f27e41aa8b9a95972dac1a78b1e906704a441949bf87fa4052478c6d127f921ee1d9907087e34a4c5cf8c14875727cc4f093e513c90e560f68bf9226241c45a7412d93e60d545c84125872a50148bd80f503564c140648125025a00821cac0a50156067c6c48eca864f1d0c39f8b9a80af2dac1aa89ea806f09640118057064e29d41ca83ab27ce2a1401b858714ee42d42648a7d14fe0e441768a71071248cc56588f11eb50e4633287430722495c43d43ab804609641938a7505c600dc2c386130c2a4f9c54287431e3a204440688d520be29b459c86951ace19843328a71075629fc1c4813d242e4bec06590cb177d00de1938023072a015c53b941d1bce2ce41f884c9006e373a1f8cdeb1eb20f6c7a84395a646008c1938ecd04b229d402b93e7150a1d0c6dd82f305da29bc5388d45027a27140eb8395101a417c53683b905bd0c9e4df832707e20c9c5af89bf004609646e58b17246600e40f182ad077246aa193d323064d12c690b810b21d50c9e5af89bf00ae008c12c82571b962c5c09e9467064e439c2584dcb937e015c6ddd0e71e252d7e4df8b5f1b76) (ReplayFast.packedGroup 6 0x2c2456a46df8dbe083c67c942d004625a675a87491e651b7e10782dd21c6481c01191b722420ee447d875704aa3ff430b85db2376141c23c9099258a46cc30c8c3913162b4451c8cb31956303c5d48f2b06fe1b1c0b38de303aa1b7c061896899f333e410783b911f6323c0118eb500c6096c39393eb1e2933e61078c8f21c6008c16e942d1e2650e49f58334954f29d454282f314dd273e2cc81d30016034c010485788ae33e2360c42b139d120e97688fa869f2b0456c8aa715b6274437f8ad0868302c4a0c420f841e404219fc33f06820d3c17b82ef0905083e2ae85a90aee15d491f91cd24b641247b686150a5246fc30985871ff24b0c1fe8013002a431c78b862908061034107825b1e2a0c9411490750d82215a107c52b097246fc011825521124024a1b92e30b3637ec1078adf27ea458a107c205041d37ee84d8dfb1c5144c662b8c93130e326c64a8c2717a144b69d784c4a18f438c8db90c69e2f481c9198f169edb18542948507237646fc824855d1ff2404421580110026473492d8f6d23b6460a895cb31170e0bb45a84f6d84b60ff48e6923f23663db278acf1504a1448600a934ca1234244838d071046a0bbc58c40b1816202a46c451198296500c1f350b382064bf24dbc9b72165200634385551001445e1e3939f003205fa884d42d20de1ca4a329300a20f0f041e1854524cd43ee7238daf07ba392a786c755085641bc1dc872920d616f400c8aaa9b973c346e54f4d924626b427b89b2936f3d344db50f7956a2a9c56984d115a908164fe820522012a065388a8714e629f4540812f14fd083e66c8cdb1756305c39d820ea1e70f9405f8442a1b3370c34882311b6542860118eb49c2b3854360509ba1a2186269dc6f71a7538562f685ef261d37ee6ee8b6e8d371a6c05349859e5608cc71449359bf6274c0498934924f27ac1a48b3c923b1d3c65392fc886f249c4c2891c84bb097421b4dd9a40238549774d2f9e5234bc6ec5095810e1012835d42d260241bc97b4eab80460b744998eab1e413a7e0118f211d5624d26d9cdb30416081474f4eab9c52038c6ec4de39e723aac1048de2a0af38cc76882311e913cce01a935d27d64fda754d327006a46c26f0cde11d52082479b4f1fa80602d278bd40f2135367602c8dd6974f51240dd4a6b9e563c7c790434f94d60d3a053d0e7014d068e00d9056814f468483990f32142485c05381a3162f2c5c79941a3a16a41cc83590f302c64284053852b1b3a536c16e8ba70e4643640d181f91696015c78b5001858642527ccc595172d29865418a870b8e29e2053ca61014d3c661b1908e9bbb377404c80971245377652380931331029e05390f31b3b41cc78c48d39266024c4e847fda3fe0d8c7ab463784aa1ff47ab41cf95ae172456d4125911a0492053c0a720e642840b190d90a561c8c3a581a2814f43cc8448f19211218dc12d90a1039e43cc0e9921702c646fc86c803327b23e64011900111a606e429594db26221c9c6ee825120aa029c6ce8de89f3342d4132463784b642840e790f303a604ec90b948b0c6e094486c8f19a16a44aa6eed0891e323e646ee4f199e1a45dc78c50f584ca437612d90db8eaa462a86cc08127b1433e09492bea18f0cec22241cf839e0582861c1f704b542465428a7105d229ba802cad9154e0ba454c492d925a24ea530c16320d6298219dc577273d029e19d8f55014e14f48024dbb9b76318c17a8bc084af36ec12b8b1c91a7234c9ec507185ea0b9c59b506b859a058a223c5fd088e0364a314e1d888a035c8c44e17a632153a6fdc099012e245a3e7c5fd0f9d369e7c38dfb07b63e7216dc2db095e0b623fec25506c647fa3e7c0d904a11a4670b8da70416081470e4225842a1f3a111c2410d22096c67a82250ffa088a830c25104b53a6e74d8f288d23090434850598e6e15ec33e5057803205fc7e6502786c6094c8f3502184b6099406682509c2f38bc6d582091c2d40560bf8598a0270ca40bf4feb810202ea562cac5220d3f762e4873d03693f2608193909f6f099c81042218442096a6c5c24527fd1a6635286991b16521c845460b8b92182a7cccf9907ba439c7944f99a1ce37627c9c0cd2219323e3ab839c9863041c1414a31a6d64ce220bc4171e410d3e5188c310692323a12ec34f18ca0d6c514425b84ba096a0a1c67102853de685f870a828717dc0a14f59885e10ac26e9258989b318c2c98c60868331341a0924919050d3e1a7834d1485394e72983c69ea711ac7f94f51a54210aa3e3c8dd0f8e084246fc4e911bd3136626834089d313a47d284191c913b3630b906f280d050e0a18d8a9447288c30b4eb584b6462c132425d80460972759cfb517122d441aa89f0946329ac5184e918312060c7404e53a11e15ea6e7d27b0e1534e6778842a8fe752148cf916a834306840e94107820e1fca28bc429088a2f9a243c517234a12442434c8d8ea21d2c32c4585991a373a0fcca7716d2164c5b3414383f21612085cfd90c4e042c083814304fd11d623a8d389c8b16f42024e0d8e8e1ae2690cd211d0537ae9ed94868b7b16e42de4d8189ae11e2692cd811c3532362cb8d251919373e6928ac69b97015c5a54d9b9ea6394c0c18e90891b413c2464d8794aa49ea6bcd4071abf26d439b4d5589b611f233cc6791f7d169e2a2853f0b4d)) (q (ReplayFast.packedGroup 6 0x37ac32d86f50a7a17fc94d4329a106313418080f5019607ec1cd8307019241a41fe80230652427c0f181e52602005429f85ff0c52100c7f7c40d0b350ca662680f5060e0324834909f03ca14fc555408981120ca49428c309fcb2cf45b08b2d16c613445b24f6385223d8a056c30121d623ec392862b015a0e722a9c5531f56155c7d445538aa615547d64fc99d0a0a647d64f9987ae476c1e94f5da87243546e54ec39cd238166e983db1e0d249e97092d9058e15047024735924e1cd452183471439384e70988fa924f249c5b54eb1888202345534697852e48920fcc1f91d85011e2a893a71d063f947ca8fef1ee23b9475e80290c36011a1e6c3cd1c7e50547b941f983f21a5c7cc412d89be04b26f6cf5d1bda08247584fc78a9641626e3d17f04a21f3ca0449119222371a7b0d17b20ba3f2220dce4b1f52106c7d14e979ec23a5c14c8fc6820f0e2490b810720250a7e1cc825a84ff420413f81af039605b461882fd050909fe14f819d242e09fa886c3fd2775404e04490128ebf16443af4c4da21a03d22c2c58518994436066825a9d872a1434b8a769abb102c761417982f23572757c16f1faa4bac7224e399e963bdc1488e72867b0cf41a98abe9c1338247a44b0f9d5e3932063d05101d6031c5874949929238e2884cee700ee393286cce011bea104c6d74e198c723df26d6c30704c925266d682091c31031e06180c71291431653a8a71138a2a1c37f8a849a6b27f469a86dea1830e7c7b3507d83b243140724fe7806605240948f1e9bc7378c7d145a199de26c42298d12890316842404d7ba31a35ea399c73d0e6530ce1038fe695d708bc61945bb86ca43021b3c36715d509362dd824ca08b0e248224a1b82aa286a7f1c1d522513ef61cf8fe289031d3c2404d7ba40e4f3a07ec4f701f91cce229907c8bbf0a446bd40579f7a015a22ec73308b917762ee85df111d3a6e31c89fa9b37186436f820722012abe6c58736934b26946cd427d82062abc74d827ca18f40241324a1994324ed2848c095129529e604a8a789b9f373c3e7507181b20982126c24d22193f9e3438fe6a0db4f147c54dbb9b7637f2709c731236125b617b82ef12d9110622184410bf20f1a6a4c70b17f23522699c9af089e26824d2ce131a650f461e88f42889311542248457134941ae0e4844524e540560698444a00b32bc2c98cb0876f0edc0d54fc9a5f64e127b6c1a303fd3b5e7958f8e9c27061c0c48e1289eb3b5c51644ed89da28d464984f1192d13b62768cad09ea28e2276c4ed09f628f2799cd431e75357e2918d5e9b4f1a143204d49888210fc06b8c54945b07240d543d79b4e0f5c51683dd1bed28b61eb8f8a8cd335243348a2d06220d246a44f2b9c060f6c7d540d381a641b26b0cc57069a28d2187cd61061d3c5e52084bd14753c3631081d11e6a136c9fd43d787b20f5c6ff419b8336074a75acbdb12b611645e84eab93fa1b7c5f891009d5311644c54e9f930226cc1aa89229d3718bc829432b83a60cac6184e9994b6116c4914e29932a33142298ca89bf7265422c8cc49bf332cc51c84f71959277e4ef84fd09f62b9a4efc9df09f2274a6f1cf95090a3eaa334c66918c936ee6fc84851c050eae09f84b30e4a1cac39883aa85470a8c140813902b936ce0718f3e99f302540734aa7a09e3f7c3e7425784ae2a9a54dcd9102b51fd60cf8bdc8e6b0d141ae8c428de7066487143d5852e0f5236fcfab21f23a0a1eace031eea0f547d546c1802a007495181e680c7018c2afc4cd014d083e45d855f0469081606a825a80c708148678063240e056c09d820f0eaa41aa33ac75704b5018e03191ca8c6f38441a0d2211c9d06a62058f3c80c706a41a08637040a083c01183b91d6a096c47d87270d82018c0948f15210a42fa31bc6370682083c74d8dba8c6f47cc102434183520d0410281a502b604e410780231d6a096c3938ea8868308141a090988353081464781a71aea06a43ab9437041e19d48488637200919d61028c8f035233e2255c6f30e690e1654d87f483a307240e88f34840b378c36f84ab040a083c64786751b664024848874920de0e12241c48320a9286674c942f14551b7e10784ab14321b7a33ad0eb11f619d47e48d749433083c10284ab1432323c6fd9009077223ec8024dfba0124dfc95b90d91aea41c26f1c4ab04b61d24107918a943308141078a189b77508474f4a199d36008c4698e288de71bcc17b82eb143132ae7298019003640525ddca1105da2902255c20f095646fc3aa9108870b0e1405344ab9b6608141078bbb14ee083c1028db31776008c25589b715b62b342e68e4c8c6f18dc86c44ab840a10bc102820f1b7646fc3aa85071e1a4284647833919550e1664783850c6e4adc9a490e3236e12aa6ddcdb3040a083c7868bbb9b861a446f19467110236ec11990eb054e2eea6f1cc8f0c6e4adc86c8d7516d20bbc59648d391a629da6d9c20519f3083c755820f1d3525a67da912a8e530ff48a646df8e924282102c02301720814214808310e10816102820f0e5200cc011926907ce029c03e914c840b008c67c935119f20814011820f285a25a2102c6df041e438c903802319f24a748db912106721d5c12a8ffd0c2e41ac9ea91bb0a0e11e46558db321324b148d98205187250ac5b04cab93a22b645698ad115b6) (q (ReplayFast.packedGroup 6 0x46841d5d2930796415497081e70a82426c07f8f288717005c839825a869f0b6433c91aa85e3016400b814d05e208dc17e834f019a0e2c0bc809f00b6439c1e542f180b203cc0118059046e0c2c17e8307029a0d3c1c5807100de05dc0bc809f002e0bc4a6d852b0a4e195428d872721be40848ea8f5085e3008c00b805900de01c40a98237029a0d3c1c582fd02f2027c183943921ce4dcc0f38f4915ea14fc178927308550d3e11b833f860e096a11bd04b00b1016e99a853d25264cd42a2854700b60eaa02cc017014e439c7fd801707ae0d3c19f8307189a008c0ae944d04b6057409d90a5232245d418382fd06160b8c9628035054208dc7588058869f0acc19fd099002e35b2196c39918990ca66e586d1055b1d2c38242a395a612f456c406d80da0a8a02cc0591eba2bd211bc2b92155016602c8b608427168c8fe41cf839e2b320fbc08b09c635da0e7cae515c62b845a98adc837335845e8411f8b7e1b4460340cf94d227445208593147d011e20a8cda802f13342648023002e16ac0aa814f00e201bc07980f107fa011c0fc8d6f0c92243c9fd811f04a6421c27581b900462e1c5c18b4316c22c445c289f117021b241bf85e30e8219945a9889716ee20b489280ce823f005c1fe84c901e2053c023890f27f601c40378649004607e42d581550972047c0dcd2e121ce1b7a08fcb871d4e29f45a889f10a9a2e02023c01707fa03c48a880f3099205540a7807100de008c023917f181a243c42593fb0b564b6497090e70a7e41ac206842b08ea1b7c7554107825a1032023c01701e2053c0ac81072112011c05682a705b1011e083908709d6005c0ac908907fa053c07882530c461d6407984c9004616ac0aa807100de12e4023904b25c2439c324890f20124fec72986190dbe440410390f70dbe0f348b14047802e0564083908906720ff40a780f104a6188c843875922a203cc26480230b560554038806f0c92243c9fd80ff20964b6497090e72012394c28d8f290856022c6cc80f7023e011c60782ef1961047e5788aef15722bb45468af30e821b2430440ff81fe5112083c01707fa03c40a7815900e2096c487811f05b212c40838e12823f005c1fe84c901e2053c12d890f27f601c4037864922a205540ac84b90046027c94990e7023e412c96c92e1124e14f42a0848727160de433e86f8823f16ac1c28c1515a250e40dc80ffa0ca401204fcf79154d016e487937a80b33aac1788c5b195e28e464f8351023d01569d6933d1651005e26484cd00aa052c1948017240203bc6c78be90446016c50d815700b202046c58213011e008c8dd85ff013e4adc156908905b2372c4408f12813f2b644e88a7715a22b6c0e7835d09fa18e437887d5046d01561948017240203bc02a80ff027e3ff40ad809f060e426204fc081013d03fe194801701020cb419480170102362c90080ef24ee12bc07f830104a6166c97592ce81ff0ca400b808101de480493b815100aa027e0118d3d00b600d401081750d8101562648329002e02041968329002e02046c5920101de49dc25780550602094c1cd92cf1a7e3f1a02ac329002e02046c580ef240249dc257850521ce016425c8023032a01546e592f901fe1ef412d834f006a4b7ca0880bb013e459c9e893fb1bda121c6fc40ffa75e19647a540598652005c90080ef03ee052c6c78be900b2088c02d405983ee055c8df84cd065203bc00b920103ee03fc040803300b22fa48a68157029612e47b08055067e409c844433f81de02046c585ff05ba00cc01192f9283a41fc1568ed705b20cfc4b4817d252e50442558b1707f2027c1a8858527a2378a2ffd31f259a110c29e83c083ef0ca400b808103ee0cb601a8d9e83ef439c19480170102362c90080ef0046065493b9301095e452484c92c5208e50743de83070a7e1504977832d02fa3f042649201011e416402a8523090e07da2cdc0811b16094c1cd8d3f1aed07de7da81f6895f480435186b324fe0cb46ec4055a376190c9f9927b00a9005e01184cd0b56005a0fbcb8916a22e0c38e89f08373316c6078a39286632c200bc32901de132400b814b006644341fe8be9237606e4a0180ff02ae133487393010042016c0fb8253210e46cc89b8d091ed907de12d8dcb03ee415495b8f1283730ff46e3825b0eb246cc89b8caa80ab11041e1401787fa1334264832901de008c06e905d0f7a1bfc0ad901303724c0436a8035258a411c05d853d0a82020c02a928d002e45e4a3982532112166c1538a6b1c023b142ff41b982b604ec1fe84c901de371c9889365095e096c0dc85f90882421c36a8d5e8dff0ff419481510dfe00d49dd46ff89920ca4077905d060e096c6e387bd099a12e401191bb21ce4c041a78dcb05663d1c7a485851e7e18146578a3f1826330c37f8cc4a0bb4264194405980b20082809c6d523792b2e10a8aca87f33c44862432981ea032c0648329280a0fe27b0c0230b553aae6498cc919ae334c5a98cd8965707b46ad923321c6525a271c4e308090bc66498b610b9632ba173c2f105ce2caa00bc0232012005c81046098b9218222ffc5ff15a130ce2a58402914b14f489d45ffa20218644fe86df00021dc43bc8fed114a3aac61982cb1e150ca6011815702a20ff483484c9099a06546269083060e0c041cd90870bfe3d8419445ff8cb2) (ReplayFast.packedGroup 6 0x448c3fa80b890330074009821f2361202602c814b1e3d1f560c1806a8f6716ac87780628f33013496a47918ce238323bec059024244823afc05922311cce02c825e80e701640394711a1ce3c2a387d0e700c51bfe2518ac48de3009c07180a30f021df43cc87731182045a377c55d0aee4a1a374c08b22a11b56015935d22851ace7018fab07ba3e82351cfcd29151a262ac86ab0c92150a33cd0b706261f34404835e8cc3391400e88e48caf1c9464346498df61bd4a438e168c474474a4980628bff005400d9243211917f62548f34881f3a14740840f1cf117862f5870e849b0c9412687368b6f47d4339831881bf06fc06f81908b3724fc58f806114dd16166d186b68a9b42445b744d986c605fa24ec1471ce911a62a0853d24e10f8e02c94d087bf0f6c3d9423f82d244f2075c4d9021101ae2db89f100d627dc4f587550bfa08fc26080eb13de15341ef89ed216a14a4264850713e627d433283b508d6127443686171056161c1f043df80d627dc4f5840901d627bc2a685fd216a13244f983b525d237dc9498f6881d727ac02c891907be27b422b83df01d627b21efc9f100d627dc85a84c913e619943aa852909d627ac260823f154246ec4fa89fb08d61cec31c86170b0e1a340dbc8db10de20b468140eb93e201ac4fb90b5099227cc33287550a5227ac26085fd00b2246411f840907c60f7c4f4825513c227140618597274a03ac41381b710ce128424f83b308d211ac974843f13ea3e2c6fb84dd23ca0efc0aa916287bf08fc2fe806b13ee1d544f583e3216a13244f980591232076440c80eb13c2070c82783b326ae0f7a1f1c78b1052509c1f1406b80d613e6300827780b20992035c06b13da27c42cd87110e2e09dc4fd84f90b8e178445b88c90dde1ba419c86390b09178603589ed04ee27ec2e389eb0c464d1c4e2427793e2166c4f5871b0e22188c2fe900913c617844fc8591098209dc31e882b11b21a322f0c4cd061a21649f785fe8b37166c2dbd42513f1166e2db874113e2188c2fe860f117220a44f5827789820f8a035c9eb00d650944fc87410b22166a035c27713d227c438b85e10bc627bc4f08aa1209e1c2ca129073210e2fac4fa83b307ca27e425c84eb13e611ac035459b93e209dc4f489eb0c4617f402c89190c1e22e445f8829105a2114a1289f909820f841d9859b13de03148a989f3099219248f08e9a8b3727c411f91bb210e2fac21f89fb09d6166a324c82911aa0f8434683b30cc22efa13bc9eb00b224640ec89f1284a46ec4fc89fb098218e413b462380b2246422d89ea8c131d7c6ac45ffa516133438086bc8bfb01642fe891884ef09dc4e245bf8c3a03e478d45a3902e354a11fd42513f227ac11f84bf082227ca11fc23f13ee17cc4f085f113de008c48c85a3284a27e44f5841113e619941da8ce31082211c4358791094206dc2df9050847f168ca1289f913d6176c39893dd117e211402c8919047e2d4c97a89f307662efa2d1c9eb0a9a27bc2f889f708b6168a2a6c451089e15322fec9eb0b7f01844e242e9967e51ba11fc9ef0bfa278406185fd13c20e0c2f889f70e82176c398841113d627cc25f93dd0b2208fc28f86651172402c0f688d510ba0b8c47d89e51ace0ba44f489e3236640244f386c713f516de2c989c48b37166c4f945a380b224622cdc3e507e627d436291f08b0b21644fc454d93ee008c48c4037960e00dc537452f9d72298c75f4505864a2aba10dc5b50435138e2ab87e30fca1f7c455853b1186173c258c5890c8112be6c484a78452089c06a908088ff264c0498a4088a70a4499844278482088c7ab441580b236b21fccc99130e114c64843cd993e114c4c543c9802a006c03943ab8092036a1c5c1d50e650cfe56a8ad109e22742196cdbb2656378a178ca3114c1094e6f889490462244476a42378aa63eb47c08e851e123b9c1d085b70626177a0fec5190e1106c6218845e8333381477f41958e2a007a0bdc47319ce17246724179a79a2d5a078cb1f16d62cb40bd8b3c81df129c94640d183063932065cbf11d7d02ae29c852f0bad029623f83c880e315b40fa405987fa01c4824805880e30164991802300b2005ca0280f522f64c140648071032a2a6a038c0170192032c6c8919080df195c84586a51bd5016602c80f300b201c40378017014a051c090817903620664078901a814b029402c807100de005c011842701560dbc078825b1b2e3d548a892171ffa007475892e10d7a439c1d540aba0960162052c0591e9e005a02cc01703fa04a402c81fd002e04a45a78307189a02ac05780a501a242ac12d81511d9605cc7ef8dcf09925042068c1fd060e005c0948c4d015e46f4011930101a240e407790811f760aec8de8307061652748bc8f491f524fe40fc40d183fa0c1c00b80d1189907f684c801701ea501406480cb1536005c07a80c922f6032c19689cc8337096c18081fc82f336540cd40d196b20a7a02cca17002f0ff402c9323002e0164066904901e9005e02c9323002e029c02c833f2021016e38a868e80b3439c02c801705e208dc02d8c2925b1016e00b8059079a051c1c580cd00de01c41788a3301a21c2c02d83cb16be406c12992e102f250e400b92b7085610343448c9a879b0e2c11b825300b201bc0668071002e0bc4519801d0046057c45a813f1d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c41b8e5f063220ca41bc0350542411c9308b750a7e4a4497747b9806a0aec15c82a50e5e03dc159828708121ee40fe8833063221ec41b8e6490f70a1c15d82b9054a03dc3978409035e20cc30e81df05661ee49f484c30dc6155c73c8e7b074216cc9118605206622b454188b30b1e190241bc059201920ce15c82a11ccd0c6637185570b6a0c6445384239ffe1f7c211483186261f223dcc409035e0aec15c82a50e5e1b8c07b82b305421ee474180f705760ae4152872f0dc60a8414388310c3a399a418c5570bae22b4459890b121240cc320858f150d1ee62d785b30b6a3a347448e610c0a020496792ef1732008c8c58fcf10e1108e30e8a2e881f103c0d792350851103e15982bb035e0ae439780f7246a1c2415286e3081e2dd20d7c4230f72020c01a82b30572411c05d853f1faa06ba3f5c03527a11ee615082b308461d7c04189b506621ee401a82bb05720a9439786e301ee1fac189904701762d2429f851120991fae9748e5e8f730ae4150842325d2399a211c2b90542108c73382bb084a108c15c87b90fd6412469047eb85760ae4152861d05661094384842308121cbc37180f7050e161c73d86050a5a229c7ff87df0fd6397c2da8a2e8fd7170496790db17311ee615982bb084a1c2415c82a50e5e1b8c07b8b888f37155c43d86448ebf17046c392ee8e9f0e7c8af472f85660ae413640f785720acc07b826da1ce39ca07bc72f05760ae415282b305420a1c11990e707fa109c72e8e111cce49bc82490470c3a08ec741853f0a824bbc1888a550e9e36dc95d87b90fca09b495e80f708fa39f23a7d26f048603cc9f5817127051cbe15c82b321ce1cbc1178e728e5f0ae48738e5e8e4337941178dc881eb00d405d40c9a4de3d5c07a917b05420324551470d845a01aa02dc70d00b51c7e04380d308051c4e155929e8da703e430e879a8d171a2c20594b31f151ade14c80f90c3a333a345c68b1f71005e09f9403002d1ab60778fba8d53016405c469980b24d42345d4b314a5042e364810a847f13c411f432b8e5e0caa0cbc3fd032d157e3a5855e84eb01443f5417582ea09d228bc3a121810fc60f68d5b0e920fc21c4c1c90a2d050e1c48142802f005c69b46758aaa369a195c62f065519ae1fe92da8cbb15dc5d345d980b224a22ddc459089a32922afc6cf283512761c0873b0cce1c821f3c93500d629e449443b78e821cf466340a5894602921c3c36f09b10d962d9840b24d620c4803845b20450cde63f845b13010c6e33a8a22854b439c743427da646029a126c0592565089e2ec86b1014d088661585d4843f011490e83ba840b3c1c7d584531d0507fe0e48fd50881069e0718e9c834b2694035415da2fe1f3ca2f8dc682530ff4094875f02520f9c03e9099006649a415c83fd2036029a094c129213104e629e81fe824f3cb479384851e4503c60788b688243099412d85f304a1042e0b5831a81b703ac29240b18232442c8e1408599b633546228c1704d2334a037c85904c901b602c838702e21334037806d010a0574840815f219a0c343508277194e17c42f9901d01b5021603684cd00de02140b18eed00de1334042812102c50216266810b00da01bc0e68085188e05c402c814d225e32849e380b1066e09446938b5a816313340378085029a32840588365278e01b402c826504421202058c14d00b233cc0589052821701b4266932310650216036806f099a05c41c380590d5a058c042914521090216036806f099a1ab40af8163188e07342ac8171070e0164085836d106e1c4c32e86d30d3245a480e85f3044d01b6266806d171652fc266806f188e01b435e90ad02be07340428163024e464c13b412780b202c601580b1267d02160b8946b11c901b6266817100da05348408127010a1adc19b833304860a7a042c12700de01b40a6908102e20e1c34e86a9027206ac042833720f20482042c085049904e6036805902e20e1c8a24127899a0c34093854b0a82189c9df874f04ed049e037806d00b21334623830b07920a02036c30b099a01bc623812700da0db2093c4cd00de057409c813b23220c341858c4702e2049c15281a5066e1cb4389820120c1069609081270d520c3412d82450c2d049e186805904ca13349414121861a09da037c121024e01bc1868149040a4202037c127024213340b8838700b2069c00c855f093a01bc4438671231a349c35f406f870e05c42af901b034a13340908127034e01f47e885bb00b2034c00c849d043e2ffc094827d076e32845d1806e876f1c7c99086270c56349c35d427d8d7a42b4853871e843f0e1c0b884cd0242049c0d381a50102021460480a6834f222c6d041a5825204842668171034e2164345866b04fa24440d281a7024e04a40908171070e035410f83b71b41244602c826084fb05c413e832e8d17049c09084cd02e20e1c02c88871fae485c7e680d501a61a2c8c690ad20a519ae3a7891106663f6c3354911974642b2487c70704c92396085833691833e5c7d684891d0922d680e83aa84070c3402c8887220635d40268d7b0406189c1e4828281a3034474248819da6415a437c17708f9174e2da90350ba51fa63d887e925cd212e153904a867b0cf49a048479c123cfa422c6e30cf1210684f855d21ca1eca415cc8f04bd20a630d92d6904f1d0c17b93668feb) (ReplayFast.packedGroup 6 0xc0c381df0c3a02940648409050e145c70d84271da60c6228bc003030213d42588187057602ac2a984090566145c04184250e123e2430283db198a008c4384517800603e4143856f0ac60e8428b8fe91d6d15be2d9889d084e3ada2b1c1df0b15032615d80ab0aa610240248dfd1bee38046ff8daf1b7a109430286e31fd237d46f985170b6615ac06440a58c3a077c0018187057602ac2a98409009202946fe8df71c0237fc6d784250c0a1b8c2b68df5074216cc064c88f114e173a052c61d000603e40c382bb0156154c0c082a105720a1c0138043014a3e347d28fa901a20f6c212856d04123e0411b83a101024fac94480dd26c102960018187057602ac2a981810812012415982a105720a1c37185631f46392c2128f7f074216cc4188ee501024fac82380c90a7a14fc2a0870b04520c4452a82050bbe23e43ef856f1f3a230c7b89025014a3e522b1c6e30c3a03e40ef8187081215b41048563075e3e242128f77074216cc2c5cdd5068a40ca2b1c6e30c0a49b444d889f0a6f1f7c4558453068a14b2258c2bb0156154c024800305660a84a0e8f3f1bca3bdc7a48f4b1e8e38cc013860509623ab46e683df1d3a0fac06e889b27d61f7c7688a77042a114a258c0ab05663d1c79f8f490c0a0aec7a582a11dee187400180f9009237940138e33283a154c2048287042e3ceca4984b11fd20fdc06e8870842f18140ef839f008a15ac2138ed10b6a174c3d88dd5042e003a27ac2bb0156154c204804900060acc1508287011e00a40c183af283a379477b8f491e963d1c07181df01f2187430281a71d5a12c479d856b084e415c768839f0ba512c67ef9493059210c46bf44af8932128c1dd8f72894f114c18880f685ff1e7408b41cb83be16fc30e8005004e19147008df51bfe22cc57585b31b9214ec2b684271b7902ae87380ab0aba15dc2d482ff0612072c01190491dda10ac85f8fdf04b604845539400882b187488f440f9f5a393c70182330de1072e05585771ba102ae2ae904721ce157415982a10396105418591cd247e16a4a118755085e10ac1fe8507263202ac36c43198632387a1f1c63703063ecc7a5432f8aae3d22055c0ab065d072e0e5808b0855072e0e4855d0396152c50787670889072e217842b09be072c0e4855d1a8a283c7ac930b0a8a1ac42d443d19ee63b644228e3e875f390c0c18f3e82db05b427088131fa905d60c1802901f2187418990770239053657586b71f0102c67818fa11ef61adc770404b8d0a02c2024c1590096012401781e70a7e439c17e90ff00060acc15082bb00b20c1c0a683fd04ee3bbc1e883af02ea443c328822914aa420447889b71e1d05d613b825b0be604848d888f509ea05d450c8ea719fe123c65143af860e0ebc13b43d180b200bc8739323288e0f2a025d0e726460acc15d82b915ea012c1858f431e8e3d2c3428b8686bf172c2e28913111d012e15d82a105664c8c87383fd009200bc02c830b029a3bbc0258f4920ae38cc7a18f471e960ec4a0992188097511c1e84049805e079c29f82fd21fe012c0798307009107be106848f03de3e7a106cee9045e3eb20f7c22f1dc10126039901d0792012494e84af0241012e15d82a1056600bc17e90ff21ce079c29f840906be0f8c17e805d05c601cc53b8903165a006400d804b00b20c1c4a28b4b061607645b48743072e204440a880f0f8220b4464820d042215b40f781f90b262c2c2f991b1094e08a40358a5511e22d945b58dcb09ee3fcc66e917324823d221f1c02f21ce4c8c02c944702b20f2a1afc2b30542439c20a8023005e511c1af43af804600bc0f3853f05fa43fc15982bb00e60c1c02483fd270604849f188f129210d7e21580ab110108861838dca836349847658eee835f164c4c841899d0639ec1ed8db68007439c00182b91d0903de9729046800f0b2487e40038572000c0d790e71c21000e873800305760ae4152872f0dc603dc0c48e831cf61064302852d116205646db83db000d062615c81890572000c37783e305760a9439780f705660a84143835f015742fc4d18a5525fd000e15c800321ce02ac9918e828313106473d40ab85720aec159872f054a1b8c0d790e7081e39fc1508e6703120f8c07b82870cea230c4638fff10aa22ac85b8e5f0b820234055852d08124c7493d8e7d11e62992055c2b90c0a39ea001c2b90006439c6db400383120f8c0d782bb05720a9439786e301ee155c1508287075e439c73f8e7b01c610641ec835f011a000c3228f91000e088442981b0800f038c01287790f0a019400390368007106446188cb118e1e0c45580030156175c2989288881f06cc384848b1d22297a1d8d27b14aa42fa1d7c2b90542103a0c4c3e3035e0aec15c82a50e5e1b8c07b8557054214dc30e8e0f1376175c45787831cce00f42b183af076236d47358e690312028a207d0e71ccd0f8e15c82bb054a1cbc37181af21ce03dc2ab8e111cf239ec7fa80ed086622bc73b8783241e0f8c6db435f9cce0c6472f41afa46a41240d7803505760ae4152872f0dc603dc2ab82a1050e1ee4207868b1cce077c30e84b101024c9c82380bb004614fc0c092ef06220db41af8a8712162e6440285c30b1512c630e86e30aae0a1c73c8e5f113a0c4c21187d1114e230c25894a6881f1ee420782bb05720a9439786e301ee)) (q (ReplayFast.packedGroup 6 0xc4c05540eb806a001415982a1208e4c9c07b83310a7e49841998fcf1f261cb407541cb8dc6155c02380050092000c15982a1050e37f42488aeb1b9241243af81ca866300d47f54309800a012415d830925d2380a184c2b9057601240028331008e000c14385570dc608841844331a5d227f2184c6e30aae0aec02482a10c3e011c001828715d6191446187df08a60c4418490e71b5d0c2602480f7246a3722110c029030616fa023c00500920a84110800525d2000c0138331008e0a8415d8711000a0acc77b90490612060c712433d89ae49ea198c2a1008e00149028f0886131b8c2ab8e251aca08cc2db80a11d920ec477e404785420aec002800305660c24384833125d21c447828ef71dfe1244372804686130a84002830906634ba4784430985420aec38882b3000a4ba477b86e31dfe3c1c302804903320c242058efd1aca1d7c0418035208e3b2429f822f209a02ec2888b6a8613327464c82cfa7d2130a110d2e91ba500f601e8005200508166c0801d08c507f62478119804e1b4a064c2c91fbd02ae9288452814308cc2d9807920f619cc05040a5a1ce0aec7d6404185760124052400580920aec0028041014b439c70140418576001402090e71f1d010602080ab000a0aec8738faa8083439c15d82b30156010400283db019202947a58fad0dce3e9c28a822081934fa40fe84c321ce28fc3028fac814b0f6c00282b30576439c7a58b6b15b6083410484271d81001687382b3040a029400283091e7e181408c80c90dc20b3a025c555091e012a167c5151e89046605582b30092507479f8041147e12c401180e3123d032610282b3014a02ac024941d05423bdc0018005004e155402082870b7e12441678f44814b000c0028027061208142aa804108120a8414386e30192029477f81df0c3a16fc2488f89084a3ddc1d085b31062138c2538edc814b032418486e3000a08142aa80410812000c15082870c0a0cc4052852d0b9e08bc2d78ec9259e109c11d83df1d410296143800300820814184800501920cc430283db0dc6155420482a111521d8408c8f05067a10941888efd0f923b2421380a4823322bc84e849102310cf6457909d114e1d741508003000a01041028287061203241988f05084a3bf48e08efb02320a84143800300820814184800501920cc478280270aaa1b8c9528f0107b6123c78185131a860c1c7508c6504120cf2198c6050dc6009c2aa80f90b7e124408b86e30f261e5c3ef88ab08a60c4418984090b9e16bc2d992ef1db6109477140c986121b8c0018005040a0104150842f0192390c1ed82ce819310ac0138555050e1b8c20482330b6e032477f8edd01f20cc496e87e68663114c18890be819318148eb80a2800b0c2410285550082012400182b305420a1c8738de51bee374c3718605000a0cc445387df08a60c441898dc92666012410285550612439c1598de50dc637dc30282870542000c02080050662229c2758dd30c3a077c0478425019237d42b683a125950cc6204852d0b9e08cc2d98daf084a37d2002cdd30c3a03e43718409085e10a46fe8083092223842df8aeb1186231c0028dc91156535c9444309a1ce000c1508f0901f201247008027040a3e341ed82b31e920cc40208287061204743c987df08a60d1c5b04309809238041028f8d07b60cc41598f490dca1b6c020863908c229041848dca88c314547d24331840a1554020804900060a8415d828721ce3e347008f0907b6009c2df84911f8a0b3e2898515148508160558dc50156012410290e71bfd08162ab80ab0082000c15982a1050e009c8738f471e0e1b8c07c861d040a190496e88ca840b0b3c87380ab05c60a1c15c82bb0542000c20480411ade123c1598f471f16081472585571e0e1b8c2488fa3084a3dfc4188ee50b660e8430e80f903be12247ca802708c20cc433386630fd111862128f7f0b663c1c07c84090b9e4b744574331806a3e2c6be8d6f05660a8417186030c0e4f4c468889303ce1b0c29f854125de3f0419942059e0e18743718d7d0aae08cc051877b0f021e143ef88b3116208148d4864120f614b418a86670e821a542d892aa859f000c0138557008202ac15982a1050e0b3c2df86e30633439c7a342cfa1ce3c1a11bc23301450106873804081bb1b8c30e8645118614dc463406981f2487a020c18101561024024800305660a8415d855309ea12c40c380411dae3e9c7c78fab1f5a380c72784250c0a009c7c180691d8235247f490c9194a50b421393fd06621cd2034c60503023bcc2b6820901ba49b49f5889b113e3ba47ff88ab1b710106001818109ea12c40c382bb0156154c2048049054201040cc8f051c4a3bfc7838dd31e12109430286e31dfa16cc2e788a7115e22a43ae900710a21d848e08efb00d210c4a4980a59d4208241f540699aba118476480dd27d50106001818109ea12c40c382bb01560a8415c80a500823e947d480d11d7e10947f48f730ad6109c11b404189ea060425880a50006061c15d80ab0aa6102437180411f46392c75e84251efe20c42138ee48083060427a84b10dc6000c0c381df0c3a029406480271ae20aec055855308120a1c17183190a6214d42b4856709c646a42298381068a0c5483d88af115a1ddc45986410d0616342c7889500d21fc402082ce8633060427a84b10dc6) (ReplayFast.packedGroup 6 0x4f440a6401d808e00fc30e80010006010401380f903be001415d8287007a154c00e8e4d03063ea40d4809d02ea047477387930eba072c7b9839f008a15ac93a9245111e10c41f485d51f01072e0018001030601040138287008e03e408e87950ee600fc20a82c91fbe3e3475f80e300860824033409d803a0a1c0018005008e0104000803f007a0aec7d480691f3e39340c1802701f2077c15c92d31182072c0f88f730232128c7c083a11f1a2b1420680e31d7e0274021876283e30a1c72692d31182072c0c1802701f2077c1cf8045103e1d920e5d10900f20cf47c041a9803a010401e8fa907b63e3200ec2bb007a154c023803f00020104002800305720a1c00e80a51c8e01a472540a58dc6060c11982210cf20284247848b11e63dec19e8ee0803b000401f86e3057600f42a98047000a000c15c8287003a392c0c18233044219e405090f91a423b9419e8f7e803b000401f86e3057600f42a980470082001400182b3050e029400e8e1f161e0c4c2da84230156229ca538605075d0076371802701f2060c119923d044219e42488edf1dc6007476d80a18826028200ec61d03be135c08c83d1035212646c08477003a152c20241a98ad60e7c10f83bb00ea207473184048233128c10240a5857600f42a981190149069e45394a682330a1c001803f000208cc3718047030602ac188861d0082009c07c81df000a0acc15083b1084e47fc11d8119008615b4104930311fe1ed40ed889100ea42ba08ccd2501423ada052c001007e0aec01e8553008e1874001804103be001415c8287014a124431b8e49067a39041d085b302321ec42ef876f0622010421391ff266e386a08cc56b0ada38fc37f8e1a814b1b8c08c403f800a0aec052803e82370c1c50c40eb845e08cc71140a5857600f40528001000601040138047000a0acc150828701d5029602c80a5000a00d41fe80b700fe01f493b40c9925e008c55d40a5800a0aec05292e91f4102960528001000601040138047000a0acc15082bb050e03241ee92e902363eaa064c003008202940008047000a0acc15082bb01924ba4013828702374124075c0f91c9e060c11981170f261e5c7ff877f216e3ba41d88f8319fe4832064c2bb014a00f47d580010092000c1438f8f0c0a03247278183081d03260008005057603241068059264d032685a8b668097060c051403fa5d23eb2000c2b30576000401e8f4a80030124159803d00023d6c00082b3007a0ecc0e58f3e80030a1c1598003008e0104025803d0c3a009c07c82bb057200fc0648f4701d61bbc57a911f023a1e543b98db3000103ae1598003000a011c020804b007a06a479d80eb007e009c07c82a1076201141cf808f20ae3b4414d877b01463cfa075c2870566000c0238041009600f40d4803f004e03e479e82ff107249ac0758f3b08663cfa075c03d05660a1c00180470082012c19781a91e7a03e401f802703be0e8403c82ff107249ac30e85b30f62179c46680c91e8e35a415d82b907661bbc57a8f430c8a470c88f92450dba1a0424e80430ae1032601f82870566000c00280470082012c01e832f0352023c30e802701f201a47a188471e7e18140d38ead042e03ac79d8f4517f20fac11d84891e5e3d0476884a3067a2b1201fc2b3009600f40478847056600f4001804b011e00fc1d740018592000201fc2870566000c0238041009600f40648f47004e03e415d82b901c60c2457a8f43023623dc3ca82c90ee60006000806503e200fca458eac8613012c02080e30566000c0028047007a03247a3802701f2077c3778f3b073e011403287710eea1d6c14d884d00f23b4422f8fb11e790326159803d050e000c023804100960cbc0d4861d004e03e479f80e30c0a289c2338ead1092085c3ef8f3b019246a20d4c03d05663d22025c2b3009638ec91a82b31e92012e159804b000a4ba41ec40eb8aae009c24886e10da5012e00292e9009606042ab80470c3a01040028003056638cc7a3803501d645041598005035216d4719803507fa000c0208027008e03e40ef8f3d06123ab42c182d3277506a671983311da103ae2ab861d004e03e40ef8e331e8e03ac19885b51da103ae7198f3b006a0e7c022856b0f5e1da403a80ba8097155c023861d0006010401380f903be001402482b3050e03ac2da840b25d238cc7a38f3f283a012c3028f43035204741f5879324163cea0d4d2e90b6a155c30e802701f2077c24884891e8a3d0420e8f3d03520c2475682171e65107604184d708c6100479d8431008a15ac7de43eb80060104013804701f201241598287223e047416487951fbe1d847568dcd07d5102e00292e905660f668248e3286130e8403d841c81d7000c0208027008e03e414380eb023a1e4c3ef8453062200f41598e3301ee3b42075c00500060acc248848f09124ba47a28f4307fa38cc7688f41208e4c9c198853f0a8203aa0e5c041000a0acc1ec83db25d23d0c79d86ef1e8d03ae7c986ac80830124020800525d23802020c00525d201241598de5008e00140248003050e0c2402085570dc603ac9748daf030608cc1108679092237246fe833d21b202846fa40eb80060104023800500920acc0758181030e4ba46fe83311b921c8435b87eb1be903ae02086e30612011c024800305660a1c91a83fd039603ac6e4872107bf))) (q (q (ReplayFast.packedGroup 6 0x61437c8fa4801b452472680252212001c0018fa90002010c2b682091ff60a7c53788ff1d0a08ec08981da800f001c7fd8e84800f4dcc0038f092292393401480031f520004700800d03ca078c29f85412746004c00a822905220c4403484531f3e1f9c84e882320323e5c25790d0801b38048a49109000e3c2407c91491c9a00a41fe80031f52000494a853d27460a7c148861d0476003475f926505aa09d416982490592447c96981a10df24552006c0430ada082448081da800f4524726802900063ea4000937303ca078c700853f0a822cec23493a30026005477391091d7e0a0414181dd008615b410482c9062207d43dd87b711121f2c14f823b0f9e087429c90b90ed2100c20380fb0812133c7cb84d71f4a4b4c28140059f2e23041d180fb2489000e8088001800a007490280010006001c00e82b920920342001c007003a00fc0018041004e011c07c8287001a00f47b986ef1f3e123c47388f7251e1e54164814d0ee63f7c7268ebf008601247c680e300c9003600292e9003a41240208045073e0034003803f0002000c013804701f2077c00282b305423934007875b0eca1dec3f28453068e3e34071809a801f3934884807907623e02006c00525d20124003801d007e00040018041004e011c07c81df000a0acc15082b9050e41240688e4d001a0ec42138f811d7e0e8403c8043248a003c24788251f3e1bbc7b992a71f19012600292e9000e007402080491f1a40ac1e786ef1ee500367738313015608b48248b0e800f00f40238001000600fc05188c30fbe114c18a91a9118e22ac4658783213a0a1c00e855d000e180400680410aae1b8c0fe80270232187407c81df000a0acc15082e300ea01ec35a85a50aca412404e835f00960ebc08b404b81da012c1d88e40813b387c76e8183046d01ee1438003008e000401f801d0082155c37181fd000a027203ac6010b0e19fc3a085a51ae215dc03d85dd074601d2051c287008e000401f801d000e18042ab86e30c3a190433f85aa813b0aec15c9049014501ee1c08667268501d61cf83a100f63b62006c6e30aae187411783130b6a114c21187e311861f2c320821b0cfe00342d285650bbd001e01f8001008e0a1c003822f0b6a108c0d34007807a0a1c0018047008200fc2ab80010dc607f40138119003a161c30e80f9000a0aec15c82e300ea412405186ef000e060c119923d014202ac1bf831500f6011408b87930f2e42743ae87df100e22ac46591a906c2174432087430a6216c433393430a3e14841de407b9ede3d9c19e8f6a800f007414382b90576000c0028047000200fc02085570dc607f482480a30dde0ff4013811901f2392471f809d030216fc31b807b1c8216cc08b85570c3a077c3c987df0e9e46a40038e1a8147155c0528e46813b00748248001007e011c0018041000a0acc15082bb05721bbc3718557004e0a1c04e85bf01ba1034246822a813b0ff4371848901460cf404e840d0a36295408d40a387c60d047c28233014610648eb409da7d2148c28482ad023e042203ac3fd050e000c0238041004e000401f81190aae001415982bb05723b8c03a8e1f247a02840528edf1db6135c03d851b0a464fa432b866080f7001415982b9145a05b493b4075a0920076023803f0c3a00040018041004e0014143801d00ea155c371807b0232027405d80b10b7e19140c088c306621f7c42a8ee308a60d14066879b0b5e22748268083263a133c0e08ede819b181476e40bb8dc6155c30e822f062616d422984230fc6229c46187cb0ba2190410d8589001a177a058c0b10302007400286a881630334001803f091202c403d82870082011c000807507fa009c08c801d006a001406d8edf1dc603d493080b9017601f4823854101de3b2a07ac0cd00f6000c01f84891dbe0ff400e8035000a03d40e681b081eb007405883fd006a1ab42a081e681b71b8c11783de819b000c01f8489016201ec0208075013a0ff400e800505660a8415c8331264e03dc823802302e20db48ee8d410a7a0bc41b480cd04123eec35682d31d7502c603d82870006010401f8047000201d4371809d07fa01a40138119003a001415982a105760ae47cd80f511e602c40c0819f023a4c9c07b8fcf1a824cb4066872d01b5047677081ef07bd02c619887eb03de02c207ac6e30aae2bac2df8ee103020cc204ec2870006011c0208027000200fc03a811900f61b8c2ab809d01ea23e47ce41198dc6155c24881870b7d03d603d8001007e01d400e8035008e001400183fd1f46027422987df118640947ca9047036215040e680ee813b01ec00e8001008e0c4418980f71dc901ee91a801c80eb007491a82bb0aa60074023803f0c3a01040ef800500060ae41438fa900d23e7c0a684530fce1f9404e92d3118201d403d808302324c747b985af0ad60e7c29d407b80060104013804701f2077c7c083a10ed2010c0228ebf0dfe3dca03ac2b90576230401f800325a6011c0a684530fce208c143804100d23e7c002800d00ea03d40cf807b1ee615ac93a85df0b5e0fa490a8f8080f7001415982a10232128c7c0862100f60ccc08e409d800600fc023801d029a114c3ef82bb0aa600040208005050e02720a6c001008e0c44189811d81ee3b9a04ec0350c3a009c07c8793118604743228181030e0d741988fa51dce) (ReplayFast.packedGroup 6 0x5a48c2871d23922c5440a880f01222d8441688c908a201ec8b9403b8d8a027401d89b112ae26ac4a589810e7619940eb91850e3a472440a880d046220b482f889322e608f42ed83e51342029430b40bb98b6114463940b19362262c4d5893713023a7c33285970a9102ae2f880a58cba31d204dc07500ce01641d289231472114402f825a80eb019c8e5850709d642d426484b90eaa50948dd83a500b2095404d8a5d1246280452f8a57147229644eb806b0e761144332859714a2389c50a8301027a47bc19c807507ca0fdc77880a510fa220c46a88030d1a28248d98e3714410296a128bfb144246cc420409b80ce09548e5850709d650948dd8059013632cc5d4898b196232b45b081d50e7605a41ae8093290a03f43cf93af0ff246cc8898c388137019c12a91cb0a0e13ac85a84c909721d54a1291bb074a016404d89b11366255c4d589ad126e252c39d86650b2e0d747138973027a47bc05288d10d1a4a648d9897b0fb608544d0810b07ca01d2052c9b3135a1b141c1803b10f2224c8b985eb07ca01d44d0409b80ce472c28384eb216a13248dd83a50076075422880490706030c04d8d0b1a222bcc5c4816900c2024c32f87870f121db43d081370322308c19c91ee8137030c85a84c90972509404d8d051a1e2bb45c186650e7601842cb865f0f161e1c46a87f90d1a444c31d8c4923662fb204dc0c308a207548e584eb02d2026c5bb8ae9290a024c030918081371b140b480c30706075412a91cb09d642d426484b90eaa509401d806917022e1c483890514fa199439d80610b2e389c598813d23de0ce403a83e522e621f443f888310f220b446a878d0f4e1ea447188970d1a1a54072818f02663f842f285e90c6a02446c2853a80eb0ff443b8c751a9207446088caa80d317c40b494850f3e21e48b583e510ee31d4029865d0635019e8dd83a500b2019c0348075210e13ac28380a50136116c2288d151a1a33b40b4870b07ca1fcc5c2409b80b20e9403a80a5210e141c03491bb1966026c6574075874a016403a80a59d3228e203ac069237601d468a845b1965028e0b48b15171101d603a80a3230a31fa051c06900ea46140518fdd16a1028e03a80690146116c0528aa1230a31f203ac06900ce102403a80a308b602945508cac814b01641e640a380d234345508ced08a232ba03ac80f1192205441687a5101a509402c803b02d21b1427b916b144a52141f2870b0b421cec03a891518fe33b41be83551a9e10d45f288930cc6490203ac05908b60f32034c3fd00b201d44d691bb136650944d8873b135e0e944918067131634cc2c8904f0e160f948b9887d1106235440b80690eb22fac65589ab23664a648c7406980b226cc034892280eb01644d78aa11a660f32034c05900e9019e02c8067135e01a4218844f079902761be83831749019e8dd83a500b2019c6598a39195e0f34550809b995a3f745b04067a84a46ec1d2805908b6114474c8bb319da3454689838315421cec686816909ee019c04e88830f4e026a04ec3fd284a344c5f58d070cca1d6468a8d0d09ee1b140b4873b007645ac1f2809d11da225c2ed843f195646cc5f7835b2179027668a8d0d09ee05a43d2809ba90a2e12033c4f70d8a05a40ea8451066e019c1aa871d238e2c5440a880f012220b4464916b00f73f841b24069a3760e9402c8923134226cc5508f4d135a05a43628069135613245f5813f131614ac0338725102a12cc41684d280d301644d789570bc60e0c8dd89b3284a26c439d83a5124600ec33288951132224c46a87fb101a01a44c54075a30a2602034c05912ae26bc4d9942513622d5494c8067236625ec889894a80cf461419b404980b2017c024895680bf095485a84c9097250941d2805900be29446748ae9193e33bc63989a103aa1994032c597104d017e3aa9425209e41bc025c57723c501268e5850709d646ec1d28a01176e2eb45d88ba9151a05a42f88061162252143cf87a310f21e348b590f30cbd011e71583991c69010e64685288083276c0498a82807f07e4067809311a606bc23f403d9bba153403540278f4e2192012c001213100763a28de6801f0aa49b140078002427a002c025000a05c40038ffb000242640d54005801e3b9c0038f4900024264726822d001e3b9c0038f4905c600040018ffb004a00f401f8f092062009c02083171f5a3e5c30d8e8501f623040c081dd1f5201dc014927d000a1e4c3cb909d1fda21543bf88cb08de026c90480c11f3e0564700805f01c200740e28a92808323045de403f807a003c77380071e920004189909928522c6a012cffb001e3b9c0038f4900020092013c001004d00f67fd8e85000e3d24000828d1f923c24013d2df002a4a7a012d0991c9a0344386401d85920b44065400f800242640038f4900063ea40068e01084e3fec0f281e3233a3afc068853f00263f241048229222a2722006c0012095001e00393731c020ff40018fa900023fec0f281e31eae3a1429f93a31676004c11d935504523c24188829108a601a43f08f9f0f6a4aec75f824b24ed001e00393731c01001e8a48e4d000e000c7d4805d004a00340499295258e003c14f853d00223afc11d87cf0086082495d87bb0eee019c1e28de8801b003475f800fa2923934003818107fa00047fd9155053e4994742824905aa)) (q (ReplayFast.packedGroup 6 0x1d4c5d480a726461af435f91d50cde0f2a074c02b27b1017e79292d9014d012602c895700be2edc8ab8a0103aa01242648baf0972011c5d680c5175211445da91bb175602540748a8d0f1601842cb8fae80bf01242648baf09722ea402c8957008e2eb42288bb500be2eac5468b1100c2165c04b914b105e039a032c1d900c9017e5da873b00b2255c0238bad018a2ea42288409074a280410e8ba519020d543eb8bb30eaa03b4294919b176213ac02f421d874a280402484c9175e01644ab8047175a03145d48451176a1d645a98bb301da14a45888bb109d6024c1ae81691fc501265da80471752016483990b5174a08ac10e4047808e12e485a805904c6011c25c9072808f08bc5d98047009208f45d28237162108f65d48bb500b2255c8398a8d02b22c440308597047a2eac8f991bb14020d745db423d88ae000c7034049808e01245d2907302b22ea45da8a8d0b2e01644ab80610732000c6f74049808e0b8c1178bb317522ed402c895703b21d0c1c9881111aa0b8c85a84c9175e19940248694846f0d4c1a88236808f2ed45d48431045e2ecc023825a846f2edc8ab8a008093165c546404780b2255c8439089151a13ac19c8b1100c2165c0248b9d05ea08443df87c3119223649af8bb72376455c05c8bab1bba115c02340499622421c27590890eaa01644ab947106e20d8c5008bb717420754049873b09aa17340248baa845f0164814422b85ee2a32042c08517c1089e39e911082db05340b6422197de4b04689421f8c763ce210ecba517662eb46988956843710240ac821b173e50842048b9f043614bc10384b6843740b403fc07d00fe05d210bd30b04a1005e1fe8016841b0ff4404420587fa1ba2101c3fd0fe907f61fe864883eb0ff42fe41f187fa1a220f7c3fd0d4507761fe850483b70ff47f3408987fa0222077c3fd01dd074e1fe8eae83a30ff478641cd87fa445a0e5c3fd1ddd07161fe89ce824b0ff409241c187fa394a0d8c3fd0c5106be1fe833a83470ff40d141ab87fa4a320d4c3fd0b79069e1fe8d7883430ff41ca418f87fa1be20c3c3fd273d05d61fe915082db0ff49a7414d87fa3f320a0c3fd0281002e1fe800a82870ff42cc413587fa15ea099c3fd1a95047e1fe9194823b0ff493b411b87fa4fea08cc3fd2805045e1fe946482270ff48a1410b87fa3ff2084c3fd2631040e1fe90cc81f70ff480740f787fa1cda07ac3fd03a503b63aa80eb8a0e14a2072c98b16c2024c51c40e1809e4b5206ed23f0a85036e02c93ea81a34afc15f9434817b29fc5418a7b16a62a12058c63d054901be5b38093147d01b602c806d1a5a3832036c0591a5a0ff402c8bb900da193432385f70e6501b669d806e80a301b418286710162383432691030c4e221c5dc84cb22fe050c028885904b501b605e910300da21cc94f80152175033e42c8276817b014442c83050ce2016448780b190e64042036c0b100a22164182867100b2243c443805110b219c402c90e900d902c6881827b10e6520a036cca704c90146439888700a21d4c03680bd293e223405882491f7e35d47f88c54817b1d4c09e8887220618bc195824701c102c61fe8753110e0c14a4f888d04923efc379812480db0ff40288753027a221c8818305063e4e540e9888d04e90146058813d110e440c182867100a201b413d93951a8e4da405e90e901b902f62be87010c9a36941f885f7017a10b2028c3fd10e604f44439103060a01641bb83750e8e146406781c900a2034439680db25fa0f2491940d187fa1d1c338949f111a093c38182e90bea2f7415840cf87fa1d1c618832b279502c61fe8873027a221c88183050162189c9b180cf0d4e034490b824701c24e5409240e1a2064abc10140d1a206189c439805901ca1aac182867100b201b46a38e1504c9033e43983050ce2033c5dc830301a1033e1fe8873220602c4313936300b21a9407080cf2086040c80e888a81c3440c058862710e6016407080e586ee0dd414192af0e0217fa070c67101621a9444385792206189c02c85590a9e40fc13240b190e60c1433880dd016248ac35d874701a1037643983050ce21e448cc80d19a8e01b41bb40b1910e21cc09e9103060a19c402c86af01a2040c06d80b10492097a06dc3fd277a42ca068c6af10e6033e4438579027a440c1828d7b04ea0924195949e819b29b455440cb81821c4414c8ec281830a3414782a481770ff411340b187fa184c48e40a584ce18cc03d40a380b225fa04ec3fd1dd5026e22d844f132d02461fe86d480f700041634079a09e096a03ac5f1209e3872034c059136d019e0758ef5045a396a02fd185101e232440a882d0f4a203439f81d706fa14748e386c519be45cc5128d4f1fc200a41d08079205e186c07d87ef114e401c42a926b08de031459c849b026a224c3ad85eb121900ee02c91bb284a019c8e584eb0a0e01d404d803b1906345c4d98d110e86028a01dc09b00ea019c8e5850709d642d426484b9284a46ec1d280590076017c75980b10862114405d807b195900ee04d807500ce472c28384eb216a132425c8059284a00ec4d68bb11a0a31f46568d0f0186199439f918510222054435878f17062c5432f81bd079e128201dc09b00ea019c8e584eb216a13243aa942523760e9402c8eb3007601ec05d806916a101ee39f81d50d8a) (q (ReplayFast.packedGroup 6 0x11544e142759e224ca2125c92d12da092a134d38108a22dea0d1c1a30401093e26590d0849724ec4c182eb12e908de215840d00c908be8738e708457096c3fe882a833f1a740cf86470c9a17da0f6c0110032430c6eb41ad907a06b2032c22f049e08ac4e98237149219940118921146a019451580610b2e07b4523824b2012281c12bc63d0f8e1a4a125c22f148e093c11589d3046e29243328023124228d4030859703da293c3e3801e845708dc524822b049d08be11b8a49049e08ac127867f13a6346c52581ed046e292433293d311ba205c125822f1455092e0f68d5904d108ae25e8a4683db08ac50981ed1496092c12b8a2a8457093c17789d283db092c51582e3049e07b464790eb13a60bd41538a0683db08dc0f6824b14561d5c1278a490cca274c12a82f513fe281c8048cf5149e287c39d86c70fba29148e5822b0a35092e125824e846f3094127822f046d09a602c892080eb45fc03a40d78886035c26342639eca2a92130c26714a9095ea128a4d0c0208be12b8a351496164433f8261146a292c2c8805912420c0450989d30cce01843e38591045e4f4a130c059124228d4525845b0b563cc212bca351496164402c892108b60b8c844833913a601ac17782f51426281c67a9009143e293c363860b116e23243758639148d08de11b8a2a849f50945264237899242d411b824b85ee274a11bca4b00b2248451a845b0c1208be2608a46815b059c056422b9a92137426f812482bb1c2c0ae808d03ba42fc191845c82bf2234169410580b204fc82d90a902be013c80e8104840b00646ce42039f520f7470040b5806602d20ffcf8f1eea0f3c70141d39dd23b7c2448e5e82d700ac0b541cb888e097a0e3c2ab2339070631382ab0cb506be02c90c6829305240a3814b014d02b605687ac835b02b43d5419f8dfa1bdc07b419b84ae066c02882e714ea0b94538419d829a08020cdca6f163a095c17580511631027609e809c82df0e6442c416b80fe02da085c0471fe1042608485a8816b02d40a48118815b439c6b84085810e0812041c3c7087a042a029d0a104ed011e02390cf047a13241d28059010a020c11e816f074a053c02c8053047a05bc0ac83a5173e021402390cf099213348ab8059033a066c32c819f0a0202b49d390872326422464b8c991926325464e8b5d186a45dc275833908d60edc0b5916c833f0e9411e816f173e067425b9157099a066c32c8159008e433c264819f035a418c0ba9421098a425434393ad0d2e152c6948d2308ee11ac73e41ad874a35440b7419f874a08f40b78b9f033a12dc04284cd01fd067611e8085074d05be042823d099a16ac0b740838a1605cc8ae93c1210e1c8c8be84e50106490c13090d1209e30ca0b7c23d22ae13340b786590337092c042827682df0e948ab823d099a011c04292e902a201648bc816f049609920b7d3af1f5905469749300815b19648988501274d021604290dd047a133498a8755010a455c8e6923f015a05440a790810db204248f14151847a13348e683a5240a01640b7812100c6054408e908127c505be11e84cd01df157487740ada19e4c8c00191b6810b1d5498a8047047a13341d280850be231d48378445239a4252042c755286e412c11e90cf04aa1d54a1b9157099a132498a91cb015a03bc0b780850c260e949e48659008e01640c38151053e080c516811b25d24c047f74187a5d2018a0b7c5ef0cee066c59540ef84aa185c8e6923f0db203dc8f2867d1aea3efc04240ada19e08f41d280591a3a464c0a88202810b01646ba88b50159011e11e84c922ae011c285852301de02140d781870bf248b411e83a50992011c29191570a1645fc07781179b9e1cca042c23d008e13248bf850b074a455c29180ef1b9e433c2668059039205c40e0804f010a4bc40e9843b0a7e35d49299230810b433c0e3823d008e148c26491570a1605c40e0804f02b60b8c1d28011200645fc0778dcf033e07240e884cd10ee10344888d751a9a50dc9bc84750dbe0212077c22f0782045c0b8908e808f08f426483a501de011c88e8c4f20060eb40e4816f02e6004429f8405088103be867823d09920e9402c80ef029e013c90892930a8a07fc0d680538056072a023d1cb210e433c11e84c9099a455c1d282e3008e06cc0d693c111be072408d823724be121a023c23d02a20b8c29487270e4a1ce48e59087099245fc86784cd22ae0e9402c808f04c6006c0a1805302e205cc0ce811b04d2110c6e78fd50a96492c13f8c51090e01ec1159313008e08dc061824f08ae11646574269847a098c02984c9028606740a885290e4a421c8bf90cf099a455c1e085470caa09fc03d830e84c708f426483a507860f1c2a281ff047a13241e181512396421c02c907101e908de26484cd00b208dc4508c9281df14a439190cf047a13241d2815b236e438c09d9365261a4c442a28547088203bc272904c849f0764a2c424b8eb250da124c02b033e044a11ec059216a355a11bccd31926319c66c8cd7133212fc304422b84562f1a117c143078508ae6418c7b18fa30bc1348c04843b319c62b84bb18d10126024805912ae0874171830d06162e945ce81d904560e3c1a58b10845708ac5d4805912ae087454682e3045e42d45d9422f90221f040308595042108ae2668048843b0124266804904b6) (ReplayFast.packedGroup 6 0x203c46480a503560b8c176817a83572d5c14d81a3008e01ac5cc9185101e232402c894f03aa13f40bc86390dda1c5492784c116cd068e26494da82f74e6c59a40a580d62e6427e8b570e7e05e40eb8b4506f21b1c67b834322361bb408880a516490396239817a818f41cc87384cd0992011c02c90890152421c07280b9018e0174825884b005e058c99192d90226511c1b8825f21d614fc82792f1081a08dc04d8475039e08e472a40c7a112016402380e50172031c83990e7099a13240548d7502b646dc09d825f25c616ac0d181e524ca14f42a090e1035626dc31b869115a1068e05c837106c6027c1e19301136e45e472640e5a10e13ac063907321ce132402380590972422405491bb0a0e039494e90ed209200d4438926922e201fc08c8441242e4c44980912108f2412484b90e72132411c1b1853d1fca3a940d18d351472262c6578cb31fba32b2072d0870a0e011c02c908901ca412c017901d0792136408940e5a0e6132410d9089282202a426685ab25c6016412f90870a0e46ec27580c721ce011c25c875921c635d48db9301023610ac7a880e524ca05b478c819c81cb439c128930b0026078c1b18ea51a6a0394348421ba0e6132402c80a904be06b6844815d8eb2057482740c7a56e4222056c63d193502a6839908904aa091c153836306e20dbc873807325c64adc01180ad099206b4017816325b209ec80e83c9022614fc2a090d102fe4c8ca23821b1b3603b4a5480c7291e02a472841ada1ce06b2056d08904aa091c153836306e20dbc95b83390972439c26484cd044e02b40d6c0630f7a0962056c0230c0200bc991827b203a0f24a548113050a0a340bf80ed01590326235814081872dac5b18b6916c22c245b240ad815a24dc0248af31572089456f40ad87ce277c0568639127a2a445588afb157e07541c180c3026e059c0d640ad87ce277c056892b127a2b2c06440ad83aa0a3c5738a9115b62ac457d8abf08ae0e0c061813701590a3e0ea873b0a662a2c55b8ab50186173422b883f083d0a36011806b125229f45438a731502075427e873b0c7203b41f38532850b245c4e389d913a2272c2f089d4848f427c825913300c507b638c805909d6472c132418d9ac60adc2af414da30a4df48b94141858e063209cd1cd21de120a081c7c104210386060829104d902de05b82a504da0a3c73640b7816e3be414c8710816f0a347b140a984b600bc0008587004652a48ec901d022600e41d58387099a06ac0768637080610346498adf0b2e336204ec2330fa901ce011803500e602dc03e933f224642640008139164e411c090853d013a0802039c103208e150429e80230252426403992c500f6439c2f98139015200045939049006a0ee4a1680e100c6088ca35814125a20a120a0c1ed1b250386823853f21ce00d408980e1049205cc1c44103827242640008b2704b501ce84c8139006a008c9ae80a900022c9c823825b0a7a0504387810300e50506123814d028104e684c8001006a008c94e80b305d2095482390e70272407403142e9a0924372145c55d0006439c3d9400985160022173c4570b7507d639581f483ef06a40fb420580220812172c00304f902260e4808883fb15640fe41f58e4a07d206fc1d501bd09ee09e834e841b09ec6fd403380660832048c0f30121076e02c81da85b309bc16c42d583aa213a168c4790c310aee1cc8e2c85730e6471742398472251c5b88b6d19a22dca11cc093047225c44ce82ef1e6d031e032805904be01a4a5480c7012625544bc899f0fb6265a063c947165e2c345b6939d00c2075446791b9018d08e6049899b0b92267a04bc09712a20264492417b82f62dca113c2b915ca2a1411c8b010b962b6422a804713ba02641688227160a4024578823505aa13ec20f83571076064a113c04713ba016449d81d505722b9454282391602172c56c845501320b441ae84ff0e7a089c5898abd15e223b48d993a9046908e615c8ae5150a011c4ee809915b20b44011825512762a3c0ea845723a61e243e982bb04722c1215dca85008e2774011893b03aa0ae4572809915b2115c1688255151e474c3c487a120122bc411a82d509f64e1a15cc2d10eb20ae48b289dc8573060415c82bb16010ae616891bb160a2a14843850715fe3f7415c42d5846a455c4ee811515e10b46168827685a73a543028e9285a30b444ee9157160a47cc5728ac9004624ec0ec8a850b9a0d4c279931515fd0b460c082bb15ca008c05c893b15b2215c12d920521b50aee4ee82bb15e10b1e01384948577008c49d82bb01da46ec85a8aff160a13240b48af9227e220c3d3948515090aee27880ed15fd0ae602c893a83171244242818b037a127a159c63904a50ac69be9184819b033445142278b8e089a156c4fd03e50aae636845b12fd0aa60eb81d912350a7e017944e81a7034c010829f08850a860ec8252853f022c07a409b87f2026c66684511335040e00880f326ba040a14dc7430e822d5a129c73f110a33720f4cf5703d24264001825280ab01545904071a16a09da004c7df1fda0b2c10392e7001201c20b1c059294903a600980e8807300e402c816319e2044a01cc02f0072058a082c13f020a12d20cbc059032d02ee05d8470812f025404b806a8483373c1208aa6850719649d682a484ff116c672427b88ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa0a2c04714b631fc8c288150f1e009c02c89af09fe13dc0248d0d154232bc3168cec8207011c52d91bb028a040c0244181991631fa0b9cc7f02c70164645414380b226bc01d8143009105160a291bb0091051602884eb20122fbc1ab8059135e02542848d0d02d2050c073c059135e07540c887a30f1a039c6578061004d040e8048bef028a009c02c89af008e4a2c52d8caf01fe344c03082f519f2040c3c5414580b226bc0a1c457195d04fe4d78093170904ce867815a82433fb407ecf8b1d724aec6fb40e185ce026a065c1b303490296827800504b5020e36d828280cf04cc34f86a104f9012603382e30092031c63340678092319c6498adf00b226640308067010600141868ce104221f14023878f007a039a041cadf192601644cc80610092319c0418cd70b2a011c84480b9007a0ae49918daa810701240548c6680cf01644cc804918ce324c22d8cd700ab0014054404980922b7c6498059133201845b7942519b21d0c43a80a480930e3412d8c9300b226642288cc90e16413c06c82650eaa17cc0248fdf22fe051433d81f701e901261c6825b192601644cc845119921c2c82780d904ca1d542f981211b9e42fc0be845d207901062649174806f050c0414005860e078c0068255060200440fd801507321d5c183830d00b201cc14581e525523fec7ab8541050200dc024800501fa019c71e4005802a07942a082810a7e3d5c7fd92a921ce00440fd804103d236a40024041841e43c47e5847d008101260f2853f1eae3fec954828b21ce04fc0708055044e22ec31e90f100922b4455c80cb042a3b1a02ad2a91ff603847ab81e91b520a647374037802a07942a082810516439c00881fb006e04fc02a80e11f9611f40b182271a6a2e1a0b1c63d16c229f4a0685971d4504fe38880c11e9500de11a8a6f163e00dc2cd85971b81041e05594a881fb019c31240a5808e0192020ca9515122a7410a81d2804f009c02389da804f010455d8167284a089c57780591272009c5638743014a2bf42788b1515050296a128027044e2b1c0208abb00b224e45778643160613f46b585a311dd01060208af7284a089c3328aef097a016449c81d5014a2a7c31e8027158e0d341799262814b06bc581804115ee5094113866515de12f40138ac7117a0d5417185fb161204f467582d915fa1cac2c0817d20890106a128027158e132409f822700820b8c17985fb23b22a7c08382730cf611b480b82050256484c052404180b224e40ea8027158e068c5818aef09fa18e41aa83ed0e2a498c2608ad6804f0144013833906ae31e454f402795de5094113818100b224e4020805103aa009c581873b09fa18e407e853315fa2aec8d98a9f0cb2045415293a115c6141c0a48f5f0cd63962013caef284a089c0c080591272010483984b903da402454f863d022a064c0138496820f13245e640c3a84a041c38c80c2820f509402c8107132a31946638a430e8605a42788141962a2daa083c163284a0164277810718a63c5c1aa8141131a32e431c82a082830ac489f41078d8a041c5148a411476199461080571b61041e02c8107227e05044418c631326205c39f835528b5058e26489bd177d050689f887d10d633ec43c88e310c611ac31c8b091a9e125419c825d0cd23004088826f1041041e62e8cb903ae0d5415940c380b241cc5f584b9020e1b14061898d187632e451d81d523661cec0b48b3317ad030e362846b028206f40b48a41143a1cec31c86652366308424f8a0528fe219c06188d11a3228420a0c46b0d8a449c43e887910d6238c67d81411482284439d8639018651fa0a0c46b224e21f444187a710c6016463b81412366310439a8b088283256ca428b1e820f12e402c89951976310c521846b236607540b493af17be04540a0809316d5030e267830123de02a419c8db1198629042e480c281670164059826502e6016498083cb005e044c0b18159182a4074059807f05c20ee447d922d0be217b45078107155105ce8259300816705cc0598c1482e70f2c0ac930081670b8c063407f80e6016498083cb02d601fc01580b307921e641248113085205c40b990bf04be03540e58216835713f42994107820e237a0bcc02d10b504de3a99498826308a48d840a581ea1dac4374051814a2e3402c894f170a0144023942500d62e5c33284bd03562e6439d813716ce09a45508b930d8a2c24610863f067204c40bc413780a2016409b894e8357014402c894f237604de5b8845716cd0146028804700d501465b3805100b2253c5b88181017203aea59885680a301448dd8b9880a32e140528b8d00a203ac5ab918510222054435882d227e2e4c2838aa125162dec5cb945316cd03ae5b39425172e03ac19c835b026331e459240eb970a02945c684bb00a201644a7866516122e4c5508b7b26a603141da886910da232442191df0e2e10e2028cb8500b2253c0528b8d038604c40de8137166a01445cb8665097a06ac5ab875923de0ce458480eb172506ae39d84fd03aa0d548c288bd03e6205417181110f1e23aa0bdc4ff214502965c28beb014a50945cb40a596ae01644a7804700d607540d18b9902f213f48c2863910222054406880f04a61fb43d287f911922e4c052817b164a0dec08a82f304c20a720bdcb570346011c0358b99230a20543d2880d0ff2) (ReplayFast.packedGroup 6 0x2540c740a1876e028439d8c630152330a050cc650152331202fc0470e860e344e8805f0e561b0c05086cf0da22b5461e833f156a4db40f980cb022a203454c87f920824d62050c9d1071a2b6c3ec9185238a477a02fc67f071a028406a8a9905fa027406a8a99008e27440ec8059249a017c4088815099221ac3d28ad31efa1994319863915b61d2c382833906d629dc4698ab50316451a06ac04713a207643a182f30c7a309c9f083ef249e2b4c4078ad50e2a132446481eb0c7e2b6a050c04713a207643a1867f071a12e4151867b020a0b8c17e924d15321044408863d069a045407b87ed053a1d2c646826701420a9454b863102ca036407d40cb83ae33f205dc6c723bd02be16c81cc8143274456087d9055a2b6a04ec27701230b8c86e855d0271023e0ea81d9145101ee48f897d132a05344c7407780b2044a022c725094a06c2017c5910b2a089a014c77d207500868738008801b376c62c8dbf040e381a004c0590012003495b8e7a801b0084721802900120034132825f047600bc7fc9011264615748ac941700260d8c6fb8eff1f1a3da40ef80f9073e011403b8edd048a08a419280ba80ef01dc13c8218805f03f4790800925c63e3c14b800d04be08ec132838d0042390c0148f8b20da15540178df70416089c2ce82f923323da43fb8fdf024100be00492e31f1e3e2c2aa80fd20da3c84006826504be0084721802925b24ac4825802f10963e3429f854106c63bfc03d814f0792155414b823b01aa03d49f18edd0462086403587cd030a22cc7c488291aaa3e1203dc11102e630a48e782268043002407e800d209200d484b8059025239ec84c81e704ca15041b79121012241b47c78f8b1e4237dc053820b1002089c1278f84801303f479080091c8641247c580211cf604a40798df7041641fc8368f3f001a42641138f8d1a56441417880af04e900860048e4320923e2c01a80fd1e420034088808f1bee412c07992e100f609948368859044e081c75c90ff009a0b5c13881190041023e07e8f210012390c8248f8b041601740888035014e079c90190990a823e3c836807b1002089c7c2810f049d00267c68f3f046603f479081950266023c73d82cd25860c9c83f8f8b20da154477f8f8f0c3a1b8c32088c31ffe002485b8eb904463b72047c0fd1e423cfc0ca82330266023c088809d019605d46fb92e11f1e01ec050923d1eee139c7c24175822203f402e9074826703f47909011209629bc7c5820b1bed03f60008ffb1f1a4aa484c81e303ca39ec7c78e430026005429f854101fa04cc79f80cb014248f404e8f771f0a143c98e4133801a093207ec0012132390c07e8f8c801b01cc72181331f1a003407ec23304623cfc76e839901f9003609992a91f1e00346fb8ffb1cf6000c7c581751d720824000802314de0a6479f8399032105d609980010006436c899413380e6390c7908133028a4b84971919d20fe3e2c6fb80631e7e0abc73d820b0446060c77f8edd062608b45398ccb00d504ce7c78f2100e618047c6906702663ddc2068175033640bc12d8247114e2c9c3ef806b03420ebc79f8e7b0dc60b340d7417580e604cc206842b1f1a3c84721802304623b742138063264608ac1dc870704aa0332099cf8d1f1e3c840398e43034a04cc79f92b71cf600a40cd82311dba42fc2138243063a0c8c75c870f1dfe491c0ba8f8683373c847c781331e7e4adc73d829704aa3e340cd82a71dfe187407c81b307721c1c8d58b16836708ec0398e431ff24c8c008870f044615e41008edd059209ac10c413384aa3e347c78f2100e6390c19c82330dc6066c0d78ff9059a4c8c0088e7b00f61c3c04e857904020b5c09941af87721c1c167906d17350696054825a83434adc1538e7b1dfe46a416482cb04b23ae20cac29505263e3c83f8e7a81fb096c11d800103c6004c0f2853f21ce46747fd8003032a109c59d822906223e3c73d805d1dfe0a4407c89310fc21ed407e4195801a439c6fb4191800643d20c7c44d23d106060ca91de82ff3a2c04a8bbb145105ce7c38f8f091e39ea060ce3901821c4414c8e66828b000c077827c81ff1ca4091817e81df1aac2d583bf0d5615cc8e6854703e218542944067a10e1c04844400780ce03bc82491bb000e48149918062814b3d944df400785ca001c9028159014a001c30981a1239a1d240a281731f9623c407f8f5b000a06042068047143103fe052817311e21d247e5815902ae15dc8ab804101fe476a0c0d2f1212a04720b9c1450c2606840c7857523c50516052948d0e11029630981a1239a1d240fe8528800f001c217842b0046184c0d0850d028a029430981a1009505168e6840717ce0064043901d219604741e9414386d623c200bc4c9002d03fe00d81cc81cf03fc073410386ae014207fc10302e5039ea1280e7044219642d580ff02863f0a06fc1d5071e20543c787a5012a33e406f907c81cf01640c094251a26009c07382ef008e296c02c89af060e31e40288093195e16ac07f80611bbe024415c413fa3da064c0df8111075201748ba40e7983e01644d7804714b604fc5c280930e32011c52d8cf51896059c0d78d150692050c073413f983e0bf4a128d13035e345439d804714b601644d78c7f06aa461440a87a5028a04fc8f68193037e04441d4805d246504fe0238a5b00b2)) (q (ReplayFast.packedGroup 6 0x405402780d280471d443ac874b0e4a065c01680232646011c04d852701aa5104096851b02ee017c027804d1fa602cc47d817e80bf1d643a58725005a05dc26d804f0ffe509485a807f0092001c01f80fb1936415417b805e803f13ac2934007a84a028c2758047000e28646168c5700ca2b0c0388c6918de165c33284bf017e012400f850918d623f407584d10222300c17e87bd18322e7c07940bfa9b6007a051d28b23f2007e024807118d2315c63784bf0cca2b0c2cb8007185a011c0328c7115661cec41a80ba800f315c0238065158601c4634801f18d6001c63880a3251631bc2cb8665097e1cec0248ab3227e4f7c34640a3803e001c023851a800f041c1b5874b18ae028c0038aad0c2d028e62b81a10041007e13b90b500e20874024875502fa1b5c0838c69099a31bc332814f017e061c171818d0146007c63840bf824a05b49cb92168147236c3c78c57158605f40518061008e019408e80bf019d053e0ac8022820f028c5618c5700c2020c08384f918da42d425c84cd009231bc2cb8256820f509445140eb8106011c032807118d212e4266804918de228c31e811509e211ac43040cf8cbe2d32038c4c900e1020e13b8bc1008e280c0758bcf029e033c5e294a9216a509401091cb059a48fc0a284c9046a115c5e48107178e2f0c1f98421244e020c2128bcb0c6e060c58440cf829e033c5e040eb80e6053c8dd80471786280c0758bc0819f114401040a580da4fa40e180a5019d070e42c806d24761b34365858504ed029613184c280db051405281c7014a070c34d806c838f1a7403641c38c9e206a052c6470c9a363405284c281770d2405d41c180720a2a022c7310089005e0238016816b433c05a4033a19e00ca0dfc00526f100de0118622801700dc00541bd81521cca0cfd0cf1b3d046676b818905325072070c29703110256070809508a23402070c45b089e046204dc09b033e038401441b38e16244202dc05b217901be1aa806e8363103491388de835f4bc438f872883570c1c06341a785a63a3a064c06517a2325407d8c97022a07540b480c881f3455c35440e181c2026c22580f881bf17dc128407988ae115406f405980b201e2020c059008100fe02c803e80630164018407b80b201ea0d2c05912bd05fe02c817e83430164155419f80b21122070c05901c1066e02c82a8812f016404b40b580b202d201ec0590079026e02c809a832b0164714419380b23ad20c8c0590419063e02c88d283170164125418580b244c20c0c059086d05e602c929c82eb0164438417380b249a20b5c059134d059602c896082c701644b5414f80b225620a6c05912b5050e02c8962828301644a5413f80b2254a09cc05912a104ce02c8940825301644a1412180b225da08cc0591351044e02c898a821f01644be410980b22652082c0591265040e02c896e81fb01644c740fb80b2261a07cc059131103de02c898c81df01644ce40df80b2259a06cc0591325032e02c895c8173016448d40a180b2247a04cc0591381025602c89c2810b01644b2407f8b5602ca03cc03b01ce012422a8ea8807300e40ac80230072056406382768073412c03c8001007101e60bc815321120164011826480bb025451c40418082265202bc1d9072e205441684bd1efa18cc2af814309da015c61a88d7192d015e416878f00ae28dc51e91b51439015e0ec80cb012a183461b4041a84a01040768cc1008247cc521805709e232ca02bc04123e6290c0b481408083011c64e8a43008213ec659404183b232741c68091072e20543c78a43019632a404a87a5198e015c06f819300ba0444a5480410b0e32ec1c88cb280df18e433284bd24c500fe64e8c9b130e325464984bd1c3100c678e838f03b2264a014d42500f2330c0148031007e2f6a018c047147e01644c8806f03aa00c48448339071a330c0739009236633140508c3f0c7206aa01fc2f5004d00a60148cc5008e28fc661803101ce42248dd837116ce32645ed84fb0132045431e8059045e02e47189001057500a60238a3f198600c407386db0e7618e427e9089067201644c881d500de14cc61f836317b6196408a8e31005208ba018c047007e0c2c51f8031007e0e6463082e301ce2f6c1bd837507de32f4284855f02fa18440e3819f1346307201fc031007e01fc023913480ff455c51f803f17b60b8c073807f18c20fbc3218cbc80ff0e64018403f8062039c15b830718c2322401f837306d6157c51f8cbd187a2d9c2788b1500b2264201fc0470062330c0738cc50c720b8c19c830718c23c7440788c9102a1e9440888d5191228fc27e818123be016425c84bd00b6264401f813f196d00c6018830700f3058c63040318062011c51f403197b6040c5ed80e7022a3fec136402b8382347c7ec4023a84a00ac01880850042008c06c923f079242d40aa84c901de08bc868807f18160122015c03101521d5401180f7203a5094076809100f200ac69c407981ee008c85a84c9284a40748f98031015247344dc8bf500f22aaa07bc085006202a4a1290b501222aa42648c1901e74c8c059403180623fdc2ad80d98eaa02a4850408588122e7c01190b5010a17c414f40858812008c0b5840900421d5420684e9010a100c0d388c51d9a14fc34f810880ff03b401d91d905a100ae015944700fd03568738e428197) (ReplayFast.packedGroup 6 0x35402e81128013103400481b10236152c84a40098c6e002420c88c0800b455c354874b0a52142401c805322ae50940d1800725d207040248005009e00b45e880b11935013e76b804f0011001602480650e02515c038941d0312060c08a800501a901c60248029005a325c64a846b034d01be2c9821e80db02340ee406780ae17240144057803a005e0148adb00ce0c346638593037e005c5ef804714860e6402b831880cf005c5ef8adb1966019ca128cc680cf00a433f82f50b2651a40e086591e71005e56d80471486042463c91b3060e06f419c8b6b1886024c0b38069002e32a403380c5198e360c7f1406997d606b2033c109008e290c0ea8029002e32a406291af1645015e1ab8b6a805f00bc0134053a0120072016c065009204545e840238046019c00e40238006144c28486f50df6008c329864b005a1004029801f05f60902002c00500ad013e002804e80c7001403c4029800a00a202fc0050349016e00280e6804f00140134059800a0392028c00500a1015600280bc809b00140fc404b800a169a022c0051d9d010e002824c808300140b5403f800a282a01dc00517e500de0028bfc806700145f14031800a2fda016c00524f6021c04580f502be037c3994023800a1bec284851300da1bd48d392f107fe425407a815f022d007e0028732803b001413b4017800a065404a8005800a1d5400b85f120de00742cf80d707ea120485f8d7300ea1f3c12d816f015100763aa8005002e41bc91f8145154200848f991bb00e6015401d90b5099214a40a782cd015611dc1f2842113fa18dc071807b00964fd200bc005004246eca128017247e00ec07690b5099203740a782cd037611dc00e90e727e900763aa80050a5213ac0769425002e48fc85a84c908ee06ec0a791bb01ba008401d805523e601cc026802d003a007c018863918c6008c65f40319c16038c72b402d998e31943a180408047030c18893c30cd2220c40b8030803f007c62f846b18b9007e00e808f003e32fc65a8a3d00de330200fc0c308d60c443648cb9197619a4849401d821e028408480fd1ea603da00bc75500aa4282002c017000a1d548508003002f00740548755007200b400b90e303de014a00ec039030d005e09e800702b5003e8bf813d11f643ac60c81610e4a07d4315800f0739002e39d859300161c6c38b94890d1d002e39d860f117222dc46a88c900b5001e005801d000e00b40ab80230a561c9ca2083d307ae103400b865c80170074016815700465094293944107a60f5c2bb91cd25e2002a00ec02d02ae536c00f802d003a509492f401d805a510400e80b5000e00cc3a8912c806700b40ab852a803f5104016815720e600b4003801d016a055c023884729b6097200ec007005a011c1839441056a076c4239439057a0ad41944007805a0004a12801d0a0200740039425006600b40ab8023288219642d586b2803b00b40ab94da800f00b4a12803302ae04448398029008e0b8c003801f006d001e0328007003a20443f68bd11936059c0b48c35192e07ac64e846504ce0dec52a4037800e019401480fb03721d140f94033805a055c85a402d804646fc016803700aa509401992e9030e45fc0c282cd016500ce023803f006603a40a4910c807f00dca20803f009a508201fc023237e00dca20806322fe0b349804037805a008c8df8047284a00dc0b08fd720e6536c293813b28823e6482a825d030a508434c8f12806f50940168023237e5104019810b006e421c29480430e96237c280818503fe476c76b4037805a042c01994410972509401191bf0222011c275802100b200dc2848045007e017c014819308b218f406c405f80f2115422b863d013100fe02f803f04262294870405f8052064c22c80a101ee03f4235849510be219443388790f4e33ec46b85ad020604843a6810e808b013c0228213114a019c8708184809f013c02b863d04fe03ba02bc0cb08b62f8a027c0ad0325011601f8069019100dea128059237e196401b8501007e031c0c2403f9e56476c0ff4037898a4eb40c8402d804646fc023812b024608f4266814b006600b429182cd006e06bc2dc85450a9606a430b867d007e441c04d815100d2035201fc5450b7240541fd917f015d00de166823d00661334a208023237e011c02294a900aa103401b80070092054402680fb192a326c01f874300ad0116a2080c7001206cc04d402d847a133401691cb0b5500b6022823d099a00b415f8c790139013602a8090808b011411e8033099a510401191bf009a0b0c02788df00920cb48bf806308e9013602685450a7a00b411e803302961334a208023237e011c63c80b322fe15fc16f8385095603349c7818a809b0afc026404f9bc6106c024404da882008c9808c79008a00b411e803302961334091812b2882008c8df8047038a45fc1e381c90032013407f82d911be2aa2026d16f11be2864a0e4045805a08f4019814b099a048c0959441004646fc23c804521ae151c2a085a9009a0afc63c9301038a45fc270810d0199013611e8023237e133423d8123008a4d64016908720a900b611e8033099a048ca208023237e011c20b8065009200b423c922f21ae151c2a085a90abe0b7464e8c9b09fa12b2016c23d0066510420b8049058a049a011c02d00ee0554295810102a6051c01687270046))) (q (q (ReplayFast.packedGroup 5 0x3600682e321120072003c67f000d003600e8243001a0474183815701120084873919d0181003600e90d30026439c016800d0021004e00e90d321ce00b484c8011930a0122006c245208e020401886c10065002600e802f256e439c0088145005e0e640068753001200dc01c90970ac20b0495680150026407c3898fd900564d241908303026a4d92009c011005e0b040108039028a0e64004818903320a2416e4011805e0e6401b801100360d8c01c8ff9008a007c025801304523c5200dd011002100660708ed6802300e4006802f07321d4c35c866d026e299c004801f00220d8c8708019003648a4019c0370a7e07840984011807200840f18011078e00cc697404980725072020d0fb227208cc1018f9e805f00bc006c01d007200341cc80030012439c7fd800125520464010400d844e070401b8039001a007c01c80a721121d6401b8041209e1c2c0d687cf095201b201fc0312325002601c801d001201240028067038200fc1134049800a015c033801d0012089c021c039006e010c001800100420d646f8402d8072019c01f8027820a00a402b873d00ce011c01389d1036a2b540168aa1159900fe01b8dc31bc1009e0c78026807700142668658806f007401b81ab03c900de00e80370356078a01bc53d003a1d640688039002235d4100403597d60072019c3d525e500c68238035213214f41b18cf5006205e406d817502e6080419a807d0e5a094400f4031a132009467a90470a7a00d401c817128e20674393801f1032067a013c9d1004e2b3c56d838b020900b622c873d09fe0d740bd88bf11da456a011c35b0631002e31d800a804300840248083210e13ac83984b900120014011803700b64eb402780330a2a141c01f803117d61b1401d823f08d600b443e404f8046018c0144049871a007201ec66705de164c9e9402f90b20072011c023284a08d2011c741004600140b1802f028600f40a6805f0b222a840428165097e199433f93ad09de11ac0db918e807b008c01e402f804600bc01ec0cb00c60532017c4c9004600140b1867f02ca4eb4a3090730172060404184fd0336149c2838253010900b643184928047116c22c87410cfe00140178bd317a2015c5eb8aa10cca2f64016808320e642c425c8a0517aa4ebc89f8c2110fa51fc46a8022805f19fc5e9845b08b22f445508bd9005a2fac041402d88b6001402b838d008e097450284f7275e0a82011c6050d1900262669072800f165c0174005a3764ba43a59157000a00b40d18529000e1424354800900461032016c00522ae016c07c802d08aa00f406a402d80b600140168459022500b607c800522ae) (ReplayFast.packedGroup 4 0x28340978b948017001c0048b73000e011c04b8007044e011c0028009001604e4035805905a9002e0048050800f00240288047001201ac006801503aa0184642845b003a001c0e08009003e006401082f500162fac008400b80420bd43ac835b0632002c1cc84eb00de00ec292401188b600145bf8b91097e217446d880b0021006600f800d002a07540308c85003a0014004830717d600640d68b7e803300745f591b3001a00540ea8061190a002400d8b770c72006200dcbeb18f2057400f401996822ddc5bc80bb27122d52006c0150e82007400380050382002400f813f047600348d98307025205042608639017623a447188d5007a1fe48c7813322363edc4a6400d800a04fc01082f506b60c641cc800c802b00242ec801d000a002422d801f150e001c0e0800914fa0054183806917d6015200ac639000a19647e14013804202dc9f48367023d0046a3b83e0801b19640374009803e007400880090cfe07040038013073200540068319000200949548ffb0042388474b40158012004400980390cfe07041cc802521ce0102009d089256e4b8c87380390012004433f81c1006e0b74059801900420d8c15382db013e46fca08401180220014013401180220014033804300ad004601480090b2619fc0e08037000a019c79b80391b85)) (q (ReplayFast.packedGroup 3 0x241cd8001050e0c048ce92bf009a004a005c01d061a007400b839900020024035804d0045001e180830d000e03c2000c0010041001e867803e800b00d400e8009009a002c002815720e50016003800902720024003800b000a014400f8b8f166e28340d68014800b001c0048301001e04e40288007044e011c0028009001a007a005c007044e011c002800900160c049198c19037a014409c800d973601ac82781d50e7a306c5be400b801641cc25c800700120044006805102722e3c59b8aa1002b512c5be40118eb214a400286590eb2001c0e08009170e439c05981d10dbd003600291b3168e2e6c5c78b37170e) (q (ReplayFast.packedGroup 1 0xc00e830d000a00741cc8001004a002c00380a500120a1c86783012326468c8ce804d016d001e0058009003a00041438006801700741cc800b014a) (ReplayFast.packedGroup 0 0x4063801c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30718 : (runProg 6 (evenMask 217) (s30718,get4 s30718 0) p30718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h48 h76 h80 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5095 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1919,(R Z5598 u100 100),Z1919,Z1919⟩,⟨Z2859,(R (R Z6846 u34 34) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u81 81),(R (R Z5203 u84 84) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨Z3074,(R Z7133 u34 34),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z437 65),(R Z4199 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1426 76),(R Z5310 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2369 u48 48),Z5836,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3222,(R Z7591 u34 34),Z3222,Z3222⟩⟩,⟨⟨Z671,(R Z4852 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5397 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6563 u34 34) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R (R Z7746 u34 34) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3647,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1064,(R Z5131 u106 106),Z1064,Z1064⟩,⟨Z1955,(R Z5636 u106 106),Z1955,Z1955⟩,⟨(R u113 Z2940 113),Z6943,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z272,Z3797,Z272,Z272⟩,⟨(R u82 Z1316 82),(R Z5233 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2214,(R Z5762 u100 100),Z2214,Z2214⟩,⟨Z3106,(R Z7322 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z486 76),Z4759,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1480,(R (R Z5333 u86 86) u106 106),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5861,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7645 u34 34) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,(R Z4876 u106 106),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6691,Z2684,Z2684⟩,⟨Z3452,(R Z7762 u34 34),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),(R Z5155 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5670 u100 100),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2987,(R Z6993 u34 34),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1332 82),(R (R Z5258 u84 84) u100 100),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2256,(R Z5782 u100 100),Z2256,Z2256⟩,⟨Z3123,(R Z7361 u34 34),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5355 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6023 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7691 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4901,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),(R Z5532 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z6776,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R (R Z7830 u104 104) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5178,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2053,(R Z5714 u100 100),Z2053,Z2053⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨Z364,Z3868,Z364,Z364⟩,⟨Z1393,(R Z5279 u84 84),Z1393,Z1393⟩,⟨Z2339,Z5805,Z2339,Z2339⟩,⟨Z3194,(R Z7448 u34 34),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4819 u106 106),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1526,(R (R (R Z5375 u86 86) u100 100) u106 106),Z1526,Z1526⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6343 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R Z7730 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u82 Z910 82),(R Z5073 u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1843,(R Z5552 u106 106),Z1843,Z1843⟩,⟨(R u63 Z2814 63),(R Z6827 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z5108 u106 106),Z980,Z980⟩,⟨Z1924,Z5607,Z1924,Z1924⟩,⟨(R Z2881 u24 24),(R (R Z6867 u104 104) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R Z5208 u84 84),Z1291,Z1291⟩,⟨Z2146,Z5741,Z2146,Z2146⟩,⟨Z3087,(R Z7145 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),(R Z4309 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1433,(R Z5316 u86 86),Z1433,Z1433⟩,⟨(R u112 Z2377 112),(R Z5841 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3228 u118 118),(R (R Z7595 u34 34) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z691,(R Z4860 u100 100),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5402 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6595 u118 118),Z2652,Z2652⟩,⟨Z3393,(R (R Z7750 u34 34) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5138 u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5642,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6972 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z282,Z3811,Z282,Z282⟩,⟨Z1320,(R Z5238 u84 84),Z1320,Z1320⟩,⟨Z2223,(R Z5767 u100 100),Z2223,Z2223⟩,⟨Z3110,(R Z7341 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4768 u84 84) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1490,(R Z5339 u86 86),Z1490,Z1490⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z5868,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3252 127),(R Z7649 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,Z4882,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5466 u100 100) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6716,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3460,(R (R Z7766 u34 34) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),Z5159,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2031,(R Z5688 u106 106),Z2031,Z2031⟩,⟨Z2995,(R Z6997 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R Z5266 u84 84),Z1341,Z1341⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z5789 u106 106),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u63 Z3140 63),(R Z7413 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4791 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1510,(R Z5362 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7695 u34 34) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5059 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5536,Z1817,Z1817⟩,⟨Z2768,(R Z6783 u34 34),Z2768,Z2768⟩,Z3517⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3718,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1236,Z5190,Z1236,Z1236⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7100 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3876,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1398,(R (R Z5285 u84 84) u106 106),Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R Z5817 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,(R Z7452 u34 34),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4824,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1532,(R (R Z5380 u86 86) u100 100),Z1532,Z1532⟩,⟨(R u49 Z2596 49),(R Z6495 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R Z7734 u34 34) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5077 u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1887,Z5563,Z1887,Z1887⟩,⟨(R u63 Z2824 63),(R Z6832 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5117 u100 100),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1933,(R Z5611 u100 100),Z1933,Z1933⟩,⟨(R Z2885 u24 24),(R Z6891 u34 34),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z258,Z3767,Z258,Z258⟩,⟨Z1298,(R Z5221 u84 84),Z1298,Z1298⟩,⟨Z2155,(R Z5753 u100 100),Z2155,Z2155⟩,⟨Z3094,(R Z7154 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z459,(R Z4557 u100 100),Z459,Z459⟩,⟨Z1447,(R (R Z5320 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2384,(R Z5846 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z7612 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R Z4865 u100 100),Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5407 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,(R Z6623 u118 118),Z2664,Z2664⟩,⟨Z3399,(R Z7754 u34 34),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,Z5146,Z1086,Z1086⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z291,Z3817,Z291,Z291⟩,⟨Z1324,(R Z5246 u84 84),Z1324,Z1324⟩,⟨(R Z2236 u111 111),(R (R Z5772 u100 100) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3115,Z7349,Z3115,Z3115⟩⟩,⟨⟨Z512,(R Z4773 u84 84),Z512,Z512⟩,⟨Z1495,(R (R Z5345 u86 86) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z5911,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7670 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4887 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2701 49),(R Z6724 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,Z7770,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R Z5165 u106 106),Z1181,Z1181⟩,⟨Z2037,Z5697,Z2037,Z2037⟩,⟨Z3006,Z7006,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R (R Z5270 u84 84) u100 100) u106 106),Z1369,Z1369⟩,⟨Z2316,Z5795,Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R Z7434 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4797 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1514,(R (R Z5366 u86 86) u106 106),Z1514,Z1514⟩,⟨Z2541,Z6147,Z2541,Z2541⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7713 u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5063 u84 84) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1826,(R Z5542 u100 100),Z1826,Z1826⟩,⟨Z2775,Z6790,Z2775,Z2775⟩,Z3525⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3725,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1264,(R (R Z5195 u84 84) u86 86),Z1264,Z1264⟩,⟨Z2108,Z5724,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z7108 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3880,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1405,(R (R Z5296 u84 84) u106 106),Z1405,Z1405⟩,⟨Z2355,(R Z5822 u106 106),Z2355,Z2355⟩,⟨Z3202,(R Z7471 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z647 79),Z4829,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1539,(R Z5387 u86 86),Z1539,Z1539⟩,⟨Z2619,(R Z6535 u34 34),Z2619,Z2619⟩,⟨Z3351,(R Z7738 u34 34),Z3351,Z3351⟩⟩,⟨⟨Z925,(R (R Z5081 u86 86) u106 106),Z925,Z925⟩,⟨Z1897,(R Z5570 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z6837 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,Z5125,Z1046,Z1046⟩,⟨Z1940,Z5619,Z1940,Z1940⟩,⟨Z2912,Z6921,Z2912,Z2912⟩⟩,⟨⟨Z267,Z3789,Z267,Z267⟩,⟨Z1307,(R (R Z5225 u84 84) u100 100),Z1307,Z1307⟩,⟨Z2189,(R Z5758 u100 100),Z2189,Z2189⟩,⟨Z3099,Z7295,Z3099,Z3099⟩⟩,⟨⟨(R Z482 u12 12),(R Z4752 u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1470,(R Z5327 u86 86),Z1470,Z1470⟩,⟨Z2394,Z5854,Z2394,Z2394⟩,⟨(R u63 Z3239 63),(R Z7641 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z703,(R Z4869 u106 106),Z703,Z703⟩,⟨(R u88 Z1643 88),(R Z5416 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2668,Z6663,Z2668,Z2668⟩,⟨Z3417,(R Z7758 u34 34),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5150 u100 100) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2002,(R (R Z5665 u100 100) u106 106),Z2002,Z2002⟩,⟨Z2977,Z6989,Z2977,Z2977⟩⟩,⟨⟨(R Z297 u86 86),Z3828,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u82 Z1328 82),(R (R Z5251 u84 84) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2242,(R Z5777 u100 100),Z2242,Z2242⟩,⟨Z3119,(R (R Z7355 u34 34) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4781 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1500,(R Z5351 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2519 49),Z5943,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3264,Z7686,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4892,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6764,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z7800 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),(R Z5173 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2046,(R Z5709 u100 100),Z2046,Z2046⟩,⟨(R Z3014 u106 106),Z7033,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R Z5275 u84 84) u100 100),Z1388,Z1388⟩,⟨Z2327,(R Z5800 u106 106),Z2327,Z2327⟩,⟨Z3175,(R Z7444 u34 34),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z611 76),Z4815,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1518,(R Z5371 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2569 113),(R Z6163 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7724,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5067 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1836,(R Z5546 u100 100),Z1836,Z1836⟩,⟨Z2779,(R Z6819 u34 34),Z2779,Z2779⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R (R Z5199 u84 84) u86 86),Z1273,Z1273⟩,⟨(R Z2131 u106 106),Z5731,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7129 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1420 u12 12),(R Z5301 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2365,Z5827,Z2365,Z2365⟩,⟨Z3213,Z7585,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),Z4840,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1550 u86 86),(R Z5391 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2624 113),(R Z6551 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R Z7742 u34 34),Z3359,Z3359⟩⟩,⟨⟨Z961,(R Z5086 u86 86),Z961,Z961⟩,⟨Z1906,Z5579,Z1906,Z1906⟩,⟨(R u127 Z2849 127),(R Z6842 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u81 81),Z5104,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1920,Z5599,Z1920,Z1920⟩,⟨Z2862,(R Z6847 u34 34),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u81 81),(R (R Z5205 u84 84) u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2140,(R Z5737 u106 106),Z2140,Z2140⟩,⟨Z3082,(R Z7134 u34 34),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4273 u86 86) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z5311 u84 84),Z1427,Z1427⟩,⟨(R Z2370 u48 48),Z5837,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3224 u118 118),(R Z7592 u34 34),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z688,Z4857,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5398 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6567 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7747 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R (R Z1070 u81 81) u86 86),Z5132,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1957,(R Z5637 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2943 113),Z6945,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z273,Z3799,Z273,Z273⟩,⟨Z1317,(R Z5234 u84 84),Z1317,Z1317⟩,⟨Z2217,(R Z5763 u100 100),Z2217,Z2217⟩,⟨Z3107,Z7329,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z488 76),(R Z4761 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1481,(R Z5334 u86 86),Z1481,Z1481⟩,⟨(R u112 Z2492 112),Z5862,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3248 127),(R Z7646 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4877,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5454 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6695 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3455,(R Z7763 u34 34),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R Z5156 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5671 u100 100),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2989,(R (R Z6994 u34 34) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1333,(R Z5259 u84 84),Z1333,Z1333⟩,⟨(R Z2263 u48 48),(R Z5786 u100 100),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3124,(R Z7380 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4787 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R (R Z5356 u86 86) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z6063 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7692 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4902,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),Z5533,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2756,(R Z6777 u118 118),Z2756,Z2756⟩,⟨Z3512,(R Z7831 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5180,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2054 u48 48),(R Z5715 u100 100),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3023 63),Z7076,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1394,(R Z5282 u84 84),Z1394,Z1394⟩,⟨Z2341,Z5806,Z2341,Z2341⟩,⟨Z3195,(R Z7449 u34 34),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4820,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1527,(R (R Z5376 u86 86) u100 100),Z1527,Z1527⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6411 u34 34),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3321,Z7731,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5074 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1844 u34 34),Z5556,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u63 Z2815 63),Z6828,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z5112,Z990,Z990⟩,⟨Z1927,(R Z5608 u100 100),Z1927,Z1927⟩,⟨(R Z2882 u24 24),Z6873,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R Z5210 u84 84),Z1292,Z1292⟩,⟨Z2148,Z5742,Z2148,Z2148⟩,⟨Z3091,Z7146,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),(R Z4311 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),(R (R Z5317 u86 86) u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2378 112),(R Z5842 u106 106),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3229 u118 118),(R Z7596 u34 34),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z692,(R (R Z4861 u100 100) u106 106),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5403 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2654,Z6607,Z2654,Z2654⟩,⟨Z3394,(R (R Z7751 u34 34) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u81 81),Z5139,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5653 u100 100),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6975 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z3813,Z284,Z284⟩,⟨Z1321,(R (R Z5240 u84 84) u106 106),Z1321,Z1321⟩,⟨Z2224,(R (R Z5768 u100 100) u106 106),Z2224,Z2224⟩,⟨Z3111,Z7342,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z499 76),(R Z4769 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1492,(R Z5341 u86 86),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z5872,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3253 127),(R (R Z7650 u34 34) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4883 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6719,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3462,(R Z7767 u34 34),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5162,Z1167,Z1167⟩,⟨Z2033,(R Z5690 u106 106),Z2033,Z2033⟩,⟨Z2998,(R Z6998 u34 34),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5267 u84 84),Z1343,Z1343⟩,⟨(R u76 Z2278 76),Z5790,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3151 127),Z7417,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4792 u86 86) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1511,(R (R Z5363 u86 86) u100 100),Z1511,Z1511⟩,⟨(R u113 Z2534 113),(R Z6095 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7696 u34 34),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5060 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1823,Z5537,Z1823,Z1823⟩,⟨Z2769,Z6784,Z2769,Z2769⟩,Z3521⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3719,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1259,Z5192,Z1259,Z1259⟩,⟨Z2084,Z5720,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7103,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3877,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R Z5291 u84 84),Z1399,Z1399⟩,⟨Z2348,(R Z5818 u106 106),Z2348,Z2348⟩,⟨Z3199,Z7455,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4825,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1533,(R (R Z5381 u86 86) u100 100),Z1533,Z1533⟩,⟨(R u49 Z2597 49),Z6499,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z7735 u34 34),Z3326,Z3326⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5078 u86 86) u100 100),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1892,Z5564,Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6834,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5118,Z1023,Z1023⟩,⟨Z1934,(R Z5614 u100 100),Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R Z6894 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z261,Z3771,Z261,Z261⟩,⟨Z1300,(R Z5222 u84 84),Z1300,Z1300⟩,⟨(R Z2157 u34 34),(R (R Z5754 u100 100) u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3095,Z7160,Z3095,Z3095⟩⟩,⟨⟨Z465,Z4615,Z465,Z465⟩,⟨Z1452,(R Z5321 u86 86),Z1452,Z1452⟩,⟨(R u112 Z2388 112),(R Z5850 u106 106),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u63 Z3235 63),(R Z7633 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R Z4866 u100 100),Z696,Z696⟩,⟨Z1629,(R Z5409 u86 86),Z1629,Z1629⟩,⟨Z2665,(R Z6643 u104 104),Z2665,Z2665⟩,⟨Z3412,(R Z7755 u34 34),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z5147,Z1096,Z1096⟩,⟨Z1978,Z5662,Z1978,Z1978⟩,⟨Z2965,(R Z6982 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z3823,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u82 Z1325 82),(R Z5247 u84 84),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z2238 u111 111),(R (R Z5773 u100 100) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3116,Z7350,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4774 u84 84) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1496,(R Z5346 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z5915 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7679,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4888 u106 106),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z7780 u104 104) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),Z5166,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2040,Z5700,Z2040,Z2040⟩,⟨Z3009,(R Z7018 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5271 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2318,(R Z5796 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7437 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4798 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1515,(R Z5367 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2542 49),Z6151,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7714 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5064 u84 84),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1827,(R Z5543 u100 100),Z1827,Z1827⟩,⟨Z2776,(R Z6808 u34 34),Z2776,Z2776⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3726,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1265,(R (R Z5196 u84 84) u86 86),Z1265,Z1265⟩,⟨Z2109,(R Z5725 u106 106),Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z7118 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3881,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1407,(R (R Z5297 u84 84) u106 106),Z1407,Z1407⟩,⟨Z2356,Z5823,Z2356,Z2356⟩,⟨Z3203,Z7478,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4831 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1545,(R Z5388 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2621 113),(R Z6539 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R Z7739 u34 34) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z940,(R Z5082 u86 86),Z940,Z940⟩,⟨Z1899,Z5574,Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R Z6839 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,Z5127,Z1048,Z1048⟩,⟨Z1944,Z5623,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z6922 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z3793,Z268,Z268⟩,⟨(R Z1310 u18 18),(R Z5226 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2205,(R Z5759 u100 100),Z2205,Z2205⟩,⟨Z3100,Z7296,Z3100,Z3100⟩⟩,⟨⟨(R Z483 u12 12),Z4754,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1471,(R Z5328 u86 86),Z1471,Z1471⟩,⟨(R Z2399 u106 106),Z5855,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3241 63),Z7642,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,Z4873,Z704,Z704⟩,⟨(R u88 Z1650 88),(R Z5417 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2670,(R Z6667 u118 118),Z2670,Z2670⟩,⟨Z3418,(R Z7759 u34 34),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5151 u100 100),Z1129,Z1129⟩,⟨Z2015,(R Z5666 u100 100),Z2015,Z2015⟩,⟨Z2978,(R Z6990 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z298 u86 86),Z3829,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u82 Z1329 82),(R Z5255 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2244,(R Z5778 u100 100),Z2244,Z2244⟩,⟨Z3120,(R Z7356 u34 34),Z3120,Z3120⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4782 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1501,(R Z5352 u86 86),Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z5991 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7688 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4893,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6768,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,Z7807,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5175 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2049,(R (R Z5710 u100 100) u106 106),Z2049,Z2049⟩,⟨(R Z3015 u106 106),(R Z7036 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨Z1389,(R (R Z5276 u84 84) u100 100),Z1389,Z1389⟩,⟨Z2328,(R Z5801 u106 106),Z2328,Z2328⟩,⟨Z3177,(R Z7445 u34 34),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4816 u100 100),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1519,(R Z5372 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2570 113),(R Z6254 u34 34),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z7726,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1837,(R Z5548 u100 100),Z1837,Z1837⟩,⟨Z2806,(R Z6822 u104 104),Z2806,Z2806⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3735,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,(R (R Z5200 u84 84) u86 86),Z1274,Z1274⟩,⟨(R Z2133 u106 106),(R Z5732 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7130 u34 34) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1421,(R Z5302 u84 84),Z1421,Z1421⟩,⟨Z2366,Z5830,Z2366,Z2366⟩,⟨Z3215,(R Z7588 u34 34),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),(R Z4842 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1552 u86 86),(R Z5394 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2632 113),(R Z6555 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z7743 u34 34),Z3372,Z3372⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5087 u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1911,Z5584,Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z6843 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,(R Z5105 u100 100),Z978,Z978⟩,⟨Z1922,(R Z5601 u106 106),Z1922,Z1922⟩,⟨Z2871,(R Z6854 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z3745,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1287 u81 81),(R (R Z5206 u84 84) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2142,Z5738,Z2142,Z2142⟩,⟨Z3085,(R (R Z7135 u34 34) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4285 u86 86) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),(R Z5312 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2372 u48 48),(R Z5838 u106 106),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R Z3225 u118 118),(R Z7593 u34 34),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z689,Z4858,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5400 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6571,Z2645,Z2645⟩,⟨Z3380,(R (R Z7748 u34 34) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5136,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1959,Z5638,Z1959,Z1959⟩,⟨(R u113 Z2946 113),(R Z6961 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨Z1318,(R Z5236 u84 84),Z1318,Z1318⟩,⟨Z2218,(R Z5765 u100 100),Z2218,Z2218⟩,⟨Z3108,(R Z7333 u34 34),Z3108,Z3108⟩⟩,⟨⟨Z491,Z4766,Z491,Z491⟩,⟨Z1482,(R Z5337 u86 86),Z1482,Z1482⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5866,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3249 127),(R Z7647 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4880,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6703 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3456,(R (R Z7764 u34 34) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),Z5157,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5673 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2990,(R Z6995 u34 34),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z309 15),Z3843,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1334 82),(R (R Z5261 u84 84) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5787 u100 100),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u63 Z3127 63),(R Z7395 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4789 u86 86) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R Z5360 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7693 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5057 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z5534,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,Z6781,Z2757,Z2757⟩,⟨Z3514,(R Z7851 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3715,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5182,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2055 u48 48),(R Z5716 u100 100),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3024 63),Z7079,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3874,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1395,(R Z5283 u84 84),Z1395,Z1395⟩,⟨(R Z2344 u111 111),Z5814,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,(R Z7450 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4821,Z618,Z618⟩,⟨Z1529,(R (R Z5377 u86 86) u100 100),Z1529,Z1529⟩,⟨Z2594,Z6439,Z2594,Z2594⟩,⟨Z3323,(R Z7732 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5075 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z6829 u34 34),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z5113,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1928,(R Z5609 u100 100),Z1928,Z1928⟩,⟨(R Z2883 u24 24),(R Z6881 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,(R (R Z5215 u84 84) u106 106),Z1294,Z1294⟩,⟨Z2149,Z5750,Z2149,Z2149⟩,⟨Z3092,Z7149,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z450 65),(R Z4341 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),(R Z5318 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2382,(R Z5844 u106 106),Z2382,Z2382⟩,⟨(R u63 Z3232 63),Z7599,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4862 u100 100),Z693,Z693⟩,⟨Z1606,(R Z5405 u86 86),Z1606,Z1606⟩,⟨Z2655,Z6611,Z2655,Z2655⟩,⟨Z3395,(R (R (R Z7752 u34 34) u104 104) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,(R Z5141 u106 106),Z1084,Z1084⟩,⟨(R (R Z1974 u104 104) u118 118),Z5654,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z6978,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z286,Z3814,Z286,Z286⟩,⟨(R u82 Z1322 82),(R Z5244 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2230,(R (R Z5769 u100 100) u106 106),Z2230,Z2230⟩,⟨Z3112,(R Z7343 u34 34),Z3112,Z3112⟩⟩,⟨⟨Z502,(R Z4771 u84 84),Z502,Z502⟩,⟨Z1493,(R (R Z5342 u86 86) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z5903,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z7651 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4884 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5481 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6720,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3464,(R (R Z7768 u34 34) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,Z5163,Z1171,Z1171⟩,⟨Z2034,(R Z5692 u106 106),Z2034,Z2034⟩,⟨Z3002,(R (R Z6999 u34 34) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),Z3849,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5268 u84 84) u100 100),Z1364,Z1364⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5793,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u127 Z3152 127),(R Z7424 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4793 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1512,(R Z5364 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R Z6131 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z7698 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5061 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,Z5540,Z1824,Z1824⟩,⟨Z2773,Z6785,Z2773,Z2773⟩,Z3522⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3721,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1260,(R (R Z5193 u84 84) u86 86),Z1260,Z1260⟩,⟨Z2104,Z5722,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z7104,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3878,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1401,(R (R Z5293 u84 84) u106 106),Z1401,Z1401⟩,⟨Z2353,(R Z5820 u106 106),Z2353,Z2353⟩,⟨Z3200,Z7458,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4827,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R Z5382 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6515,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z7736 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z917,(R Z5079 u86 86),Z917,Z917⟩,⟨Z1893,(R Z5567 u106 106),Z1893,Z1893⟩,⟨(R u127 Z2834 127),Z6835,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5120 u106 106),Z1025,Z1025⟩,⟨Z1938,(R Z5615 u100 100),Z1938,Z1938⟩,⟨(R u88 Z2903 88),Z6917,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,⟨Z1301,(R Z5223 u84 84),Z1301,Z1301⟩,⟨Z2159,(R Z5755 u100 100),Z2159,Z2159⟩,⟨Z3096,(R Z7161 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z478,(R Z4661 u106 106),Z478,Z478⟩,⟨Z1454,(R Z5325 u86 86),Z1454,Z1454⟩,⟨(R u112 Z2389 112),(R Z5851 u106 106),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u63 Z3237 63),Z7638,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z4867 u100 100),Z697,Z697⟩,⟨(R Z1630 u24 24),(R Z5410 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2666,Z6655,Z2666,Z2666⟩,⟨Z3413,(R Z7756 u34 34),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5148 u100 100),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1980,(R Z5663 u100 100),Z1980,Z1980⟩,⟨Z2966,(R Z6985 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z295,Z3826,Z295,Z295⟩,⟨Z1326,(R (R Z5248 u84 84) u100 100),Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z5774 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3117,(R Z7351 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z530 15),(R Z4775 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,(R Z5349 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2516 49),Z5923,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3261 127),Z7684,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4889,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,(R Z5492 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6735,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z7786,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),Z5170,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2042,Z5707,Z2042,Z2042⟩,⟨(R Z3012 u106 106),(R Z7019 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R (R Z5272 u84 84) u100 100),Z1376,Z1376⟩,⟨Z2319,(R Z5797 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z7441,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4804,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1516,(R Z5368 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7715 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5065 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R (R Z5544 u100 100) u106 106),Z1828,Z1828⟩,⟨Z2777,Z6812,Z2777,Z2777⟩,Z3534⟩⟩,⟨⟨⟨Z194,Z3727,Z194,Z194⟩,⟨Z1267,(R (R Z5197 u84 84) u86 86),Z1267,Z1267⟩,⟨Z2122,Z5726,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7121 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3882,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1409,(R Z5298 u84 84),Z1409,Z1409⟩,⟨Z2357,Z5825,Z2357,Z2357⟩,⟨Z3209,(R Z7488 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),Z4836,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u86 86),(R Z5389 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2622 113),(R (R Z6543 u34 34) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R Z7740 u34 34),Z3353,Z3353⟩⟩,⟨⟨Z941,(R Z5083 u86 86),Z941,Z941⟩,⟨Z1900,Z5575,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z6840 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5128 u100 100),Z1049,Z1049⟩,⟨Z1948,Z5626,Z1948,Z1948⟩,⟨(R u49 Z2921 49),Z6929,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z269,Z3794,Z269,Z269⟩,⟨Z1311,(R (R Z5228 u84 84) u106 106),Z1311,Z1311⟩,⟨Z2210,(R Z5760 u100 100),Z2210,Z2210⟩,⟨Z3101,(R Z7297 u34 34),Z3101,Z3101⟩⟩,⟨⟨Z484,Z4757,Z484,Z484⟩,⟨Z1478,(R Z5329 u86 86),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7643 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨(R Z1655 u80 80),(R Z5424 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2671,Z6675,Z2671,Z2671⟩,⟨Z3420,(R Z7760 u34 34),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3677,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1153 u24 24),(R Z5152 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5667 u100 100),Z2016,Z2016⟩,⟨Z2981,Z6991,Z2981,Z2981⟩⟩,⟨⟨(R Z299 u86 86),Z3830,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1330,(R Z5256 u84 84),Z1330,Z1330⟩,⟨Z2245,(R Z5780 u100 100),Z2245,Z2245⟩,⟨Z3121,(R Z7359 u34 34),Z3121,Z3121⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4783 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1502,(R (R Z5353 u86 86) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2525 113),Z5995,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7689 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4896,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R Z5525 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6769 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z7822 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5176 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2051 u48 48),(R Z5711 u100 100),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3016 u106 106),(R Z7058 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1390,(R Z5277 u84 84),Z1390,Z1390⟩,⟨Z2329,Z5802,Z2329,Z2329⟩,⟨Z3182,(R (R Z7446 u34 34) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4817,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1520,(R (R Z5373 u86 86) u100 100),Z1520,Z1520⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6255 u34 34),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3318,Z7727,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,(R Z5549 u100 100),Z1838,Z1838⟩,⟨(R u63 Z2808 63),Z6824,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u81 81),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,(R Z7131 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1423 76),(R Z5304 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2367,Z5831,Z2367,Z2367⟩,⟨Z3216,(R Z7589 u34 34),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z660 79),(R Z4849 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6557 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,(R Z7744 u34 34),Z3373,Z3373⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5092 u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1912,Z5585,Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z6844 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z5106,Z979,Z979⟩,⟨Z1923,Z5606,Z1923,Z1923⟩,⟨Z2873,(R Z6866 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,(R (R Z5207 u84 84) u86 86),Z1288,Z1288⟩,⟨Z2143,Z5740,Z2143,Z2143⟩,⟨Z3086,(R Z7136 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4287 u86 86) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),(R Z5313 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u112 Z2376 112),(R Z5840 u106 106),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3227 u118 118),(R Z7594 u34 34),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z690,(R Z4859 u100 100),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5401 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨Z3392,(R (R Z7749 u34 34) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5137,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1968,Z5640,Z1968,Z1968⟩,⟨(R u113 Z2947 113),Z6965,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z277,Z3810,Z277,Z277⟩,⟨(R u82 Z1319 82),(R (R Z5237 u84 84) u100 100),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2219,(R Z5766 u100 100),Z2219,Z2219⟩,⟨Z3109,(R Z7336 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z496 76),Z4767,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1483,(R Z5338 u86 86),Z1483,Z1483⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z5867,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3250 127),(R Z7648 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4881,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6715,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3458,(R Z7765 u34 34),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R Z5158 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u111 111),Z5679,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2992,(R Z6996 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),Z3845,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1337,(R Z5265 u84 84),Z1337,Z1337⟩,⟨(R u112 Z2274 112),(R Z5788 u100 100),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3128 63),Z7412,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4790 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1509,(R Z5361 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6083,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7694 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5058 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R Z5535 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z6782,Z2767,Z2767⟩,⟨Z3515,(R Z7852 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z1235,Z5185,Z1235,Z1235⟩,⟨(R Z2056 u48 48),(R Z5718 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u63 Z3025 63),(R Z7097 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3875,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1396,(R Z5284 u84 84),Z1396,Z1396⟩,⟨(R Z2345 u111 111),Z5816,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,(R (R Z7451 u34 34) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4823,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,(R (R Z5379 u86 86) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2595 49),(R Z6455 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7733 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5076 u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1873,Z5558,Z1873,Z1873⟩,⟨(R u63 Z2823 63),Z6830,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z5116,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1932,(R (R Z5610 u100 100) u106 106),Z1932,Z1932⟩,⟨(R Z2884 u24 24),Z6888,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1295,(R Z5220 u84 84),Z1295,Z1295⟩,⟨Z2152,Z5752,Z2152,Z2152⟩,⟨Z3093,(R Z7152 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4416,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1442 u84 84),(R Z5319 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2383,(R Z5845 u106 106),Z2383,Z2383⟩,⟨(R u63 Z3233 63),Z7606,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R Z4863 u100 100),Z694,Z694⟩,⟨(R Z1627 u24 24),(R Z5406 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2656,Z6619,Z2656,Z2656⟩,⟨Z3397,(R (R Z7753 u34 34) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3660,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1085,Z5142,Z1085,Z1085⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5656 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6979,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,⟨(R u82 Z1323 82),(R Z5245 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2235,(R (R Z5771 u100 100) u106 106),Z2235,Z2235⟩,⟨Z3114,Z7344,Z3114,Z3114⟩⟩,⟨⟨(R Z510 u106 106),(R Z4772 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1494,(R Z5343 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2512 49),Z5907,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3256 127),(R Z7668 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4886 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5488 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2700,(R Z6721 u34 34),Z2700,Z2700⟩,⟨Z3465,(R Z7769 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,Z5164,Z1174,Z1174⟩,⟨Z2036,Z5693,Z2036,Z2036⟩,⟨Z3004,(R Z7000 u34 34),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5269 u84 84) u100 100),Z1366,Z1366⟩,⟨Z2295,Z5794,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7426,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4796 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1513,(R Z5365 u86 86),Z1513,Z1513⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6135,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3295 127),Z7702,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5062 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1825,Z5541,Z1825,Z1825⟩,⟨Z2774,(R Z6786 u104 104),Z2774,Z2774⟩,Z3524⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3722,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1262,(R (R Z5194 u84 84) u86 86),Z1262,Z1262⟩,⟨Z2107,Z5723,Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z7105 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1403,(R (R Z5295 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2354,(R Z5821 u106 106),Z2354,Z2354⟩,⟨Z3201,Z7462,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4828 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1538,(R (R Z5383 u86 86) u106 106),Z1538,Z1538⟩,⟨(R u49 Z2610 49),Z6519,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R Z7737 u34 34),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z5080 u86 86),Z922,Z922⟩,⟨Z1894,(R Z5569 u106 106),Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6836,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z5121,Z1031,Z1031⟩,⟨Z1939,(R Z5618 u106 106),Z1939,Z1939⟩,⟨(R (R Z2906 u104 104) u118 118),Z6920,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z263,Z3774,Z263,Z263⟩,⟨Z1304,(R Z5224 u84 84),Z1304,Z1304⟩,⟨(R Z2162 u34 34),(R Z5756 u100 100),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3097,(R Z7170 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R Z480 u12 12),(R Z4751 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1455,(R Z5326 u86 86),Z1455,Z1455⟩,⟨(R u112 Z2390 112),(R Z5852 u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3238 63),Z7640,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,Z4868,Z702,Z702⟩,⟨(R Z1631 u24 24),(R Z5415 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2667,Z6659,Z2667,Z2667⟩,⟨Z3415,(R (R Z7757 u34 34) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1100 u24 24),(R Z5149 u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2001,(R Z5664 u100 100),Z2001,Z2001⟩,⟨Z2968,Z6988,Z2968,Z2968⟩⟩,⟨⟨(R Z296 u86 86),Z3827,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1327,(R Z5249 u84 84),Z1327,Z1327⟩,⟨(R Z2241 u111 111),(R Z5776 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3118,(R Z7354 u34 34),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4777 u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z5350 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z5931,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7685 u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4891,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,(R Z5493 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R Z6738 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,(R Z7794 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5172 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2043,(R Z5708 u100 100),Z2043,Z2043⟩,⟨Z3013,Z7026,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5274 u84 84) u100 100),Z1381,Z1381⟩,⟨Z2326,(R Z5799 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z7443,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4806 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1517,(R Z5370 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5066 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1835,(R Z5545 u100 100),Z1835,Z1835⟩,⟨Z2778,Z6817,Z2778,Z2778⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3729,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1268,(R (R (R Z5198 u84 84) u86 86) u100 100),Z1268,Z1268⟩,⟨(R Z2130 u106 106),Z5730,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7128 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1412,(R Z5300 u84 84),Z1412,Z1412⟩,⟨Z2358,Z5826,Z2358,Z2358⟩,⟨Z3210,(R Z7578 u34 34),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R Z4839 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1548 u86 86),(R (R Z5390 u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2623 113),(R Z6547 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R (R Z7741 u34 34) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z5085 u86 86),Z960,Z960⟩,⟨Z1901,Z5578,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R (R Z6841 u34 34) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,Z5129,Z1063,Z1063⟩,⟨(R Z1950 u34 34),(R Z5635 u106 106),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u49 Z2932 49),(R Z6936 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z270,Z3795,Z270,Z270⟩,⟨Z1315,(R Z5232 u84 84),Z1315,Z1315⟩,⟨Z2212,(R (R Z5761 u100 100) u106 106),Z2212,Z2212⟩,⟨Z3105,Z7304,Z3105,Z3105⟩⟩,⟨⟨(R Z485 u12 12),(R Z4758 u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1479,(R (R Z5330 u86 86) u100 100),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5860,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7644 u34 34),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,Z4875,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z6683 u118 118),Z2678,Z2678⟩,⟨Z3451,(R (R Z7761 u34 34) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨(R Z1154 u24 24),(R Z5154 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5669 u100 100),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2984,(R Z6992 u34 34),Z2984,Z2984⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨(R u82 Z1331 82),(R Z5257 u84 84),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2250,(R Z5781 u100 100),Z2250,Z2250⟩,⟨Z3122,(R (R Z7360 u34 34) u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4785 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,(R Z5354 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6011,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z7690 u34 34) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4897,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5530,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6772 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3509,(R (R Z7828 u104 104) u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z147,Z3707,Z147,Z147⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5177 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2052 u48 48),(R Z5712 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3017 u106 106),(R Z7072 u34 34),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1392,(R (R Z5278 u84 84) u106 106),Z1392,Z1392⟩,⟨Z2330,Z5804,Z2330,Z2330⟩,⟨Z3188,(R Z7447 u34 34),Z3188,Z3188⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4818,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1525,(R (R Z5374 u86 86) u100 100),Z1525,Z1525⟩,⟨(R u113 Z2575 113),(R Z6311 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,Z7729,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1840 u34 34),(R Z5550 u100 100),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u63 Z2811 63),Z6826,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u81 81),(R (R Z5202 u84 84) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2135,(R Z5735 u106 106),Z2135,Z2135⟩,⟨Z3071,(R Z7132 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4191 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R Z5305 u84 84),Z1424,Z1424⟩,⟨Z2368,Z5835,Z2368,Z2368⟩,⟨Z3219,(R (R Z7590 u34 34) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z669,Z4850,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6559 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7745 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5093,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1918,Z5586,Z1918,Z1918⟩,⟨Z2855,(R Z6845 u34 34),Z2855,Z2855⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30718 ok30718)
