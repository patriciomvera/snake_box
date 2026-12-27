import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32769 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293523) (lf 1098986069003206724) (lf 90117)) (node (lf 11142328850567594852366) (lf 1008901980485435432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 134155384815628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250566708) (lf 81366679322644) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751532957843482) (lf 123156980039726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218715) (lf 1004423674323501094) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 801731996492808228) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 927851485340483656) (lf 1237015) (lf 1237015)) (node (lf 127007486189767) (lf 963882483865796680) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852630117) (lf 108858027147334) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 1044956066809085988) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 8855337954478412857360) (lf 1564833) (lf 1564833)) (node (lf 120960038027460) (lf 131956025983066) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846250187) (lf 81366276538380) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 1044950569250865194) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3293533) (lf 1044946171204337738) (lf 1335435)) (node (lf 32439284441139) (lf 900825483422728232) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 1004423673115541524) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 747678909252026388) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 864780748316999696) (lf 5301723143) (lf 5301723143)) (node (lf 516151) (lf 981894675969933364) (lf 516151) (lf 516151)) (node (lf 778327) (lf 882803389875388466) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 118753161723940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 729109) (lf 1080977171206242382) (lf 729109) (lf 729109)) (node (lf 48933703852103) (lf 8265105225299742343240) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 972888576562495562) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 101166210482214) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 123154966773776) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 9298239996915272777818) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 107756703219724) (lf 7449731119) (lf 7449731119)) (node (lf 3473719) (lf 945853783786258482) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3211625) (lf 127550597431376) (lf 1105927)) (node (lf 64324987412501) (lf 119860458373160) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454570696) (lf 108864469516324) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710125199448) (lf 9002812830075578630164) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10035389081661512728588) (lf 100060054863912) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 581699) (lf 1080987063388209204) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 12348809296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105595) (lf 120958627840036) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 119310502125765) (lf 16107798640) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500754985) (lf 122610311200848) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 9002956955159259398182) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1008892084880736284) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 81370235961356) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186193) (lf 118753161723916) (lf 70926084186193) (lf 70926084186193)) (node (lf 3178821) (lf 972886383511928902) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086343) (lf 3539313) (lf 4899086343) (lf 4899086343)) (node (lf 100617327796375) (lf 1008923970718318632) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 127550328922148) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 9002902902068126203924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 105564055535668) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 8265042170506912530496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 107757508788287) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 1044943972181000228) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 900799095143563280) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519691862294538) (lf 123159127523406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835899593) (lf 1004423677678944344) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 12348915754) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 8043708243428550230044) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605092909203) (lf 5369225228) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 111056043720716) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 1098997068683182168) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3473751) (lf 1098986069003436100) (lf 155659)) (node (lf 16040452239) (lf 13690634280) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 122605478952980) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 81369229459476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 138001260109979) (lf 927841584031383604) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218701) (lf 1099000915765919782) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846250203) (lf 945847186716147748) (lf 16846250203) (lf 16846250203))) (node (node (lf 712727) (lf 1080973872671359048) (lf 712727) (lf 712727)) (node (lf 127008023109831) (lf 1117004871196672072) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 972886377539240006) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 801731996492840998) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564827) (lf 981896878617214992) (lf 1564827) (lf 1564827)) (node (lf 120960038027460) (lf 136354475212896) (lf 120960038027460) (lf 120960038027460)) (node (lf 13429788193594314408036) (lf 101165002031116) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 891813893235064882) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3408225) (lf 1044946171472969802) (lf 106501)) (node (lf 92487031319405306755432466) (lf 963875879145439272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288969) (lf 122605479493652) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 909808493555695636) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 9664225296) (lf 11745239183) (lf 11745239183)) (node (lf 1564855) (lf 1671220) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 882803388063301668) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 5973286983) (lf 9150566955237920948296) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 111063493083210) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1098979475289178150) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 8265105194513416765456) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 105013293342740) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 118753161674764) (lf 16175194287) (lf 16175194287)) (node (lf 3391803) (lf 97863783284786) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 1044950569519480914) (lf 2617368583)) (node (lf 1387172460461703188) (lf 138552156323880) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398278171) (lf 122609103093796) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 972878684514615316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422724115) (lf 1335336) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 1008918478931623990) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 118759604609112) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 891820483057057828) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 837748699420753936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874296258756) (lf 1008923977966157910) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129453998121) (lf 12818677840) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490073) (lf 9003056034351061729318) (lf 3490073) (lf 3490073))) (node (node (lf 10773132748219717271556) (lf 10469408796) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12396716473473078722576) (lf 14965571596) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248952553) (lf 107764488110092) (lf 17248952553) (lf 17248952553)) (node (lf 3293509) (lf 972888582535184458) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598033) (lf 3309941) (lf 598033) (lf 598033)) (node (lf 9076653869361651925142) (lf 1135030259721961512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 134148203995172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 972858889278717972) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946329107) (lf 117658683621428) (lf 1946329107) (lf 1946329107)) (node (lf 1026930679425286276) (lf 1008918479602712640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 111057922768932) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 1080943082922737680) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 8043744299713359953998) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110461640) (lf 122610042896472) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260709) (lf 1044942872669356074) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981061849222) (lf 123155772080156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 115455096930316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 127550328799244) (lf 16846315731) (lf 16846315731)) (node (lf 3490127) (lf 127555697737832) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 990900775847329862) (lf 1138821)) (node (lf 1433745) (lf 123151745187880) (lf 1433745) (lf 1433745)) (node (lf 135804116066455) (lf 1004410478975811604) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555110105316) (lf 1098959680723779604) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1206980094170578948) (lf 3441023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2072763) (lf 112162668757044) (lf 2072763) (lf 2072763)) (node (lf 1135030266232520908) (lf 12818448426) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072701) (lf 91266713174052) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 1671363) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 1044943972181205062) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 1044926379994726438) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 1135019265948090384) (lf 1826967) (lf 1826967)) (node (lf 61028331806791) (lf 138555109113976) (lf 61028331806791) (lf 61028331806791)) (node (lf 1639378441399517284) (lf 945837291111350284) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309875) (lf 1044936280565940274) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 115455969345616) (lf 1409392645)) (node (lf 133602945163411) (lf 927851479636181032) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709622509769) (lf 12818137124) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 1098959680723828756) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 11745222791) (lf 11745222791)) (node (lf 1441222253865320480) (lf 1008919572671742004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 53332555735073) (lf 97863783407666) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056891) (lf 1044932977064558628) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 16912769148) (lf 3959644179) (lf 3959644179)) (node (lf 5436416069) (lf 963883583645859918) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 891803991053746214) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 8855446040869469945872) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434569) (lf 107764958093380) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 801731996492808204) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 1098976173398786098) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 1044953868054364248) (lf 11208351879)) (node (lf 65424633258023) (lf 1080977167783411752) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 14965932068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 1098979474081218580) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 123156241842216) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259681833026) (lf 109963645616186) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 942183) (lf 12819300460) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 1044942872669356068) (lf 2056383) (lf 2056383))) (node (node (lf 10477894764999764770828) (lf 927820693310341136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127557845983430) (lf 1008926176989413466) (lf 127557845983430) (lf 127557845983430)) (node (lf 108807456308923179341512744) (lf 134155384815696) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440925) (lf 97861903990826) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 7600959364060951412764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026183699) (lf 14966784012) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 118759604551692) (lf 7852679251) (lf 7852679251)) (node (lf 3227975) (lf 115461069619280) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 12886417590) (lf 105564793733166) (lf 12886417590) (lf 12886417590)) (node (lf 53332555816989) (lf 122607895887910) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 1098959680724140052) (lf 8389615731) (lf 8389615731))) (node (node (lf 3557007381) (lf 12483584058) (lf 3557007381) (lf 3557007381)) (node (lf 56630687948871) (lf 123158187999296) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 1044942872669577284) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 127550328799268) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 918839886764048400) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 8855446074954330406990) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 120953527591004) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 972888576092618794) (lf 3211559) (lf 3211559))) (node (node (lf 7046766631) (lf 8265105201110486532124) (lf 7046766631) (lf 7046766631)) (node (lf 48934106587207) (lf 120952655151116) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 115455969345548) (lf 2007157) (lf 2007157)) (node (lf 3244369) (lf 7969885260326791331908) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8560235114981610897478) (lf 1204359)) (node (lf 1974465) (lf 900822184887795752) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061472918) (lf 81370236452884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 3154255887) (lf 3154255887)) (node (lf 2072733) (lf 1080969471201902644) (lf 2072733) (lf 2072733)) (node (lf 1135030266232406172) (lf 14966161450) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 68727329366109) (lf 107756703268900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 131955086876784) (lf 14429905047) (lf 14429905047)) (node (lf 44535120453701) (lf 131954818023496) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 8117369124431514189862) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 8855446079352376918102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 91262015537164) (lf 7584211023) (lf 7584211023)) (node (lf 3506485) (lf 9002893911361545863218) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 1098997064119550032) (lf 4630683653)) (node (lf 1089973376418857106) (lf 1080973869248479272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1117015867454570696) (lf 12819300388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259515496) (lf 801722102901522452) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (node (lf 1581217) (lf 15033172020) (lf 1581217) (lf 1581217)) (node (lf 106390194929471083827036192) (lf 107764488331332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 108863999754276) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1135039058432458864) (lf 12550643867) (lf 12550643867)) (node (lf 57730333810761) (lf 1117005970976735310) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 118753631862864) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 990883183661285414) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 62127843434513) (lf 115461539487826) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1098969576328445964) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 1044942878038360132) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 16107044904) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 122610042732580) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641107641) (lf 9002893894868871446548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 138546787147816) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 138550948364346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 106994141370981130044981282) (lf 134155385372788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 108857020432420) (lf 1958111) (lf 1958111))) (node (node (lf 10537361557) (lf 1134986279256391696) (lf 10537361557) (lf 10537361557)) (node (lf 58829979607051) (lf 1117015866581385312) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404873) (lf 115455969452114) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359007) (lf 12348686378) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 13691486236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512453668770955282) (lf 108858027065356) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 134152767569932) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 12348915792) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033287691) (lf 3539321) (lf 5033287691) (lf 5033287691)) (node (lf 136352328261814) (lf 13691633710) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567305453124927516) (lf 1004413778718703654) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255266907) (lf 1044916484659019796) (lf 8255266907) (lf 8255266907))) (node (node (lf 10470203538) (lf 12886237248) (lf 10470203538) (lf 10470203538)) (node (lf 98531217785703672605851654) (lf 8043744292016778559552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 115455969345572) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 7600959357463881646096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634004080183119200394) (lf 131955757547606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 127550597431391) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 120952453726250) (lf 3162411) (lf 3162411))) (node (node (lf 10994736881380117200906) (lf 900815587817930792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426781003847) (lf 12818677772) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389300) (lf 1098997064119549964) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3162451) (lf 972885277557784644) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 8560262135479863541828) (lf 155653)) (node (lf 11142328850567594819598) (lf 1135002771930857512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 105013292859412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 101165002162196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 111061010333835) (lf 3416479) (lf 111061010333835) (lf 111061010333835)) (node (lf 12550824091) (lf 131953073193006) (lf 12550824091) (lf 12550824091)) (node (lf 123709890977949) (lf 1044957720237375526) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 101166210138148) (lf 16980598971) (lf 16980598971))) (node (node (lf 188435) (lf 13422362659) (lf 188435) (lf 188435)) (node (lf 113812943986823) (lf 981896882375311432) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693637) (lf 122608834707526) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 127550597431332) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 927853683088670736) (lf 1826977) (lf 1826977)) (node (lf 120960038027460) (lf 136354072559706) (lf 120960038027460) (lf 120960038027460)) (node (lf 137454927306954) (lf 747678904554258444) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359023) (lf 115455969345578) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3342685) (lf 111057922818122) (lf 1335443)) (node (lf 32439150206995) (lf 112163071459368) (lf 32439150206995) (lf 32439150206995)) (node (lf 5973401673) (lf 1044916484390510612) (lf 5973401673) (lf 5973401673)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 900809545336029200) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 1008916274136809524) (lf 516143) (lf 516143)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 127550328487972) (lf 16980599029) (lf 16980599029))) (node (node (lf 729121) (lf 14631067738) (lf 729121) (lf 729121)) (node (lf 57729796874311) (lf 9150548940839411433544) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1004421477716131914) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 131951059927056) (lf 270353) (lf 270353)) (node (lf 131405532684431) (lf 9298240000213807661152) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 108856349065228) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 972875381953134642) (lf 3506487) (lf 3506487)))) (node (node (node (lf 188423) (lf 3228009) (lf 1099005860212703312) (lf 188423)) (node (lf 64324987297813) (lf 123158993305640) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354476007624) (lf 108858027065380) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554793) (lf 882806691967041556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10738606222) (lf 105564055535656) (lf 10738606222) (lf 10738606222)) (node (lf 614467) (lf 918844287360761910) (lf 614467) (lf 614467)) (node (lf 9445746397716005191840) (lf 14966784080) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105591) (lf 127555697704996) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 8264843985735028801552) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147973) (lf 16644669560) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 127550328922192) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326229) (lf 8560262118987189125158) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1080949679992406044) (lf 1368227) (lf 1368227)) (node (lf 12396716473473078771784) (lf 122605478772748) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577380161132323242064) (lf 101167015542796) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195205) (lf 1044943977549987910) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335879) (lf 3539315) (lf 335879) (lf 335879)) (node (lf 135801968418983) (lf 1008926169741606952) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 7248273444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360920) (lf 909808493958610964) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161436819) (lf 13691543604) (lf 14161436819) (lf 14161436819)) (node (lf 1026932878649893058) (lf 8855337980866691924032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 107758515519556) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 108858899480612) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832378013) (lf 112159850135568) (lf 14832378013) (lf 14832378013)) (node (lf 120410416455883) (lf 131955220676686) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1044953867785855064) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 134152767569962) (lf 3178789) (lf 3178789))) (node (node (lf 819750800901554310) (lf 8265069172313467502620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361344659) (lf 12818448396) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 115454224498700) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 1044956072177893468) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 909835981749305414) (lf 286739)) (node (lf 131403384938639) (lf 113254932578344) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 1004400583371014164) (lf 119311441649815) (lf 119311441649815)) (node (lf 138555110105330) (lf 972858889278357524) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998078618) (lf 12214255668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890863261) (lf 12819300394) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846250171) (lf 972868784883023908) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 113263389204558) (lf 3691175955) (lf 3691175955)) (node (lf 118211393151111) (lf 113263120072776) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 1004421477447696454) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 101166210170918) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1008918476381487120) (lf 1826971) (lf 1826971)) (node (lf 14765629636) (lf 138553498501216) (lf 14765629636) (lf 14765629636)) (node (lf 13429788193594314408036) (lf 882786895388639244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 101167015788594) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3440993) (lf 972892974139195472) (lf 172037)) (node (lf 92487031319406406267060242) (lf 1008911876090232872) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120967257) (lf 1098959680724262932) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 81369229508628) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 963859940119330832) (lf 13892722831) (lf 13892722831)) (node (lf 1564847) (lf 119860458373172) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1004421476105519154) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 891810587452260388) (lf 17249050845) (lf 17249050845))) (node (node (lf 1946378251) (lf 16107462768) (lf 1946378251) (lf 1946378251)) (node (lf 7047028807) (lf 8855446071655795523656) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 111057922941002) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 9150548910053085855760) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 14965792804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 127550328438796) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 1098976173398556722) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 9003056058540317540434) (lf 4764852231)) (node (lf 1387172460461588500) (lf 13825065000) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 67626206978123) (lf 5369225252) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 990893083024130068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 119852807553059) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 113261912113206) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 122610043519064) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 107757508788260) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 864770297587630096) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 1080981572004216918) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500509225) (lf 7248535632) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522841) (lf 1098969576329019430) (lf 3522841) (lf 3522841))) (node (node (lf 10773348927599102173218) (lf 105563585773596) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1728595) (lf 122606686879756) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 108863999754252) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342661) (lf 1044946176573243466) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282961) (lf 3342709) (lf 4899282961) (lf 4899282961)) (node (lf 9076653869361651826838) (lf 11677368366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 990873288056635412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3556941843) (lf 123156241842228) (lf 3556941843) (lf 3556941843)) (node (lf 1026932878448541828) (lf 113262583201856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 972885278027612228) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 115454224498724) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 7379517363785671557136) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 8265105228598277226574) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129425608) (lf 1098997064119607384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309861) (lf 909835981346619434) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 131951865233436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 122609640030220) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 7248412684) (lf 16846315699) (lf 16846315699)) (node (lf 3539279) (lf 1099005864776204392) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1044943972181082182) (lf 1204357)) (node (lf 1974447) (lf 131948911951912) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571270) (lf 1004411578487455764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 747678904822841364) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094371930116) (lf 3506559) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16980074653) (lf 900825483422728244) (lf 16980074653) (lf 16980074653)) (node (lf 1008927827197264028) (lf 6375997482) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 68727732084845) (lf 1098969576328445988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 119860458971226) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134155989721284) (lf 108858899685446) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227907) (lf 1098969576328478758) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 113259361976336) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868452) (lf 1044916484389896204) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326259) (lf 101167016017970) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 1098993765584617552) (lf 2483134469)) (node (lf 837769598262853778) (lf 13422362664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930391) (lf 14965620772) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 828760197903564820) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 85764591607836) (lf 13892706439) (lf 13892706439)) (node (lf 1441222253865320480) (lf 1080977167783411764) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106390194929471084095537232) (lf 122607492759602) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 97863783039012) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 981897982155374670) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 115454224498751) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 9002920926362240368678) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 9150593946049359642640) (lf 15100813457) (lf 15100813457)) (node (lf 44535523123217) (lf 122608834625599) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 101166210138124) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 891820490707484740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1098997064119713880) (lf 13355835527)) (node (lf 11437512784544503578646) (lf 14362001448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 115461539381284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 7305793440084505690132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 123151745310760) (lf 10134659219) (lf 10134659219)) (node (lf 1459205866317692932) (lf 113262180548666) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 942187) (lf 14966784108) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 107759387836452) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875818004) (lf 9664004112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127557845983428) (lf 1080983771027472474) (lf 127557845983428) (lf 127557845983428)) (node (lf 108807751456828358694338600) (lf 1004421478253002834) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 1098976173398310954) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 107758515421196) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 120958627840012) (lf 7852679219) (lf 7852679219)) (node (lf 3260743) (lf 118759604551760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 136352328261814) (lf 918844286823890990) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 882796792805621798) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 8560235087493820203028) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 1080966176089964602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 47834057990151) (lf 131954281152576) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 107759388057668) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 7248412708) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 105562780467216) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 9150666037728258162766) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255283307) (lf 122610311331932) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 1044946171204288554) (lf 3309863) (lf 3309863))) (node (node (lf 7046766629) (lf 8265123215508996046876) (lf 7046766629) (lf 7046766629)) (node (lf 65426915254355) (lf 122610311200780) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329415221) (lf 1098993765584617484) (lf 68727329415221) (lf 68727329415221)) (node (lf 3260753) (lf 8560181070686570725444) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 8560262136579375169606) (lf 1335431)) (node (lf 1974417) (lf 12482723880) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 122605479264276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 747678907372978196) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301739535) (lf 702640711203520528) (lf 5301739535) (lf 5301739535)) (node (lf 138551351525532) (lf 112163608395828) (lf 138551351525532) (lf 138551351525532)) (node (lf 1826911) (lf 134148203995178) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 108856349114404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 188437) (lf 13825064995) (lf 188437) (lf 188437)) (node (lf 48933166964805) (lf 136352864600136) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 111063492853834) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 801732000385220646) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 9150512881256066826256) (lf 270365) (lf 270365)) (node (lf 100949364644899552838074382) (lf 9150593984532266614870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 2818867212) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 891810588123512882) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 1044956066809086032) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 113263388508200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159866687688) (lf 14966784036) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710259515480) (lf 7969795161945964691476) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1140973581) (lf 1008895937198424092) (lf 1140973581) (lf 1140973581)) (node (lf 2105537) (lf 16107044916) (lf 2105537) (lf 2105537)) (node (lf 141302345474265) (lf 122608701341764) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007711) (lf 111063023042596) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 702640709391581200) (lf 14698127515) (lf 14698127515)) (node (lf 5973352521) (lf 14362968150) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 122610042732624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 1044926379995037734) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 112160655343644) (lf 303139) (lf 303139)) (node (lf 62128917192777) (lf 122610311200831) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 12348375052) (lf 62129856913489) (lf 62129856913489)) (node (lf 3506497) (lf 107764488437828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 891803995751956615) (lf 3457393) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 135802102669491) (lf 16643981352) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 120959097602084) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185305) (lf 891794095449096212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 900815587818102830) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 918844288031850560) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 891820484734795844) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 945864778902454308) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 7379481334988652527632) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519692063694914) (lf 1117024662674407536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835915977) (lf 122609640243282) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440927) (lf 118759604551722) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952352403462) (lf 963882480913006620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102158438020456222074355730) (lf 122608834625548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111830139851395719213236274) (lf 107757508788236) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195211) (lf 134152767570000) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 16644571321) (lf 113261375242286) (lf 16644571321) (lf 16644571321)) (node (lf 12839492374438441861148) (lf 122606687223846) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803))) (node (node (lf 10000416900) (lf 1008911880586788928) (lf 10000416900) (lf 10000416900)) (node (lf 98531217821732469624815622) (lf 8265123235300205346880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 909835989198389318) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 1044953867785797668) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 109960827043856) (lf 1319067) (lf 1319067)) (node (lf 8634058123378647646346) (lf 136353804124246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 1099005860212703327) (lf 8255266891) (lf 8255266891)) (node (lf 3195179) (lf 127550328799274) (lf 3195179) (lf 3195179))) (node (node (lf 1433647) (lf 927837185984806952) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 7248535564) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681396) (lf 127550597431308) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3195219) (lf 990899676335702084) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 1044942872938086468) (lf 90119)) (node (lf 11745419407) (lf 105557411659816) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 122605478903828) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 882786895388770324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 16845856947) (lf 136351119769646) (lf 16845856947) (lf 16845856947)) (node (lf 139103053766861) (lf 122606687453222) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846315739) (lf 891803990382395428) (lf 16846315739) (lf 16846315739))) (node (node (lf 188423) (lf 13422362691) (lf 188423) (lf 188423)) (node (lf 127008023060679) (lf 1008918480139583560) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 945864779774967878) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 1099005860212703268) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 13691387920) (lf 1269911) (lf 1269911)) (node (lf 13758972100) (lf 138553095848026) (lf 13758972100) (lf 13758972100)) (node (lf 68727060930667) (lf 81366679191564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 1099005860212703274) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1098989367538090058) (lf 7158066364012550996100)) (node (lf 63225878454323) (lf 927847081589604392) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120901719) (lf 105013293449236) (lf 8120901719) (lf 8120901719)) (node (lf 16712130743) (lf 801722100888190996) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 9731956875) (lf 9731956875)) (node (lf 1581247) (lf 1080973869248479284) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 1004411580500721714) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 134148203560996) (lf 16980599005) (lf 16980599005))) (node (node (lf 1261056276323024916) (lf 15033720928) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 5436416071) (lf 8265123239698251857992) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1004423676739420234) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1044936279760633894) (lf 3211529) (lf 3211529))) (node (node (lf 532513) (lf 136349106503696) (lf 532513) (lf 532513)) (node (lf 1071978770998051014) (lf 9298276037806919712880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 5369004044) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 990889780731052082) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3260777) (lf 134148204101712) (lf 319495)) (node (lf 1387137825643986964) (lf 131955086458920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 122608834625572) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 891813891221798932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 109962102112296) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 109963377180726) (lf 680003) (lf 680003)) (node (lf 1153045214564941984) (lf 122609640865874) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 12348915748) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 79168327188496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906183) (lf 16913105020) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 127558314950736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 8560280133385698639910) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502259728) (lf 12818087948) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13577380161132323209296) (lf 97861903990796) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3227973) (lf 108864000065606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 139269) (lf 3178869) (lf 139269) (lf 139269)) (node (lf 7010591510958326464662) (lf 1080987063388209192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 7248535588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 909808495837659156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 113260637044788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 918844288368394372) (lf 13691781184) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 122608700489796) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1098987168514752548) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345237) (lf 927820693310439440) (lf 14832345237) (lf 14832345237)) (node (lf 129206509478091) (lf 136353267253326) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063176) (lf 1044957723592818776) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 909834881834975274) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981531652258) (lf 117658213859356) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 6375997452) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 118753162035212) (lf 16577880275) (lf 16577880275)) (node (lf 3359055) (lf 120958627971164) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 945864778902536262) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 426024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 101165002383380) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885498596) (lf 1044916484390027284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581243) (lf 963870381587218484) (lf 1581243) (lf 1581243)) (node (lf 139103322218653) (lf 14966784042) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 990883183660941348) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 1671203) (lf 5838659603) (lf 5838659603)) (node (lf 8486466157489772093634) (lf 8043708267617806041160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443580645) (lf 990900776048754758) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 909818389160345638) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1080976070419546128) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 1639371844329750628) (lf 891794094777597964) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162419) (lf 972878686527881266) (lf 3162419) (lf 3162419)))) (node (node (node (lf 303109) (lf 3473761) (lf 990907372917112912) (lf 303109)) (node (lf 102816619585683) (lf 1080969471201902632) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901705) (lf 1099000914557960212) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 1044916484390076436) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 1581121) (lf 123158993305652) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 97861903990820) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 16107044931) (lf 3959660571) (lf 3959660571)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 122609103372362) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 882796791798988838) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 8265123208911926280208) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 122606687084582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 7248052236) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 9002983983354093436978) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 1098993765584830546) (lf 4764917767)) (node (lf 1499191) (lf 981897974504865832) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 12818448420) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 1044936278552674324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570224147) (lf 119852807774248) (lf 5570224147) (lf 5570224147)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 122610311954524) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 972885277557686308) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521677) (lf 900799095143464976) (lf 51129505521677) (lf 51129505521677)) (node (lf 127556839325892) (lf 1117010369023246422) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487820872) (lf 14966161488) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 101167015542826) (lf 3375389) (lf 3375389))) (node (node (lf 10773348921001831055364) (lf 8265006121918684200988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 97862910623756) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 111063023042572) (lf 1990771) (lf 1990771)) (node (lf 3162439) (lf 111063023321162) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 9445854496202495295672) (lf 1044916484390387732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 29139004465171) (lf 131952334995508) (lf 29139004465171) (lf 29139004465171)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1004421477313478724) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 118753162035236) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 100065222246416) (lf 221207) (lf 221207)) (node (lf 129206375243915) (lf 8265123242996786741326) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465800) (lf 1099000919121363032) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326245) (lf 108857020432426) (lf 3326245) (lf 3326245))) (node (node (lf 2751782949) (lf 136349911810076) (lf 2751782949) (lf 2751782949)) (node (lf 8929206034056095482002) (lf 118753631862796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 134148203872268) (lf 16309182643) (lf 16309182643)) (node (lf 3178833) (lf 134152767570028) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 108858899562566) (lf 1335429)) (node (lf 16174669969) (lf 138546787024936) (lf 16174669969) (lf 16174669969)) (node (lf 8191327264458147414166) (lf 1004413777510744084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 6567788569145960087572) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1581213) (lf 112163071459380) (lf 1581213) (lf 1581213)) (node (lf 1135030266232520860) (lf 122610311200810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084829) (lf 97859890659364) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282159239) (lf 123158993854560) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 119860189937736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 828760199111524390) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 8043708236831480463376) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465414) (lf 8855419057754612645974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 81371108376588) (lf 1957999) (lf 1957999)) (node (lf 3375413) (lf 1098979476094484530) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 1044953867785797712) (lf 4630618117)) (node (lf 1089973376620322978) (lf 963880277192015912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136903762043081) (lf 105015306240036) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621122665) (lf 7231925398996240449556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 85766403588124) (lf 13892968591) (lf 13892968591)) (node (lf 1581241) (lf 14362001460) (lf 1581241) (lf 1581241)) (node (lf 106390194929471084095537184) (lf 1099000916571226162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 1098976173398310948) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 10537361555) (lf 10537361555)) (node (lf 5973286981) (lf 1008919579919646798) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 115455096930384) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 945847186716491814) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 783712100156768284) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192783) (lf 122609103093823) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 91264834125836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 107764488208452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 1099005860212736104) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 14630469672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733439179) (lf 122609640030244) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 882786896194338836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403094675) (lf 131952334995496) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 123157785346106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876579) (lf 134152767569983) (lf 876579) (lf 876579)) (node (lf 2023647) (lf 1098986069003108388) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875817996) (lf 1008885487810969616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 1117012568046501978) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1004423677276291154) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490077) (lf 107764488110122) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 8043681221830785957916) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470404365078690807826) (lf 122608700391436) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896979) (lf 127555697704972) (lf 7986896979) (lf 7986896979)) (node (lf 3293511) (lf 120958627840080) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 136352328261814) (lf 109962840309806) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 945837292856688660) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 112163072270400) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768226848834) (lf 136352327729216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 122608700719172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 134148203872292) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 8265006115321614434320) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 119861129461846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 1098999263142862940) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 1098989367538040874) (lf 3326247) (lf 3326247))) (node (node (lf 1333122667058085924) (lf 95661001654312) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 48934106587159) (lf 127550328922124) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867061) (lf 990910671452045324) (lf 68727597867061) (lf 68727597867061)) (node (lf 3293521) (lf 9002902928456405270596) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1044943972449714246) (lf 1597575)) (node (lf 131954281660560) (lf 1008908577555300392) (lf 131954281660560) (lf 131954281660560)) (node (lf 1777753) (lf 1004418175557320724) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 8117315071340380995604) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 89619861667856) (lf 5301723147) (lf 5301723147)) (node (lf 532543) (lf 927851479636181044) (lf 532543) (lf 532543)) (node (lf 794719) (lf 134155384815658) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 111055640805412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 729111) (lf 13825761358) (lf 729111) (lf 729111)) (node (lf 57729259987013) (lf 138551887888456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 111057050402890) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 117657408552976) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 8855446081551400173658) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 97859890610188) (lf 7449960527) (lf 7449960527)) (node (lf 3408183) (lf 9002902918560800620594) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 120953527566416) (lf 13221666949)) (node (lf 29140480991253) (lf 1671208) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007638) (lf 107758515421220) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872496543863466164312) (lf 8560090972305744085012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 1080953531236483100) (lf 2214731789) (lf 2214731789)) (node (lf 12953526433) (lf 16643981364) (lf 12953526433) (lf 12953526433)) (node (lf 123709890961569) (lf 122608835559494) (lf 123709890961569) (lf 123709890961569)) (node (lf 974943) (lf 12348686372) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 702640710196887568) (lf 12550627475) (lf 12550627475)) (node (lf 7047094345) (lf 14631403610) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 120959097602128) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178773) (lf 91266713518118) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 927827290380107804) (lf 319523) (lf 319523)) (node (lf 53331750363153) (lf 127556167467103) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186217) (lf 111055640805388) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522881) (lf 1098986073566904388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 101717107859607) (lf 16912449576) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 120952655151140) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 8560181044298291658772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 112713432342661) (lf 109964048269376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1004411581708681284) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 972886377069330468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832345243) (lf 95667175669776) (lf 14832345243) (lf 14832345243)) (node (lf 12175256455500754599946) (lf 117661569302606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803301) (lf 1098993765584724050) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 120958627840042) (lf 3473695) (lf 3473695))) (node (node (lf 100617059360903) (lf 113260167282716) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361377491) (lf 111063492804620) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 108857020432396) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 1044953873154637912) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 117659421818926) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 1004418176765280294) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599027) (lf 1098959680724369428) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 1080969474624847936) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768159698950) (lf 927853686846767176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 118754504278052) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 8043681215233716191248) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 138552827412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 134148204101727) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 7248412714) (lf 3260715) (lf 3260715))) (node (node (lf 61026049810471) (lf 11677319208) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151174) (lf 14966161420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724918087124272316468) (lf 1099005860212703244) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3227987) (lf 1044942872669454404) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 9003056050843736145988) (lf 155655)) (node (lf 16040452263) (lf 109955995041832) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 1004393986301149204) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863588) (lf 891794094777729044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (node (lf 16845856923) (lf 138550143057966) (lf 16845856923) (lf 16845856923)) (node (lf 121510733389981) (lf 1098969576328912934) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846315707) (lf 91264834125860) (lf 16846315707) (lf 16846315707))) (node (node (lf 450583) (lf 1008916278633300040) (lf 450583) (lf 450583)) (node (lf 118210990497927) (lf 1080976074177642568) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 134148204101668) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 963882480107700240) (lf 1269903) (lf 1269903)) (node (lf 14765629642) (lf 131956428636256) (lf 14765629642) (lf 14765629642)) (node (lf 68727060930661) (lf 801722100888010764) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 882806693980307506) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3375457) (lf 8117540281008563880010) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 12885426216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769417) (lf 81371108990996) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 101165002211348) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 1564859) (lf 1135017065582231604) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 97862910869554) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 101167015542820) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 8855419050058031251528) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 101166210711590) (lf 3227913) (lf 3227913))) (node (node (lf 794657) (lf 138548129792016) (lf 794657) (lf 794657)) (node (lf 999912930287337614) (lf 122605479125012) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 115454224138252) (lf 16175194319) (lf 16175194319)) (node (lf 3359035) (lf 1044932977064804402) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3309929) (lf 990907373990936658) (lf 581639)) (node (lf 1387172460461703204) (lf 136353133035560) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398278219) (lf 111057050353700) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 101165002522644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1543675923) (lf 113260637044776) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 13691699254) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909216) (lf 118760075100248) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105567) (lf 134152767569956) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 819734300642836496) (lf 1286173) (lf 1286173)) (node (lf 128107668906181) (lf 981902380201885782) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 7248412735) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 1044926380263669798) (lf 3424537) (lf 3424537))) (node (node (lf 29139809902597) (lf 900805692213329948) (lf 29139809902597) (lf 29139809902597)) (node (lf 12396716473473078771728) (lf 6375637004) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194345) (lf 1098976173398310924) (lf 16175194345) (lf 16175194345)) (node (lf 3260741) (lf 1098987173078532166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3277173) (lf 335889) (lf 335889)) (node (lf 9076653869361651925158) (lf 1117015860944044072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 14966161444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812229816) (lf 945837291111841812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 548916) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 963882483328925760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 111056043720740) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084564) (lf 9664102416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113813212455051) (lf 138552290541646) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 118754504335448) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227941) (lf 107757508788266) (lf 3227941) (lf 3227941))) (node (node (lf 1035923583015338118) (lf 119857237147676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 14965932044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 120952453726220) (lf 16577880243) (lf 16577880243)) (node (lf 3457359) (lf 1098999267706437724) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 972886377069412422) (lf 1106053)) (node (lf 1581231) (lf 117653515960360) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 122607895740436) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908754148) (lf 81371108507668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1206980094371930122) (lf 3408255) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1532061) (lf 900822184887795764) (lf 1532061) (lf 1532061)) (node (lf 139103053652125) (lf 107758515421226) (lf 139103053652125) (lf 139103053652125)) (node (lf 9298289549712696230074) (lf 1044926379994693668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 1671331) (lf 5838921751) (lf 5838921751)) (node (lf 7896134315035445444742) (lf 8265069196502723313736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 1004423676470984774) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 91264834158630) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 1117004867438575632) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 138554572243056) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600868458) (lf 81369229328396) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277107) (lf 990893085037396018) (lf 3277107) (lf 3277107)))) (node (node (node (lf 565253) (lf 3490145) (lf 1044950569250865232) (lf 565253)) (node (lf 133603213631667) (lf 112163608395816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691900407449987498056) (lf 122606686879780) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577650871) (lf 81371108556820) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 13892706443) (lf 13892706443)) (node (lf 175926223028256) (lf 13825065012) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332555800657) (lf 1044932977064927282) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975708) (lf 972875381952888868) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 16644333688) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874309) (lf 13826097230) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1098989367538212938) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 9002893904764476096550) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 8855419019271705673744) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412361) (lf 14966784063) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 134148203511820) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 9003056040948131495986) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 8560280160873489334360) (lf 4765048839)) (node (lf 30239992635415) (lf 1008919572671741992) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 6375997476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 101165002752020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570256915) (lf 123151745089571) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 127555697705055) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 990899676335603748) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 112159850037264) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258756) (lf 1135024767532761174) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820840) (lf 134148203995216) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 909824986230177834) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 918844285615931420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033618214931) (lf 122607492284428) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986913395) (lf 12348686348) (lf 7986913395) (lf 7986913395)) (node (lf 3211591) (lf 1098989372101787722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120275460) (lf 3375481) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 136902151184567) (lf 7379562416274619760686) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 105015709843494) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 81371108868116) (lf 2056315) (lf 2056315))) (node (node (lf 1946329093) (lf 12215148598) (lf 1946329093) (lf 1946329093)) (node (lf 47834058006599) (lf 119859653066816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1004423676336767044) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 120952453726244) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 102264245534736) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 8855419053356566134862) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 1044956066809110620) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162407) (lf 111056043720746) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241189) (lf 138548935098396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 122610042732556) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1044950569250865164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211601) (lf 891820483728162884) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1098987168514834502) (lf 1138823)) (node (lf 1581201) (lf 12214255656) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061571222) (lf 105013293219860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 828753600833699860) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 10939293748) (lf 1140973575) (lf 1140973575)) (node (lf 2072769) (lf 12885426228) (lf 2072769) (lf 2072769)) (node (lf 1135028616763637916) (lf 127550328922154) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70926889558125) (lf 12348375076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 123158994116704) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1098987168514957382) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 801731998506172454) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 9150566962934502342742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 1098959680723648524) (lf 7584211047) (lf 7584211047)) (node (lf 3424565) (lf 882803388868755506) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 118754504278096) (lf 2483200005)) (node (lf 1089971177395601554) (lf 1008916274136809512) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136904298930377) (lf 122607492284452) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077785) (lf 7305712375291212873748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 17248559289) (lf 14630469684) (lf 17248559289) (lf 17248559289)) (node (lf 106390194929471084095471648) (lf 107764958822468) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 107764488110116) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 1080987066810892384) (lf 10537361547) (lf 10537361547)) (node (lf 7047028805) (lf 1080977173957705806) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 122609640030288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 972868784883367974) (lf 3457297) (lf 3457297))) (node (node (lf 1008911880453062800) (lf 864776894657396764) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 53331750412305) (lf 122609640030271) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 1044926379994693644) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 972885284000301124) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 15033172008) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 118753631862820) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 8560172037099036901396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 138546786926627) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 131953878499386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942147) (lf 134152767570015) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 909835981346619428) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875768844) (lf 1080943082922639376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829979639883) (lf 1080987069562355808) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 1044950569250971730) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 111063023042602) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 8265042150715703230492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512451469747699730) (lf 108864469516300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332435) (lf 12348915724) (lf 8255332435) (lf 8255332435)) (node (lf 3342663) (lf 127555697705040) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885804043) (lf 3506553) (lf 2885804043) (lf 2885804043)) (node (lf 16644513974) (lf 8265042160611307880494) (lf 16644513974) (lf 16644513974)) (node (lf 1567320846489067610) (lf 1004411579695415334) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255332411) (lf 9002983966861419020308) (lf 8255332411) (lf 8255332411))) (node (node (lf 85771907383428) (lf 927847087293972544) (lf 85771907383428) (lf 85771907383428)) (node (lf 98530627489893313900199942) (lf 138551351017536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1098986069003329604) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 1044950569250865188) (lf 17249050865) (lf 17249050865))) (node (node (lf 516111) (lf 918844284810625040) (lf 516111) (lf 516111)) (node (lf 8043708269824413548682) (lf 123159664394326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 118753162035242) (lf 3424553) (lf 3424553))) (node (node (lf 10994736874783047434250) (lf 864786790262095912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426915254343) (lf 127558314950668) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681444) (lf 118754504278028) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342673) (lf 945863679390908484) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 945866977925791818) (lf 1204363)) (node (lf 1466419) (lf 1135009369000722472) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1004421474092253204) (lf 6510288983) (lf 6510288983)) (node (lf 16712130803) (lf 8560036929110215540756) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 89619861766160) (lf 3154239495) (lf 3154239495)) (node (lf 516155) (lf 13422362676) (lf 516155) (lf 516155)) (node (lf 778331) (lf 122607895986226) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 5369053220) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270357) (lf 1008919577168183374) (lf 270357) (lf 270357)) (node (lf 4899528773) (lf 8043744296414825070664) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1004418179181199434) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 882806693175001126) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 119856431841296) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 9150593986731289870426) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 12348325900) (lf 7449927727) (lf 7449927727)) (node (lf 3424567) (lf 909824986633027634) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13154549893) (lf 3178857) (lf 1098999263142838352) (lf 13154549893)) (node (lf 64324987412517) (lf 117661435084840) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354006221000) (lf 122608700391460) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259417176) (lf 801722104780570644) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5435957261) (lf 100059182333987) (lf 5435957261) (lf 5435957261)) (node (lf 565315) (lf 16912449588) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 122609103994954) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 115457138689183988937637950) (lf 118759604551716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 7047159881) (lf 15034056800) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 120952655151184) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 1098969576328790054) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 10469310492) (lf 352291) (lf 352291)) (node (lf 62127843385361) (lf 134153237332063) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 5369053196) (lf 62129722695761) (lf 62129722695761)) (node (lf 3547567) (lf 108863999836230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602695) (lf 3506545) (lf 2751602695) (lf 2751602695)) (node (lf 135802102669479) (lf 981902372551442472) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 122610311200804) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 891794097328144404) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 100066497314868) (lf 12013756563) (lf 12013756563)) (node (lf 125907571875973) (lf 8043681241621995257920) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 990900775847247908) (lf 2105473) (lf 2105473))) (node (node (lf 10805813397) (lf 864770297587728400) (lf 10805813397) (lf 10805813397)) (node (lf 12175328513094792527882) (lf 119860592590926) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388489) (lf 1099000918718709842) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 127555697705002) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 7896134290838605381660) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 122609103093772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 1044943972181000204) (lf 16846332147) (lf 16846332147)) (node (lf 3260747) (lf 118759604715608) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957909018) (lf 119858445107246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977997) (lf 1004421475300212774) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599019) (lf 91262283989028) (lf 16980599019) (lf 16980599019))) (node (node (lf 10470203524) (lf 112163609141320) (lf 10470203524) (lf 10470203524)) (node (lf 118211393167559) (lf 13691846728) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 1098997064119549988) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 8265042144118633463824) (lf 1319055) (lf 1319055)) (node (lf 121509793849541) (lf 123159932829786) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 134155384815724) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 134148203872298) (lf 3309867) (lf 3309867))) (node (node (lf 11142328850567594852390) (lf 981880382318559272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103366625961301253300994070) (lf 134148203995148) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798452) (lf 747678904554389524) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3277139) (lf 107759387934788) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p32769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb24188430d85920c32187c2c9061d0de6165837886f70b2c1bd43eb859a0faa209c4a908251056254841489871294261446b894e11aa233c4a708cd1196253846488d3129c234506185964182260c4a5098112fe25284be898b129426240b1859202c2279c2cd22c10076279801ca17312a485c50e9838a43a2863c2a9218d164e0e18592a31f00f483e518d82ca03e28c5c12510561d1e43a8746a31316fc75e41e78a6a079a8c3c03905ad4616286856723071394304477790ea1dda8c0c7a3101720c4405479f90ea1e7a8bfc5fd05ae1f24434517d8a6614ac332517b80b20d3a105c6dd0416065a058c0590a6a0c52056c0b1015a009216bc2bf05ad45e624e86f3096945de8b785ca87d30b341f45175833e45ce09681528eaf1efc3ab44e7835a139a25cc49d097145c6295856aa2df16942d184f4a2db20ac439c87510e545ae2958566a2d31b0c36586ae87d317b41f45167895218ac182841887d3038c1f444e7893a1bcc25a90f505650076273801d03d11e063d8878085d70dfc175516581b20faa8b1c4a9094a10f28b0c4a709520f928afc5330a5e1b72113c1c1044d457616680d907d143ae37b90eaa2b70b341f45159908e1ca64128728a2af070c29581e4a12f17143c1d0970f05455604c8202a2a713640ec8721107945468a1914aa29f13f42a9514d8b6216b427a514b837e01cc0fc44c78e06131a8a4c42d16412cb6212841f08462cb28a3c33709fa0b5a8a2c577037e01cc89581f92287423c39651418d961b04335513f8dc61a7289ec2a70bbe178c145513b806a0b6289cc1bf00fa07e216cc50305b11c362818577057e06fc03980350e191f2641287c88e8320943a051378b92171c36e51358d5a182a3a1c7b10e851a3e27184e50d1d419e29a9066a2671b4436686cb03be09b40c6820c8753129405583a8a2631c1c262512f8b360a8c04c820085631b9c158512d893a1bbc1e084b685ab0afc28182d4a25701cc86d51298a0a15dc0df807303a207dc893d08f0ec5449688186f50db9448e16484ab09520c5288ec70722394486325865d0db9447e03e81f68f1b21ec3c6511d894a06d4263511b8156030a88ccf1f03da3ada804d1190a12141480451199da6140476a511781c60fb2129c2a104a5445638887c2a0af0a7482b51138592014c05a831483cf070c02c820703cd444612b9066a1ef0f041da8982a1e70a7437790f321ee443e3d9910d911a1e0a885c1810326030a884c829220f220c3a750ad885642b2878c61921e14416377849d0b320e642e290970fc9440e33f867d09e944062bf85b4a1ff070c0f350678386419a87ec1ed1de543ee28686570acd43e62cd85c4a1ef166c0ea8202a13f12ac05a909ea1eb1eec417c831105d43ce1509056a1e30a840ea859b040605cc12a50ef8cf604cc13f50ed854e1a2c875c5a30db943a62f680e3046d439e2ee84f50c42183286bc4d921ae1642872c4ff039d213e291804f05f521060f68725839a1c7603787650e2321f4392466d8cda3f742878fb70a1a3f7c38e8dd08cdb210438846698cda1b0c3344841805a3afa38ac6f70d5d1c4627b8ebf1fbe07cc0e68fd30b7e0cf427b87650ece1c4438a8841109e1544871c4cf0b1943868618766a1bf07cc0e650dd8d32164286dc029017e023286cc4d921af212c43d8834a1ab1a642ff41cb8376072a0e8c1bb00660742869c5bf21a315d42c650cf857e0b62866c5770b19432e16a859121931f14861c86d109d1de686187788e3b3afc0198fe1037613dc27084df057e0b3c289871d219242ec7c68e4901ae08e413e8f5b00e615dc386c1f90ef21c343e082d88e3b0afc27b876b0e3a1f2416c50c9838213dc2868ebf1fc208fc0e850c78c5e046413450c5837607423ecc7d9218721ec3e050c1829e024285fc50700720b6285ec0cb01e542ee284824303a142e63178119082d42de16285d101960f6239fc0f30ed2215c39f50b58fb221ec39650b38c86193c36e50b1829e024a857c749106221da856c2a1020e186412a863f0f36223443740ff8d02119a07cc0ff002603e2855c4a5098d42a6324865b0db9164e295825d00aa07a22c7c5930996163a853d0a101e942962ba859085d30b1c1a382e8a147133c2a850a181aa034c0cb509f8b660ea2172c2c705c941960e290648eeb12ac1d447218e421dd23eac8250fa942762c6909b8b6e15a2840d0810ef1426635f85c51116425e4468858a12b21ec3ec5093858e0baa3e6c70d0f99424606b80faa0fb0b1c83e508f90f61de2846c7cf0fb5420e15a827a8fff15dc84147198e321ffa845c51b05f1422638888408f1f1c643c75087805200bc6ed47cf8e221f3a842c2c705d1420e4258590a10321ec425507f8dc617123b8c87d0ee141f628882eaa0f700b40148da4a0f3035c07e47e18e3a1f8283bc77110fa1dea83ac6e90c7541ce6d0850f1b551dbe43d876ea0e314742a9506f81b203f2836c82d0e6f217439b506b835e059a834c113022e0092088c11502220092833c05903d105de0bb816f0cea0a0434f87a7111a21fa159c29d0565184606b82368c17184426f860aa0cb035c2f18236a0c72d6420f8b4ca0c304dc09d837aa0bf095c13a41cd8376073282ecb05078225da82dc3bb07622cd2169c2bf05a541660158029005a360282bc1ad0561) (ReplayFast.packedGroup 6 0x1140ec525981e2066c0a952578ce61a7a922d24502a51f9e1cb87e71059495611090eea4a7088413f525181ae08ca927c1190831493630e8252a4970dac0a08468a48f0d8c92352498eb61faa923c6c10d8a11a40c38774a48b1d543d65243808a1474872474f88ea1d3a920c28108a21ec43d6523f830e11a291ed089106d48ee01a923985ae023491bc7350f9548d60fc804523bf1c6c3bf40ed81da477a919d0890f8547ee0d891faa4631d1c3db82b2a38b1a048e2522fa14203ea916c4dd09d61832915c2ff069148a6286860ca44f12242625225902a20a2911c1b1091647ea0aac2b302aa48863aa87baa43f026c060521da3ce0b5a246c6f90919486e3c78716826b04d409b8024a2bb17848ae475d8e6e1d7290cc1d304d5485e288860ca42b1644909c73510a9484631386dca41f16841cb45e78bce1b72906c5a10401482e2a99209a1121d92903c7bb105e12e2902c12d02a9480e369820ca40311d437284b6a3ff20b442d8827221a166c87cd0f903e221b28fec12d0cea0a028fdc703098947e62889084a3ef1b9c8fac2b30d3e47ce43387b4907720ec4038402a35b06b48d651f1a346170a8f7d089109947b61aa8396a3ab1bc48ea51eb8df212248d251e9839e479e3b687caa3cb044413551e381460e628f0c68d08d5477e0948152a3bb1cdc06051db878246b28d5c5992355476604d8399065617128d0c2b3234203028ebc59b23ab46dc43085c28eaf1d5c44451d38b52172a8e8c52b21fd473e29a8312a39b061c06151cb825e11cc3398450a39306948da51c78b3207cc2e251c586c611a28e1c505232247068708590a37f06c424584c4a37b050c3468468a3770bfc1d586d3083146e60d084b6a36f067c8dac6f1056546ce24184c4a3431ce43dd448d891a46828d8c82f0f1146be3da82b2a35b1bcc15990f5096d46ae04d8396a35314342b551a790b61712430c7bd10c146960d984c4a347466425c51a1836213128cfc7490f7546762cc85c4a33712dc8ccc82f10bd465e2d08202a2ab1c643e351478ce6113a898c86710c5447e0d890aaa20b1e043b050eb87160e141b18494a1cb1c6c3af50dd82f220f286ac5a70755432e283917ea177169c2e550b185fe1062845c12b0e1522563d788329127038c2f682389123003c00c80fc911f1a74280869e84170aac105488d857e432a420c02d1081222e01890b09107140486a48818a02437243ec3b5220921ee017914690eb19fc87542eb85960baa436c2a322a92176252913085630a7415842d9857e0b62418c57d223d2096160908a902f00dc85d47bf837643920e4c1bb03910806151820083f306fc0fc41f7837e07da25bc49d096d0bd616082f485f70b0417d4255854209520ecc1bd03b1075e0de81d683b706f40ed42038546080a1afc2c306bd07fe15181fe839f06ec0e7422b838208aa114c1c104510abe14e82ae85a30afc16843d7858a0f5a17bc2c105ed0be616082f885fb0b0417e43d3858a0f4a1edc2c507b50f5616283d488a3127c228439789460e5a3adc7bf0eb51ef63df87bc8f5f1efc3d747a58f7e1e923c5c7bf0f151d2e3df874a8e771efc39d4179906205e23aac8310ea91fa641887e88f6320c440b473990621ce23a4c8310e9100363d8800c8edb1ec43b647358f621cd2395c7b10e551e4e3d887928e37209438d4821904a20823fac8250fe91cce412873290032094400485b90ba216a3f3c85d0fcd1e1e42e87868f2f21d43cb480790ea201a433c8831101205644188148f53220c3d44839911a20e238fc88d0e3d201644688048fcb22343f247a7911a1e9a3cdc88d0f35215e42b8866903f215c40f481190ae204240ec86d10391fc643687f08fbb21b43ee473190da1cc2406c87d10191fbe43e87ee906b21ec41a470b90f61c2a3fcc87b0ff11afe44a86be90c7223c35f483d91261afa41dc8910d7d20e644586be8bb7218c2ed44d99072136241bc83709b120d641a84d88ec320f426c475f907613620bcc75f02f11d763ae81788eb71d840bc47598eb605e238fc75902f1003638f800c8e371c6c00647178e2e0032389c71300191c3e387800c8e171c2c006474f8342127425b882911061d3c0968153110219d434e8827111a1e9c120827ea32b0e2c1bd5193807a424a13fc29f04fd0a0614f828088a7127c229444f893e113a1fec4a107f91006250840087ff12841ff44038942100a1cdc4a307350e5625183948733128c1cc435d85860d721b0c2c306c10d6e161835a87b30b141ec44b5893a12d2259c49d096545e60d6917881ff129c07f44c7894a131a8b2c2cd22c9444629a9110a25b06ac89650578de6415a89cc57d2271445e2f69116a17f0afc85f51918a0a0742877c29f21dd213e160884ea2c3143c174420d855608321d6c4ab07590b9e16382e688c7129c23142e3858e0b8a1bec2cb06f90dde165837686eb0b2c1ba4611838a18421d3c4ab074d0e9625583a4875712ac1d542678552099a135c2a904d509b6154826c87cb0b341f2428b854e0a2a0f4c1c303d107960e181e483d7070c0f54233838a08ca11bc1c5046d0fb616683ec87cf0b341f341e38386078a189c2c90625106e254841a883312a420c44178952105a132c2a904c909a615482688477071411d4235838a08d211cc1c504710c5616483148623)) (q (ReplayFast.packedGroup 6 0x174406582c520e607c40f98d991b3a36b40f481c1049a089c6cd878d0f2615dc43287610a8217f2839c5d1019628cc195833d20e60f5c1f783131bb941ce401876d0f7e3692828c51b0656154a827c33d0b7e1542814c0750e1602340308afe9f0b3a3c6fe8ef49d1f0cf457f4dfd83e628f26efc257046d209619588249b27137c27b84db004e004c00782c51b26032c0908ddf1e0a37f455481bb004e004c11e935b1f5e3fac12b8f4903da01147c293070399377e06584f7004e17446ef90511df606ec1219361102e0f643b58769088a1d0442b90bd0bfe220c0a38691092e413a6efc4dd09ee136c0138013001e377c7818dfb03764bbc2e880cb004e004400783d707b20fbc222831306f64074814804700ea4d726efc5d10196137c27b84db1d1e41cc9b083d707de0c4c6ef8aff064a37a29b0c1bb25dd4d7612181bb0ba2032c162870b001a2194401935e9d1f032c162936126ba09047588ec3046e08e412b827d1d1e3a8c0de80450aee01cc8ef914aa6bb4d842e880cb26c60f5c40187f90e86219485e85ff1106051c3488f01093212f477880bf26ba2614770911b06214d8e9b083ef06263b849ae8ef0a6c3174406581bb0486205c3b187690ff2215c9afc3d70bfa0fbc716c631087d364e73c8e7b1c1a364c716935f07de0c4c72e8e6d26bb0c9457f4e2d847e4d7471e8e4d0472095c13e8e1f1c5a07b42bb81cd224e452a9afc5d123221d8c3b587f90e660f5c00490db1cd94d7611f82371c794d6e11e82371f5d4bbe9778816a6b30c6c16b52718c5e49c29abc35306194d562f0845522c94d4e3e493518076142c867534f8a1600ec862534d8a12174c0e7934b844e1e343b1534985621c7c3d953478cb244d20aac19f02a94d1606885d907b14a86285803b25414d0e2bb8590a6831964305533f8f7a21e299ec6ed267718ec43c93398f7a0aca03bc6ed056501260de80770092003299bc76f03ad4cd627284df0ad54cce86790c90b194cc615382a924a14cbe10d8568a5a70734969876aa65b15dc440532b888e0d82994c33705ad305e60b92ba8397072c993d0e10b194c7e023931ea647146c2df9322a64b024423990a4a6470c8c2a8532180de45642a8531f871e0be284bc0730ec61dac3b3908f0e66430c0fb808d21b616342c8859b0dc6425c436531d8a36154298bd31710a54c6e90990a4a63313e428d83230b7e15448f7858ca62f1ccc97e508da11a0d7a637cc6f0db61b2498ac2ab054a442c2e5821ca627003c842531185560a94885821ca1e7028c879530f8bc2456a962c6992149314e32a8564986b03240658c35258a314a88ac02f05ae445403751058afa441489c530d866e0b42985c0d10e154c26084926f215f42bc092521d80764872983c07325d94c16007801901f5487690e81cea5f74bec0e65303846a08cc272801903d54c0607e92ff8532183a97ec07301194bee195876b0f920b4297cc80b10794bde9528882a47b48f42a9526d8aee20d269ecd3d24da2d22637d2eb18dd418e2be835e9a7b0fbc2129062982f34f40a78c16a5eb10ac5c9520b89fe482c3df49b3884a10ac4d449ab9356107c4d952f38946028c0bc52f18f9e1c3a977c8010ed54bb638d876aa5d70aa41559156a5d3158c33152a1a19e4a843e552e78ec61dac3b390950e66430c1af808d07721632972c50f23254b8e03a92e18ed61ccc04852df8a360bd296ec5bf0b194b6e03e857d06c14b6603a8090a5af196413c52d5868e15b2969c7c9219d4b4616080470e354b3e31b85fc8f471e8c3a4c74902494b363b485f990ae17e2965c5e10c0d4b261a392c78a1e0b8a962c2a705524b0e07185ed0475458601e91608b17430c2c552c18ed61ccc04652bf8bc608d295ed21301214aee0398090a57315dc8a552b78e621d9a953d2a7039d46068c09280a56b18c413a52b38656146c958c04705f54abe2028345255b14a418952ab8bb203441eb52a981b203ea953c5fd254b215c3b452a38ba617f2435c5fd10d64a863b690c4a53f4604201527f85520a941384c6f85520a941388c6ea343166c2e14b11884a49fa587c29f0cea20e24c0c6f1035246824bcc98112f22c3c1dc897e92f30f041da89789303260458883b716554a7601d82d123ce073294dc3e10835179e2f585e6a533391c7ed82431d794a5e01b81c8a52b1c0c8d252938366131a907c18508d521de051920e900b01fc1c247e78356026c3f384b88e8b185c08486eb034e04943a28749100a21dc201863f05da14e41a6529182861a34233528f8dfe199a946c0a5014e0092942c6ff2509489e37c9226a51704b4944c67504fd21760da885ca50f18b413652858362130a941c1b32155487e0d583b7243d4a0630e810f04a949fe0848617080149f63cf87aaa4f71ea443152798eda1d8293bc47514b91d4e42d8752a4eb11cc5c55273820e186412a51499fd218dc7f64b9b884a2dda596cb2d22922e6a591c429164546762a3919ca4e3046420d4b23883e10ac591526f8c2e18ea936c42b20c5037607080dd032d49ae2148b1aa4d30694158526782760da423452658b6602d41d5524d821e4932931c15f2141498601e80faa4bf0a0487cc7a90f6915be88782008adb15b426d856e8e9b166c3a68753221a216c87c525d821e18740bc87a304a51d763ae80c0a4b7) (ReplayFast.packedGroup 6 0x129425390cf0f8e215c6598b83171211bc23885f7172227b42e685d30ba20a4c9d08ca8996713f425484a7059a445c06c83ed0b9a17dc2fe869918ce08fc6594d25870e2fdc36c86c71ae635042e585bf1681243664080b11a1d1e065fb8781275a34949928cef070600d45fb84fd26b6355403a82c30952129c2558b3b167a2cbc48690cf079a0f3c1ab87c10e1620d402082f327494c9669286cf07064ebc27e87a126b64c946ad53afa6b61b3c3d08ce89a4b349425284a707122cf459f846f08e22d1414c89d8a75b0e1c8c750a5888e06542528183094e12ac5af8b7f214a0edc061899ea14b129c2548b7517ee12ac69d83f11a0602c463d81f114a91e069ad81830316308460a8167183a30a427c85751dd21f8c84a8781109642943488c09257209f49d4829aa75713fc0e853a9856a303a9d3c44726894c9601a90cf0f821f2c3e290950e6a430c99253a58a2a448c68753a38bc64e8606b8238a64b01d42ba836100ea4c929cfd2bb246e0b629ced37300dd4e6e9cd84a5095235166a28b7aa73712942548b9a9b4702fc6d15397809e148c17c4d45883e2e225fbd39717ee06540c18d45018602fc36c86c7094a26841da85cb13454e6625484a707ce13cc00c84e522454e5e5fb8195030612ac6a280c3017e264a8b6d16d0c7d2e6e2158b9a8097012c3855395828e03e297ac42525e94e4e34c8b66932b02fc1c78994a723051c048538f80260f9a9c6c4eb07d927be25284a713de2e142388b8aa717178c11c538386fe4e0a9c4c0bf12814e1e3568494a70b1a4424a5383894e12ac1bb83750022137484940a1813a028438551f3a3e61a6a9c0c4a9094e4caa9bfc4a9094e12ac186830f09c6005c1be537d853203e2969c03b25a54dee2f1860ea41b028c906537984d608d29bbc1a126eb4dac25b480d901a1f0a9b9c7310e4d4dc6378859903520ee49b7d1a705654db637783c1225a4dae8cc85c4a34f469c3dc5369835a1bcc339846f056247cc34e4421894a12a46b28421084e2dda6b2cd65067a34ea9b3c631094a12a42158b2ca6cb03641f65363856a417a9b0c25704e14cce25484a726654d763189162a6b71784279533381b20f9a995c2cd222d4c7e12181cea60f0ad413a4bdb97b602c45e552e793de279e23789e6a3eb1b9c33991f4a59f140c99951cf848243ba8e6c059239d454e8b6863aa20b1bf433550bda466154284ec17b239926ce37f91a4935726cc4d5502989f64b3a813c04f03ad3e1629592ee9dd301d49954ed790c61ea413f4e8f84fa4ae26fec0750aea4b9a6fac5290621368e1c7899290034254425909c8f2320043c84d938dfa198c631c6d30b95221e1eb800705f5221686c92dc8f430f2c23687a090d310dc26348258c6e10ba3d0c463088e2cf23cec62b09e91e4e2158b3e8f0f06ec40b42dfa4120732024c03d059e144417082df0a1e01223a1c0bf01251cf600280888e4301d4046471788861a7c37e86dc8923124424c813b08d51a7e2218623087501260138011001e364c024869f15fe0cf4737469f89ba13dc26d8e8f1c123a3c73881f3039a1d9c861876303760b142e8869f0e2e15d441a858d0a7a2bfa38bce8f1cc51a7e2e881f3039a1d8c3fc87cd1d1e0dec1bc8445071a0f641e9800707de0c4c4128e5a89b308fc71c417780ea05da024c027002600440078f850ba2032c26f84dd09ee136c16287930e4201240dd824303e6073c3b1876b0ed21fe43a0873310ae0f5c1ec8121217a17fc2fe83ef088a051c0a786910c6210fc1bd84972052409a024c5d10196137427b84db1d1e136412080491002366c8a944d99d1e3ab212ac51b0656011c17c41778aea0d7a024c8690ba24b3c2fe863100921cf43fc8df4809321a42e885fd0c6618c402485ff0d264b3c74780cb058a42f40a4811b04aa1c6475687910382089c0bb822884ab0f5c8a983ef05da368a0bbce8f02ee147426c85771d3d05de3bf82550f3a1e843d48787050215dc03984d903ee1c5c28b809f040501262e880cb058a31946318eb3048237f411382291dae21a42ff92cf0bfa1b8433a86310c6637d44018743217a052c0a4814f02361a7c44288870f3e05e40bb804904a93b5e2e880cb0faa20041eb83d907de1114189837b1dc63ba47798e858a360cac98f4dfd8ba21e443c6880110ca04842fe86311be91c8626d8dfd0e4207c47428ec525de3a42742c5d10196137c26e84f709b63b5c74282389daf137c11b4e8583e2366c1628ed70efe20041eb83d907de1114189837b1d093b5e13e92b9260e095c74b472189b613dc6fe85d10196137c26e82c5046e08e4390880307ae0f641f7844506260dec6cd8e8584fa3ae476b82571d0a3a6c486851d22091c8613e824d0f021c84839930704ae3b1495c8e96a60f09f474892b91cfd454e1eb83ef06263b626fac5d101960f5c1f783131b4710fc76e8d9b86562bfa3c9c5d101960b143c98d9b1b4607cc0e787630ed61da43fc874110ae0f5c1ec8121217a17fc2fe83ef088a051c34884730c62125c21f8df49b470b142e88d9b1b46454c0f88d9f1b324bbe12b81e89b471744065880307ae0fbc1898da306562a7a8a9c7211b3e08dc12682571b3241ce28e925a9b37090c11b8dad1b3e093412b8d991b3606f428e81f1008a15dc8a947938f2609041218d9c8f27))) (q (q (ReplayFast.packedGroup 6 0x2e842388ba289ab15dc039803309fe350433c884b10a6423c39981f709aa4bf233cc577094a129c2c8859d88e615ee23a8b7e8af315dc039803309fe1f043e587c5211e1cd486181f725fa4b7426ac1fb0172330c258c2b50439112e2bb8073006613fc0dd846d266605a41bf844b26521f043e587c5211e1cd43b690c3257207dc97e81cd25ba1634096819d0b7a1d340a9444b99d2339467c93af058a174444244218016302464c8bf7084203e2224c4a5094e11cc23a8b9c8843051c01984ff094e12ac0b28c9508421dac3b3873321860244038837d0ae21374275859111021a443078c9c884300cc1c943fd871e4e5a04ed2370121002e005918d01390fee0a393848737484c86d439389fe437a1abc4ff03990be625484ab008e011468a80b1190905a60b284a5094e4e1a0a6c51d0a36043661780b11889042e9ca8090819f48dc16b409d982a02745fb86d90d8e12ac60d838f1852172c066c5bf16c5027660a8bf71826027461484ab095202c4603804503e200a49cc8c1d037a01d4161810d09f215d4066883f209e306a066c70b07a220d204ecbf70db206543638183094e306c0618c290b9602fc2df89ae80172fdc25481830316126c25587810016308460a8ba702ce30b4161807509f602746088035219e1f043e587c30ede425439a9089019a107408680cf06c213542bc857b02d2304c0588c07008a0cdc0a681f10e16453c0ec810b0c6618d43a5812482d330b46108c1109f600d486787c1212a01d40c1818b02ce1074067835d071e306a067c10d09f600d486787c710ae1f043e682c3174e12a424d84a7088e112c60e82cd222e302c0e085d3019e18cc31a88350af20d5c41e880b02d20ff4200831d009a0be20b4c4a5095212ac5b5847113bd043625484ab0a3a146c60380b11825033e2e985f70d3230a2066cc2d18422fdc36384a50daa033204ecc2d17ee1b1c25286d5013a033660f86630c6e32cc5c4847113d9027604e8c1d088e06540c184a718360334061833d019d033660d81950306129c25583411826030c4ca409d858e01d416184a9094e445c60584f307ce070427280c50032448c6098c1b00520e3c023870f0f9e0952005c781032a060c2558d2500164ccc04e80cd021a0e0c1a080c302d234dc6d18d0687071294254843a82d31e04692809d0d9e0e1c3d0410da6661b1c36a84a70cc604349b284a5171212bc69b410d894e4d946a940cd9a4a1e0404e933326ba0332067c0bf12f9033625284a9094e033497a8d6c819b2fdc31b90a51aa5027669886cf0d8e1abc69683870d322d12005cd250f022fdc999800b057e13f401a809d019a347c69885d1219e1f04067883503763122067c4a90956147428d8c79016233fa066cbf709fa0afc99984a9093612ac03a810d176e357c19b887b019a1f043e587c30f9a1dbc84a873521120d841af814d089605a40678d07016231f428e804520e6075c2a985510c32166c08386350899033e28d80470726033c17d416983e63152086c0351dd21f64867409da666027468f85751ab5033e2a986330c6a4be458840cd806a13f486787cb0e6a0fea04ec4d3099e34943c08421001600d45fb84fd0952126c25590cf0f821f2c3fc8735021a2ed46988337013a4d141e983d90012001c06680cf02d216741cd8c7901620e0c0a6839707f702ec0464397a4920e5a0a6c035029a02f40454383832a060c05f838301860d344bb439b866e1f043b7803503e241cc0eb939d014649720b4c4a709561d7a04ec337176a00d427e90cf0f8642243e0876f0f9a133c254849b095619e4224809d04aa33fc0588c79008a07c483981d70aa644542a886190b36041c31a80bb017a437204ec337176a107424d809d094a0e0c59f409d8b3a112433c803509fa433c3e388570f961cd43e087f90f9a134c23785f70c6618d441c883d104e1fa404e839b09620fec3cc409d82d202743a284b889631fa40bc84b1072d1f862528b3e8e971d2c35f479989a6133c4434745806a11c43a2475f87062cca3a2c3b7011504363c085751afe134c3c08d250842002c01a8bf709fa433c3e087f9088e0f4c3e19089099e04343a2874989fa0cdc0f985528e8b18c420e84a5095211041c184a5094e1d145a8410d8f0234940058bf7088e129c0868337162904363c08d250842002c269803517ee13f486787c10ff2111c1e983d9021a4e9c20e84a5094e0c5c3af917f16fe09140d387490f311d7e20e8bf70c6a18cc2698bab2759002e9998bf719be33e467484fb0ba24ebc9b3844705863ba43ef87e10e321d7c00583d8a75f12a4255851d0a3631d40588cdca75b15e424d857b107a202c22383d307b2043420182ed06994e760a680bd273a022a9b3c57519e94c9614780f4884334943c08bf70d8e1b54331842119be33e467686371966111c9998ce89967129c5c1444d889a112c86e44218daa1e0436386631a4a2fdc27e8035219e1f043e69325196618dc9b381f1008a108488a80bf1a754d9e5fb93571a4609541c78d3aa6af12a42558c7f0162342a992cbf71ada34c436a86c70cc632cc9d6932509ca4d5c176834926cd4d5e25484ab26ae34629d6cd6d094a12a425392f59abe111c97a53a5895212ac64480b11a3132ce6598d312666129c6af9365888e2e0a992c4a9094e4d92659c03509fa) (ReplayFast.packedGroup 6 0x34ea200c34926b6007436c86c7095614e420088311aaa4e0c68f8d5b0b9634dc066c38f019920c629c801d009a0c9c1f882ed09520d445894401803a14e441883f108da12942548183031610044f2816701ce002c5bb84af17cd10061f884a5095210042388b76906311b49ad84a50306062c29c8beb0016053c0738167106234da200c4a9094e0fc45ba4349809a14e4200800b06922fba3ccc3f11a6d1d3611e8c5888031004026801d0e9a13f401c82d70f8642241a48799029a1534318908319951e661a4804d1a7616fc6b44349809a00743a682ed0a720d2425284a90c3b2c4c20f8b16880310049ad8ce8880300740268ced07e21d342548b13003a0bb429c8348809b0134200861d19e918262f186088e7f00dc39f81ce8c3b01342008ce5009a100429c861d00162f5230ec04d080230fc27f801d0c3a4c8c424876d021e00dc3df8cbb047a19649b18ca28803187400e86d90d8e129425585390656011c4ca802b080213e42e58799264616fc4238b63170e1ca41db806e8f331e646614401932a18746a680e7003a06540c1818b018626bc1c788852706059c5fe84011ae522164428bde935f0cac0a684a5095609545b089930f9a02fc1e0883f179213fc2a849958a72002c5fe8539001618745f384f9003a4c8c424876d179200b40e6491b894a12ac443ca4b14ae0ed452c4885817e254a41bd2e713d118760ca8183031620dc07380c303e630ec30e8bc918a2196405f913502ce250241bc53900161e645e8461d894a129c0a393871792053c62f404d8f3230ec29c8bd1001600c400e831d09fa0b5c3e290c30f961cd43e0908f0c3a032c5d782c1029a126c0dd8cd3191a1d2c2bb80730e1a4bf495d85d50bae16340fb870b025a052c2de85b90132013486e47d5937a0ed44e0461da6b61f52279c65921050d665b18b87076e268a087c539135e043c6448bad18fe458c32c8c70821f00741ac8c75063a221427e82d70f8e215c0878c7d175a31fc2e88995048630ba1acc10f18fa221c00e8c7b005613cc63c835909f23212279cc7b01ce06540c1818b270632040b38bcb018610060a7938886b3011c160814d0952129c255838f12362d745af8255079a1f5c3e7800d06b220da087cbad003a064425486d5094e12ac16683cb222e09b463d84f307ce13ac00f837d18f20e3c5ae8acb0c3a043c8c08400976b004c8424bad8a7204844d7c00b1795221e25484a70196032463e932b18d9221601d8c2e906312bc4f448178376205c893883090770a4411a47d58f3233122a1c7d50ed5150605f838f0b7e266200ec01d021b12a4255810c803b14e400e89ae88830d041c143ffa6260c3a00ec83b02424d5c01681f309fe221c0e787630ed21e343fc8857088220f408d801d0a82150c4428bad07fe4d349ad93a4975b12a452943ffa3020ffa2a1c5d9044e0f5c940861d253d007612b801d0f324e942a18995a6ba17f241dc0cb019220ec44285ed0a81110663b82c903e600b427f81cf0eca42243b488570ed61f2425284a9107a265418b84410c6219649d285430bf926560a684a509520b5c2a98c750c620d04220488782424d5c12193a50f3220f21c9c02d072520ee25484a7018a032c1f688848a8712a425385d10ba6221488b85408a7f0ebc528414d829a048429f451984ae08dc00c92ee829b146c28e8539135e146c28e8519029a4e922a0c4a90956265228cc51b0a3a2ed20a6c5190486053229fc51b0a3a14e44d745198a36147429c89af0a3614745db93a50a2a2e8c9ab853f275e2f0c63b88870a82146428b84c909a212a424d84a7005605345d987630ed21e343fc88570a8620ec4428bad07cd20ee06583d707b217f42ff81090c6a19cc41d4bc3895212ac1a0830c976f146c28e8ba3176b4d5c3cc8886976707cc0e74bad803207a22a1c24d04ae329406482268a8312a42558bb301622eb229fc51b0a3a2e8c9ab8887099213440a6879900764e9429f917f05ae15048f4453f8992134429f8543254d2e9e95281ce974712942548ab9083e2ad25d0c58b0f8926be00587a0932b32940588c6c910f147428d883c910b12a42558c7d0162341a440c6c7094a12a436a8665087921ee12b8841856a09c241ec4a9095632f40588c708f4312a42558bda829b12a4255814c8f3319648b147818e561f5a3afc00b17851d36193831d19d91d2e0df84f924d910869188124801710840058bf7186615dc27c8c5125ba214c399912a8e8b48cc8a746798d3217da2bcc2bf265a432489d444b8aee4c62210c00b18cd0be62e885fc8017002c5fb8421089600cc17c81f307261dac394806f017e3532225c31726fe34541918d4c889301144204421889210842bb807300662fdc27f86d90d8e306c96e85cb1096214c847873303ee4bf40fd80b927520872224c4210016112422544d58f961cd497e444b894e12ac1ba84dd06ee007c0088bf70db21b1c2e58577006613fc26a844b0af24ca226ac8530e664aec0a380f488974b748c98ce4889310840198bf70892051c95d87330ed60e4a224c4210aee00cc5fb84ff08924aec3968735211e215495c92dd0b2209f43488cc3056a0a6a224c00b08422fdc225857700e600cc5fb84ff0db21b1c25284a70b9613542df92dd1096214c847873303ee4bf40fd80b9043a0a5c15a8ccd0892)) (q (ReplayFast.packedGroup 6 0xcac81a540f884a2c4a5bdc423085a2dea5b8cb711ff20c7c807540d88e22c52a05cff9066e40d297cc6ef25f15026296830ca7ef06cc2614b2d89b65022591cb2316594f5e9ee93d6939b066c4e64157a7ee48840ab540989ba16d2546c6171519501e0cf93f7244205421bcc57f06f134b6696894ea80b003c07e495192aa0ebc4a8540381be0a0c119519980a60c42259d19909652e268398b88a80304649ed826ca7ff007c07b480b90161eea9fec5250ad14fee00d8310a7f313641928c70a7ef067c15953f589ca13ac2da412581e2066c15987b70f761d1c3aa8124a7e705f420b53f184d2099c08a90fea7df1b94078847525f14fae36686d3045e4fac13653ed886e4a0a9f5c18505154fa60e181c504cd4be60cd84b5105620a43a39107024b4be40924815902a218a9f3c5250acd4916945812d24894f962928564a7c700b438e8392979716bc5e553e1834a03c421053df882e104c08b8310a7bb0b3416484128a7714ec41a53db838a0b342f684f49d5f090475753d98cf604cc22753d7a0d21062320c5e10c1918f632086b30c794f562428468a7a717d452e4c7d883231f420953d1a2b611aa9e7d0351ff20c7480753cd960a10b45ac53cb88d6061420d47578ce604bc34e875702a5495e2fa8a0ca26344c492b53c98f3e094a857d0af0c754f1e21884c6a78b3dec19b8f66a787046413641b5836a489a696c4ad1a594f06636832b18e14eee4f580f115753ac636286d32775381e0d381a312a931b66368e071d623c1226cc4d91dea38241208eac8f03011c959878100dd4efe6f483371bb53ac612082431d614ef60bd846697d706bc5f553bb886e198a9dcc47509cd4ede2188d1498fb044c1f54137803e04dc63e53b5820e265a9d9c46908c604fc8ad44038c2e100a9d8c6ef097112ce37784b29c0f31b47064c7198e2381a9d7c34d086a02c29d6c51b24154ea620f8b78a74f0bfc2da539d8d2620e2976c0c925d94e660a1813d07d54e2601683930656011c38e5387823209aa9c2c4330cd54cde99b8762a6ff41041959014a6cf0ecc559458b8b161d9a813c523204d4d960be8418a6bb05f485553599f6a4d3618f8fbe9c2b385411f8e22a46f037c91b5329902a1ed2991c033261a4bf298cc03300024c3695b81cca61319842b652f982da054a97ac24325411d3e372874ea5e749b402c85b319654b9e236838aa5bb03c472852a792ae2544952c3b512a94a7e02a81e89dcb3adc1988ebc9d5709047004e079dca381c1208eaaa537224c1365281890a1aba766cecd06760cd47654ecd9dda0cc47665249a4922e3293ac143051549b602c90fea4d7196413d520180aa4802933c045222949760d2924fa49e0aca8edd1db1d95493e99f863ea49310ac5c351538bea454c25c524780ae102c1895237850608e2919c6e10bea18ea918c619020e4372903c1a508520ebc8eb507784823a020ebd07703ad480612e81e8a3d306b48eb51db863e3b628ecc1a523b1109e0d08426a317462c25c51d98856475e379920720ad45b610f8244884f109c8b684b881271964221408f8c3218fa000c0930002023a8e2c5d3019208a285ed0bd05ad46ce079800901214606064840097ab0efc5ea41cb8a0a072a8bfc4252611453e2bf9194911b140c44644ef8c4e13ba642c1a9190919e62808678a27700d49ac5127847e4d323a1c0290e851f9e1db87e6a2471bc48eb4bb389fe2eca88bc0330399033627e80cca1bf00d486750d389f24c8a856c4f921a5429615192f2a12f11c493a5073885649aa827c1ab23b5406637590ac9a9b142c6a64ee983e241ca770c627253538f60d891b29c6f121c9334d7f833e0ac26b0c1a12401356e24291c49aa70afc89d4c8381564352087c10f1905353601d82d69a6f13f49864d2d94760edc5214d2580e615dc0fb4d1f88aa0dea277c4f109de41a4012830708313456317924e9a0f149429386dc99ff178c30649978c32094a4bcc99712f133d609d846699d306c42604ce5867a0c9480c49998d0a266266fc057061d2dc619883251fe126c60c2817d02cd266609d83dd090e119a4cbc999132e0ecc1df8b70932f26644cb83b1136133362bf837c93330ef41dd83af133132ce29683109947014c0cb49839306262c1d98b3493070ef41d78982993b32741de83bb131932764c583bf16ad3266214897a990b0abc887886c98fb03ec0b34c29835e029c0cb4c0998fa30a41958c0898fb30a46048c29067a3fba63dc577212d31e677883251dc130266048ffc98530cc46144c7781921cfa63ac51d03ad136626c823d04863eaa26cc4d91ce131c6638823f047a3982638ce3704863e72636cc6d1f5e090c71e4c6d847e08f473d4c29866e0c7c8094c09867a0c947f94bfd8bce08e25f5c4ab0156065a5f3c1a50249207640e87fc97bf272c0788a9697b708841244bd58b321eec3dc87e910b647625e5c5ab09e92ede23f8363248e13140bd817f08d22ebe3668774975b026c1dc859907312b2e0da8707098526be36286cd0d5d265637a8662910b06bc88d48318342054a200c5d3044d0d261218241186d033618e9186809b00740c1818b0a7201341a4840117de002c07380cd02ce14e40058d61029e1b6436384a5095627a44ee8d3b0b960ed44f540cd8db21b1c25585392706348c6b485cb019a) (q (ReplayFast.packedGroup 6 0x128424e87cf0fde0f0c2df8d7b2a4b0d0ca91cd172a43011c17b551f98d207e4251849d1a9a1f0c3f7951d878a02fc5ff551b83da50d20fcc33d06620cec6bd8cf722c235aa03dd08f00f607e4098870aaa33176411355178aea0d82a8ac02900dd544e3b68392aa231bbc25b54ad814652b2a10d421160a0edc57e550f8c0618145e5550d8552189436e550b80b2542a754c55d0aae13d2641cea9167e0ef41dd898519062d02754cea916820efc4c291a501561b141d54ea98e06169c262817f075538d67548243047e38d24b0c06712c1542e29a8310aa1318ac20c4ea99c0a0904754550789c613742b555058bce08d2a81cb1d153e17d458d486b8a1221aa2f2c5e90bca1b72a80c6270dba17a420d54ff968a2aa42fa8b42a52f03ac94b42ef95fe2cbc1778b3aa9fb14ac0f454fb92ee019c51754f98fe21f12a7bc5df0bba1b72a7ac657226949be376926f056553ce341828aa32f158c2e54ccb8146465a663cccb198e065a310c6210c3e13d22e1c5990772170aa78c617084a18faa77c62329db0bfc85894eb831a0eaaa74c721216a05da201c109084a100a8cfd19f2369539e2ad94e68cfb1a0433e86cb086a26543028c7d060a440a755c6ef1d55539e2b09102a9cb1bd435754e385fe4992755c1ab078212e26cecd810482367274aceab1d2953863018994a9bf188c20c54dd87c611aaa6dc6ff086e12faa6cc50f2109535e27184eb07d6006418854bba97628caa6ac30d2812534e29886dca9a3341c2b254cf870e0df426e9085071550969e98a5a9f8f50947e354cd83860832a65c3bf07722a72a64c1a928fd531e2458ce8a98b014c18754c383520acaa60d2b725752f560d486f117aa0aca3c1c59b0b861e0c10154ad8b4221dca568202a97f17841f253fb89d24feaa5ec3b9130152ee52d854514b152e601e82e4a96f1b3436085caa96b15642af9102a537046468a90b924da4a6aa59c55d0aae440aa58c27b04d152be9068877295b1fa43c454ab809a2fdaa54c6ff21554dde377937698a71494629513b8a0644eaa36c50b28d924fe0d1893ea3c716848f14bb3805a2ecaa53c505222d4fb637f93eca70f18bc9c3526d8a6a49b2770c1131dc138de3448e3690031414400444d893e11321cbc4a3072d5106a2093b0a5e714bc9794d45a1920b4226ac4d505ad2e6e5cd8d44926710ac2128932a93714942878568a803500485c4327a9363fbc1938ffca9370ccc18d9012a0b7526c82d83af166d529618d8333065a404aa51ceed1e6e37947bb903509fe07bc99154a1876a10ac5b2549f85fe34529d4d3a9170d527657889cb08e22bbaa4dd05b16ad48760408461028903ce285921c8117053c07980090115076e7028e1903de395a027c04f03b552667658f2d03de3ff2a4bc33b2899299e5338a3299cb3394817832b201951e60d9911a9e8b51e40f981ed1e89525629781e4a3371bbc8cd85c2a927296c2158a56a92349c421e5489a9122912a47c5750aee3d5a510ca21235a28daa46c4ff0656011c38e548b9d8a07b479350fda1fa3cf2a44ca43076a28ea9a7d12b228634927a3d34f1e8e07b4781534f83e64d3aa43cfd3067a3f72a42ca31146e0ed451c54838152030aa3fd47f236952061d883bb149d152e2a58549171950cea198b06a8ff2184a18506380fa418a6dbcdab03da36daa3ec1ed1e5151ee6d581f11b3151e678081f11d1951de5a08b3f076a2cbaa3ac41f147d4d3e74881f11e05479e9a791e71a9951ce27f9054a8e351bc74181f11d8551be0f981ed1e4951b628184fd1e05401627f85050a164012a35c52f21fd51a6297820721fd519e01790caa8cb460478945ff8ba617faa31c85728c317442ff544983da5122a2fcb1916160ed458b545d9d7e07b4791545b8762293aa2cc1f31dd9515e48a83bb12314dd63779374965746b459554559dda07b479b54539e4207b475e54519fae07c4790544f948a0ec451d544d9f6a0cdc7eb4f1188562c22533c429085a299a751cea303e207cc73f4ea39d4607b478853c5a78a07c40f98e86a78b3bc40f68f3a9ed34f1419e8f68a89713e42819002a8930114282871d805a1c740e75447873a4402a22c0392195509e2f69426a88714140e752158aee01cc90a808ca81f140c8044f31808e01147984b7b96f6503a4e6c1a513995106377936aa34f1bc48d391b6a87f11c459e543d825a05524e6c1a7139950ee0d28617282550e62828448a81f503c58d54378da614b49ef9408906304bc2388830a86b142c94e5433876a2bf2a18c6f10b853da61988f68a3e31bbc8f853a782fa063406151fd8ce604bc239844e912b358444a91fca2a714b49d347af8dd6454a3d2c29f0c32088435f87a50f5e265e4cb816d04fd18f62fa863d24d150be244838a8c7b4cfc31e542d912649c29f7c42b27dd50ae8b384f482af03c40ab526fa67e49ba49fc1a5033624faa14cfd70c6e3f6aa13c0e307d5509618f8fbca847400418f9016a843260c4bb5365a6ca42aaa0fc6192825109e37583af084d41ce874841a971341cc5c4842d162d3b761928edca83b15dc446541b82fa09aa9e5c6cd0da64f2aa0cc4050699505e29683149d67383c1208eb2a82b02ac1d34e3f847e38faa09c6ed249d5046053805a8e4b00b4392525d8dda4972807d00f067a0c9480d500fa01e) (ReplayFast.packedGroup 6 0x20746ab87df0ed620843fd47df8f0e4aa461145899a4e2c043f187df212a1db438c884b07a6355c2c492c51add162664b8cf683a30f1c0ba81d117e915560f985bf094612741e187f70fde1fd43b6884d108e2ecc2aa85510bea133c2c447db8946127458083c30fde1f6a3c0c6fd0b951d0e37e86230cc51cf64be87d10fe20f0a23dc4a10682344c01681f30f0111de250849d1049074623b85bf17f6319401981d1028e07cc05f84a3093a0f143fb872b0e6a1cf4a8a447783a213dc251849d08ee0f0c3f687f50f9a211c4be847b18ca344c1a08d6703e618dc2aa447b894612741e187f3103e1fdc39a81470e8611ec4084743828e1d0c5e38cb1048605945e0447788ee143c57e447783a2051c27b84a3093e127416d83c308ee1fcc40f881108f611e46b8447b893e1274615847b17e1204624f849d18ca317423dc69908f5074628784a3093a07446328bc70b7e0f0c3f687f30f9a4254408881f12fa0d746218c47179a2bf41bf87fb18b92f36250849d0682209462b4afd8946127457e41d189be13dc0e88bfb0b7e2f34009803d00922f045f4824303e6456c5d987630eca1f34844897d0aaa2f6431b840517d92f365fd85bf094612745e683c30fee1db45d94cb1805a07cca2187630eca1f34844897d0aaa2f6431b834117d92f361218bc1047e03f406b8bcc83a3128c24e8ce709ee30ac27b81d1048608fc6138d17196134be1cf91989857128c24e85bf07861fdc3f787f50eda213442391910b1a163c26785f50a992fd61e3850f02ea30ac5fa4cf78f0e41bc6114c2b8a1e31846158d7919ee46443c3823f184632bc68bc03d20f133de251849d19cf1dac3fa80bf078930ae6bc8147185635bc64b876b0e661d0a64bc78702ca308a615c1470066127c24e869908f6208c39a92bb192d11de24f849d090e122c59243c7985605d45e98c3d078e02fc01984a3093a0f143fb873508ed335e2bb91c08a87150c4be4ca198d22bfc2188b3e9937128c24e85bf07861fcc40f87fa991f1f043e187cd0fde25f46438d591a26359c20283e50703128c2508c6907020d8c5ae4c87894612742df83c298e7090c5d94c6989422cea406c4a1093a18dc168880d085d0d76251849f06b930ae0ba83c718561f0c3f784a3093a0f1405f8bc709ee019c94e4c2b89ee0b425ffc0bf17f52efe5808d7896df0b5c8aa83d3893e12842e883d2963f53e416843c786620f1c51dc32519b5207624f84a10ba21fec40e83d28ff7127c24e82d2878f0cc41e38ce719e630f45e9802d0ba2127c25080bf0ff61d8c3b587f90e660f6c004808c8ff74644a53823f03da32e4650911118e50f1e1988317078e0cec6754477a5fa323a1e3c4df09b6101418982f58032456a169c69908ed05d666b82d319ee0f1c0ba8c2b0946127c17a8d7b0ff61fb43fb87cd212a1cd44be8d1717fe02fc51d8b1f06ba34ba58fc37f111635d251dca3b03e631a251dc4a3094228bc51d82ff147d2c06251849f0aea0d6a3fdc2f50ff635ea17ac3c70946127417a87d10fe2547217ac2d319ee0f1c25184a12a4a0b4c67b850f078e05d461584a105ea45c42b58c870a52213c68b42f58cc20bd24bec4a309424b7a3fdc3c7093a128c4be42d382ea30ac16982f5824235aa169c3c705ea0b4c1e384a3094212743e087c30f9a1fbc1e187fb1af60d14a9142f59a9a31a2169c175185600e41e384a3093a0bd46b582d309ee0b5c3e187ef078616dc5808d7b2612335a580c3c7093a128c0ba8c2b00720bd46b582d309ee0b5c3e187ef12fb0f0c3fdc5bf1af90bd60ba812118550b4e0ba8c2b078e00e424f849d05ea35d416987c7103e11e40a78bfe87ab101458942f582ea30ac1e383d51aba2efc251849f094212743fd87c10f861f343f783c30b6e35f42df8d7b12fa0bd468b8405164211fc58f42f58946128417a85150ad125f624f849b094212745818b051602115c25d843329a10d7603a835c8ff705d461583c700720b546be43d580720b4c8aa81f8878f0f1c1988cf6878f0c5c0ba8c2b067a0c9419d8d7b1a2e35ac2878529210a003c1898bff080a02fc6ae81f90a1e128c24e87fb0fde426c1e341f9893e128406583d482eb35f4a8f8cf712fa35ec28781751a5e00f4251849f094215d41ad87db0f9e07e4a92908492fb05d469784a3093e35f42ba835b212a212c8564175aa3e33dc01e817506fe35f417594b925ca13dca938d7b109a16fc8668c9a82eb547c67b803d0946127c24e8d7d02ea52e484983170a1e35ec2df83c30fda1f345b7897d16792dbe25083412566345a4bec49d16de2cfa0bac4a3093a25f41b1817516c142be16382db28552dce3e692b282eb35f4a8f8cf7007a2dbc8b08d7b0b7e2dbc20e80e70d7a128c0b581750d6a4ef48fd91bf0dfe42bc5b953bda0de03dc06a84670d821b342e58b6296df12fc67484c10d8241bc9de497daa3e33dc01e849f094254ac4be84bf19d21304361906f02fa105c5ba497daa56547c67b8d7d007a128c24f84a122c235ec2df897d16d22dbc218922327fe533a4becd7d2a3e33dc8b08d7b0b7e54ac24f84a112fa54a45ca497d9afa547c67b91611af616fc5ff843112f954ae24f849d16fd2c9e38184be92fb127c24e81f9017e2c94593929512f92bf65838afd160a54a638190baaa4f0c5ca8f8cf70946))))) (q (q (q (ReplayFast.packedGroup 6 0xf941f5830906ca008c27a4bd9aa56127c5e9c703168f2d1c58a4bcd85ee127c0bf90ab0e062c543ce80ab168d2f1e1b284f497830e941d386d3177b063420d4b99830e11aa4d4c3a5282a169c4d483bf17312ee61d283a70d9a48fa494cdfd232111ee0a191e085ef11ec24f849d16fe11ec251849d16c2074417b847b1772127449483a5059224945b649298b4e1b340e882f708f62ee45de849d124a2c5c4948b8717960efc1ee89a108d605ec88d4bbd8946127c24e8b61124a2dfc49482ff16da4f2c1ee8bca977311ec5d8c4a1093a2dda23dc4a3094211ec5d88b5d176e2cea5d8c47b0fed2ea688391ae96df440c36e4b6d874a1dd42028309030e28ec2354b6ba7960e9223dc431093e11ec5b58b1508fe2bfa5b5c47b093e2c7c23f8b5180da29525a3c99f077e2e0258fc06d147928ee342868909e925f635e816b28262b9223dc43305c2128c42e881308f62d945db8b4288f70b8420e843310ba204c35e84a302d62c7c5db941315d50bde17b847b12fa28ec58fc43108662c7c0e884a3165e2bfc64183090aca01a494a8984963f07441718afd85c233c41988afe9477127423d8b3e92fb11ec6344825866233c223dc47b06c620942174935894612745b0482588f6209424e836309462d82412c47b06c6128c2188b0b00da292a23dc2f705c211eca95885d1027107435e849f02d61ad45c1924f15dd1fb6688831919e118fe35e816b0d6a18fc99f91b48e7b02ac1d5447b8fee127c24e843316fd0dd601e908485ef127c25082f706ea2dd425184a1093a11fc1b18b6a885f128c2508b5c878b127c2508b468743128424e8b4886eb31a417bc2e103a2127c24d849d08f60e843f6882505ee0dd41bd801100fe0f141738cf1176210bc1d58813097a2d42217c49f0936127436286cd0b4e53442198b50878b127c24e873c85ef1fb417084a3094212741bf8cf117a624d418b834519b602fc02383c5085e0bda49ac37f0fda2ec41708cf1074211ec16581d10946127c24d849d12fa28ec49a8b6d173a2c943f883bf135a02ac57e81af08860c9466d8495073a0c248924a3b85c233c4219856c92fb1fb4170837f19e20e840e8849f12fa2c5458f8529147525f61708cf103a225f42ab844292fb15ac3308cb8904b1fb41d0847b05960b840e8849f093612740bd8187031202041bd837d06fe33c44128afd0b4e0eac2048309163e24d40ae897c963f10cc2b54afd95fa10cc9f285650a520eaa57ec49f093a2e7459283bf223626b2412cbd3093e1274218909d104925f624a91250885211e369839d08351fb61d087ec904b02fc4d6481388160e7c0cb47ed893e12745bf843106622c523cec4a3093e2d7a1d0c47b05c205d422a845b08ba1fb4412897d06e22bf421884bd097610cc24188471aae0f4c38c87c7163e0b846ab8bbd0596074424d881316de41a40cb839f0742106ca80879c96df05d4283802716dd211e16581d102ea126c5d488130fe2211c0138bb929a2169c36e4bb98a0e2ee45b7c33116dd211e40987f120d203dc20d80d70a52211a5d4c2cb03a205d424d8ba9217e2bfc48787c106321fc43fc83d3177234141ce86dc9753126c5d494d1121e169c3f886dc963f42fc6114afd904a1fba4bec7db104b128c24e8824908f17bc27a47ed894612743f6882588fe0d8c5b04813802a008c07b480f80224ffa406d457120d1fb63f687ee8fe3149c31384f48fdf127459f47ed88b60b840e8849b086212ec21982e319e22ec4683856a88f711ec1b4836f0fb7128c597447b88f60e0239ec43116a111ee251849f06ca2d7a1c0c49f16790b8623d817505c20e045e9847b02ea0b841c084fb067a30ac61e4555842249b223dc73d08f62034170817503a20d04171837f0aaa0cf42df84fb0fb630ac623455589f62f1c19e85548e7b1cf4170817509f60cf4407473d867a05d464d82e088f70b842df833d08f605d4251849d07861fb43f787cd109a1fc41ea8d0c88f70cf40ba82e1070216fc27d81d10fb61cf466d8cfd06fe11ec6158c428e7b0b842df84a3093a1cf223dd19308f520360ba82e10b7e13ec251849d101a0ce431b83c30fde1fd4426884721c61532407c55518b920360ba82e109f60cf42aa8c5687ab1a642c7438189f60cbc58f8c8685c305d417083d509f633cc197880d1ace128424e82d10f821f343fc87f107a6344c6ac84050fee0e0423f8b768fef127c2508b748fe30c8c4be4477903e11e21eacbfb08ee359c0ba84a30942127419e80bf078a1fb43e687f925660f4c6898d5906820f5223bc33902ea128c24e8477101e1fc45ff83c48a871bfc25f447b97822f645e3854318e510be3f887d085c31fdc17081d102ea128424e9193184e11ec6b38637085e204c3b69093004e31940f982430f7d11ee1718c6517fe11ea3fbc2e102ea13ec24f84a119e62fec01a880d0fe62dbc16b8d671a5635643e087f70f9a35c44be84551a2610145a34811893a32823fbc4fb101a127c23682d118d2323c1ee8b3c8fe700d41ae87d905ad1f7ea7c82d6878f1be494142e183a20c5c19782e319e507460ba83c70a1e0744170833d1af10b86287833d05c20cec6b145898df212fa170c33d062e143c26f82e10b12355c02482e48b130c5c172801322b60c942028d1085c3143c19e8c6109ee0b842c4837f1ade) (ReplayFast.packedGroup 6 0x177c2f085dd06162f0417f952b05ce244c20b87750b4e2c5c5c38c530702152452b430b86e2127c24e87ef16fd0c260788ab8859b21c41b8849d168e0b34185892508be2f2c5b6836f06c613d4315830907b9117e24e8371168e117c1b18b3e88bf05d4288849d070a2cfa185c87106e205d424e830b0a221434564922b162d0c2e4388b47059a0dc424d849d124a0c2a166c2cd05960b245b5430b979610441858a3b09ea0dbc3ba819308be1b725a3c3712a552b260ba85110a1a07423f7c36306e21fba438cbb106e32ebc438806906e210c424f8b15176e20421b8d0ab02fa05fc8dd8371093e2c545db8afe86e342ac0bf83dd030221c40ba849b062e0efc1b88bb70fda24444878b4103a2169c2868ac886e32efc43890ab062e05f405c8175093e126c5a38b3d0b4e122417b8b5306e2181a438c49f10e24a0c5e34b1f85fe0f12438c49f086221c45a88b149027127c2198431162a0cf44094871886610c420e8bbf08da05d42f886bd0d761ad42408b1f16362c7431d887110ce1a7258fcbb7163d25f619e897c977f127c8d28bbf178f267c5db8984977f2ebc25f8431093e2efc5db806910212efe0348b14975f127c250835b16e9222699c888886e32dbc3118175082e0fac00991f906e12dbe311843521612d4e28685ca904b0cf44124b3385664cfc31c445f8d96103448943098156064c0c6849b0dba117c164830905fe05d424e8915147614342e58b21993a2c1222fc41b08be0e9257ec84b2199241e58289150b5e13d23fec33d24b91fb628882e28b5f1444286834c881f143430343dd8b5e0c241d543a18fda0cbc1918cda870305d42f085e30b9a127c2508d27195e355c06883db0ffa1f745df41d183a233ac19c8cf085ef53dc2f085dd031e105a0e8c32f065a358a0bac90702ea0bdc20790ab030205fc0be8381097e11fc1d081d109362444487841115921b4c5e583dd082d2b2651d86dd0eea189c1b784f4920f05d41c082f7081e26a425f440f874205d41c082f703a2128c36186c127ba103c4838ac9098205ec0be846908ce459c1ee891d09ea0da45974ac9870205d420789a9894626a2483c38102ea103c2518907135311fc597490785ee05d42078703094613040d98b0b16c60efc4c9440f874205d41c082f703a22edc40082e305ee0e8420788018d8a1b0ca76440f83a20bdc1c083a10d864f7420881750e061bfc2b2840e8823139427483090615103e0ba8381176e2bf21d0c4a309422d741c0817506b72edc6344175926a05d4250849d06b6103c49a82f7094212741d0440f926a0e0417b81d109421274166840f126a05d4250849d06b5103e5bb83dd124a0c2a1d0c3c516ed0d6e17f8b7685c304fc0124175926a0e0417b81d1093a05d416683a107ba0b844838bcb06160c2451d84f506de160a185cbcb074a0eac1b7818d2a1213d2170c17507020e841ee82cd05ee0744170830b05c642141b1801517960e92185c30b19d60c64684430b86420cb466d42e182ea0e041d083dd059a074424e830905c20d8c1b7891509e90b861d0830902ea0e041ee82cd05ee0b840e884a3093e0c2c842801509ea15c419d8d631a42315c6b3880106b50c2e19d82f706150e8617b84a1093a2c841b884a1093a2c841c083a106c626a417b82e103a210446b18529081d26a6250849d13511046250849d06762c82207d31306250dc619d830b866233aa0bac4a1093a05d45bb42e7830a06345d7846a82eb0e0417b83c502ea1b4c366839d241e105a0bac2f7078a0c24164838103a21274173818d0eea0d8c0ba8915147505d61c082e7031a1dd41b8811305ee0f1418582c905c207440ba84111aae0f4c38c87c716660b840ba849d081e33c4483850705ae009c012441185ee0f141738411070206343ba8363061242e45644b3386c60b8a564c49b031e1b740e88ac90dfa15a2564c2e103a205ac24e85650e0a2ba49e68ac9283e2d62173c2f7078a0c24164838103a2127420b86cb0c4e244c3ba836f06c613d400a82e7120e103c17b83c50612074420b86230ad5244e0c3839f08d50f1620a8413031a1b4c1d54381aa560e043fb43a9a952188c9f94381878a0e0417b83a9082e05f485587030d8a52a4260818d0826074424f879d05fe0c243ba8565162a0dfc20743c585ee128c24f86c30da642ac0bf83c50eea2d7a1e2c2f707521b0c855817d082a0b2425f911f0c56189c1e281d1093e1e7424b8923178d0f1617b83a903a21be425f90ab091205f41e28913082e188c315879d05fe0b8c4c4856b081d0ea63fb82f72a560ea4251849f12260bfc5af49138946127c489817d02fe106436983ab16bd244e85586c30d8a1064a75879c881f0bdc1708be8875354ac5e682f7093e2f641d48bd3223e103c24b84be881f127c5ec82f72a562f341d4840f17a642ac0c081d11226128c24f8b3292270b3424f849b0b4e17941d583e5081a0c244898b6e9313127c58a440f960626241df8b528753126c94181b30d8a1b2437c84c101ba1e7424b83e707d60ea41d584eb081e41840cb4bd9aa562f3417b82e103a2127c24d8bd925064a4c0d986c50d921bfc26080dd162a1e741f583a909ca0dfc2b28be99ac60cb46784bd9aa560bdc5ec90ab03022f340e8849f09362c543ce899f077e2fa42d38b8097d30b342f283ab0eea)) (q (ReplayFast.packedGroup 6 0x285610290fe938702ac9d391ba935b0a84083875a82ab1b9c097847302a926a604d94bc896f09ec1354451896e48942284997a36e04b492f4989886e447235bc6b704fd25f61b493b2926b0bfca0a4929808a13f419b9114922f136c272860e92271894335490d8b361bbc75583c126d5241e22b83e48ffb14143fe487fa4ae285243cd42724e121c6068951890df034489348259c6a3e6411e8e589027142c27f8fb89023140c27e850720a9203601a82d4819f00d406780888fbf033c00043c9806a1f7c1e447fd806624a23fbcb3b084a2d0a3f7c4e309ba159a3edc4e909c2159a3d2c035273d1e7668a926d270d1e5631282688df7143c29483430ad51af693f8cb68d77141499394a68d6b14742a8469b8caa46a231fc9d9168a11d459f42938526317a31dd213257518e60df80730e1517d61c78a308bbb1f1486190cc8a2f0f04527429397e60a4c6bb85090a2e32542fa93228a2f325403985170a12177401981bb177612a424d84ab03da07cc64080b11a1e0b042fa8639011a35cc6a0872d0aee485463d9145269e01ec41a86970d264644111859f0a3e3b5a149c2930bbb12a42558045008e2432264c3f125650a4e5f98c9500e61774677851126b635541628639018a13240688c21195a00f49d185e301fa0a4c3074639806606ec38987310c711776019850b0bba0b443e587350c7302342fac0bf1a8117761988d408b630d1c8b845af8a122e9ca3044c98196032426445178ba61744264ccad27023552240c50b066a4a720ebc0730902132c26481d703ed12060e684110ec6133c217d08f03ed10b627f81f3072648248284411a66e0732123c9c301e2284a0b8c2210c3219d437085f508221e54437887f17b6091c91986390d3613e421787ab04fe05c43d285b90a2e07cc01b81cd0eca42242168550885f08843cf93b488231e6c3d38996874349b405a950a86b73aac87a91b483a3188c2094175855616c436e416b89460d6c0b5849f02ea07442508b6908622c340368a4c86b705d40e8816b094612841ad81d1082211fc42e816b09462bac0e88175074210cc0b584a316162d940ba841d0d7a1ff21d0c16b085d0dc6294830c86b710c45ae417583a205d41b883a106b60b861738511098212fc0bd86ff25960b82208c16b0fb50e860b5879c86e305ac251849f16be05ac251837107162cba1b8c1d106b705ac4d442e78df2120425f42e188ce1b0425f42cd890203fa0a0c14105c1074649a816b86b6074456482cd074220040b582e7093a0dc41b18b0486e30d6c0e88ac902d60b341d08801093a05d42888385160907461ad82cd0d860e849ee880102d60b9c0e886c5093a10442d78371101a13d41b7877501562c821b8c2cd03a20dc40ba45af86b60b341d0880102d60b9c0e886c502ea12741b1877506e202ac58b8b87077e26821d0c16b17610dc637e86f70c0d0d6e0b582e7059a1b1436081750ca20d6c1b183a506e2101421e435b82ea0b34328841d02d6074424e8b5906b6181c37d86f715d22d5c31f854714850d6e16686c5094212740b58b4906b6101417383a506de05d448b81d109b6144428683a1120d0d6e0b58175059a1b0c36286510617110c21e82ff061505ae17382cd02d610745db87070dfe0d6c2188aff12fa2d0a0b5c2e7176e0b3438386f90e0612842d785dd16962b9c5a781750be21aec0b586b50fee47cc03b45dd8b5e0b9c5db82cd0dfe12845a645af82ea074416686f90dfe0b9c3038ac9176e200457f42e785ce18c40e882cd02ea17c435e849f02d61ad4250849d0bba2e4c3f78b2505fe200420e863b0b5e21e430387bd05661bec57d47ef85ce1fbc43c87bd0bba127c0b5849d102201dc57d4811859a127c24e8705173a0efc10b89ac8fdf05d42f886bd0d6a18ec19c86388bbb0b9c25082cd0e06127c2ee8b950e0e2be43fb81750fde14346bc854714bd177616687070df20b9c31881d102ea17c435e849f0d6a177420e84310c76181c43c85110a1a1ef4408882515bd20460b586b505651776166849f1002177458a47f782ea17c435e816b0d6a16fc59947ef859a1be4173863103a2181c0ba45dd859a1be4173863103a217740ba42e7859a0b9c24f84a1093a2e4c37f8b9685cf0b9c16686c90d8a1b040ba849f093612745cf865129de42cc3298b25199e0ce466442e783a20b340ba849f0dfe1be4173880116521776564860688bf06cc26042e7859a1bfc24f86f903a205d425d86070a220e2c5aa41d1859a05d42f882e708be1bfc38381d1083a204c35e849f02d61ad42508af926762e5a0e8c2e70fee0b3422f87030dfe0b9c0ba85e109be139436286c306160bfc20b856502fa06342608775131207441bf87ec88bf54ac173c45f059a1b0436281750bc20dc41b182e708ce06140c383ab0d86128424e8b49082e0bfc328844288bf0b3436086c502ea17841b8836305ce119c0bd818707561bfc38184c1070231a417f84e509be1594412881087030d043f642e7859a05d436086c50bc20dc41b182e686e30e94489877485cf31a416681750bc2137c27286c50d821b0c18582ff12261dd41b187ed05ce0dc437f87030aca074457f437182ea1fb435386c90d8a1b0424d849d0c1642cc0e88b0485cf194425d82e686172ef41d542e785fe110a166c175093a0dc443882cd09be) (q (ReplayFast.packedGroup 6 0x5ac68048dd82d634e2056c2c703f6008405642a1854248c2045c03101151d5e239875682af06940ab48d583e64f8a468c1f32919231e376808e918b0e2c243837c918707b478748b981561dd245bc16b192522be0b58ca6914323ec45083b711ed22962399258913b1f74831428183aa151c80c42158fd2478a010c8dd00420a044528215116e0edc44e42159ae2085446383b511a9229601088dd114a084444e48a5914a008446e820f1185229614081ab0172008446e8d710de622e4452905723ae107445788c69173084c46a48b79ae2231a457c7b910b61eec3f4846d0b322f5456f8bad0b8a0bb429c835111fd0a06010828111a1008646e82130041229e37e919689db1bdc2e54021804213b414088dd1ae2245448583b5123113b646e821111ba00840e193c50a72083c2768067115d13b614088dd1ae224544858d5d11e9008646e820f1256231445388f9004223746b886f1298613b445b88b908da2b7a276c8dd1ae2247437894c30f72216c0e183b90b32471c8d381f11d0d0086462828111ba35c427884e1004213b414c88f106fa0e1c23681650c1e23cc4578921126e23f41db91ac91e723746b881c511e6229445088e107821362479c28111ba35c40e2891f11d623cc45648f1918a0a0446e8d71090e24ac47888fb123e22b43788adf298523c647c88a7123a2b7c82b48a5a09e46b41da88a4918b084446e48bd9e4e3fa40f78ec491730a0446e8d71116e22ec45e83b523591b7e49288b908e2248a140c8dd04220a021d4c1a51a090a060e282810d82070c46e86c5041a061c1458d730dfe1be436f82131ae2229c495891d11e2232449888ef125e128c2cc83b90a8e0a8430c867521310a0646e820f0502237448788c5075210dc0e188c904f651c2479c3b909b10ea66b884f10046006c27484bf21560d4423f817d02fe0c541f594cd0da6105a140c90f11ba23148df8d71038a14e41d4834716da447425f90ab08da06640bd817f299a1654366828b0502247445383b91a0a019c461428191ba084c47e88bd12720a0447943a9918a084c6b887db09e2008c00d84e9086e12fc1a5847f062a0fac1d448c58426138427485691189240623f837c918b35c49fd821309c2070c00a90851812240446288a312120ee49e24d7b804213b438184c508fe0df485585cb068e0e126bcc1c318bd35de6d981ed1b3d35d637f84c49ae707140e186c30d8a09b452fc18d041906a60d48a5e9ae302d42d994cc95fb16641da9430850319d409686e7033e35fca1e91f70f661ed43d388670502223c57e8d249a1f1edc3a38cce8d6f11cc34e42538d6e094a0a1c1431a1d16b62d6820c9adf33dc334862504e135ae16394b3226d359e116828a9ac710148e64d5d835a0ed46acc5991a09355e16386fd0ac645da667c41f199d355632286510db9353628e84ff03de154a6a0cab90782259a695c6d30d8a198a688c17f030e0bac0b34b719a222dc2693c2c70d0e1a2c7544d21a06617647d54d13847e21aa688c32906760cd47f74d0f838a1a34145446b88d6119434084989a1b200485d4d0994ae26fc51393b914b93416378936e99fb06948cf8be699ef1bf49744cf3834a0aba678c29d025e4d22677c62504d5244636084c4879f151ca0942c7858e2442178c2f1079e4392418c0f1106133ae0d3918a99cf166c9bb4cdb9c02389411f8e30999f04245f34cc98dfe130a3d5d3c90f55297e2cc8a5e86730ce47f94cb98de2171265bd259244249a234ec6730dce1a72658c19d248932be20a86c326b932b631282669943518c4284afda11e2bf203cd3cf06320cbc80d404b80f2012a1edc4a1093e0f6a64dc50b25a5325e7c6823f1fc1075e01981d6992b00b428293270399323e7a181ed1df5321e0f981f11d15320e356860e990308fc8654c7b8a0635142c64c698d961b043334c6581320b2e0d580c0858f0b1c165838498c3097c0f44c5fa8f607cc6db4c5d886e2db262bc6552451314e2d383a4988f43e48774c43a716224c06f80fe987b1894133917d27e11d0e2b184350e85292652189bb27722922615c3b51461309e040837c98470ebc56048259c6a2092610c1b329512ffe9dc893a97f70c14317940097eb17843074bf39cee382c11f8e3a97e327ac5798b8727722e3a5f6c6f50cd52fa622a849497b711c42734bd994a20edc5324bd396aa038c85c4bcd8dfe447a5e3c11307c12f062f083ea977f01fc2c14bbd8da61b143354373815e0dca5ddd00528da3b4c27c8ed09763180c30284f4975f0f043a74ba782ca03f25cfc03505ad2e7618a84e306f92e5e312826c87c3188c20b42c985920c14089841707c213d25cac03509fa147485e4b939d8618dc7634b6d8df2122425f437386e61dd25b5cdab029e3832265c03500e602343968735211e1f2c0fb84cb05ad2da644990c696bf169ca0b404985ca0124171448f891e0e2a5acc6ff08664a0a5aac62f27851d163a28d36904b209476a4b5388aa509a5a8c2ff0e792d3e110925524fa49325a6c58108b60dea5a4c55d0c412d1e2f283ea966714443074b2988aa0faa592d42d218d2c8626e84eb0c1d2c360f9938895f70c5c1714af9831e064c0c0818924fe331a574c69105352b9e27583ea95bf1eec3f483b90b32026c8f68386959312a4908423b8bce08ea52fc3b928fd) (ReplayFast.packedGroup 6 0x4ccc2528ab9179e340c25484a50f322dda652cca907e2329270ac1910daa09b410f90ef0f4e1ecc9344bcf81ce074c12b8e152956002c5e48c01047e2f3a70ace1d18b2385471ac6570c153876330827a8fc31f8414c8e1c9c2b38546b64e25981e1d7c3308c1e9c3b12942538db19b622cfa70ac23f1955382e20f8b3a9b6f04246754db1968a11bc59e474d8e9a32aa6afcd5f048631521a4c349185a301411f8c0a86930d2465a823d18d51f8625387e11b5f50fc4ec401d808a011c00e4d9d89f613fc6354d9985ca0b8c00784db062135f675982431c7d2d7620f83b516b935ee1db83b9170d35e62158a849ae749b468a4bb19762044c20a46098a1a195c3044d71a1d211ea6b7cd9f1bb208fc6e14d67848638ca6a7c6812501352e39692ba9a87188c3334d1d87261d8c3b2876f21123ba41268d1c9a7f04242104cd799ae529a452c12f1149306637f91be90b31bbc2e2473b88e63062060c1ab01321bbc24e859b0fd61f943c5873b10b244bc10180c123421714014857709f216444258853211e1dbc39992b91dd24aec09689ac8fff4b6c84a87fe9a7312241c34d35852e087268ed2b50aa5344e01188c88e0f1c1c8df4d018b363412671c191032a016a660c487027641aa651c50d0c1d015e02b8ca2997315842ad83ec994f1bbc8dc4135826a059a649c5631add313e0598024983304bc8a393291afd2f96936909f2a15114609781a108a12f2e1dc92a49763104c68a8627046d2e5e06583d8850f0a1c14d4b49964a542c9c34a3b8da61b143324933807a4aa247cc52d29a50b1e1638bb091df0b1c5a448ed858e28ea3f8c2c70fe105061638140826b0b1c09a48eb858e539a33ec2c70cf923a616394b28c430b1c31048e5858e4792471c2c72a1d238616394b4915b0b1c75448ab858e2f2a451c2c72519225e163914c8f1f0b1c8b7477d858e449227ac2c721cd13a6163910282230b1c08844e1858e41a2012c2c700490fb616384f484a71edc3d9879f0f4e094a115cd9d1b5d06e6031870a8047228c011824d1081008e45588a309d207140e1884116aa24bc0be80231d223c6c46f8e21047a23a444b88ec8287174c6894023838613a40118015028606e407d8d82837313a40e181c51b62366445588a3108224bc0be8b5501ce08f4456889711d1050e45588a309d2210449781c3038a2d5415a84f109c206e447086530cb2237c0a192ff09e21384307892f02fa06140e181c516aa13c401186a30d5a456c23384c30dbe3c6411e8e1c828705f40c284f1038a008c0e18e811bfe0324471814305361a8c356915b08ce130c36f8e8c8287070c0e28e811cfe13c4011827d02864ae41f6877d1d121e3c11548e389e2138497f48e189d2008c00a88e301f62382471c1c50386238c749823d1e39238e0e281c3048641da470c1c5038638546ff48df8046005407d41b99156228c420892f02fa070c0e28b5500460054474889701f606e244bc4e91146070c32b86530cb2225c6438f42912f107c85588ea837313a445188ab00420ad447081a5055e1ecc8868ccb11ca070c0e2884116aa225c31881b9006646443b1878d212a05dc46f887111c6174c43548e389e2008c0e18f411e660fb41b188e291bf46443b58733006600840e281c31e12237c97e859b190906e627481c50372070c73f8e811bfe3a4c03980310192018c90d8400915b07140e18d991b62360c4568db891db07140e18e911e3638847a588ad819222b43c348df838a070c28291910ec61d9c3c690c3219a3c24a328e12915b174c9a548aba106228e27481c31d0613a427881c5004613840e180151e2a22ac27481c311463c9c2828db323221d9c8618abd115a1f6c792854711d922b60e188ef1e15228e45181c3038a32b445688de91df16dc86648ad89d2070c0e28f151d0613c401184e1002a22ae11e823f1c2e4c0479448a389d207140e188a31d063c547858db31e4e00cc97e872d0e66423c3b592b904424642451c4e9038636cc05f8f2091430d8c45c489fa74e09b244cc07307364332434c73321b50cbe1978b9e89d300840fd81c5003613840e184e9002a228415a88ef16aa2264499821d0e0609ec497817d10d20c4c85586611af24f148428c09017e228a44cc8a1056a23e40e181c511de2d5445082b51266019c456889f1156415c37987b70f761d1c417827b125e042420f8ccf27c245e4073889908da26c24c1c5a7114d24ce47788a1056a09ec9d3892e91eb11d49b648a1914223be01081d511dd22c621a89c2914307140e18cad1142086c3ed94709143070c0e28cad09c213a4a388567043207140e18cad1142019c45848a189c2070c0e28cad09d251c42b3826502fa2d54450841d098e24ca450c1c5038651c42708cad09d2159ca29856b0a7200840fd93f10da6184c132818d02fa517492e834511ea43546bd88a09273075480c48c5918a0e12115c5d9045524de2b18623086a4412498cdb303de3752497c1c503862e5a495c43d06a124962cd8cb885ef12a417b435b835a0d6a491c983284104f609e8d66920f17a448349218d024f5248fc13f29b9247630f94e086e716ac1b9416b82d6306248cc16b19c524560b58d42921f05ac69f490b82d63302484c16b189d23fe0b58be491fb05ac6a548fb82d6347247bc16b1a6923ce0b58d4e91e3)))) (q (q (ReplayFast.packedGroup 6 0xa4c9c18cbf19a62f443fe8cc287230edc5124349a88a17342e883e519890136026814d0a721294254833703e232341a4843d0c621d121a4c1950322060c0c58cc6866717443a541698c62420a07ec317188e03f2087d1d1042645aa086c4e50c1903f669f83331a1503360d68293231a03f40b4883d107604340878c6b180a0d24318866117ee36741f88c51029a032c5d586df06460ffc61f80cd0f821f1c3e187f910ae42245cb83d70bee15341fc839087ff06b414984ab27062c2c1c78c4887e318c40d68293032a060c25583f1187e4e0c5e48c510186368c62443f1862e05340658bab0dbe03343e087c70f861fe442b9089172e0f5c2fb854d07f231441c8c6e30ce606b424d85bb0b7e44c21a4d16301f9043e08780fd048610747129162821f05a40d68293021e4e0c6988c01021a06540c184ab0c12030c6d1431d894a12a433083470871043e07e883d094a12a41c88169069220f45fb831d03de21ec087431d8e9a2fdc18e810d81fa20f425484ab021a1d7c05887e1021e2fdc0a684410e9a34dc3e087c30ede4224774874906370ad412692b4821b05a441d82c501fa12a42558c6b0dbe311408687e117ee367418d87c11a6e30fc5e1834109b60ffa18dc14d037a1e6207ec0fd1c6a132471a831b01fa05a425284a90daa12ac1f8875f0162311c3048b9b19ee246c0908bce8ebf05a460982431a310fc61f880fc89930484602431b82d206b4149831b231a20ea18dc0fd065203f418d83f182d21b1c25284a90daa198c5cd431b835a0a4c8c687d701fa2bbc3af831b07e205a41a4874d0c1213241c79520899320f40d68293094e12ac2648243180e30546088f84899305a40d68293094e12ac2648d311823005c1bf83768e9b05a467c8243182118263048c1a86370fc417684a9059e0c6c1a58b12899305a441e874d196a32242648f8517ed1f5e0d68293231a03f43af816906921f5c0908c2c8faf20f412185090fae21ec60347d7805a1f5c3b689ef83da07323afc0fd190605a40d6829318d61b7c62a83f10ebe1f4c38c83d701964634602475f81fa0ca46418c550e9a30dc41e8aef10f630ba199c31706662fdc623833519b903f641e874d035a0a4c6558c590ebe307c0b280d701fa2fbc007803d001635ec7c28d0b1a7e27ba605c563173518260b486088ebf05a46b6824318b118266a8824318a105a641e81ad05264d1c304816902423162199c333186505a641e81ad05264d1c3af8bf702d2302c19b8c3282d31d7c0d682930d5a05a441e93470e9a144430785e3191a32aa605c75f035a0a4c41e93470c122fdca558c0b024233b2605c1ef28691d7e0d6829329ea20f2304c1ad05261ab40b4883d0e9a1d7c3048c0a991b04843af4c8387964d6c999883a907b320c66c8c3b0486303c36a86c70e9a327c0c8883d04d6494413e8e590cce062c0ca81831ced20f664681ad0526320c66c8c3b0486303c0b2874d193e035c2848e3b03a614ac41e8e3f03f6084c5e88cd3006634943bf87c91cfe458465d831f05ad39fe0e9883d032a0644363818303161b543338cc722d644ec2878cba9cef4e6c6634e59991a320c66c8c3b0486303c71d91611976334c3868bd09c7f501487f4ba781ae2e9a71dcc830daa1b1c33284a9032a0644252818303162e6c21e8cc699071d3464f81ad0526064425486d50956178c6418bf72956074c1358237003230ec35681ef26f6136c2888315197632f418ec31d2869320e3a68c9f0a1a178c0d68c8305251d3671d874d047a30ea3a6ce3b01ce087c0d6829306924d1c090874c8f3320d43cc8c669c77087c0d682931c6a303c3af94f5069138d60d6918d052538568bd81e89af712a42558d5f8a520c5269fc329063e33b2687c329064a34ea681c28b0535338e0e994ab0a1a195c8b84ca98a5615a2652d38d06f9311e25484ab06e130ce19f8cec983b195c8414bcf83da301a577c3f1109d27be676951b18fd279e05f92389077129c25483492656357c60e47e1895212ac1a283708bff142411f85fe8f4315dc86b46df8ba2174c36f8c548f3315dc61946dfa70230da367c9791a7506b60d692e70fc1167610981e4835b1b3c0ca81910306062c288859d0f4206b441d86df183e331c32b8cff0e9a1e6241dcbf703e252aa36fc4a509522e6c32b8121181d06b60d684a5094e1b7a40acd7b16c11e860d680f88dbf26fc52b847114a916768b186cf07060d041a394ab03a6338c36c86d50a6e1f8416e935b0b3a129425381ad0dbe11b43018659058e03e41c386d5032209ac0c5836d004a20ec07246cf8d8e1b3c23686af0b3b06b44f781ad094a129c2ce89e713d1167625284a70b391e660d684a5094e2ae455b84711391114e62382ae87ef19548b143918cc210f2158c1a51a7d06b623684a50952060c0c584a707222dfc5ba82950532059c5778b8501ce06b468782b0872311b4252818303160e441fb8299052a059c57b84a916fa039c687905687ef0a645c5439188da129425481830316126c255869108de19cc5b08b77051e0a540b38ad515722bc40739333053e04cc3738b4f159a38540e980b10f3232a45e78257194a0e443d0800b021a08fc71a93a487230fc41c783f7072220542294ca9853e064424d86d5198a09a441e821f07220fe493d90ee8f33330c25484ab0162) (ReplayFast.packedGroup 6 0x355626d91829a834dfc192833d20390ca66a08ed906523bb21fecf271f8a3f3403ec57d00fa0e3c84683fc9aa34c4c6fa4d4186763b7269fcb23191a15aa69dc62f087934de2e98ef49a6307b46da4a35946e107c51a4d27948647a45114aada3d22ab2584cb05235a2b6a561ca43148e47645114939958628bc5828b09127229ca691c62d04d11e8e08387a324e534662158ab89a1f18b41364d0b8b060fb2514c00f1be913be1b28582859313bc1648ee08d17107c51446878d161a1c65c4d07894a43ea635c5070a16503c783428b85161a1c6354cf98da61b143334c8d8a5254221bbc2a7063a0ddc6464ced8b061fc23c8c7912555338e343828a99bb0cd419d8fb499a71b2c6694cd9a2fa199431281ea99a7160c316468d8d1a49d2663c38507160da424a436786ce1dd25b4cb69217133163be81e299871b2c142826c8d571a943554cbf9c162cfa65ecec71d4e09047014cbb99760d32622cec5188a393a65dc353086a505a65ac6f5095532ae1fb81e89943097c18e4c9f836e09e412e8196976343a45d84c8d8d0e0fb25f9cac90c560fb23d7c6190f5d20f65f9883d1d5e3bfa644caed083e2bc2641c94112e626849dc89a6933f267c23789a698ff0b1c51d4c6b8d160fb2633c2ab0daa444a630c993076a2682355c6ab063931666e886371ba92fa624c8be90709315662a8e57063e397262ac3370656394a628cfd706563efa316c62d0c520fb2624c8ed028211a2623c5810639311611e8f92987f191c329831c987708fc6e24c3788721842619c64d0cbe0c72617cfbb06623f62616cf5906623d52615cb17281a274a274c53709d1102e1a6840b06a530a62998c6088d711ac2494c238de6055a60fc6cb0d82199260dcd411575305627e90bc9827011428e93209823035c0124bf58a222fd2607c96701e22502603cc071b5a13e46d54c0789fe14146fd4c05a2a24bf2600cda51d3e00c497e4bfd89d21aba5fbc6d10b051f9e2d087e697df2f3c3b54bd18282119a5e7c0310e821ccc8d941c9a5c207225e4c509006e4c7a5e1c14f0a0a4c625d5cdfd294d2ea687081cc974743841ea4b998a0a142473e44d38d3216ba1ecc4d30ae20f64222837c972f00cc9868aee968f138420a4aef80661c82559c62327bd2ac62ba86ba954b4bf431c872c953b10e411b4a51837606f474347e18fc229441d88c2294a31f8455983bb156128e62c0837c9463195c98349e786d2160a4abc94d076e28c24a8c8ed08d1246e280869919420f5247cc2a71a4e0c72440c38f29d121d618e86af054e0a6a41ecbf3048608f47d6483b9c8e08f47c547fd9dde053c6d247e1954a2a741da8aa28faf25441d983bd149d0c9e19393ce8d13228c06143af866244621d6c3ad075e253451b873d18550ebe1dd83b112aa1cf452743ad947229944ab83af0e7a29421b7c36f0d122e641d647c38682358a3ccc0ad04191df602a8051032d1d7e07185ed1bbd1d3601789e68e9313ec83847458482460238bc01f01f51b7e8ae85e1086a183236ec24323cd1b6631184350cd5015e75f81211c05002e00580568dab002c47c46cf801635aa363c00b1aa9182600595048bef002c5a345e7801648ba2f2c00b215108ee005823a82eb002c0ba45bb80162ff22a6c00b0bc9150600594f68993002ca6a44ab80165432254c00b214d129e0058c28894b002c683449b801644da220c00b0e2d10e600585e687ff002c93140dd80160372105c00b04150fe6005887487ef002c8af43f1801644821ebc00b0ef90e0e00590b286ef002c87643498016428218ec00b0db9065e00581968527067c5d49174835b295c20f8a52832b188433341918016015c18840038012000c04641838b7e43320a6c4e7144903ce10d8922819b464401992c0809b139426f8568803b148c41a400b835a0a4c36c81950d8e060c255800b003a01345e480cd187e0c74220938317ee31146248c6718a2030c2e58540819b013400e800b019a03cc31886610cb22fdc63583370dbe519a079d16300390136016801d001603340268bf7029a07cc8b18383062e18c4905404d8cc2458a00ec00b009a00740798ced1a76316401680cd035a0a4c25384ab17de02fc0c88d2306fe0ddc6b48071011a4adc8c84191819a1ff46b440f38322316406682cf06960bb49ab81ed01e508a63b290892639007662c80cd003a1dac5f791911ad1007669d8c59032200b40ca81830e521f2400e81ed18fe338c6b68509018603340d68293094a12ac49182d71ad233b41bf8bef0ffa348a00ec01d17ee311c6858047005a01bc05f8bee803b033425284ab029a00740f98bb309fe1c743b280b9211215442db86ce8323359418b8c471a1e342a0c5c5d9045103f626f8566809b03345d1400b832a064436384a50952060c0c586d500160c5c1c18cc716460ca43358c471979002e0c18191001606540c5804d07060484663404d830606440058c3b019a0654254818b094e048466380fd197601341fb8cd922c618c41a4404d81ce2fdc026888081fb03341a3844117ee32f46618bd1017e2342005cc3b032a064425284a90306062c07e8cc7087a303c9998cc5005a0334318800b0caa1f848b08cd9197a32ec2e8831f2195002e0058bd081fb30ec36384a509521b5420e8b9b0cd60f5c65d80fd019a479a1ebc0cd035a)) (q (ReplayFast.packedGroup 6 0x2b9c8b2801901c2416405b8197036e051c95d873500ae2154835c5052199160e1bf856317360d0c2ac855f0b8e17246898c39244213ac2c18ced11da41aa910c3ed0fe21534209521b876e2ae22c5c58b03990c861908563062e524c6a2cfb7286a3afa190c213069649b418b85b706421a44668d48b2232163c2818d448643084c1a5926d06423342785c0b70691334618b85b7291635dc88c940f173e1f1486190cd19173a5c0f68f0a8643158c2af85c70b920c8235ec6bd19163d04668432198720c820a2c01902893f3e7e586371f9d48460908e46a41f0fdc74651fb8366520a66fd50b19bd47de38191d2a30346047c544a9807a12a28f9c705217547c65de878092af255c51b51ed8d96187c68551e58dfa15742ab88ef22c6199a8f0cdd503e6367a633c31d094a16d22d6c0b118ce16b28ebd26d1e450e5e2cc8396a38f0eac05991d0a3773d648948dce98f7522c63d9118a373143c8b551b38c5a09aa66fd387061a337c298826a9bf716cc6fd5003a8160cf419890029e233f747db83371e463f746e88fb703e22e526fdc0b504192c16a389492881b171c2e48d130bee10346fd4a619e222c124c5c067131528d651a8429084629820a2c017028a1df28d7c62d04cd46ae9f89156a35314342b3519fa27645e28cecf5f03e23c2a8ccd26d0695180601e94d8807f0b7401f45fb9fd207cc76244cd8c0213342fd4c5998b237628cbcfd7231707cc75e51839fda3b14121823f1c9e18447c951819fb608fc75e517da8fa3b1a8bdc77d23a145e6833929f29bd458e327864322c545de2ef86a1194545be85c906708261054299929ea2c70f5c8afc541194545763ce81e324da079408b9508a2ab166c8f851518a5215a2865c0df04713a5645583a499b7336c74a823d04863d4a80ed29121952df620f8b7c9a4f2c5c2738adc9723231480e4b839a5a349a4f6cb9113da472c5c1514d933a10944d251478b9642ec1bc44e9935e13a289bd13715e144ee21a8d14a26f2bac1da8af2a2632d749d45125886a537a69bcd371d5941562849054a243400411f8f9696731f349cb4b31967210945984d9d9b3a0a6a882c6ef0dc62e2a881ce25070943e6180836507d92df65be846f16e9058e84f80b082bb058c0ae8196a1ef1a8c25250f591da119a669c6d319a543b643c843ca1cf08e49fa85ba81bf036c06f4f919fd608fc7c849138dfe244a872c27b04e21bfc871c6250cc53a9620f8a7c9d2b3a5475250e19c9a3b0c11e8f909dc31a8c3074d1f9dc249c2594cd1f09d62ca286bc12f196d2d6e59a837a96972d2c2128b5aa19733d414d4757927e1d5a2c0c57f0b020fc43f750bd88fe26ca859ca9f01e2274a858c60f188f4fd42a04b358afe311a573cae706f926364c68b34a15b28cc854ca590776295a522ca2f148a0eec52150a794723334255505b91561cf280dc57f0b0230ca602c57718092cdea278a2e931b43dc4c683b7166d353682d901a85bf353427f82dea1432abc55c83b5157505d60ba92010415426e3519068a13312ac6555077a8ea290a838c4ab04e11d5e078875696af00ec5ab506b98fa2e6a5a6cb4d0639362e27184dd0ad100e601a803896af00cc01b8d8a966b262c59a83b916ad41a636586c10cc5418636986cd0bde22aa80ecbe90715406ea198b04920324041c540fd89ca03f25eccb3f130a0f045a04bcb93d2107c4f24517a54e2f649538bcb0a2d406645583aaa00b29144a783c11485135601a84d49fe711fc25d868f07ed3fc65a18a3d0a8e2d0251fca47084a28fa4c3c98f084a261a47cc6fd11f11d36198874c830713e40c14db7883e36da228c47108a1012e160804a99e3067c6784f8d8a0a4d0a060c3c10181030e05280c28cfb23ac33e4e918bd63a421b7c5ab06dd247e1dc91aa8d0b1a1448f4f4388aa0dfc26e837b003e137c1f543f783a60fda678c49f19e13d062bb8c7a80f706fc03d4421834a1082799c6e923392fee5fd8d149e5318bc94d4d2d9a5a290a792d0c703be4f6a78dcb3f165e0edc4c2490192020e12685cd131a153c661358661096d3c5609692589e1f09a49f481109a47348c0e182649e133af4a1a8fb49dc317b49cc889291cb4fa44724edd8a9a105a06fc0df032d3b5e390921321a115be2b782b29d931bf43324eb3834a47da757c4e1082d342e3c78d0a9d530c947d94bf397e60c72753c5a929293a4614282349d1b1df487f4e898abe0fb2740c2850b7539fe01182c69cef15049144e5da4da0d32647d26d28e1321e6438c8e9cb306bc0614e53a62e4332676c6cb19d938fe1928ec8987331bc0f68c389c773afc0f98fdc8d1b4a441f4868c9c6b074c0f283f798de0fda6c9cd930c0a355a712c5cb217633326b9cd7316a937ee476849a9bbf08bc1384daf8366030a624c305060e31226d6d277137d36ae911843c9b47061404181109b3b1a3424a4d7b9fc607cc7604d6da13a41aa6b5ca571ad3139c513468b8d1628aa6b2cae523d22cfa303c1d519950ce66d78b3e864f11c45824323802e0c52190c5410c0d01e6193832100f23fc41919002864352941908338807300e46c041ef9e3e3adc0f78fb8926324c46cf43e387c603fa524ca4914452d165a28ae513b24ee459f4191801632ec0c84d63a89a0cf41988fb898c71b0c63147938f262d0a609c1f11825) (q (ReplayFast.packedGroup 6 0x2fc7ed43c985ce0c5c10c84ad0b6e0f240298431083a14e452d8a272876294a203ca9f185e3b946168577080e072a375c019016e037a270c6a30d8d0b9e17384e10432358c37549579a26168c2d28c7e92a3057424c494d880a5022173c2e70436158c4a694fb080e22b24a6c2e7043213842b1838b08da35ac2038d268bf317e442848e18aee17da45ec94b12aa2ffc4ac47f192e2263c4b1863d13210b9e173844300a51f9e2bb92ce880f0ebca29436f843616dc6b1894d080e0dba3ebc7d712ad177686482d683df22f449881ef233a140c2ee8b9e85cf0864173831709c21baea3886eb28e2086c2db836f080e253a375c38b08da086c2db836f080e1af64a584e712a9124e0c68da2880f124c05f8dc9005e101c6d94493817e3752203c51d1baa30546e443dd9fce392c1218ec086df51447eb8fb51e422e546e742e7862e16dc173836f0532182ca7f832086df086418b84e10b6e0e2c23683dd1ad50c867f68f631e823ef2173c21900a610f41a2855f0b92171c18b84e10436344c2db82e70d7a39dc5a2869111c21abc3558cd117e6124c203836f17050b9e029843d270e084c2af85c90b8e0c5c270821b1a2616dc07c838b20b20e1435e913506420d543f38ac917e61a44148857106ca334411a82e7104a1baa1eed48b07ba31ea3f3c55f1a260c8424c8cc717e51bae55e8a0b13ea28444a286eb0fcd01f675c8e971d7a3a0c03e8eba89c31074029c4e1042649b402987f11fba3f7c7db8fc1005e512c71d92fb1d7d248e7dc81f31d6d1fc602984e104261fc48ae845716f51fc637e8bbd228212ac71a4583842649b2270c0530b6e0d4c788949728e228ca22bc05306a50bde5218a231376290423891ac85cf50d44918ec480a7014c17b82e70e0642ac0c084bf0b8e158c2ab855d258e0dfc22b91ed251d115e2ab855d1a26458a029c2e70aae0bdc3818d130426171c855817d00a643fc8ab80190c4a12ac3ca88f90bd608e2029c2e70ac6086c029845729f5014e17382f70e0642ac0be8cef02fe171c10c82130ac6086c2c18cdd00a60eac5858a33158a29d44bd8add0b421382029c703215606042e385570aba158c689805322c64a3a1e4d1192916514c6bb8503017e0f223abcb7b0cd90b9e17b870305ce447c07c44e183aa3212206cc8d07da1fc476e42e7842616dc173915d081a13822fbc505264e4312206c21b092e019c8a642e785ce16dc270821b229a103424bca53084a296a206cd77017e514a173c2f70e0612fc206850f0df642ac0be911f0b8e344c20a841905ce17dc24b845519d917de38185c70a1e42ac0be8419097e344c2fb42e7a15606045b682e68bef0dfc67642e785ce424c00985f6881b084c206852b22ba49b41a58b7b12a1103610d82f7081a2db422b86910b6e334451e440d85ee1c0c88f840d0b8e42ac0c0897f29fe276496e8aa8881b0bdc38184bf08fe447c10c821b081a296c51389bf141a295452e86ed27a61d5a206c5b7081925fe2a0840e88af0c5c66e845692a319b42b549399f0e3adc11f8fbc9247140c5d082d691df003c189440d95ce522c1eec57719150bde02b821304360bdc1ee855d05c6115c109805704360bdc1ee855d05c61032456c069129d103666e821b29f50f76206850f0df645c41ee8fdf1fa63f047918dd11d7e0c9405f943887bb45c42b58a67164634fca29818d07ba248a206c40d08af3edc7e9833129f5103629c8b2322ba1e74533945322320cb449c42f780ae16dc17b860108ae10342c1caf90b8e344c2db8fb71fbe3f4c281802f06620b543e290c30b1a15c48f2440d8b6e015c17b860108ae160c5b8861d29be063c2ab855d0b8e1724689840d2441160e2e380570b6e084c17b860108ae014c93688ad14660cec2c140538aae344c311805311dd22b62db945322320cb466886911872171c2e4915f0ccd115e5c4866d0ad614a45b88fb71fbe140c91282d086e314145d181cc85ef015c17b850f24564214007801306e2115a206d4df031e13ac2ab85c91a26188ca6f8c7d081a2cd40c2895086e3155c2e385c91a260c4c9178df506e2188c3ba88ad0cce064c2a044578b92171c02b82f72456084c2879085001e474422b85571a2616dc27081ad0c46537c333818f22c50dc62ab85c715662fdc1b8445784365174a298d77067602fc64c897e881b188c0e88c7d08ae126a1b8c5570b8e2acc0298df5081a1dd40c683e080a70c4c1b8805306ca1dd2915c0570b6e2e2427051878aee325217bc5b70b92171c02b9187070a155c2ae8d13245628cc5b88ab311de22b4333916305ee28d457c4ab386ca0da418694d7156548ae2db80572456461a917c5571a260c4c6fa862306ca199c17b88aca457155c2ae85c70b92084c68985b71872458c6348667095623bc0f2857115cd461e5c48fb71fbe3f4c72485030662461c912c7c5218643347ad4ae7a8ba4464a29832d18f5160e7da84811d790c862ac855f1a262384476849480af086c02b83210b063f4c4a780bf1ba10c8602b83210abe084c2c19093001e4744a2e458380ae158c3c940578ac616dc2708057292513867ef8fd31ba23afc7ad85051131015e190856304262e6c8ae85830ac62e6c16e83430ab2157c2e385c90432084c10d8d130b6e30e4a45922109d6322c1c3836506d20db46bb8b4709c2) (ReplayFast.packedGroup 6 0x1b1c91684f4a54f4e1c9368b24a36346c489752a580260b9294fc50301394a7610991d08b1714142c548ef85c60b9426d88eea537143c654529589c613749168bfca5272614948c06714794a3660f86aea4fb337c938527b80664b8c88b526f8cb233fa909d2bb24264d0a28cc4df09b61462199c2c50665313e93d8c4ea3470694212926e989f10c417f8801189e0eaa799c6ef076a468c799527b85fe1b14369843126c9450e8a18352a4ef4fa413385e307d9319e59a8c66a40733e49f3516fa2de480c20951c582ca0e2a01ccb5700712186492886120ad17f63b488570bfa4a8c2e88fa0965b2cb41d24609863a096c3044241848247128acc25f03c930a62e98b8297b71df46144a2d945a139c5324aa380de45648284a938b3651fa4e3caa3138e2a4c5ed8aa0a4eb0114a8a5263a4ae46f292fc31108620c5292ec1211c19495e2969446982716fc609524f8656377291fc43d2832110a274c6af22d213a2804c0fd24513f1e28291c1294d2fb63348bed0c1d1b5636a8312829b0ed40a64f899e8a5222754c5051e052c6e20391811f8e3aa411f83191f11152ea5d854b163521e643c90c69e0f35f47d88f07047a39f2635cc6b201148e64438a40a46728142738a10a46307cc707522f8a220dd2915c21b0ad942069a190811a49043626d810ca44b1a049d94d1f9a3e431a910cf471943317c6028ea2985730ac6934ac1840e328254cca9909ce2b02584c98f08352c0e18f8e5a939f31fc9568b70907720ec75e43279612273c1938b02994b47341068dfb2811309e80e8c2681c303840408461194948760a78e4c9e0b14243924f03a4363c0c2808f04a43713fc27d84f91e0d47b61f8856ca3cb0eec5085055839e510c82a51db8b724e724bac1a5034625d28d9c531062934c66988da4976334545d8519d85fe3a5269fcda51bda090c6c74a9d9a7e2a728c3caaf2436259a07ac15901e92d7e3698b5504da04545af439189ce0e428c2c6572309460e14a827aa2bf0fdc0f550e581f64aa487251439abe0d2a04ec09d173d3c9636684689e171bfc21b866a9d03084c68e43018602406268ec34d24da014a5b2c4ff1a392b9e5b289a507722e3207bc80f1e1603da315d0111dde10b481d4407880e476a191c56306450f8e3608ae6827f04fc1f143058c560c121b7c6ff06dd30460e28c109a3b07c468e42f1858a0bc20c8c6db03210b2626f82c899af141466b4ced8da633b2630cf25270d2b9e3668e80902b2b9c55c435986b22054630436786060d9a890c49323650c0e18180aea22701cc95d914303ed20561e08814a1ef07cc6f441c98066072228bd4710a2d4396069841aa177124c13443e5a84e0f941f58b55040a0372314c4e50c524fc24c7c6c3131d027601a809c9cbb3974a384c8f991e0d3a82ed4291fa5400e10394709f9f263494c4fc9807a0d4a7c3cfcf1f910c1618284129e9310dc5e64f11a22602c41064ee5840a09b2059d09f24da02ca768ced129964d9a76ec8ab0ee93b464b283b112d13aee636833d09b132be65784129d2700c401b8da49c973bac806842d205d38fe4cf89a09b5b03645a3428385060a6a5a2c62327ad20465a288111daa13ec7684c5b98b6053c6014da384b60a1418e40af815e0eaa6b8d1211d9534fe15382329a3310a49e64367804a02bc1b3428785360a9c1434b1b9632151c58d4c4f82fe42aa591c6f923490ade15b8708951b002c59149478c322a32143c197050e0c720b8c947129205c44ac4bf797ee0cc46274cd1817e4c8a663cddf053532b605f8984993b35c411a4c479a322af25a6c27b086e439225dc4bb1699058e0b1834c874f095c98143a5988e1832059c3a7074a02cca354c998e2e03ec08880d704d93236936826c98ff400c19f833b066a3ff210ac21510bd31ee0f68f48989f0cf48034c2d873a0d32057c0af189d30560f68f3e97ff327482e8b0697ef410c19b900081cb03943444bf3842e09ea4fdc59b0b3227ea5d1c21704e11a16342823297430aa4102825d02b50586219827a82b705840ad81968e2f004438b4b959d9607b47964b838a124b348624b7d857e0b147fb4289832e0a248654b7b822209b25a7c9eb077e25025a2c8110a1213fc8034b23886e10cc187480b94962f544a944039016100a573cabf08de2ada564cdad14ad2ace519806712f5288e3618a2294cf42e45cd446582761192520ca5723d2289a511c6cb0da62fca4ddc337286925c65be89709333038490e49919e0a07c4749498f8d961b4c36b8bf292ff49948338dfa92e32b345bb8ad5169e2dfa2eec5dd0b1921fea12887f1579258e1de8a4291f338dc4cc83ec8fe343dc34d440f8a521a6a203c3311c7d0dce06b85ba86df188c9c24323886e0d4a190c5e319590b9e52f8cee83df0dcc191405383de014ca388a3c83df014c2db8d6305ce07bc1b742e780a60b9c38185cb0b4642ec1a9834d08622d7c00b890080a70c8402986491a26171c47c82e70ac608641e49223285e0a6a1e4ca3d00da2bfa190c053083a086429c82e7043616dc1e49335087e4e1c19094fb1dca30bc016840724521fc4148848d046a03e48c083311049101e2fb857718590c8602983c9087e4e1c99a82e70b6e488ca17840f01f2101c8c1929906423b9461683af230d0c86a8183208fe3182ca7f87f11bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31bc0f68be3294e1d9c861802d0a0a063c872896b258e43941bf90d11a3525ae5f194a70ed61ccc60b8c9092b7063c30090e491370dfc96341d5989a064c36d81d50eea4394287818f18de06040c48375258e2f148748c31180641641bf8045186a059c62d889b15490756872850f031e31bc15482ab210a2f14874800f008a37d4620832512b625ac0ea92c51861063e87286db0d92063c1a19314831f1b6c87286c9031e0d1c98a418fa1e2063c36b8af908320d446059310a1e31b24872818121560d1c36d931496530dfc59444fd8a1600d40e6876b0f92354a197c4fd065d43a605f8c4ca1cb49fc63781d300a64c4286cd2eb22f542ee29591aa9d4f070c3c785a90c523a9a6e1c243047e36243088dc2a14731ac1a38f02a00f10d41a84eaf8dfa474a4c7c98f1d5d3fce3308fb1843209ea7d7c06d29f52a8e05f80888bf313ec2de86350bf2163a4a1c1a3034e250a195c32b008e2a8a581c33116050076160801c9f5b09746624f1da4da47441a64e9d805a00ac704479ba21a1e6c8784cb18b36080a446c70d0f4a32c497e485f80e6140c3a682bf0aee052c0a48029111a1774168923b0dc61f0405d908f1a4a166c2e2885f02f2031c021863896533d0c849801100262ca217ec7630ed21f3442b82fd09a2220a34fc4990d3e1aaa164c4eb059130de9988c3697b719ec74e4a15858a3c72181c6d717b5006e00d830285131b44144472b8da61caa4bac051142900e6167803887c7069c4ba42f38da20f8a178c2f305e12e464808b909f5712b489841918a5a06427cec50d22c50f9615483e49f334fa485d4c9991be32623f8c6a90fe1177628185dc859313c41644303801e0c0a768c3171da10a262f582889f2b10d48cf4f7589123fca7b9cd9f286a37227b8c2c729c93dae413910d10660a8c3ad82030202486273ec03d20dd31e663c833d06563b62532c33d064a3f0a29fc53f28b6086c532453f84360eec29f4e7b962a2c7456e8cf113a539c67388ef109fa3b2a738c4ff0a163ff2730c243200d394634c92129c470cdc27e92b69b2f39447118d96967300b40e684490ec60ee459c4e31a0c642d46e34e1189fe1f8c84a876d10960d5c2a490d09b2f39f473d8d971c2207cc1c98765211239c464ec33d1939388e7308e7d1c22365c71885051ed639c405f912b2646388c3964e619c6239f40fd8d97269e39c2711d08f04fa01cc014857703da0334711852b074e0e6c936886f0446398416086389ed745147384b7384460032374c1f3008e00b40e68725085a08a40d187630dd245fc5b94c9d89fe16fc85186ba8d0b126424a837f21d2327423d86849ecb011c97892b29eaf02fc9334f019c9a00c46ea4b6b96d63c027a7c18702fe059a78fc09301f212349a04ca5a39a37eca628ca49e3b07049854f0d8162099a1fecfd907fa3d82782d16b0fde46ba75ac6fd0ccd13d636186cb0da613d274ec1332481390614b8abe9c532ec41f44929934246b44b94813a1a201d495e40f581ea3b0c75b89291d0503d6409943508923c7a06ac0d501e905060a083ea9b8f00cc97e4dbd862e50d2669c57721b243325ded1891d852ece01992c1294d112e74b8ec508963ae25cfc0d7264a4942511c9bf01e22832437c005008207dc0fd90fe90931b2c36183f722b11cae361825b15390fee8a08bbd213102468c8876b0e661d8c84a80330aea01d41b091c3012211141fd45659446104a0ecc0d7038a1a240af9078819f124c669826a80073a7410d81d91e1a033c7b28003062e4a6c6e34227849a21ba001c1d91e1a15940018f5703b23c340f982268007011c0168f57017201bc395884900063dcc27f90510c622fca001cf5703b2000c78645658aaa3daa067c1d91e1a033c7b980031ead033e7b78dbd0a160cc45cf87cb0eda02e40f98bb3222a0014067814701e203e4714422780063dca0ecc1ed008a3dbc1138f730aca3d5c7208f750cae0762720c0b91e0907660168045017207b403787230ede086c87d851503b2093413b456584360c5c198833b064a3d947b88f6b0a1e14a42b286611ead089e0f6802d008a02e428e84ff067a01bc391872b0ede21247748553049a18c413b8f568007086c29590fb1eea08448ab824d04ae3d3c74e8dbd0ba602e47208eb50ec61dac3c687330006089a614c23f1851371e6e38f729d6b142401690c51c8308fc43d8f4e9b8f0cf47b748d58056090c0f985ae87373ad41cd8f1d1f5639047d7833d008a371c05f88d49c833e547208f9c9f2b0e6c78e80451d6a07b40168fab064a3e5403787110eca3ec4a538dc69f2b43947d54e4187363c7475a81ed1f5639047cc833128693906720850f06860dd2720ce4102423e547d682b50cc24b3294bc2c3006e06ec03a8aef0e5a1ccc385876b252d439605f8dc69ea71de4692439b87363ebc7a992b51f613d4e1cd8faf1f623d4c6e3422989fe07cc1c9832b04513d4e75a8f530aee07cc35d492ba1ca24aa1cdc39b1b8d4b3613d8f9487374b341cd8f94a59b3ec40fd8f53269e3eaa1cdd2cd1d6a3ec428292cf056a08747a985b7219a0e6c7d552d38b8e02ba966c1c304222fcc8e88661259a3eb2967c0731ea54b3600c800f0d1206bc09088911c814b1605f912b26e6545295bd115000a48ea95ac5bf1f55304e05f8c12a55b224c5aa44f5863a) (ReplayFast.packedGroup 6 0x2a1c3618a79298e11fc9d389c514fe105c1e5873a928f107422f490585262b5a184c30913d120ee10889fc8feb166452546c9843629e4a7194768d3700941ef8bd08a53221453d44ad8efa2d3a225c217042229c21e1ccb1221e46da166d0090b8e077e80481b58dee1b220b0cb6d0df212240ef81610a521be434d86a3094905860ef81611a26122437c81b518ba42140088013059a0dbc9878b6d09ea34e459a84c502f603fc1be88e309c10b360ef81b50cb22db2123c505238207320dac1df02c2190468984890df212fc26284f502fa18342a081b523f210fc1c3800f0836211c65941b58912077c37c8161097e13140be848d23d606d449f82cd1a2612b4348843109ea09ec30685e3083a17c41348247157a251c99e8a96848f0d0418b860d0bc6150407c8c45107643842df858f10a621343fa908907860e3459690030b7e091c8698e44859b077c2f881611a26123424481b50df21a442db84ed059a12fc935878f18ba10c41a080f920b2178c7539471120a311441d90e109f2163c5d4844a920b2af450291a3141d0b360ef86f9091247e40088387098a05ec0b08d1309da52dc71285a50b460b347b886408d5f1efc82a4529868e12fa0efd1eb091206d437c86af03be3a4461a852918ba09d429b8903984a2832294d1eb0a522aca29bccbd0a6e365c33fc23d073514de11f8d6688a714144b241df83be122437c81611a262ff429581b522d212fc262817d1e31077e24486f902c247ac6898bfd135e45a435781b5296e114c25f834103be14da229c4890df21abca5b81b5091a1a0c0b091eb1a262ff428a866f135e353c2948691127e03e48428a9f15ba274c4818ad11632241400980f10b76365c229899718da35f42e9921b0f4114a60b091eb1a2612240da86f9062e14a484280130d5e26bc5fe867f0d0616ec4b494b7244e05f494381df83be08724b4c52b1a1e2d548d7817d0986198421f495f845e0a2a49ec12d04fd14a60b08d1309121be43578bfd1d2224f4294895f097e45849fc49658a023b1a4afd1eb067524f68f5893d067525166ec8dc31b3d24f624486f90d5e3a4424680f91d75058624486f923d6137c28785110d5e1a0c61a8c3f02c208d475d833b80d2259a0b0c5110a1e30fc61a82db0676122437c86af296e26bc27b84db091a06d48f5821d188214644ba81dd127a0eac25f8161194924f618893c11da22514035895f127a25a44b2819f0a9235624a2ca0b140a284c5ea8944988347ac0da84890df21abca5b821d03f61a446fd880b18be3d1c8408ea2867714442878c3f186a0b6c37c8489251a1abca5b848d23d6152c7eb8dd5067a0cec90e8fe2987f0b6c8f58ab288a72b7458a845315a130e6636842d18e130d624680f890172964513880b146530ce12b8e909863292c52c8a271352254a612c06712cd06060c08fac8d3f060434f44f5830213d25f5c18117d52a360c08a8c8acb06042b243fb83020fea60bc18118cd18260c086088dab060436a4b2d83022cb21d2c181074912a60c084a8958306045604c0b8302368a601c1811d192fe60c091ec81ef060407b44bb830212ea4a8c18112a1056e0c0815a86e706041b9440d83021032270c18109c11fc60c087f097c706049074bdd83023e725ebc181219505160c0814496b706045ad40df8302037a0aec18102b916060c08580978b060480d4b3583022cd25c2c18121311aae0c086aa96ef060464f4b4f830232aa585c181187d2be60c08c3294cb0604662477d83021df2005c18100151b3e0c086ce8d8f060436345e78302179a2f2c1810bc908ee0c0823a8b7706042dd454d830215322a0c1810a8113260c084c8894f060425344a58302129224dc181093511060c084408873060421c43ff83020ffa06ec18101b90fe60c083f887e306041f843d783020f5a1c1c18107050d260c08348863b060418e41978302065a211c61d08462dda41bca6518a115ee41b90970af62e1250cc28d1431068623a81a11ac244249024a61a2b606049fa854c827f007c916860d027e0df2375c18121ce007c3754a4383024c1405b85e681e703cc6a64a31857a09ea514c1811a0e1a8c8c2498b81e22aa24b5c1090de6107c9f0495b802608b4787489b830242c243acd1914c11f5e87c8edc8db7169c93291c68daf262c52146d1993a4824a5346c9830239da2fac50f0a520d0c2b443bf8a1e424a1d9c38f1c610aae1558b63077e2c2a155c3b905550cee5a789d285570ecc58c42a9853a0a8c53842a7807a0e2a152c5d101964d7a0ead2170699060636486db03024c520c9c76910ae0be20c7c0750aea490a0c4c02d03da0cfc16f4181a21606040c790e511360624872850f031e1b6c0c9877503aa35445eb41d583261b6c155877503122f740ea8c6f03da063c19285f483130754152850518de07b4022818112b6416415590e50a1e063c36d8193017e529c0c487251bfa0dfc19290850eea28a467d42a597f231bc0ea81ed008a06044ad82ab21ca02fc0c4837f184a4a5c69441898556063c87292c912ee0cec57c4181a1ca063c96382a705560e1c0c0895b0312059c36484c51a26063c87286d10db6064c15282a918721f5c1d583650a521bec7b8829a855306044ad818902ce1b2436886db05521b5c1528a3110e90aae0ea82ab054a352410e85b712b6)) (q (ReplayFast.packedGroup 6 0x1aa435691a5093a058c0e288b70d4610ec31784a1112e22ac08c821b0cb233bc93e8b4907ee038c1bd83ea893b178c62b80df0d521ab48d2821b116e178c0e282910472310c009801f003212740ea82110fe103d6a3880f48fe31ab4354843d252a18bc8a984a0893b1ab435486a30956238c41c8cbb070e41f21bdd1012379058e302844281bf037c32c829704f5037e2f182910472127406f8299052e06dc43186ad115e007c62186a9038a1fc421b8431117648a494a94711cba0dec0b147f18fe2358c57f48bb862e26147b980bf1e111276354817f0bc60a4411c80db116e48dc35188bb0da6127413548bb8d521ab40bf84c5116e1a8c2558d3b094122de14892be915f218c356838a827f1ab435485e30472310c09f48638d5a178c0e28511052208e411a8c430026007c306907d10720e1a42fc50d094a15a2428c3f721fd20e635486a30956238c853413f803e0df485384dd027d208e2f181c5229e333428888aa903f1074533423b803208ea40ed06d1d55206e689878e900741f4009930e8fe707ec0108896826f004409b416b82d63daa3eec16b10bd1f660b591da8fa705ac86e475d82d626b2150c16b05411d6e0b58b0e8eb305ac3ae471f82d61d620bcc16b02f11c660b5871e8d7f05ac3ad465782d61afa2c7c16b10c5128e0b5883889431aa4351831c893f3044787449d84162f8a23ccfe71d8208fc7c744779faa3f942df8fe287b7307c5c243d384ae38d2170c50d0a820fb2163c34123f107e601689ee811f21cc047416b83f223fc1e982e102d611dc47e849d08f20f6c45781c520ca178c3128337094224543278b35058d0f6e23c88ff11fa128447e83d305c205ac23b81f911fe4d5447b83db0e321f1c6a9447983f223f4281847705c205ac47f803507a60b543f987c111f61fe424f88af07b611e2163c64f194645dc25282c6893f23f447f81f9006a0b543e0908f05c205ac1e993a304fa4ae445b449d88ee44d41e94479a6aa23da23bc8fd03f2243c170816b11fe127c24e8d530f8e207c9ca847885c323fc0fc8035093e127447e87d9121e11dc16c41f991fe0f4c1708317123248bc0fc858f02d6245448481f30cae243c1bf84a28caf053c24f849d08f2208c3b694a711f9163e1e989190a222bec17041f987a6246428882e1062e23fc3e982e307a648bc1bf816b121e23f40a7858f0ada16dc0fc458f87a6195c48541f9893e127423c83d30a22206c40f87f910a207e42c788f70d224b2a3e9c2e111fe128e47e84a191f6242425181770fc61db439a94a700d62bba0b3c483027606c40b3435da16a4b62170c35d11fe0f4c48c816b0fa61f74487814f10061fb447f890f029e200c1e984a3093e128440e88bb13c2277c21882e0917723fc487814f0942313c4ed481d829e12744f4480387a61444251849f0942127440182dd103a278c45d89f313e20d8c6248bb8903b128c25089dd189e2792401c4a3093e12744e889d7176e27523eec16b0fb31f7409088dc8fa7051c3e988dd0fba243c1e988031036208c3e6876d0fb223c44848393122a195437d47dd87a64d1c48547d3824205aa1aec8ff07a60d7448c922f068624543e9890f121203e40a388032a26208a3e9c3d3007a144417588fd11f62c043f1876d072624221aec8f112320f4c8c7803d093e1f643e987d10e32207c3ee835d11f60dfc4878803028e39f483c88f7268a22ba401c49f093a11e21edc5d901a20f6a3ecc4a3094254821e9c8ff11e623f41e987d9121d1fee0a7878704862fba3ecc7fb103e214499688b687a723cc47e89091006246401a8501219e1f2c3b687d911f60f4c47b9191047e251a401c3d311ee2ca447d8909094605dc3f1876d0e6a0f4c47b80330f0e4b644ae816a87a7207448783d310061db44848787231a05aa4aec1471cf91f663ec88fe88ef1f1c0a784768fb32464283835d0fb2437a4a3cb53115d247621986ff1a850a26365828904d1231e84e808291630a5410e483b80e601d4001482f8a1a19542b3473ba30a1aa45144715a0be081c1f846c98d3217fa0efc1df0c15151ea5b87148a533024264938f05c91326604804919c912e625c830d099204e434744b980160c3a225c04d0c3e3ad2212c563123a364a20bc345068e1b6c0294395855a257403389fc855b20ec1088425042229ac225821b15061bc41ca8a6d020e105c9f68a81055a47a49f083b50a522712156c211072a29b420b93ed1502112c15682711076086c541841f14fa22c453d83b52316357220bc44b0436084441d8a8323921edc4398a850a8e231c6bc841715010e56108844b055a0e54542827b0d910e56108839524da112c10d8a8323921eec41786f1034a4fb439d913b15023a9425c46c984220e549368a6b0896086c41d8a8323921edc43986f1034a151ca788a7d276e345443c8d1f1502107479991d90c7a29ec3648d5b150d0e5622582ad0436084441d8a8323921edc43986f1072a2a1413d854729e24e1c53e43958896086c1088a8323921eec3f4882f0de206949f68a810e7612e48d6841d083e11b453e949f16aa44ec79490b914f60bb4a138599072a0d548de473b84224fb45408a6b04362a0c22583b514f64e9c5b7888514fa25ac4e2442580da29d220bc211083a105c6108a84882f251c20e844b0422109453e83c72506) (q (ReplayFast.packedGroup 6 0x3afc10b8dd11fa602e47ad85050052451490a827d15d11a7e7ee8ebf062e02e427f8b0d08923f042aa8f228d1f0064a7e463d80ce28320b9c05523a207ec0b982ad120516c628785b08c7718ec0efc1df1b3d18ee8f38f551f7644a46e44609a6b23c220efce9703f63b149a78ebc82e714ac02a81e904c247442c9820703be05cc29b41df8a56070c5ee81de82e714ac98294fd01f225d42cb918d11be1c5c088803d02e60e2c948459782b2057c0cb4173a60a4744109930523a208442cb895302e601b44bd4597a60a4744107841d260a474410889530a5603e4073853912e64a742cb8cfd00da0a640848ab3134e26741a286090c7a3e54932899a8c13107467e8d5d02122684218899c82e74c148e882110a5625d42cb94fd01f2039c29c820f12e60a6437889a70c1233f431e82b102e604044d2899d02b62dbc68a928513260bb443e89a08c134c148e88211040e14aca7e88df01f2182431d899d229a107c3128bdd251e268231dc28f16d1182698291d10422083c4b994fd01f214e42c98ba104f64a144d0841f1aba26745b789928b2f4c148e882110b1f296403389a28a6353ec7d788ac846b08d4a1145298ad21a3c25244bb8dda1b9c5d24441843617d21c0d2f717910c4e06b926083970c7414285ba80134b241a08313039601246cc9049070200242d394b708810e066f894790a5240c2004c3130702072c0048341009241349649049297239d477c8c730ed61ccc6f88d9905ca009c7c18073097602e404481470d3e427423585b324ad12ee5ff903080134b241a094b90626072c1c084bb0a6241348248ef903e63be42848df1006639d40a7824317921cfc3b580090e662a8c81845318682012225dc31303960d04024904686270d0420288ee83970d040e5804905c6136c172800f0626101477583810682072c02492c91b320e3417184db05ca003c1898405206610249238011297241646f1858f203e34bc1ce85310976165a298cde30a6240b22cbc6ab12a1163e0bb87e315fe1db470887871ce514c67338eeb0ff640ca294c33d017e25da0e5c34107020b8c172804929724b2426d84f7001e0c4c20285290a62163c0e545319b4e3bdc05f85bf160e086c4bb41cb8a6216fc3688df31b2231cc12187652112154426781ca8a6312cc6f7452986820b9400782e309b60c4c20294b9259201241c085290a62163e0f98def1ce6412c05f8243019a01cc7c045318682012496482e5001e0b8c26d8313080a14a427b833d1bde33447c04529867a3bda27ec3b916cd11665a58b310772261a207d07714910cbe3c88870865b14a460484c905ca0b8c7a184590026137c9e843199b9e3d647ec8fb500e64a7a16ac63b2199060e282927a80bf017c7234131a11a095202fcd891c9e380c28281831c9a02fc014805f1c86389c602807322564d3c991827d019a1cd40fd81ed10aa385c86691d122ae16dc00c805523721e549c5813083070b54727405f9c9e060c16785bf1c9a017c70141838306362213fc0730a161d320c1ce4f059e380c0c192a104fe389a0c1ce4f0306393401a83190bba15dc7134319862e0c641968e45081e39220c1ce4f065e1f1486181831c4d0b56701822383e61b4202fce4300be088c71385311c9d088e72183311c8d017e721802f00be16dc02985c90b8e344c727852b1c8e0b8419885710bb9017e2868e430a1600bc15f8d891c4e393c03984fd03da385c654831705aa479c91d87c100be423c31c92b9018a09f4111938b1c6514c613f91e68a3f14140fc427f9b2e380c721803b0a6e087c9a887cb0f8a1cd48618f8d0d3222346c441319b2e142410f8cd100e6365c284874d1c8602fc01981bb181a07b40f98e171c9a14c472282c1008e393c2bb90db228a4854552872d0e6a17cc34986970262215441a827f219a165c28f87a90b1d14c62c185f4871f3a141c7889d0fa1148e2e9803b190112b674894030959141e00c823889a3190c59a82e0846b0cc411a44b3817e141488b87250ed60014434449da18e0c542988f0c819f0bac067444d8d421a9c18e443b8c6e00dc1218bc924161da426888572051013e291804e841702c402c869a83d713942ef820b03d503fe23380ff122e23b21fac4b310b10fce05c883b011907460e885e118f90fae250860a86f7160c02942efa2ba51c211ad001064a3fd20dad48f1929058e0da860a827f141c86740dfa1923e3206dc8630bc60a4411c80db0032037c11a813f038a058c369946904d60d4c91486cf0e75058e2f182910472007c06f8235112642e43568c430d521a8c0e284ab0c12183494a919507121fdc336413f81be178c91b86ad0d521a8c0e281630532181445b84ab0b2a1e3c455889706f60fac07f90b9286e0a4414b8239027e004c84282a9072a0e245978ae515fe276459e82ef16762d0405183b1033e4034805901107e60fd4378844c87d7038c4498e2924c60faa1bdc6ad0d46058c1bd80df0d524fdc30288b70956178c0e288ab05220a5c09f838701e635921bdc1630c0a1aa435188b70956178c0e288970f1e34d20b1c8b702c633fc1bd84a104b6037c3ab437b82c6178c306886301be178c91b86ad0d521a8c28683e901fe0a442f18239003e006441186d500f20e2457f416381be42e4148889281bf1ab435480df234a127422185e301be) (ReplayFast.packedGroup 6 0x228e32a8d55105d0c3e5cd827e861b165c44842f5861a0c3c27282f490a314dc62347d78fae406240fc2571d221c523c8ce6b1cde4cb471546c598f626420a2c14510a118b621b8cc8896b35fc99491ca86cf086c52c846d0dde0eec1da83671466085c9d384b5083a270c52544b5939a12d441987bd14962dbc5f982b30cd90d9e0d682171ad108c61b1893483df21b491a8200838b09e413f414d842e07149d3835305b61894136814d0daa438a0a6d3a70c4a09b41a982dd193224bc61082db06a21bd41b3814d046207bc05587d686cf1b1436090b917f6279ca13414da74e24bc1a982dd1146396436283670dea189464c90591842085c10d80b9053609f491081ad1592295c516814d294507be10f8bd3045a085c10d80b9053633040f79059035a4ea464493c5244247247d587b30f4e43bc5bf41c584f607120f7cc87247107161a9835104361554a3881ef0f224e9c677826504d6296c0e286c30c5a4a0c28882db291241723c8c3510aaa51c49d3947919de23720f7c2110f3a0d442aa84e309d607bc3c8800f00260c549d3915b28f233bc40f827e83df138c0f7479186a21554a38879111ca1b0c94188dda92609fa45dc29b2916322c13e8c04916f019c52b48af840a49b2456c01f1b59227651d87808eeb1dd48a148978052484a18cc98d06310c0e8a4827e82eb0c0c0ba488d983203e2248c3c118c906060c28180803b06f400e430189b60c02164c627059100e601c849089771bc425d4889803e256a320c5110c81006e00c801a90eb06fc6694803864a2ce207bc89101ed1f6e1608f648fb31f6c78245bd8b7a1f620bac17517c51fb637a928c8f1f0c5c4e7430189ca0c02353ca9d04c6072a309cfdb1f6a4bd475e43bd877a086c57f83bb16810ef657f83bd130916c60be818d17ad10b60b0942e86770cec4b08a06879b17c4371842c85e30f34178442d8a7210b43ec4463a6123082216c6130cc50f6e4ec80f907b50de66ef8ce281ff28f407f8015232e514c28786a685cb465c2d8945285bf44a47ac40ff81fe4b2410d8a3d195a478207fc2e501fe1c0c88f92e507b6276207fc2df01fd0b9663182e5002a0de438190ab02fa09fc20c87f686f3318c1bc801505be21d471d437985ca086c00a894f06f20b7c4b18a2e86f31c0c855817d04fe106451f42e5801209fc1fd80150df6160ca38821b002a1bec1728379231e00244a780bf18b10de600a86fb0b0651c452342e5802a1bec2c1800904fe5144523905d231e0fea16fc27f002a0b7c1a18583043634f4a3882ff1a590b7e1a880150f26033207fc01510ea09fa00ac2e505be10b43f68009086a10dc1bc909d0f1e1cf4a0a88850da61b1451d851120fa200c008801516b6238c24c80fe86f30b7c17287ed086e2f6417287ed086e10d421682df18c61bf44c18781296e3b244ab907d10060de4008914708c636c46bd8d2c8fdb10b4334918f0ccb0fec13f442d85ca0d1c066850f23260fee090805e87b7262c02f42df85ca0b7c1a386cf25ca0b7e1ed82e5062e465c75e802d1fae1c0431882df085a3c847df805900120fea1edc6310cca0f6c0048fd71d7a10b47df43db87b6463c367466587b6463c33282e487b70f6c01e909123022aa21edd299152a4a641ed4665868e1b3a1edc2e50d9e107421b8aac85cb4b1c44487ed14761994a5c8009083a0b94007801315fe0f6c38086fd1aca03ce44680f287b7307c51d84ab115a0f6ca388a088ccb222421982e500260b8c26f915b258e1fb437f86650c4a28ec02494b9001218c444b889d155222b654e93c0913b2a7461c8a9a912f3b6c6cd8ef691134b1c444488d8e7a2ffa444c7ed0cd121f62848505208921c60fd91d090d31a8c3548b4f15822142430ca0510c227d2431c5591d110b862e382e0907333d44488bd087470e8c689854107ae183a098c5750261208e017802d005236823fdc0f905322c823f8c5110bc6206a248cb571b4200c47024379a0fa2fd43f68011086e0de424847d197122d1430e47a9886a09ea188c311086a0c523c8c62511c91e3e10d94768eaf1b9c444869c8e9b04b4929473ba4da52541d541d586a20d340ea907d0c1617840b094908ddb0d9474a419383262f2236ac5e301b6183a085c0290e161cb4085418f805213e40c746d18cc216c2367d2111fa51a8607c90b300bd1a7e2218b8904fd19b607c8bdf00bd0dee07c805e84ff0dec7ee80cd1d7e37447db8fd304fe3d6a1bdcfdf1fa63afc1118dd0867b00a427c833d182503367e986a10bea3f0402382c11ba203347ef8ebf005a0dec33684b328ba45ac3218f5b017e4d3c8a28aa503f609f4062938b217503366e880bf0d3e3afc350866d24063f847ef80cd192e090c02f8f5b01ae4d3c8a281fb04fa087415d85ba819b03340398f5a8d431a846e846a7821e003c1df46a19fa63f7c05f80290b6e3afc2828e531eb50dee1bd8dd1290e3f4c19280bf1f8217d47ef821324da3afca2e850526463d6a1bdc3171f6e0c7c350837b1f811a7e34f8fd28d4319b418f83371f8245447ee469f8d423edc198866d0436351471d869f19525172350c2110cda02e475f86a10d4e3f74a438b0d09fe3f0422491d68d4f086c05c8ca90ada17d49fe945d18420eb2350cebf1ba20c5c34f84b31fbd1a7e108909d0d3e517486c81af1fbe)))) (q (q (ReplayFast.packedGroup 6 0x171c9f34365983a014c10990ba8677084c8cc43278c061fcc1eb42e1805a17da144c4eb06ca4672134c50d20120434306922d09e20b820f4c18702fe244423341638caa14340f486550b8e058a0f4c82f27ce149c25088a283bf00cc5d541dd88923c9a0d0c1a103ba474400b800f24da0a5c0e1827b0dea15743308561043a077c4d7928308da09a43e88d2683bf068414b827b0cc207748e8850f0aba08742b086f500a2212493686ab27ee0ab413483ab071628cc48a8adc83bb068414b84df09ba070c0ee8cb904f507760d081dd0422084c103930917f209a434081a10ada1bd412f86ab052e143c14c84bf07162ffc19341dd83420a5c13841a1a6fa143c27b852b0d22017c0d081dd03d200e410382890a6e098c35581df04863fb46ec8f631fce053c9094289834207ec1448317067507760d0828903ba0a4400c82330a6e0c5c0fd833b8a1e18ea0d0c05f0512157c26f82970522143c93691d122ae00640288239034214dc369821d0e7a184c6d790a085130a4426f82990512086c10991d1003208e4448853706750e861c583c8851315b4144821112110a2626f86f523a2455c61e8019052208e2134c31704d24a6c18b82690ada1bd414c8407239a419c93683a100b24bcc5f28623170a1a0c14b86ab0866084408c856d036e065c144899926120f82203c47300320c5c1348b710ada1924984804d0522101c11c90bb0422499418b826916e24c2422a4473862e09a45b89309009a47449328291080e084422aced126b1101e11a84071636090c9d0805e8843344c4748382880712f415e42698436150a0d0c17304d105ae24483c881df238c2504097916e2682035c403052a03bc03582950806025c45b82a702d603c455a841f1d560f043778a2323fe0ac20b5c2a707821bbc6db806714a5054605d8150812f100c03588b7080601ac14a890b051a03e404b80ef80ce26fa04bc2a70c461c0404b80ef04de2da459290c7083a10d466f821f1d56209c3d381a1025a24f433786b9063a16cc1ca809902d503be153809701dd068614b8ad881df3904078884100bd025e1e086ef0c6211d46b08827105220cc3d3910710ce108422a812d0cea2ebc8b9889503424a2c447913f11ce2a2c07780e925461d7443280970c7111560338a1a8843358441387a704de2da48638435043e4a2c0348ad088070a54201826f0f35100e420879a80d701ac380812fa37e0f22035c06b025e26244e9412f825e01a4607406b825e303c0788a0d131201ac54f4369883a2b2a097c0f9025d0ac61078394854f163c118c0a30791069e07c93bb00bd04be15a805e8147085c579812f171e47ac5c386f301462e0414c89eb27760a442388904825f069c20e8af30dce028c5c081a501720acc3dd87b50eaa1ec4433812f13d6531c57981a701462e0437381a505661ed44338abb0f6644343de841d0ce60ab4151892d170e4ea4237936908523acc44785f31632270c5b185a106d2195a097c6730dce06940978473096a05544a3840302a5069e57986e7034a0acc3da88670f661e9c3dd875514b2028c5c08abb114a27ac0d380e7051e2b5c92a90ef239e2b3c10f869d26d211b45c391a5136626c436194b0834f069415987b3221a1edc3cb82ad08420ac40838b79110a2b3c5b18ccb03a607b48b68b5481472aec0d3823113d62bcc1538b8f23d62e1c4b58b79014629640368b18834f10740d3847f08bd0a9e348823113d603c407c805f17e242f413d423195e6330414c80e7171e49a43db8747054e2e1c118888516c50a9e2438cc1234a1b0467a82a725510da69068ccb0a4221d2118d207199e2c640518b78834f2e1c9d4842901462c620b6c09f02f1028e10b8af301460da41b5823116c6344c9d38455034e094c1c58b8711de1bcc20e816c88ab121c242847f08aa2fc420e83e12491028e84e8387124211b4243847f170e2e3c4f582ad15764fbc5c6843513862d8c2d080a3042e2aec4f58b8f01f21b940cd82ad017224b45798c23196e04a452c90590ade018c55242538862117a0d3c1af1cb2330471b80c3031a0e2c477893305b60d04584416d95e6069c15680b9125a27ac55d93bb27c20acc0b68103020a1ecca03910d00522a949064221825a067c083822104a60acc35886b30f561d32463c0a5118d254610e91d128d613b24a7cc0b186d251e25a91fd088e47d217ac40505e9250e0dd81c11d59197e6f68c3b1b490ade32f82b6926b21fc5118d969233516481a42bd857a06da170c5c905c1242e0cd89428f3703e4607805e87930f2451e890b042e1e6c59f8a3d15522b94949821b055a2454442891904f60f6a48cc885274e27645b7896b167524565a08b3f20ae1eec3f48b2f28ee43cc8f191e9158e0bb420e8d151c15243e14792a68f3728f4485890f15ca1e6c51e490fa522085c4c2490b80ce26123cdc21b27da08441568b4116863fc437891c90f6e1ecc439879b29e22b1c59d93b7023218bc93684b692132acc2a1c06d00d2254a219c4330a851cee0f180510e75240e63090b891ff1c040ca48fda08a37b477a8ab1204923ee10c8a58880703bc4478ed680ef0694201807691ef529c1c990408bdf187c2f748e5801e005c0ee88e48db749b436d414188fe12fa06ec19701ba0502479c50528e523c65229479166d23be16e82c9215d) (ReplayFast.packedGroup 6 0x76422f8a5923022184508423b9266463407c813911620a3c2db85c90b8e0dcc7ec8fd11fb63f548c0891a8043035419084bf19d216245cf86c11a05003603c8021001903a644f827080430084074823b05c3420c325803d1932210211dc0e90042164c2958975047105b62f4849a81d300844208021278a097401093c502da49b415a81d3007a035413d863101f205942cb82990c5602544ba84db0a5e1e042588beb2326245c1c3888d01d20d5415682a7295a44149c9878282db00849e2820502da097411cc59701f105b6420802081d33bd40f990428043465ca29852b12ea04e401e802103f63af40b980e90b2e41e48c04021a8a63f64287813923a2455c02a802123021e5469187d90ae216dc1708ebc8043474402a852b12ea165c68b400d801a07ec010919702724a6475e80e9a3763f62010c00d00f200840748e092106198415040e9a78a3a7c0df8ef31c123a740fd8da51a4a01cc3bf816d1dd608e407480c90ebe3ab211cd3c505823b643e18121123105b616280cb01d3018c38d4021801a01e4010816d278a081c0fd80e882db07cc73640e985ca07e40b681f9278a07cc821851101d208f47d3825719fe3a4458541f983e641020b6c24301d344a487b4021801a07ec03c81390042027c87e88c303da3cfc12191291b690086368852b040e143c0fd8021042645ac65485f50cba0fc434380e90272143c8b5863109b205b40fc81211f4507e626c816d1d3a050c11c416d9c5639bc8948d8e81d3095c11d92ee81233ea48358f50801b01e474e80e924da00347048e2b1cb607cc023805f1cda21ec09c850f23a2455c3688e6f1b1e38e46b984d91b2e003c00c919100e61d8c3b38a152186399c3c8909305d60f9c23f80911cc5003674e816d1d3e00348cb850f23a2003c17482a0801b49b476c8047058206fc0e9887b1de63694756807301921c3c006871306ee1f3c39881f91de21b44150c1211dd907e642a87e30aee0b040df825509f2146c66594ad0ec21e2496d92d90bb21ec48fe934282db07e4150887b02d90a868cb81391fb505b60fc926d1d3a08e409c816d047a07cc7d3416d82720b9487b926d07061dac3b38733218605b406482a0870746449d59040854301cc09c82a085cb07cc7bd42a1837607cc9689012847306ec74e90451efe405c6f6839b09b201cc160804725da46420fcd26d1d3a090c28481f904720ad43c387630ed61da43b3878d0e66215c861816d0e8a09348ab81e303ca003c00c84db09ca09e431882f91c964214803915a82db3ea47a88dc520d64bf42db816c8473465c85d91570c4a0b9436741f990f6465c28791d1001e0ba436741d78b8e17240e540e9813e03a4a2993c50cc20484a2a416d817212c2074d08328a5027e70481ed1c3501e67b38fff1bb63b2c04f80790a0a4ae48478763072607e48c88ffd1e5a04e42958fb51ae2035c12b82f303ca0ad438a409f9caa03a47fe8ecb072601e404f40e980f23b2c09c90010f0e027e3b1908f2572376a03ccddb1f6a027c13e900102723ff4765807903f634948478763072501e680080731d9600cc2bb8505037601e472a80e9074e49b47cb8fef047a032416090c50ec6423c385804110de21a448b40e9856a04e47fe80731d963cb4a4c94a70ed61ccc07493471ff2052e28e833f16c903a6765803321823fea03cd001056a04e47fe8ecb00f23cb428e8b65062e3c7c63f407981ce400409c8ffd1d9649b42798fef00f21ba204fc27d1d96141404f8e5501d23e5c06b8fb50e5608e492885eb049a095c7968b95008a147c0eb876303f61dbc7748ffd093612c402680b9062e1c92074c09f1caa3b2c0198505047e43143b390c3265a46347fd409f9d96090c89480730706052c0a487870ed2215c3b5803303763384074811b013e21ac0a184cd09ae4a2438d816d0f59027e1c18ecb0a0a15dc0198073048644a40a4814b013e1e1c3b4885704fa0a842ff88931f2d0a8676582432252046c1c180e9029605243c3876b0e661d8c3c68ce10d2e1a4c15080991b8d0a8638f81790f3e1eb49458401054207f4939409f9d961e1c3b488570ec61fe43b6876b048606ec6708b7d1fee174406590b705f21d8438d94610ce61b8430a859f020a027c3e943839d961e1c01994c086ef01cc8ef8d2486cb0eec4dc4233a5862f1c11942f586820bd2193c34114650c6607c8934859b057c2f34139859a04e46aa8319027246a2190c4bf09821b0ca0d43198b92171c2a0813924510b3616681398a1a193c32181390ac6171c2ab8d1306ee101c91793a306c904e609c806b842e01aa09cc1390c9e143410e8327053206bc88d889a84cf22ec6bb41398c86307428681390632099c6548a5f04d50c663f982070641099e09c855b0632058c60e864311ca0e0c2198267218e25d410387748867143436a4383983a04e400a855b0632190c60e850d07060b7436a8f988707156c1c2831983f60084321864f183a14342688b35040e49da09cc1fb0042143421983190d0e0e0c3f9913d02720c9e07c84068633193c18c82070a8253f400c800f0a1a4c042034319886630740b1820f0a1a190c0fd80210ab60c9c10883171bf6115414d8147080e46341ff928524c20e2c18c4455886607ec010855b04122f72219c64f0a1a217c0268ee0880f30740b186648757)) (q (ReplayFast.packedGroup 6 0x85c170841d001a289c00691e914ae086c0d984c50dfe152a170c0210d9d0b7e6f484d51ef500c6018850908222e5c9919319295e469c51241e386fe0fca020c0b91bd23bc481d8bc31cd9001e18b80b904220b8416f82cf001a0bac0038e6f0a0a11243928e1b008e49b472d400785d60b7c167800d05c23a741088317043602e400385f5068249b4177876b0e5201bc02281211e6d001e17582df059e00341708e9d0422085c18b80b9061a21f40e687250ec6001c02080471e621e347df901703c6095c121824d08023e6a186c317017204e41a882ef0ed61ca4037804724d63efa177c1cd11ee301a175c2df05c23a7405c8da51c120bac39187270e621c844458ee71dde0dfc5948eeb058a032c1778ed9008e18e474f42ef9c12002415042eb859e003418b80b900de011c0908ed906823bb216fc2e11d3a0c5c05c807903160b5c3e5873505be300470442df84220b8403c8317286a0b7c936809f278a1b7409c8c1485bf01e418b91e7286a0d2c20e82de85d3369426a8e9e85c30b840c5908700f2084410b93a7213a0c5c10d82e91e3a0b5c3e5873505d6514c9e2827b1c3a1974325834b01d2035c0e5925707e634c2175c317017250d49338e8685d3129c44842e1859e008216fc00d059e085c10893a705be49b41a6834b027214ac8e88975061a387494c42dfa8a64f1470e945483bb07747624283832e165c141826c84eb1394295937884a303e4184805e834712640d1424f9402340451542479046248c3ef91e0847700ac0148d8c844f143c96a865b0a5107f65668b610c0e295a0f5c21b00da2b8a0ead2311cf107265cd82ef2925068e31f8f44833b15142a48a5a831731ac09c8bba8313244c3128139251d042e9528a6081a3086c5398adb160e166c1d4407185be3af202ac0d10315008603c802100aa03e41ba926109b625d41ff405580f20034010805500e2042c1a8853512ea480411c410b80aa075493080c501f20d048c683131266015418b810b01ce062480b8ef5208623cc3744189828e062432f8029033a428c7798eef0d32484c74f419d847e3e947d4869919ae3d420c4c341062e062443e81d3005a1abc3b488570392011c0ce871d1f4e40bc0d191270f460be20e4d0152022134c806419d805a05a49d641899de63bbc34c81c880e301e4010800d00e201540c48341033a24cc07c9261260a034c1ff81eb087a123443f8fda83d749c420d86c30d9608148af419d8626062421b803d231a24cc0e18c1f107253948c088151fa906260e1803d0a221b5427a81890ca203e493080d50e2e4c140af829901a63c3c0f5860e831314440e184f5231e0d0401e860b02c224aa038c079001a0084085827e80b301641a8405580aa042c8b08eed005a01c460e8f85126653f481c8fa3044e40aa038c10b22c23bb4016850f007a53f48e8810f0c4a07ec81b849f0a0a01c40e68f770ec615dc21741838a1e45c20a1c50f0ad5042e01e841d038603e407d810b07fe22bc20e88ad0359042e0b28ce880ab0154028830c8043003403c810b0042062479d81831e7e18dc7438f3d12663cd42e8802d1b6a529c3b4814310ae3c5c33c81d91e7106260ce8183243614740de893303fa18dc0c48eeb1de60b142e8823b0e9248f4422857510ae3b9c33c8eef06fe0f2211dc33f033906260ce81fd0c6e06220fec19d030610740108ef5047641740fe423b856a052a0fec1831dea06240ce41d9807a2e9a0cec0212082060c8218ef10a12039c7bd8de90aee00cca5387630ed61d9c847873321864ae4692932d03fa43346e38247257641fc0ce875322e5070627c8ef2830724cc288803d083a03e48c687fb11be1c5c674898f0359042e03c800d0306070479081c1021648bc7ed410b83b200f41a0823b1dea144436f90911dd63ab40688ed9058201140de8da5021601cc74f423b838200847eb81d903820d0418b84ff01ce1ba47df41d984fe070601081c1206a3cdc7769039245e0c5c28e82b516c9070601083131266075479f904503823dfa0eac2b5007a48bc96b8659058e07520e0c5771286410c8198ef51a423aa428e8393058a49e20c1c079001a070449985f1004200f41898943231a03e407d83ff030634dc7788e871dd63bcc7818eef0a3a0b1434c87a11d3d072614c8abe830700f407d80c501f224cc07381831e7a41047d48deb047e00cc0ec91270c6218d4126824f04ea33ac42e8ab88307142401e80fb018a051c49981831e6a40bc6998fa11bc640b42e9823f0066529c34c81c9224e1d8c98c83711f8e484c2fc800504a21dbc2dc85730cae31d43c5912e830700f407d80c50e2e24cc0c1823b1e2e36d479c823f0066134a11dc5d1058a08ec81d8de70a3a529c3b1874b1ef108ee2f886990476197c01685ae84771a642e88033294e3f1c2d787630ed20dc411f87cd0ff2215c7d383d90cf20e341cf8545272e3e6a0c1c1470be20e1c232823b0306197c6f38447156d08ee7cf823f1551070603c831300f200347c585f10042460449981c10ba63c8475e8dcf1fae3f4428e850900660b140e78763106a3f642bb8f5883b314242fe81ce80430b848b0827f0a1e0b848b0918d0a7200f409c81d91a26084c1078dfb0bea296490180210f32035c45691810d16282c6ae8a1083b304e48b0918d0a7200f411d821b042e) (q (ReplayFast.packedGroup 6 0x376c284801d1bc601048b083471b1e34fc5e487630ed21fe442b82a48083376c6f4804700820c4c69f40419bd237b402a8040808f37b402a865f008100766f68ddb003a37a402a8047008301040108d8e808f24cc69f401d9bb637b40069161068e53646c78d3f001e2f2495787630ed237743e68857003a0fa41f7804b030636d4023884e809719846e7401d868e536400792af1bba1e348b08d8f0a1237142e987451bd6220c1268de7165237842ba801d29fa36d2023c3170042363c6f68ddb00aa37a4a6c8013001a2f243b187f9048614243b48857054a378c02383e922b6371427292a30c62050a023c0211b1e37b402a800d17921d8c12185090ed2215c3c6841d07de37ac0238dc518ee174c12087450bfe4a8c0cd8883240a1a5c0478750808f003418b80211b1e2f243b187f91bb61dac12185090ed2215c1528de300aa37a49648deb29b2003c9578ddd008e208484a9427088a012c6f0837f1bce1a641c082fd05a611f426685cf084d015600683170042363c5e487630ff2090c284876910ae0a946f18055080a493a02acbc90ed2215c121850907d2371471692a28097111496d8dbe808337b40068e930f7e1d9484487630f9a13fc0258ddd275a4c746f5804111a24acc12a811f1622026c8ee8808809737b4006843b1bca0c9c6ed4037806e04846f240379bb63a4c288800d02c637a43df87631b9e1fe49378dc5006e11149a281811bc500de6ed851102c637a46e7926f1b8a37ac32c800d1d261efc3b187f909fe046c39f819b0eda06ec01b8de1058615d402580131782378c95585d907de1d8421f851b06823772025c2c302c637a40dd8be1058e377402388d10096422c3ac40379d2637a41aa800d01421efc3b187cd006e376c6f492b3024237746e78de500120d0432c809302c2182a01bc3ef00aa00da050c5051bd5015606280cb261e378a01bc037001a073c3b2908907de376c28881bb0f1a1f345f0873f033604240908de51b9e058c32c926f297e37a421f8dc51bc60c5c1a08055058a37740968255263a02841cb4181824237946e786590c81048e38b8a42820b146c28e8f2a8207295c52583b712a5039621e830e81a3526c695408b8c8e194c288844d0a822c8448b83ec8023007c008879880df040c082871a809304b40bc404189f6174416281bb03e6090c63988d503261d8c2c2853a8063070c15a821d10f6060484e80e4800f4b240b0847f044d00160188049008211b40028217000e01bc03c808b01a209fc19a8a2081a3001c10b8211000a0104024803100de022c03c821b14b211b42b68539083a034488d88850332048c45c85e506aa19bc22d819d13ee26dc6738a2a833b1bc4682859b136a280422889fe8247086c0248a59000a14e410882170b2a510412740d193f60fd451b8a01149e28ac18f82151249022e10d856d213a06cca3c94a9151a1822037c0310092001409c82cf00424a6450640318436012452c804108da001c002856d027214e41088217274e02e49848c21144201bc16785f52536143ca4d80211e62537c194932f0e7a28d428a89fb20723cdc6f280311cd101be10d8007000a01042368049042e15b49848c21144201e464d8ecc809301042368007000a14e41088217213a01bca29855521b206cc024934d001901be00682cf008211b410d8007000a15b429c8211042e4c246108049066a2dc42aa9454809301bc024859b14de46b453b4049875201241fa8ae080df086c59581ea80930ea4570812326e9010600285390422085c0038041001a0b3c1c5806d01a1010605c8007042e001429c81390436296402085f52536143ca4d873d042227ec9978515059e00846b68f31009206740378da5011638220cecded1b2e022e0a783a9136d01be05c8217000a14e409c821b14b2001c020929b059e00842fa8f3129361cf4287932f0a2a08444fd804920f614240e6876b0e821ccc0ce824300de022c6da419d8172010416780211b1e4c8c715406f94b214e409080311bca4c246e740499bce3bbc81f8f39006239aa020d08700f2001409c80b90082369477a813f0f961cd497e8e9e8083326c03c4005800a01e405c8041066e0124a1a80791c463692024c00500f2010419b8e71017207cc1744041800a39c403c80b900824f142aa8c0905bd01060028ef11bd239c405c93231ef5001600380b90082001416780211de237a474e800d05de1dac399872120422ca41bf8049205d001602080b9000a3bcc1c9876b0e6601bc1bf8deb15de408a037c0051de613fc05c8b0d202a002481b8121059e008405c8e09161a396c2aa80091c3639a419f8448800b13e402082cf00423a7400680b9033a38246c78393161a2e5c5d9876b1cb6398c002872906fe01bc004833f1cd1067627c804108da086c167800d14b2008410b80b903c636941c98b0d0ed2377442b85551b6a11240908545033a373c6f286591bda34fc17c8de305ea51e46b541e38082001c16780211d3a00340f18a3309f2010410d82cf001a29640108e9d017214f419f8c791dda15540048a511d0e0dfc0228ee7058653a42ba80750e420e3439682f5212a20d43858eeb07a2545a0f1c3930ed61ccc0f183c88083001c10b82cf001a0b84010804105d6290419f8a3285d7085c0d984c50dfe09ea020c04120810b867eb82cf000e) (ReplayFast.packedGroup 6 0xb6c16e8a5d019e122c06589be819f4fb452d821b054e47243d986f1055a0a8c2cd847704a6294c30b91a30d2a128a065c16114ba033c23f8a1714aa041c6784055800e015410d82a7000a51e46d78033014a0ec45198a3d27da0d1c3f7890080ab001c0d9821b295209fc1e488c90ada1fbc24b9479274e030c4778900806751e45254019985e0152003d4710436032c9f68033036635d400c8007291609f40028d77228a322a00cc21b28e2032c9f68d8b0031032e10d947100661fbc96a8019a8f236bc0528018806751c410d81b3295215b418b8217078e117ca2e80b9019651e46d780a72286357c6bb87f7298e0dfc03e80331175032e94186c3036652a40649471043615b4a458501062e02e49d38d771916106426a86fb2231012614f8048819351c409c917c817702ec48e403b98660f4a01bc03b0d3200da063cfed047e3e4a05dc13906dd02861b18f251141027e6cf8db32892375a049ccdd04fd0246002821b11e1023e7418f571d6d015602a8fba811303c402f4061881246ca02ac0b924ce3c9a025c5d50bae128a023d31b0e41010e03985030fba027201bc0df05b100d62b191f0805f1bdc6a7402b884610a430e401992020f22007c0190b6e00ac00e8139001e3bcc7778ef520f60f5442987330f9204fc017814f25763a7a007c01902720074007803310fa003488b876b0e6600d4017814f25763dfc1218bce806b0074007800d003204e443e91170ece430c01585b7207a43347bc402f80423a74006802b0b6e39ac7048e6f06e2365a015c02f037600ac2368019043616dc00e8139001e00cc43e8079001a00840e68e6f1b2e1d8c3b58767211e1ccc86190d11cc62ca473382c50ba238ac10c857700e6349495c88350b161a5c01a8a270b3e530c64287b30a421d6a01ac94b05260222017c02b1c1200840178ef30b6e011a015c46d0032007409c802b006a00dc6a38ef3208a06ec007887d0f0e01e400687630ed60dfc84790950ff21ccc8118aef058649ec03a80bd0176052402186bf02f23df440c87eb0f5a205c89c92db20c615f402593d8806f00d401580190272007423685b7006e01e4006837f11fa015435d85750aee3dba02ac501005600742db8c4b1dce0b0c2ba8ed721a2204c03a80bd0176212c0a4908f212a1fe40bb95171d3e06fc0fb914b0cf6010c35f817910321fac3d6844f0097478c87782f12555010e02180c70e1500de2db804a806b00ac2db8035006e0034025c00f008f1f9c74f4037803204e42db80371d3e3bd42bb85010b1a214c3e490bf00f24b241504037803200742db800f0d7601e42bb92c902423dda01ac01902723bcc822800f048600345044019803216dc8208ef11ef615dc007800d1929006601a800f004200d400e800f001a012c88b876521121d9c861876b0e6601e400c85b70d76023c8668037099e1544114833f1eda3ddc004837f1ef201a44454037a1a241ac7b740358032011c7738575003a01d41618035006e008470480290426012c2db8e9f21a23b5c409884b00c202f40a4908f212a18e41ca913906c20d7c06380c9214a1eb487740478a7200d463c803700f20cfc77680090042382400e80290032012c2db837f0ffa0b5474f4035806e00341098019009616dc01a8055108500de00c85b7066e3d0474f4035a63a1ad476c926d1d0d00667798fd9001e003427f85390b6e00b400c8d41042649b41ab8f3d0ec61d9428e876f2112496c18d854e803300b4007800d09fe16dc1ab876521121ad479e8ef30b6e160c1149014801f007401982130b6e0b3c0078019278a07e49368c09006d006600782cf0b6e007400c86bb286a15dc7b44019801e26ec820400f806a006400785b7003a011c36e8e6e808f00cc2ee86dd0aee38aa01ac019001e084c64d92f5160649b404f401982720b3c1098047046a49b40658f3e801f0b3c10d800f003204e402383170a6246341c54019859e084c048800f059e007400c831718fe3c7c5fb40198a1616dca1a81f9006a0b92007c2cf042600640078091a32e014c9368c092869003e0079082806f17742bb82e4801f17c416780190a26318ca5b82130f021bf433185a50b4e206c01b926d001e4f146de40378be21e042d185a5059e144c2db8c09006e4f6c8f3823f1f4e08a47cd4037859e17c46318ec91812144c3c0881b0dfa52dc10985ef07a64f14a1a400f8622253400790910bdd006600c8563006d006695082cf003202440498317266a08fc0508f17019707b464d40a18c22035c12d81d681270c5ca83821304361b6c93691d116e2005c22189010a61024600c850b003a00cc10985b705ae50d48f387c5047e430c049915704ae0242049d0fd219a230a00cc2cf0426014c8e88019012617c4167805323ce46042e385c90d4d024e10982cf00a649b49ac408f8b6e39bc8668e2a80ab430c8668e9e809713fc0e04035806a4e5416a40478b6e41147a08f7e8083158c75740378436242200ecdcf02d2373c6d280371bca00740b18661157a197c52d81ed26c636d200ecda5003a0b3c9df90f71b4a50d400e4037808237b46e78c1d1b4a43dc01b40419b9e01040368da5003a148c0f68dc510f636d2020cda5006f120400ec01d1bca00840908d8e803b00846ed8d8f003a14446d28dcf24de371411e80c9006d00766d28ded001a))))) (q (q (q (ReplayFast.packedGroup 6 0x4847504149824236a209fcd8502423702092c5050a023bfc8c681211b2d02ce35680070d22463482c80b310f604947a38ea9021504960188005023f0d9c52b410b81723a8c90a8c5e8167042c1e4837f0d5a043400388410c4a26548c69059083a1aac352846d04221bd431882170d224e9c018821b04da15541fb80b30b6a15c408f8ea90b22214c39983f3024a4eec54c8c391b01049610b846d0d5a043400388410c4a265420e918d0216047c9d3826d04360f241bf80b3006200142df8c6d2141047e0188f07246607545ef84e70611042e0868007108218943558291042242749d38031043602349368061a4ae09b41c2889308d500ae0038c1d0cb235cc1a880330056403a018d1fb28f200c48f583c70df2086c03092c9001204349f68b590066042c264406180620f1c0038061011a029e330810c80c336bc053947900622c8c1e3925f00c214b4355408d98120d340194031842e00c2019c21b011900c60d991fb023e35d48d286c3274e001c98384b71b5e025407c821b0066094c118800703a6086c1e482ad007e32c40188785221a0f2c40387b323922bb45888af48067086c019808d811a0a9a019c3c9000a086c05183b100da00ca08fc11f27da042208fc11f000e06cca54827a823f42748fd94790256001404683b10366001c8c69347027e047c532825727f201b4505411f82560014046811f28f2427420e813f1a8217048c69059076211b414d827d028626f451281251415050e05c8ca0827f06cc0038a8d04f504ae10d82a6823f001c10d84632455042613d80068143306413d408d8792028404682171b5e02540868b59217a306458981091cf504365f98006814302348f583c8811b0234002821b28bd023658b821715ba22144e9821101424ee4046841d000e085c1388d730c39023682b87bb0eaa085c44289cd014211d454f80ed0422087c04640df84360d8c45080d10709023623a90570f761d543db87970dde02e40ab925901e205bc0958029048a092404681bb0a12112439683c311b606e44fc40a1a0ae1eec3aa909d0142037c5538291151d037e4188b1d162a032e6ad83c88143221484e80cb01422a9a065c12d000e415c3d987a70f761ec410b8271049a221484e80cb1536356c55089c708e219ec22790ef083e0cba065c885213a028682b87bb0eaa04b410b800524b211b41de84af014230aa055cbb110a102968318dcc8127001410d80932909023e8f28a0680ab0d944e040199d8e07cc7f5400780aa085c00c8007000a086c04785550bea51c485440938a7e0012047c055042e006418b8007000a086c05c8837293601b41d6405587920e2c2368217003230bc049841d000a001c02a83af06620c942aa8fb280ab001410d8a5929020eec2e0888514562704092923280330064003800504360f6c4429476803302ac10880a5011e001c002821b0172006402a89cd053603e43368251034e46d413e905900be1ecc1ca8a23221a166c13381d303fe032c1a3827f22ba3eaa065c0b923c230142fd4055811e006416d82dd0156084484e93a7014a086c0a381af094e396414780550aaa43fc8e88a6509c6139469193a11a22032c1534055a74e001c002821b01720154000872d0e5e1cd4399908f0e2221543b5810d0046322ca38948b019215dc6928343068e04e490185010b1a09fc06f8cef224a44dc8e48b5d0f6644340fe410d81720434a5392751e4d043605c92751d05015605c8dd71b3e50e46d94019842242749d3808f0032129c78e80551aee3dca00cc08f071611b400380190aaa0d2c083c41d0cda139c12840ab814a02ac0474019814a02e40c5882304ce006207aceb704863ef2055c8850422427400390eb01f20b6c82c8885053603e405580b900be288c011826706021f5c4af873a81bf086c38487ef081a2e6a065c0050196037c7f48f61071e3f1206fc005017216fc6ea8fc31e022202065cfcb0b7e3f32052c299011e029433680cb0dea03d406f8d4302721b6207ac29901f2017c51180cb0dea001c128841d09ce11b41c58387068e1fb43228b351cfe51c429784e081bf086c0d38005000e094413f81ad00462d7437a80ab01be180c30287d681bf19a433385610c3e1f5a065c00701ca0a6410d81a7000e094406f841d1386032a06fc299042203e41ca821b034e001c12893a704fe139c236838b070e0b6c1a08291254e037c5a888470c8226ba06fc005076a086c06f80f50d520e9207ad16920e614da06fcabd14160a0454440cba9420012052c29907b5023e10d8007000a1a84442945e80ab02e40c58055011e322c26a9118812332a409c81a080a3140c16840078422001c0d9909d21b215540658091106e01442608a65087e243c350409180a2001c6d7897509c6136c9d381b3042242745328d23014a51e42aa93b707d207a41be8387079101460038daf12ea06cc108909d14ca014486c855501223c741a883c90a66070c0d982dd1eea22243444091800e36bc4ba84db042206cc84e90d90aaa032c0868837019e024405c82e30d4220440a38246819f122c35040cb800e06cc37f82111b5e4e9c84e805112ea299486c8cd909b6138c36a8d2280330064047c0051ee612cc0474055817230bc0ee4007800e001410d80b9054e085c02a8d13144e36bc0198095076203d451983c902c2) (ReplayFast.packedGroup 6 0x10920d9c003116106be689869a834f000c48441a380061baa0d0c003125106766898b7a8337344c96941999a2615920c9c00307c5062e0018f1a8307000c8c3418180061af207bc00301ed05e6689912082ef000c5734171800605c20b7c0031c7d05a60018fce815f344c0574157800622f20a6cd1311f1050e68990f8827f000c8a6413d9a262d1a09acd1319d904ce00183588257000c80241259a26124a08fc003183504466898686821b344c09a410b80062dda084c003190503ce0018c0e81d3000c4cf40df9a26355a065cd1311d9031668988ea8187344c33e40b99a26188205bc003127d02ce68988aa8153000c70340a7800625e2051cd1307ad02866898110812b000c05b409380060872048c003036d023e00188a8811b000c4b340259a260092030c003127501560018948809b000c4c940478006250201fc00312a500ee00189a68067000c4b6403180062692015c00312e5008e001896e803f000c4d5401380062672003c00312a900164ac80038006001c00280130e0e0282009c00500260434001848d035e001c37f93ed18422d646ba86611c7a00cc25c832d120e1322002c0050066000c442806d012500160038bf30792000c44281af0186001c10d8005118a0e145e28581005500160018e59012a001c01f826f0046074c095800523921ecc8868cb1055900160018005110a007a011c3c905ba000c0d793a7004610d401f892f0d120314003826f0cc20b6c0028e59110a086c01d90591a22221c00181470172317c751883b000206fc39880031ada11b40028885043644dc0188063124e1c4a01fcba3000d00ee3128c9880470f2416e80070006001472c80a9213a22140d7821b05320ad414788410c4a3ca401190d901d2326410f8d6d198211b40519137239200c43d98ad516fe2e2c3d38133251100c6002821b1f56139a011c0031cb202a41a8926d0299004e4428003800e004c10d802314b2085c60e80030062001413d829b0cc200ec0198a4500aa024c04783bb01be28ac5348a631592435a01dd09d000e004c011821706f209ec9d38271125e00c4002821b007e1a1c65c83f10b5615fc1c294888047008c00380a70025008e10b803b0046011c01fc007002608441388441274e143c084855b00064274018800504360a6c343837905160fc409e88ab10f6345c8809411118e009401f9476808f011c01d802300260d2c00393a704f609c4325856104da001c009827b0cba09c410880310006001410d829b1bbe302c92b88ab070a51da023c03b0aaa0d2a009c007056a004c001829b008e42741bc8b32808f004c001802b2682001a01dc06d0065007e10d91368027001c001909d274e0ad4420829b04f624bc1bc821100260234289926d1986007c4558af900570d4c63f8032803f000c00382b5053609f40308211011a49b40158031000a086ca44811f0715004e0018007056a2104030829b04fa00c4002821b01f2004c43d801f005600eca4480930682053201dc00700060ad414d827d04f6210403080f9002621ec015801f00624e9c01d834116de0534207402b82863d1a00fc00710820ad4001829b04f603e4009822d10f6018484e837904fa4e9c497801f0e7a416c695802b006635040a1803b806600c4002821b215100ae01880070f520b6c0d1840e803f09f40018031000e001410d802b003e0d443d4841d0d1a15ec7a28a5914ae288c97c87d480574e9ca08827d000600c424c837f118e009401f801f8066024c0a18d408027000c00382b5213a340c13d80310d9a21049d3862504da155439e804d008d000e9d38031000e08440868841000600ec015801f0026018607c9058803f04349d382110056539434089af0c4a24bc37a8291000a086c475844101221cf4079826d070e16ec00f8a388057189406d8c8d0055004e01d8003021a001c4208625274e24bc37a8031000a086c4d794e5132a1a0407c801306821cf4023804d10f613a416d83391f110136002821b18da3c1c2df8230808f001410d90a08027001c08688410c4a03e400189af274e00c4002821b0066004c1368ebb0aaa1cf43f04013800e000c4d7810d0dea0a442dd801310f600c401d8691000a086c84284f7215a042c7a3403b8742000e0868007108218949d3892f0dea18c414882110d224274018821b0d5a1a9435580b30cc20184001803b008e013201dc061000e001410d80b9231a526c1a1850f062e032c0928e2f1c1e397c5cc83b3089239947108c17165200ea092c525024a048477e4125824a048482941258436090c3c38b830ed6173439988ab22020fca065cdf702423652030d18d20b1000e05980071082000c030804d85220844003810d0cc23ca431293a70436013401980910f1e141c13640618522001c4208211021a02cc33086250d5642749d380310436011e8cc80610695000e35680b3021a001c42086250d56198409286a5274e24bc10886f50c621a4410d80b9231a526c28783170196365c09f9215008e38040018449182e2ca4709803b8076418209fc007017236042248d83007630a46c340cb8d220844148810d000e210435680b30cc21894092918d0d4a42740ab80cb027e15dc0b491c10f0d05a60908df8819711b437a8691043602e490a80470006305c1bf89d9019603c45558bdb1521055e05c8149242a)) (q (ReplayFast.packedGroup 6 0x6c2b193ae80ff01fc040810a81cb16dc6e58dd50452367a071c27b0dfa41c413d40dda55a42e2062c34120ce014a03ec5b700fa06d41fe40c38d3e02ac072408980460222052c0e30bda4f6c012881b177e037204fc15f024500de01b827f02c637646cf802d1bae141428780c322c20d1c02f8243018a073c3b18767212a430c6dd906b268616dc34c8ca91ba6027c00e837f07720292062cd9f027237648b0805f04860d1c0168d77253616dc4708dba806f04e46ec8d9f1bae37246dd80370dba374c8c6805e8187375c6cf801d002a1bec6e580ff0a1e45ac6d9850502da0a9a060c27f172631647c3850503bd02ce121805e80df34949a9877e80cb166c04c82a303564ec48aa890d026a209c419805d00ca4434897886d0aee01cc037807b80f602cc6a5406f8eba1c64774806f0ee502ce04c812d025207ba044d4e5018a426a043c0230dea4a02026c1211b01012e153835b012d00ce01186f51a9e0f22011c6a300461b1c37a829900660c743118b0b01de09fc07c8089179500ce35180230d8e05ac2c44023810e008c03580ec804701ac14c804b08da021c05b86050c0602cc37a80db0fe6206c15383950da603bc37882b30f6644340608047009a332c0e981eb0cb2130c0bd817d29e609b401182210065030603582990096021c05b80f90c0a180c059881b0fe603041ca82a70de20acc3d9910d0b2a21b40e9912f013211b43188691079231740b082ab152634044c0853909f2053c0f893430712495c62a81048183021c30286030166206c153829913ba2f5408f40878c0a180c059804b00d61fcc40d82a7072a165436980ef053217c434889cd0266025c377808701820acc5498d01008e1ecc27c80991302443444b8200818347a420e8471236e469c89187bb0f6614e427c87e9221a2fb4060804d10ee1ffc90640c1a36e1ecc88687b70f2e469c04c898110da053c0a5824a810f180c302881b054e025c025846d00d61fcc1ca80b305321a44015949d15d6030448f8bad06aa0bb491280c3010d012e03586030c0a1fcc40d82a7072a02cc2ca82990c621a440e6804b139a04cc04b91ad03420304377936d194e466c575891f175a13e48ff857520a247bc2c8404b80d6012c076c02b07923174043c06915b9012e0e686030c0a206c1538299033e46dc3dd8755009603cc0a9917501b6049ca79802280970734301860510360a9c03587f3236e1eec3aa8395055202cc2ca80ef0be2012c1488f1515a5012e8db87b3221a44bc0df886d0132067c3dd875501da1fa43de86f1077206a44d4891f175a469c2bb8087010a0b0c0c287db03de186c33b82250096176a0e6c06b0c06181440d82a701660a6402389cb13ba413c5ea89e9023f274c62e83c881df01ac54b82991392067c04686a30c06181437a869103362ae40e682a7023e413c8db83c908da11c43dd87b30f722adc3f4910d10b602e418e80ef0b2a1fcc557947f10b20e5448f84f90ffe44ba05cc62312fa02e20e6c6030c0a206c21084ec833710b41e4406b843201aa0ccc94f06e5063e0078092827b137409e4185837a063a0b6c1ed1005055e2259334827b13ac0e640958426025209ac3c1103a0b2a08bc2b902be0242052c0a51b75044e01583c115e1043e2ef8ee0820b214c42687c92112154c28d810504760b5a061c623224a030c21a818529ca11a40e8407594b20acc3dd87b90e721fa442d8a4b007e46b490f891f15fa00a452e807508de0d74a8b40cd8546026435f40cb9592055c1c88a56815f3a04055c55901560d1c029859d068a157c2ac88790c5e032a055c55f126e084c8ae80530df6043c0558b27278e2ca40be8135083102ae057821322ba014c06689370abe043c96586fb0155043e49b821322ba014c37d855f0036003c6578199082a104c08b8113021e009409a836d01fd043e16e818a815f157c2ac893704264574029803d0df602bc0cc813d082604d41b692e4815f084c8ae8053007a0efc837814d22ca189c0b6401b930602bc00d95291a1a043c187401b8036043e4c18fb0803702bc00d8b270abe260c2d3810f17362c7c400854d03aa082c3c9410f815e09fa00dc0af1306006c37d90d518a605fc59484c7078a0c3a00dc5a70036260c2af810f00a502be0578ff3082d02be2d391f32a52318c276841d015e260c00d819b06824354629830b02fe2ca41e482dd021a34240338108833754a463185a7130648fc18540d98b0609aa057c22703c6066c38186c31306169c10e85c9015e0d442c19471045902be1a080af01b20c2a116c98311b908762d3801b0439089e0f185a7003600f410ec05304263c720f1c19b0e0a260c13d419b9306169c2e5821d033600f484184568337260c84189830b4e172c00d855f021e086410e84570df643540cd817f031a035c0f184c704ca2e6c0e240cb8196126a10ed18d22c20e8210dc2070125085e0c68205096d000e001880a81df344c077408b9a26022a10ac0030a2d040e00181028247000c09142119a2643d2105cd13051107fe68988fe812f000c04b41fd8006100a0fcc003096107de00182bc83d7000c3cd41e9800625420f1cd131159077668988ee81bb344c06e41d79a2620e20eacd1310c5073668986ec832b344c0ca41c3800611620e0c003186106ee00186d68373344c10541b79a26) (q (ReplayFast.packedGroup 6 0xf241c2838b08fe122c1aa804713da12d4a788b7482772eb457541338b3241fa095ca2700ce00aa094c483033646fc1c581670d8224cc80e40ed85fe03b2093d1b11d55002e0058314808f26fc033804681fb03f413f40b39d8a02cc7f641258a6e0232086c1b10219036614e91f50eae03646bf41238e9e023208fc06b0336182c18c409b8c66128a02ec09b0b321bc414e87bb0f661ee43f4885b0732170c02e851b0b0e161491e85530ce220fc25187cd0c360bea085c2a31d56243441588270b7a21cc83a4109a28204e463441078046353a03dc86d008a01cc014807a811b18f40464105831a25d413541039bf6005a07ec3351f7103de2cd88f481df398472b40eda4ca063a072c68f046d00ee01d80c115ee4dc45b340e383f6009a024c755025a05440244025804a0302070c0bd13820f0403040df817a53248ea806081b3469c1e687b281a3499401340018002086a03ac00100e9012e000804a8007000400140cb80020342062c0010429030e00082b68183000415340bd80022962058c001097502be00081c2815700040e040a7800206ca052c0010345027e0009202812b00040bb4093800205a2043c0011951020e00090ac810300046c5407f800203f203ec00102650166000812a80af000498440538002029a020c00122d500de0008566806b00042b6402f800215a2013c0010125009627e803a803720343e290c30f961cd43e0908f0a0215e426a92b925764d0c05e9244802f00040fc400f88f20c4c1ee40018792069c00d800f0002005ca5b80250dee10b48e98027005e008c0db829129ca021c0fe814501de040a017cfb1004f0f2400b81a7004a13b437b91d31a3a0b6c00080270fe203e4753805f28e2288a013c0170792069c01282190dee474c68e84ed05b6255c21694b7005e009c0f48ea71c6a079c8768058804f005c1e481a7004a1bdc8e98d1d0a8e0dfc27682db05ba255c63183f9001e0c5ca38817914b601f406280c10605009610c8027004a00d400b80e4806b009c000800f017e07aa012c027002e069c01291f71a3a318c785800f068249b413f8035092e04fc05f8930806b00940d384c702fe05f40bd83c9004e005c8fb8d1d164e0dfc38185cb0b46020c0ee4027804a09ec38181a7002e172c758809f06450096013800101220f240d3802507160e1424a845d002e0d34005835306d6006c21e840b012a065a013c3c9034e00941c58385002e000400d88a7092a024422e81910699009600080251b3a00040d383c9004a12541bf846d05b60b7400b94b70d0a0a6c092847b045e342c1f4881b22ce038c08340258792069c16d8017296e318c000801b070e009c01286fd114e037c59a87f10bc2309c6814027834e0f2416e8017296e0004013803520de075c2bd8017001e16dc7f18dd31fca3f9c7ae84fb113100d60138035000202440d383c905ba005c6318001003609e440780f720f212a4102819c806b069c1e482dd0002006c020809101ed009e1e481a705b6005c0008025113a037c66383c9034e005c012889d18c61bf467b8341083a000404882db01be17341c38743296e003c00d85ef01c205d409380cb1e8e042c27c80ec804b009421e802504f60c3a012c0250232069c00b8c63004e0d4406c8025034e009c00b8351034e0c1c08c916721720f241c382db05ba005ca5b8001003602440528b551ae601fc0dc82c907c9009e0d383c905ba00941a08001012209ec938811907920e1c00b94b718c609ac43c924b08c21df40d74025834e005c000800f003609e4012841d0196478405f8108804b005c0d3835104fe419c58240178432069c0578017034e0004007831700a60cec20e81eb017e00da00bc1a70ac60f241a38017085a02ac13f849700ce04fa00bc1a7068e015a000c3c9034e488c01380010ac60a640614001842600d401283c9004e488c10c800103920712000c3c92446069c01a843d07de005c1a08027001e00940a3831701ca02fc000872d0f9a048ca3881e50a2a4ac47e181f31d7100d601283c9034e52dc013801705b6488c00785b70dfa0104453889d006a008c71a85a517ea10741a0947111f6039405f80810301009601383c9034e005c16d80250082229c44e80df0fe218a2012c3c9296e009c911802504261e741874025804e0f240d3801705b60b749118341087a4e1c9388879090e053492583df03c20092013c2190162005c013809f834e52dc935811f06a1009e09180b10792069ca5b80e30b52005c16e8147003616dc013809f02523d1c62f81051d4504a605883c9034e52dc071801704f6324c1a082db103617341389223001e006c12b8183024f16dc6388c6d19b63c1c160851b243621d2091c1a700360f249118103001d047e07182710fe2079c5af40b1834e158c8c1408188da05bc09d8210802f08640d38017010202be2b1827a802f0f240d3838b090e0e1400d80af0dfa229c7128017197502be1e481a706a60e2c6d5840b015e20140ae40af8792069c1c594b70102121c1c2801b199a440c38280e281030f240d3848f0036014c040834d015e02c2040c1a70792014c19d8081091e02ac6d5402f805e0f22085cf471d5241642db8c5f1e8e3a8c4708b6b05a9041675482d4804f009c04f905881ff26440f986c481df3d1c75480ed8b6e317c44c8ea28103) (ReplayFast.packedGroup 6 0xc5c05e812305623584416885b0e6e209c88686e30b3603dc2488099225e468410184f90a3a4ae43bd877121123ba42a986190856042a017c003052a047a003c003000e01040128a2f13720ad40678369005d001e02080030066001c0418a37163a26e40918a18800f01a40018083008200cc002800700c2048c146805480830a54001c04900ae1bfc09789bf006604ac0248057007e28f452e80bd034a46d401386ff00060c5c21b94db028211b4038805d0c62069405e80410fea0362020c7b910b602f446688cb00822932038c0bd0772017452540038066012451e8a5d004e04ac0018bb700bb427c1aa84b514a9015e01f8057009201741e494c7001e009a02ec0691465015e1e489bf14b604ac05e91c90f761ec43db887300d201240d286f100b228cc02b8a4b176e313c52a8a5302aa12d44a3807729e2021409840578f72216c05e86f1077216640998adf00ae11fc52a40598066297202bc7b510ce1ecc14e867301361ada024c0330092295c01f812b017a2b248274049817a012452b83c1007d012652081470066524c0d68631009228cc2148096809302f409581a5236a1ee442d831701da0124534800711a6233c0208a4e809302f40d286f100e900ce0cd804900b20a5c14c8ac300660bda024c2970532023409580bd033602a48da87bb0eaa012413d8057137e1bd4083883114a9015e0cd809680930a5c148808d0256066c05480bd236a1eec14c8057000e270450e80f1009204740144057811a0a5c0958299017a015c09080f106b6018202bc29906f5011e15880bd00c222d445980e100c9010602e8132805f0234078802984fe002402f40219c1a07b470f401f802201fc18b801504d231ac04681471046059414793a11ade24e423c82d7013a1f1c03988571e9a3a5c7b186c91ec1004600a85610ab604e400f80110532029c0af81650c5a0a3c0468009021233e401086c300524c140178dfb041a450c0c5810504664602017c02f014d00a600a801f238a0042010c00919f202343338d4306e612ac30f827f08f232fc05c89708023007c004813919f2042400f8561002a0044013870103fe350c01488912285004600a834b004204e467c801f0ab6083c0208d430c46538c18386f5002213ac023849d020a046491b8091032d011e107810922f2184410681871a05004609c80411a861bd4a71820f004233e42ad8561002a240c8bc820d002206341f08be9172218fc0c58fd4808300541a58021027233e4084855b1e2225fc65a90eb079100a627783c88043042409c8561002a01ac37f81890176009c0ca834b12fe16b200fc0150cca10741a28437003e0e2c236809700d6139c095401f811a04e4049926500d6009a00ac50f002a00dc293804100fe0eac0148021068e0d0c1678139011a02ac02b8071051a011c0928d6f04fe24cc05f8305003d01c60108343068e00a400a850f075600dc03f80410a4e04e402b82cf011a02040554057859e0234055911d004e4994106827f02fe063410b84c122ce25148c680af017e017ca6380f2802b00a400a8139004200a41a383430a1e015c038819b223a3d2414d4071859e0234055809501f201c40534095824a02040ff820f05720aec09e80a48103009c038d26500f9015e1678139004200a404680ab06860a34147802701f24994092807d004e00a401083470a1e04e404f94a90dfe06240bf843901ca0832014c2b5004204ac1678029001a02f43788343031e499429c91c90f72216c3fa85c480530ad40108343068e009c932827b04e200a4038805680531974010850f02220fc4560802880e3066c03e405785362f3403e402f840a05cc2cb40218272008401a80810c96197402b850f019601c2010c03501021974010850f002e00bc252913304e1020630083fb0c02015c01a827f0cba143c065864b011a20f4038cbb50395008602b850f0272008202bc50f005e015c3008163024a13942928047050a179401a40478a4e16c413a4021856a00d404081fe802300440134009a31a0e84010800906820dd426d918d008e03e49308387036234bc1a44047a31a00841a0837509b6002401e83871a5e045c2f3403b9d323b3c7698e511b41008607c802126fa069c20e80e7014e083c007827b04e2030c326803b0b2e00c41048198807704ac0c982af0f6e1d1c0808be680633b942cb4021834e03e48c6815f014e003c01882cf068e00f401085e724ca08140624031814e003c14a812b0716069415787b70e8e029c20e80e717ce06ec08091e90b2e02d40c540199f7a3b1c00c943480534fac3f94025862e069a009c20f1405003e01d800f069a0bb4107812b086200940148077002500a6218834d05da04ac033807714a5009621b8031086e019c52d401d89160e2a007c20f0076066c00793411699003e20e8431086e00ec107834124ca003c16781fb004a00a4055801c805302dc0958029017a292c1dc803e8053478405f8013012a185c1e780c0804b10dc0cd860a803b04ac00e800d017a292c2cc807101bd003e21b803b041e0d0493283c9033606c42458129070e083c0a382cf03f6460c046860b026e003c1be8571008e00a488980ab1ec63d8434c80248157008494c4047a3c202aa01dc34524ca0d1c29c84370862066c107812b016203040d291b500761edc3dd88730f62)))) (q (q (ReplayFast.packedGroup 6 0x10dc00c80d1031500660028631278a3bc476c832b00962b92006c0050012009c9358003007e07ec0068cdb1e0e4d3c11540138182025ca8891ad0032209a008c00500763b52003c35300020f2416e82db04f60a641a880071266424498280fb01a62f1c00889170ca6191c30783150a820e741d1815b070d004649982dd01f62f1c982871705b641a42f7918d070e33d40a18b9c800f001c0098010800f0004046802704f609c40fd862504ae097401880210ca6001a000c2b50002009c00181fb1e8e317c9e2934f1d45003e002822b104a3c1c66d800f101a1a443e0829b211e3a3a00cc7e5027600aa007c8251e0e507466d40018032008c15a8001004e09c4102800f04be09740fe86ab01860a1a011c0f9056a000400c827b26c2008c04583528047009c0fd80210119006615a8005011a008c004802704e207ec12b827b0cb20062011c005011a0ad40958cf30f6e1e5c0118089004a039c122824b043e17c48348d031f920352012c08d056a008c0448027040a07ec000884104ae189412e80210ca6536c0174023856a008c5188353004e08142544023856a0234139825f20be009c0fd800107d60086002801984563c1c66d934f09b1005e002804c802700140098e8b1df63bf419e8eec8027001492e81211c1e37fc19e8e08802300140a48d80800b00141e440078a22043c5604005800a000c0f98011034e0c5c003808d004a039c0048013002e07ec1a98139018e35bc49c802d1ea6014200bc1f3011a009400480a7191e22448e84013819208fc0144011800a069c00a82dd0022000c0f9947100d6009c0fd82050026009416680f88023001400181f3002a02340128019004100160089083011a069c15a801703f6008c60e864b0cba15842ad8005108200cc2c98205040e2b042cb80a302220a6a019c8410022008c0039083034e192c330810316aa09b408a9142804700448418003034e008c32c8352805f0ad40fb828680470234019802e8023420c00181a705ba0b6c00a808d038e0ad400b81fb006a00bc01186530c1e15040008ea31e8e317c008857701e2444a01ac007108203e438b8625014200c2019c00906a500160038005104a336c7838d97047e01bc6c3402f800e07cc636402d800e3d8c11f8f4c804b001c29b813921c100860038f9080334df43054007804a00840468007056a006414a8d1680430084012c5e3000e2ccc0119216804300840038015004e00b4138825b04b2095c012803d01ae07640568799135e0a0c6958a30804b00841388257000e0054017802104e2095c0468007002a090c012402d800e00840468313007e00540168243005f03fc001402d802a0096008800280430234003831300330054059805f2532090c6ec82231fd5004e8f081f31fd244a47af401183e60082003c0111082004415a8027000e035c179800904b2095c6fd8019051e165c13d93a32742037410484e507e23c441a78012803303e40034013a1c61bfc001805327890046003800901ae004415d828d041e0a549d193a10b76139426f809f0006224487f946e8023001c004802d20ca184492884e509be0a440098019002200da00cce150049004e00480e702ae19a40099503003100b60138007005a00bc012801f01f100b60138007001200b4017c20504c208e2016c027004a04e401a8cf905cd00a60168003223235dca45801b19150096a388002802700a419f80fc800f00940098007183a0d4c009884100260ad401381fb004a307412b800318be3d1c75180731a4a1dfc39987c91aa600e40ed806d272242ca009c0250bc648dc06d85f100260ae4001806b041e03246aa8c028027009409c80070256000c8f089231c760cd40094007804a036c9a0800680270a7402f81f31fd2010c7af4007800e00940b185e3246e036c2f8802f0192004c15c82bb095a09841318197020a01ac6aa4013a3c204ac14e805f03e63fa40098f5e805f001c0179434800f00940b18006805f00940b18d62804b00cc017808d056a009418b80410a72009c09581fb053a50d40f6881f00a901060128317005e00cc020834f222250d40f981ed008d009601782b50066023401280490a72009c095800303f60a740f680550a32021a02ac0551b0638840378e1280ab090c6dc8f4b00863c4a024c025018200bc15a8033043e0104a1a81f303da009c09591c90f6e1e7c023875f04ae4444102916f158a4934589404781fe1b7470f4041804a00bc046803f008e07cc0204047a86a00ca020c021048603fa019c02f0066000a01fc2b5007d00ce15a808d03e607b401380ef103e00ca01fc00120be30cc57c40339e5e090c70c402f811a017c059824301ea376466a805f193607cc7b1801380da010a003cfb9018201e42df8fba800b090c33f400380060a540098003000e00bc0028033007e296c2158046807f1c041378625052a0044335841d008d00ce019806b000500ce020801300b200bc0548003006602f452d842b011a09dc0b8820f00520f047558395023645543d788270546166c04c81270e32161446088bf221a01ec09a4013800a00bc0018295138100160178033028e2b240178033007e29a400280bd225a20cc0208a1f025a0f0446b88d90152000c0098065023a0332020c28d000500fe01f802f017a01041e08a56808300bc003800314ae) (ReplayFast.packedGroup 4 0x4cb400c400781f200160008015001e00e40468147183a14e40959183000600f43308017043e03048e487b70eee1e5c016802b000a018c03381bd01d6001c0128027011e0dda00bcf07104a00ec3d28cda801f000460e8015007204ac67987b70f2e023418b800f043e00ac001806701e500160338001002a0c5c00b8121006e132c0028e00807f37ec1ca403d83f6029a01dc005045500de0028e04806b001475b4033800a367a018c0051d8900be0028e96805b00140fa402b800a0912014c0050495009e0028ea0804b00146d44023800a3b7a010c0051d0500760028ec68033001474d4013800a3b8a003c0051df900060008006801b001401381fb1d8a3a5c6cf8eb71a4a1de41684007800a3b0c7628e971b3e2ef475e84f9113100060d382b5011a001c004841d000200341a682ed0792007414c838b070a4d0406184870a26004c61681430872009426c401388da064c03e8012801b001404680070012416420e8001062e0b3c1a0800d00320a6416e93412146008413d84350102008a012c0c1012e044c1e080e909cd008e0028631278a3a1c7798ef109b23b6477a851d0e920fa4195883f1c961dbc19980c1012e049c8134021891626c47a7805b02190066003800105324d04002808d000e0b3c00683410012416420e90a304f6)) (q (ReplayFast.packedGroup 2 0xc5c018813908a60032002c0010006005429c831700be00c401a802f008600ca001c2b5000a02340048001002a307463580e70a720c5c071812b1046001c0a3815902ca0a3c0af88412306000c942824d0ab6064c00882af05ae1edc3e087c50eee1e5c3b790c3005a00a402781d3007e037400580130046) (q (ReplayFast.packedGroup 1 0x5444888710011001600382b105460012004c82318d60c5c0188035003a00cc01782d100420afc0df870d003601cc3e5804516e5001e0008003002a) (ReplayFast.packedGroup 0 0xd380010272001c1588005011a000c000801f01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32769 : (runProg 6 (evenMask 217) (s32769,get4 s32769 0) p32769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h76 h84 h86 h88 h90 h94 h104 h106
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32769 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R Z7753 u104 104),(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),(R Z5218 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R Z6100 u70 70),Z2212,Z2212⟩,⟨(R Z2991 u42 42),(R (R Z7038 u82 82) u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1471 u30 30),(R (R Z5490 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2377,Z6280,Z2377,Z2377⟩,⟨(R u127 Z3153 127),(R Z7175 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨Z1797,(R Z5755 u38 38),Z1797,Z1797⟩,⟨(R u49 Z2546 49),(R Z6575 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z7287 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4865,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5844 u42 42) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2743 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R Z7476 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R Z7800 u104 104),(R u65 Z29 65)⟩,⟨Z1236,(R Z5258 u84 84),Z1236,Z1236⟩,⟨Z2250,Z6156,Z2250,Z2250⟩,⟨(R u127 Z3049 127),(R Z7066 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4006,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5546 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6411,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R Z7197 u82 82) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z4638,(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨Z1823,Z5775,Z1823,Z1823⟩,⟨(R u49 Z2609 49),Z6611,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R (R Z7336 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4885 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z5867,Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R (R Z6907 u70 70) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3577,(R Z7612 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R (R Z7830 u104 104) u118 118),Z88⟩,⟨Z1298,(R (R Z5280 u38 38) u84 84),Z1298,Z1298⟩,⟨(R Z2293 u76 76),(R Z6198 u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3097 u28 28),Z7106,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4203 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u104 104),(R (R Z6467 u28 28) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3248 127),(R (R Z7234 u28 28) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4761 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1846,(R (R (R Z5799 u38 38) u42 42) u106 106),Z1846,Z1846⟩,⟨Z2656,(R Z6640 u104 104),Z2656,Z2656⟩,⟨Z3418,Z7387,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R Z6031 u70 70),Z2050,Z2050⟩,⟨Z2873,(R (R Z6941 u70 70) u85 85),Z2873,Z2873⟩,⟨Z3632,(R Z7655 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3832,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1381,(R Z5299 u84 84),Z1381,Z1381⟩,⟨Z2339,(R Z6223 u82 82),Z2339,Z2339⟩,⟨Z3117,Z7144,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z450 65),(R Z4378 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1757,Z5713,Z1757,Z1757⟩,⟨(R u113 Z2529 113),(R Z6541 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z7262 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4816 u90 90),Z710,Z710⟩,⟨(R Z1896 u38 38),(R (R Z5819 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2687,Z6676,Z2687,Z2687⟩,⟨Z3467,(R (R (R Z7432 u28 28) u85 85) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z963,Z5167,Z963,Z963⟩,⟨Z2125,(R (R Z6073 u70 70) u104 104),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R (R Z7009 u70 70) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,(R Z7681 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R Z7768 u118 118),(R u1 Z12 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z5226 u38 38) u84 84) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R Z6112 u85 85),Z2223,Z2223⟩,⟨(R Z3013 u90 90),(R (R Z7046 u82 82) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z268 u22 22),Z3879,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1492,(R Z5513 u90 90),Z1492,Z1492⟩,⟨Z2388,Z6292,Z2388,Z2388⟩,⟨(R u127 Z3164 127),(R Z7182 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4578,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1808,(R Z5759 u38 38),Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6583,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,(R Z7294 u85 85),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z749 79),(R Z4871 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5848 u42 42) u106 106),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2774 u38 38),(R (R Z6889 u28 28) u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3542,(R Z7569 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R Z7815 u118 118),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1260,(R Z5262 u84 84),Z1260,Z1260⟩,⟨(R u12 Z2260 12),(R Z6164 u118 118),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3057 127),(R Z7074 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4023 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5552 u38 38) u42 42) u90 90) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),(R Z7217 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4660 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u4 Z1827 4),Z5781,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2623 113),(R Z6622 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R Z7342 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),Z4890,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),Z5883,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6912 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3591,(R (R Z7616 u104 104) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R Z7840 u118 118),(R u1 Z100 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5284 u38 38) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2302,(R Z6204 u82 82),Z2302,Z2302⟩,⟨Z3105,(R Z7113 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5621 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6475 u28 28),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R Z7248 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4772 u84 84),Z676,Z676⟩,⟨(R Z1865 u104 104),(R Z5803 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2666,(R (R Z6646 u104 104) u118 118),Z2666,Z2666⟩,⟨Z3437,Z7396,Z3437,Z3437⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5108 u42 42) u90 90) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2056 u38 38),(R (R Z6036 u70 70) u82 82),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u88 Z2903 88),(R (R Z6972 u28 28) u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3639,(R Z7662 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3848,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1390,(R Z5309 u84 84),Z1390,Z1390⟩,⟨Z2345,(R Z6231 u82 82),Z2345,Z2345⟩,⟨Z3121,(R Z7153 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z460 12),(R Z4398 u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1762 u106 106),(R Z5721 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4823 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,Z5823,Z1905,Z1905⟩,⟨(R Z2696 u84 84),(R Z6684 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3493,(R Z7450 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5174 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),(R Z6079 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z7019 u70 70) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3686,(R (R Z7685 u28 28) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7778 u104 104),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5231 u84 84) u90 90),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7052 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3883,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5523 u38 38) u90 90),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2395 u106 106),(R (R Z6322 u85 85) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3177,(R (R Z7186 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4596 u38 38) u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨(R u113 Z2575 113),Z6591,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R Z7304 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),(R Z4875 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1983,(R (R Z5852 u42 42) u106 106),Z1983,Z1983⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6895 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3560,(R Z7575 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z7821 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z1277,(R Z5269 u84 84),Z1277,Z1277⟩,⟨Z2273,(R (R Z6174 u82 82) u85 85),Z2273,Z2273⟩,⟨Z3071,(R Z7081 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4042,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5562 u90 90),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2469,(R Z6443 u118 118),Z2469,Z2469⟩,⟨(R u63 Z3232 63),(R Z7224 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4670 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u4 Z1831 4),(R Z5790 u38 38),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7363 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),Z4898,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2036,Z5915,Z2036,Z2036⟩,⟨(R u127 Z2850 127),(R Z6919 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7632 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R Z7846 u118 118),(R u65 Z126 65)⟩,⟨Z1356,(R Z5289 u84 84),Z1356,Z1356⟩,⟨Z2319,(R (R Z6208 u82 82) u104 104),Z2319,Z2319⟩,⟨Z3109,(R Z7117 u28 28),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),(R Z4238 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5665 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2515 49),(R (R Z6486 u28 28) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z7254 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4776 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5807 u38 38),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2670,(R Z6652 u104 104),Z2670,Z2670⟩,⟨Z3454,(R (R Z7416 u85 85) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z889 u22 22),Z5149,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2102,(R (R Z6056 u28 28) u70 70),Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R (R Z6977 u28 28) u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3645,(R (R Z7667 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5457 u42 42) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2352,(R Z6248 u28 28),Z2352,Z2352⟩,⟨(R u63 Z3125 63),(R Z7157 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4486 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1782,(R (R Z5734 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2538 113),Z6559,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4850 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z5832,Z1912,Z1912⟩,⟨Z2700,(R Z6695 u118 118),Z2700,Z2700⟩,⟨Z3500,(R Z7463 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z980 4),Z5179,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2191,(R Z6087 u70 70),Z2191,Z2191⟩,⟨Z2965,(R (R Z7025 u70 70) u118 118),Z2965,Z2965⟩,⟨Z3691,Z7736,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7784,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5248 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2240,(R Z6143 u104 104),Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z7058,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5539 u90 90),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2400 u106 106),(R (R Z6344 u85 85) u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3194,(R (R Z7192 u82 82) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R Z4610 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1819,(R (R Z5771 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7328,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4880,Z758,Z758⟩,⟨Z2002,Z5857,Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R (R Z6901 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3569,Z7596,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R Z7826 u104 104),(R u1 Z44 1)⟩,⟨(R Z1286 u90 90),(R Z5274 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2289 u106 106),(R (R Z6186 u28 28) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3093 u28 28),(R Z7100 u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z353,(R (R Z4162 u42 42) u106 106),Z353,Z353⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2479,(R Z6455 u28 28),Z2479,Z2479⟩,⟨(R u63 Z3238 63),(R (R Z7229 u28 28) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4726,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1835,(R Z5794 u38 38),Z1835,Z1835⟩,⟨Z2647,(R Z6635 u104 104),Z2647,Z2647⟩,⟨Z3397,(R Z7379 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z811,(R Z5063 u84 84),Z811,Z811⟩,⟨Z2040,Z5931,Z2040,Z2040⟩,⟨Z2860,(R Z6931 u70 70),Z2860,Z2860⟩,⟨Z3617,(R Z7649 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1370,Z1370⟩,⟨Z2328,(R Z6216 u82 82),Z2328,Z2328⟩,⟨Z3113,Z7136,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z441 65),(R Z4251 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5692 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2524 49),(R Z6492 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4783 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1891,(R Z5812 u38 38),Z1891,Z1891⟩,⟨Z2679,(R Z6667 u118 118),Z2679,Z2679⟩,⟨Z3460,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z941,(R (R (R Z5158 u38 38) u42 42) u106 106),Z941,Z941⟩,⟨(R Z2108 u42 42),(R Z6067 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z6981 u28 28) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3864,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5474 u38 38) u42 42) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6264,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3138 63),(R Z7170 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4526 u42 42) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4860,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1920,(R (R Z5840 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u49 Z2712 49),(R Z6703 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R (R Z7470 u85 85) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5212 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2203,(R (R Z6094 u70 70) u118 118),Z2203,Z2203⟩,⟨Z2987,(R Z7030 u70 70),Z2987,Z2987⟩,⟨Z3697,(R Z7749 u104 104),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,Z7760,(R u1 Z5 1)⟩,⟨(R Z1154 u24 24),(R Z5221 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R Z6102 u82 82),Z2214,Z2214⟩,⟨Z2992,(R (R Z7041 u28 28) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3875,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1479 94),(R (R Z5491 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2378,Z6284,Z2378,Z2378⟩,⟨(R u127 Z3154 127),(R (R Z7176 u28 28) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4561 u42 42) u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1798,(R Z5756 u38 38),Z1798,Z1798⟩,⟨(R u49 Z2547 49),(R Z6576 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4868 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5845 u42 42) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6885 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3536,(R (R Z7477 u85 85) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R (R Z7801 u104 104) u118 118),(R u65 Z31 65)⟩,⟨Z1241,(R (R Z5259 u38 38) u84 84),Z1241,Z1241⟩,⟨(R u12 Z2251 12),Z6159,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4010,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5547 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),(R (R Z7199 u82 82) u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u12 (R u4 Z583 4) 12),(R (R Z4654 u42 42) u106 106),(R u12 (R u4 Z583 4) 12),(R u12 (R u4 Z583 4) 12)⟩,⟨Z1824,Z5777,Z1824,Z1824⟩,⟨(R u49 Z2610 49),Z6612,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z7338 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z4886 u42 42) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2022,Z5870,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R (R Z6908 u70 70) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R Z7613 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R Z7831 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1308,(R (R Z5281 u38 38) u84 84),Z1308,Z1308⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6199 u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3099,(R Z7108 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4210 u84 84),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5608 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2503,(R (R Z6468 u28 28) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3249 127),(R (R Z7235 u28 28) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4764,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1847,(R (R (R Z5800 u38 38) u42 42) u106 106),Z1847,Z1847⟩,⟨Z2657,(R Z6643 u104 104),Z2657,Z2657⟩,⟨Z3420,Z7389,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2051 u38 38),(R Z6032 u70 70),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z6959 u28 28) u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3633,(R Z7657 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),Z3841,(R u12 (R u4 Z149 4) 12),(R u12 (R u4 Z149 4) 12)⟩,⟨Z1382,(R Z5303 u84 84),Z1382,Z1382⟩,⟨Z2342,(R (R Z6225 u82 82) u118 118),Z2342,Z2342⟩,⟨Z3118,(R Z7145 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4386 u38 38) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1759 u106 106),Z5714,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2530 113),(R Z6543 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R Z7263 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4817 u38 38) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1899,(R (R Z5820 u42 42) u106 106),Z1899,Z1899⟩,⟨Z2690,Z6679,Z2690,Z2690⟩,⟨Z3488,(R (R Z7433 u28 28) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R Z964 u84 84),Z5168,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2128,(R (R Z6074 u70 70) u104 104),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R (R Z7016 u70 70) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,(R Z7682 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R Z7769 u104 104),(R u1 Z15 1)⟩,⟨Z1174,(R (R Z5227 u84 84) u90 90),Z1174,Z1174⟩,⟨Z2224,Z6120,Z2224,Z2224⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7048 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z269 u38 38),Z3880,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1499 u85 85),(R (R (R Z5514 u42 42) u90 90) u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R (R Z6302 u28 28) u85 85),Z2389,Z2389⟩,⟨(R u127 Z3165 127),(R Z7183 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4590 u38 38),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1809,(R (R Z5761 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2551 49),Z6584,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R (R Z7295 u28 28) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4872 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5849 u42 42) u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2775 u22 22),(R Z6891 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3543,(R (R Z7571 u28 28) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3760,(R Z7818 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1261,(R Z5264 u84 84),Z1261,Z1261⟩,⟨(R u12 Z2261 12),Z6167,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3061 127),(R (R Z7075 u85 85) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5554 u38 38) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6432,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),(R Z7218 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4662 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u4 Z1828 4),Z5783,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2624 113),(R Z6623 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,Z7353,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4892,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),(R Z5886 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6914 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z7617 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7841,(R u1 Z101 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5285 u42 42) u84 84) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2303,(R (R Z6205 u82 82) u104 104),Z2303,Z2303⟩,⟨Z3106,(R Z7114 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),(R Z4233 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5625 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6476 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R Z4773 u84 84),Z682,Z682⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5804 u38 38),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2667,(R (R Z6647 u104 104) u118 118),Z2667,Z2667⟩,⟨Z3439,(R Z7397 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5141 u42 42) u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2083,(R Z6040 u70 70),Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6973 u28 28) u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3641,(R Z7664 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3849,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1392,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1392,Z1392⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨Z3122,(R Z7154 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u12 Z462 12),(R Z4406 u90 90),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1763 u106 106),(R (R Z5725 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),Z6551,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4828,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,Z5824,Z1906,Z1906⟩,⟨(R Z2697 u84 84),Z6687,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3495,(R Z7453 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z969,(R (R Z5175 u42 42) u106 106),Z969,Z969⟩,⟨(R Z2134 u106 106),(R Z6080 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3688,(R Z7686 u28 28),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7779 u104 104),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5232 u84 84) u90 90),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3018,(R Z7053 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3885,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 Z1536 94),(R Z5532 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2396 u106 106),(R (R Z6323 u85 85) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3182,(R Z7187 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R Z4602 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R (R Z5768 u42 42) u106 106),Z1815,Z1815⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6595 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3321,(R Z7306 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4876 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6898 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3561,(R (R Z7576 u28 28) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R Z7822 u104 104),(R u1 Z41 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5270 u42 42) u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2274,(R (R Z6176 u82 82) u85 85),Z2274,Z2274⟩,⟨Z3073,(R Z7095 u28 28),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),(R Z4121 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5563 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2475,(R Z6444 u118 118),Z2475,Z2475⟩,⟨(R u63 Z3233 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,(R Z5791 u38 38),Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R Z6629 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,Z7376,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z793 79),Z4899,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2037,Z5918,Z2037,Z2037⟩,⟨(R u127 Z2852 127),(R (R Z6920 u28 28) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,(R Z7643 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7848 u118 118),(R u65 Z127 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,(R Z6210 u82 82),Z2321,Z2321⟩,⟨Z3110,Z7128,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4239 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5680 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2518 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5808 u38 38),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2671,Z6656,Z2671,Z2671⟩,⟨Z3455,(R Z7422 u85 85),Z3455,Z3455⟩⟩,⟨⟨Z917,(R (R Z5150 u42 42) u106 106),Z917,Z917⟩,⟨(R Z2104 u42 42),(R Z6063 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),(R (R Z6978 u28 28) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3647,(R (R Z7668 u28 28) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5464 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2358,Z6255,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z7160,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4502,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1783,(R (R Z5735 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2539 113),(R Z6563 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4852 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,Z5835,Z1913,Z1913⟩,⟨(R u49 Z2705 49),(R Z6696 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R Z7465 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z986 4),Z5183,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2192,(R Z6088 u70 70),Z2192,Z2192⟩,⟨Z2972,(R Z7026 u70 70),Z2972,Z2972⟩,⟨Z3692,Z7738,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,Z7788,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,(R Z6144 u104 104),Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z7061 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3979,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5542 u38 38) u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2401,(R Z6347 u85 85),Z2401,Z2401⟩,⟨(R Z3199 u30 30),(R (R Z7193 u82 82) u85 85),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R (R Z4621 u42 42) u106 106),(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨Z1820,(R (R Z5772 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2597 49),(R Z6602 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7330 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4881,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2003,Z5858,Z2003,Z2003⟩,⟨(R u63 Z2815 63),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7598 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R Z7827 u104 104),(R u1 Z45 1)⟩,⟨Z1287,(R (R Z5277 u38 38) u84 84),Z1287,Z1287⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6188 u28 28) u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),Z7102,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u4 Z354 4),Z4174,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2492,(R Z6456 u28 28),Z2492,Z2492⟩,⟨(R u63 Z3239 63),(R (R Z7230 u28 28) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4751 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u4 Z1836 4),(R (R (R Z5796 u38 38) u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2652,(R Z6636 u104 104),Z2652,Z2652⟩,⟨Z3399,(R Z7380 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5064 u38 38) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2047,Z5938,Z2047,Z2047⟩,⟨Z2865,(R (R (R Z6934 u28 28) u70 70) u85 85),Z2865,Z2865⟩,⟨Z3618,(R (R Z7650 u28 28) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3829,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1371,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1371,Z1371⟩,⟨Z2329,(R Z6218 u82 82),Z2329,Z2329⟩,⟨Z3114,(R Z7138 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z446 65),Z4331,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1750,(R Z5708 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2525 113),Z6535,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z7259 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4803,Z704,Z704⟩,⟨(R Z1892 u38 38),(R Z5814 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2681,(R Z6668 u118 118),Z2681,Z2681⟩,⟨Z3463,(R (R Z7429 u28 28) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z943,(R Z5159 u38 38),Z943,Z943⟩,⟨Z2109,(R Z6068 u70 70),Z2109,Z2109⟩,⟨Z2935,(R (R Z6994 u70 70) u104 104),Z2935,Z2935⟩,⟨Z3663,(R (R Z7672 u28 28) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3866,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5481 u42 42) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2372 u38 38),(R Z6268 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4538,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨(R u49 Z2543 49),Z6570,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R Z7284 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4861 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1922,(R (R Z5841 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u49 Z2717 49),Z6707,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3519,(R (R Z7471 u85 85) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z1129,(R Z5214 u84 84),Z1129,Z1129⟩,⟨Z2204,(R (R Z6095 u70 70) u118 118),Z2204,Z2204⟩,⟨(R Z2988 u42 42),(R (R Z7034 u70 70) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3699,(R Z7750 u104 104),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7766 u118 118),(R u1 Z8 1)⟩,⟨(R u88 Z1161 88),(R (R Z5224 u84 84) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,(R Z6104 u82 82),Z2217,Z2217⟩,⟨Z3002,(R Z7043 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u94 Z1480 94),(R (R Z5492 u42 42) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2382,(R Z6288 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3162 127),(R Z7179 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4563 u42 42) u106 106),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1799,(R Z5757 u38 38),Z1799,Z1799⟩,⟨(R u49 Z2548 49),Z6579,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R Z7291 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5846 u42 42) u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2755,(R (R Z6886 u70 70) u85 85),Z2755,Z2755⟩,⟨Z3539,(R Z7487 u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7802 u104 104),(R u65 Z34 65)⟩,⟨Z1242,(R Z5260 u84 84),Z1242,Z1242⟩,⟨(R u12 Z2252 12),(R Z6162 u118 118),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3051 127),(R Z7069 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5548 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),(R (R Z7201 u82 82) u85 85),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R (R Z4658 u42 42) u106 106),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R u4 Z1825 4),Z5779,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2621 113),Z6616,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z7340 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z4887 u42 42) u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2024 u104 104),Z5872,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,(R Z7614 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3797,(R (R Z7832 u104 104) u118 118),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5282 u38 38) u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2295,(R Z6200 u82 82),Z2295,Z2295⟩,⟨Z3100,(R Z7109 u28 28),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4214 u84 84),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5610 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2504 u104 104),(R Z6472 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3250 127),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R (R Z4770 u84 84) u90 90),Z669,Z669⟩,⟨Z1852,(R (R (R Z5801 u38 38) u42 42) u106 106),Z1852,Z1852⟩,⟨Z2664,(R Z6644 u104 104),Z2664,Z2664⟩,⟨Z3432,Z7392,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5095 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2052 u38 38),(R (R Z6034 u70 70) u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z6964 u70 70) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3635,(R (R Z7658 u28 28) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z3842,(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,⟨Z1388,(R Z5307 u84 84),Z1388,Z1388⟩,⟨Z2343,(R (R Z6227 u82 82) u118 118),Z2343,Z2343⟩,⟨Z3119,(R Z7150 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z455,(R Z4390 u90 90),Z455,Z455⟩,⟨(R Z1760 u106 106),(R (R (R Z5718 u38 38) u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2531 113),(R Z6544 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7264 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4818 u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1900,(R (R Z5821 u42 42) u106 106),Z1900,Z1900⟩,⟨Z2694,Z6680,Z2694,Z2694⟩,⟨Z3489,(R Z7445 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5172 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),(R (R Z6075 u70 70) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7017 u70 70) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3680,(R (R Z7683 u28 28) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7776 u104 104),(R u1 Z18 1)⟩,⟨(R Z1181 u85 85),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2229,(R Z6121 u28 28),Z2229,Z2229⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7050 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3881,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5515 u90 90),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2390,(R (R Z6304 u28 28) u85 85),Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R Z7184 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4593 u38 38) u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1812,Z5763,Z1812,Z1812⟩,⟨(R u113 Z2569 113),Z6587,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z7299 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4873 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R (R Z5850 u42 42) u106 106),Z1977,Z1977⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6892 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3553,(R Z7573 u28 28),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3761,(R Z7819 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1273,(R Z5265 u84 84),Z1273,Z1273⟩,⟨(R u12 Z2262 12),Z6168,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3062 127),(R Z7079 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1606,(R (R Z5555 u38 38) u90 90),Z1606,Z1606⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨(R u94 Z3222 94),(R (R Z7220 u82 82) u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4663 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1829,Z5784,Z1829,Z1829⟩,⟨(R u113 Z2632 113),(R Z6624 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z7355 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),Z4894,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z5890,Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,Z7626,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R Z7842 u118 118),(R u1 Z103 1)⟩,⟨Z1341,(R Z5287 u84 84),Z1341,Z1341⟩,⟨Z2304,(R (R Z6206 u82 82) u104 104),Z2304,Z2304⟩,⟨Z3107,(R Z7115 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z421 1),(R Z4235 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5634 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6480 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7252 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z686,(R Z4774 u84 84),Z686,Z686⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5805 u38 38),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2668,(R (R Z6648 u104 104) u118 118),Z2668,Z2668⟩,⟨Z3451,(R (R Z7411 u28 28) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R Z887 u22 22),Z5144,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,(R Z6051 u70 70),Z2095,Z2095⟩,⟨Z2912,(R (R Z6974 u28 28) u70 70),Z2912,Z2912⟩,⟨Z3642,(R (R Z7665 u28 28) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3854,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1393,(R (R Z5436 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨Z3123,(R Z7155 u104 104),Z3123,Z3123⟩⟩,⟨⟨Z465,(R Z4410 u90 90),Z465,Z465⟩,⟨Z1765,(R (R Z5732 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z6552,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4831 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1907,Z5828,Z1907,Z1907⟩,⟨(R Z2698 u84 84),Z6688,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3496,(R (R Z7454 u85 85) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5176 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2135,(R Z6083 u70 70),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z7021 u70 70) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3689,(R (R Z7687 u28 28) u118 118),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R (R Z7780 u104 104) u118 118),(R u65 Z22 65)⟩,⟨(R u88 Z1218 88),(R (R Z5234 u84 84) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2237,Z6140,Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z7055,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5533 u38 38) u90 90),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2397 u106 106),(R Z6336 u85 85),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3183,(R (R Z7189 u82 82) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z555 79),(R Z4606 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,(R (R Z5769 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3322,(R Z7320 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),Z4878,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1998,Z5854,Z1998,Z1998⟩,⟨Z2806,(R (R Z6899 u70 70) u118 118),Z2806,Z2806⟩,⟨Z3563,(R Z7577 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7824 u104 104),(R u1 Z42 1)⟩,⟨(R Z1283 u90 90),(R Z5271 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2276,(R Z6182 u82 82),Z2276,Z2276⟩,⟨Z3082,Z7097,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),(R Z4123 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2477,Z6448,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R Z7226 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u4 Z1833 4),(R Z5792 u38 38),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2636 113),(R Z6631 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z7377 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z794 79),(R Z5058 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2038,Z5922,Z2038,Z2038⟩,⟨Z2855,(R (R Z6925 u70 70) u104 104),Z2855,Z2855⟩,⟨Z3615,(R (R Z7645 u28 28) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z7852 u118 118),(R u65 Z128 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2326,(R Z6212 u82 82),Z2326,Z2326⟩,⟨Z3111,(R Z7130 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z437 65),(R Z4242 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1735 u38 38),(R (R Z5689 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2520 49),(R Z6489 u28 28),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3258 127),(R Z7256 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4780 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1871,(R Z5809 u38 38),Z1871,Z1871⟩,⟨Z2673,Z6660,Z2673,Z2673⟩,⟨Z3456,(R (R Z7424 u28 28) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z922,Z5152,Z922,Z922⟩,⟨(R Z2105 u42 42),(R Z6064 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2926 49),(R (R Z6979 u28 28) u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3649,(R (R Z7669 u28 28) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5466 u42 42) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R Z7161 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4518 u38 38),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1786,(R (R Z5736 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2540 113),(R Z6564 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4855,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,(R (R Z5838 u42 42) u106 106),Z1918,Z1918⟩,⟨(R u49 Z2706 49),Z6699,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z7467 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z5208 u84 84) u90 90),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2193,(R Z6091 u70 70),Z2193,Z2193⟩,⟨Z2978,(R Z7027 u70 70),Z2978,Z2978⟩,⟨Z3694,Z7740,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7794 u118 118),(R u65 Z27 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5254 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨(R u63 Z3037 63),Z7064,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3982 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5543 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6348 u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),(R (R Z7194 u82 82) u85 85),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u12 (R u4 Z574 4) 12),(R (R Z4622 u42 42) u106 106),(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨Z1821,(R (R Z5773 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2598 49),(R Z6603 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7331,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4883 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z5863,Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R (R Z6904 u70 70) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3574,Z7604,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R (R Z7828 u104 104) u118 118),(R u65 Z70 65)⟩,⟨Z1296,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1296,Z1296⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6195 u82 82),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3095 u28 28),Z7104,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u4 Z364 4),Z4178,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨(R u88 Z1649 88),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2493,(R Z6460 u28 28),Z2493,Z2493⟩,⟨(R u63 Z3242 63),(R (R (R Z7231 u28 28) u82 82) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4754 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u4 Z1837 4),(R (R (R Z5797 u38 38) u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2653,(R Z6638 u104 104),Z2653,Z2653⟩,⟨Z3412,(R (R Z7381 u104 104) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5065 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2048,Z5943,Z2048,Z2048⟩,⟨Z2870,(R (R Z6938 u70 70) u85 85),Z2870,Z2870⟩,⟨Z3619,(R Z7651 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z3830,(R u12 (R u4 Z146 4) 12),(R u12 (R u4 Z146 4) 12)⟩,⟨Z1375,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1375,Z1375⟩,⟨Z2330,(R Z6219 u82 82),Z2330,Z2330⟩,⟨Z3115,Z7142,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4342 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1751,(R (R Z5710 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2526 113),Z6536,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z7260 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4806 u42 42) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1893 u38 38),(R (R Z5817 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2684,Z6671,Z2684,Z2684⟩,⟨Z3464,(R (R Z7430 u28 28) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z960,(R (R Z5165 u42 42) u106 106),Z960,Z960⟩,⟨Z2121,(R Z6070 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z7002 u70 70) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,(R Z7679 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,(R (R Z5488 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R Z2373 u38 38) u42 42),Z6272,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),(R Z7172 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4542,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1791,(R Z5753 u38 38),Z1791,Z1791⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4863,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z5842 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z6711 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z1142,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1142,Z1142⟩,⟨Z2210,(R (R Z6096 u70 70) u118 118),Z2210,Z2210⟩,⟨(R Z2989 u42 42),(R Z7035 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3701,(R Z7751 u104 104),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7767,(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),(R (R Z5225 u84 84) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,Z6108,Z2218,Z2218⟩,⟨(R Z3012 u106 106),(R Z7044 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,⟨(R u94 Z1483 94),(R (R Z5493 u42 42) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2383,Z6291,Z2383,Z2383⟩,⟨(R u127 Z3163 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4574,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1800,(R Z5758 u38 38),Z1800,Z1800⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4870 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5847 u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2764,(R Z6888 u70 70),Z2764,Z2764⟩,⟨Z3540,(R Z7568 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7808,Z35⟩,⟨Z1259,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2259,(R Z6163 u118 118),Z2259,Z2259⟩,⟨(R u127 Z3056 127),(R (R Z7070 u28 28) u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4022 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5550 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R (R Z7215 u28 28) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z618,(R (R Z4659 u42 42) u106 106),Z618,Z618⟩,⟨Z1826,Z5780,Z1826,Z1826⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R (R Z7341 u28 28) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z4888 u42 42) u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2025 u104 104),Z5882,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6911 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3589,(R Z7615 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R Z7838 u118 118),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5283 u38 38) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2300,(R Z6203 u82 82),Z2300,Z2300⟩,⟨Z3101,(R (R Z7111 u28 28) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z408 1),(R Z4222 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5618 u38 38) u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u104 104),(R Z6474 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z7237 u28 28) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4771 u84 84),Z671,Z671⟩,⟨Z1858,(R Z5802 u38 38),Z1858,Z1858⟩,⟨Z2665,(R (R Z6645 u104 104) u118 118),Z2665,Z2665⟩,⟨Z3434,(R Z7395 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z878,(R Z5105 u90 90),Z878,Z878⟩,⟨(R Z2054 u38 38),(R (R Z6035 u70 70) u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6970 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3637,(R Z7659 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3847,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1389,(R Z5308 u84 84),Z1389,Z1389⟩,⟨Z2344,(R (R Z6228 u82 82) u118 118),Z2344,Z2344⟩,⟨Z3120,(R Z7152 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z459,(R (R (R Z4395 u42 42) u90 90) u106 106),Z459,Z459⟩,⟨Z1761,(R Z5719 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4819 u42 42) u90 90) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1901,(R (R Z5822 u42 42) u106 106),Z1901,Z1901⟩,⟨(R Z2695 u84 84),(R Z6683 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3491,(R (R Z7446 u85 85) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5173 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),(R (R Z6076 u70 70) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z7018 u70 70) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3684,(R Z7684 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R Z7777 u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5229 u84 84) u90 90),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2230,(R Z6124 u28 28),Z2230,Z2230⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7051 u82 82) u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3882,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5522 u90 90),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2394,(R Z6311 u85 85),Z2394,Z2394⟩,⟨Z3175,(R Z7185 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4594 u38 38) u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,⟨(R u113 Z2570 113),Z6588,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R (R Z7300 u85 85) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),(R Z4874 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,(R (R Z5851 u42 42) u106 106),Z1978,Z1978⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6894 u70 70) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3559,(R Z7574 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R Z7820 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1274,(R (R Z5268 u38 38) u84 84),Z1274,Z1274⟩,⟨(R Z2263 u42 42),(R Z6172 u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z5559 u42 42) u90 90) u106 106),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2465,Z6439,Z2465,Z2465⟩,⟨(R Z3224 u118 118),(R Z7222 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4666 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1830,(R (R (R Z5789 u38 38) u42 42) u106 106),Z1830,Z1830⟩,⟨(R u113 Z2633 113),Z6627,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,Z7361,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z786 79),Z4895,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2035,(R Z5906 u28 28),Z2035,Z2035⟩,⟨(R u127 Z2849 127),(R (R Z6916 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,Z7631,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7843,(R u1 Z104 1)⟩,⟨Z1355,(R Z5288 u84 84),Z1355,Z1355⟩,⟨Z2318,(R (R Z6207 u82 82) u104 104),Z2318,Z2318⟩,⟨Z3108,(R (R Z7116 u28 28) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z424 1),(R Z4237 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,(R (R Z5635 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2514 49),(R Z6483 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7253 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R (R Z4775 u38 38) u84 84),Z689,Z689⟩,⟨(R Z1868 u68 68),(R Z5806 u38 38),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2669,(R Z6651 u104 104),Z2669,Z2669⟩,⟨Z3452,(R Z7415 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z888,(R Z5148 u38 38),Z888,Z888⟩,⟨Z2096,(R Z6052 u70 70),Z2096,Z2096⟩,⟨(R u49 Z2914 49),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3644,(R Z7666 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3858,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z1427,Z5454,Z1427,Z1427⟩,⟨Z2351,(R Z6246 u28 28),Z2351,Z2351⟩,⟨Z3124,(R (R Z7156 u104 104) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4442 u42 42) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1770,(R (R Z5733 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2537 113),Z6556,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4842 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z5829,Z1911,Z1911⟩,⟨(R Z2699 u84 84),Z6691,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3498,(R (R Z7461 u85 85) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z974,(R (R Z5177 u42 42) u106 106),Z974,Z974⟩,⟨Z2189,(R Z6084 u70 70),Z2189,Z2189⟩,⟨Z2961,(R Z7024 u70 70),Z2961,Z2961⟩,⟨Z3690,(R Z7734 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7781 u104 104),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2238,(R Z6142 u104 104),Z2238,Z2238⟩,⟨(R u63 Z3024 63),(R Z7056 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3919 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2399 u106 106),(R Z6339 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3188,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),(R Z4608 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,(R (R Z5770 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2595 49),Z6599,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z7325 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z5855,Z2001,Z2001⟩,⟨(R u63 Z2811 63),(R Z6900 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3566,(R Z7590 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z7825 u104 104) u118 118),(R u1 Z43 1)⟩,⟨(R Z1285 u90 90),(R Z5273 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2285,(R Z6184 u82 82),Z2285,Z2285⟩,⟨Z3085,Z7098,Z3085,Z3085⟩⟩,⟨⟨Z349,Z4158,Z349,Z349⟩,⟨(R u94 Z1645 94),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2478,(R Z6454 u28 28),Z2478,Z2478⟩,⟨(R u63 Z3237 63),(R (R Z7228 u28 28) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4710,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u4 Z1834 4),(R Z5793 u38 38),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,(R Z6632 u104 104),Z2645,Z2645⟩,⟨Z3395,(R Z7378 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z810 u76 76),(R Z5062 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2039,Z5930,Z2039,Z2039⟩,⟨Z2859,(R Z6929 u70 70),Z2859,Z2859⟩,⟨Z3616,(R Z7647 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2327,(R Z6215 u82 82),Z2327,Z2327⟩,⟨Z3112,Z7134,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z440 65),(R Z4249 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1736 u42 42),(R (R Z5690 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2521 49),(R Z6491 u28 28),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R Z7257 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4781 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1885,(R Z5811 u38 38),Z1885,Z1885⟩,⟨Z2678,Z6663,Z2678,Z2678⟩,⟨Z3458,(R (R Z7426 u28 28) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z940,Z5153,Z940,Z940⟩,⟨(R Z2107 u42 42),(R Z6066 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2929 49),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3651,(R (R Z7670 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3863,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5469,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6260,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3137 63),Z7166,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4522,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1787,(R (R Z5737 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2541,Z6567,Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R Z7280 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4859 u38 38),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1919,(R (R Z5839 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R (R Z7469 u85 85) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5211 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2197,(R Z6092 u70 70),Z2197,Z2197⟩,⟨(R Z2986 u42 42),(R (R Z7029 u70 70) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3696,(R Z7748 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7797 u104 104),(R u65 Z28 65)⟩,⟨Z1235,(R Z5257 u84 84),Z1235,Z1235⟩,⟨(R u12 Z2249 12),Z6152,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3045 127),Z7065,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3994 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6404 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),(R (R (R Z7195 u82 82) u85 85) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u12 (R u4 Z576 4) 12),Z4634,(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨(R u4 Z1822 4),Z5774,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2608 49),Z6608,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,(R Z7333 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4884 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z5864,Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3575,(R Z7605 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3793,(R Z7829 u104 104),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1297,(R (R Z5279 u38 38) u84 84),Z1297,Z1297⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6196 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R Z7105 u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u4 Z366 4),(R Z4201 u84 84),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2501 u104 104),(R Z6464 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3247 63),(R (R Z7233 u28 28) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u4 Z1838 4),(R (R (R Z5798 u38 38) u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2655,(R Z6639 u104 104),Z2655,Z2655⟩,⟨Z3417,(R Z7382 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2049,Z5951,Z2049,Z2049⟩,⟨Z2871,(R (R (R Z6939 u70 70) u85 85) u104 104),Z2871,Z2871⟩,⟨Z3620,(R (R Z7653 u28 28) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3831,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1376,(R Z5298 u84 84),Z1376,Z1376⟩,⟨Z2338,(R Z6220 u82 82),Z2338,Z2338⟩,⟨Z3116,(R Z7143 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),(R Z4370 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1754,Z5712,Z1754,Z1754⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7261 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z709 94),(R Z4815 u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1894 u38 38),(R (R Z5818 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2685,Z6672,Z2685,Z2685⟩,⟨Z3465,(R (R Z7431 u28 28) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z961,Z5166,Z961,Z961⟩,⟨Z2122,(R Z6072 u70 70),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z7006 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3666,(R (R Z7680 u28 28) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1470 u30 30),(R (R Z5489 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2376,Z6276,Z2376,Z2376⟩,⟨(R u127 Z3152 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4554 u38 38),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1796,(R (R (R Z5754 u38 38) u42 42) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R Z7286 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4864,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1955,(R (R Z5843 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u113 Z2738 113),(R Z6712 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R (R Z7473 u85 85) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z1151 u24 24),(R Z5217 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2211,(R Z6099 u70 70),Z2211,Z2211⟩,⟨(R Z2990 u42 42),(R Z7037 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3703,(R (R Z7752 u104 104) u118 118),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32769 ok32769)
