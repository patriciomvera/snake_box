import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s20086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85768349745180) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1062972119015325738) (lf 1351717) (lf 1351717)) (node (lf 9076798001593970114710) (lf 9002902914162754109482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056879)) (node (node (lf 5033271307) (lf 117653516222504) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 8707601867903835865096) (lf 16107552912) (lf 16107552912)) (lf 7047258149) (lf 3211559)) (node (node (lf 5570207763) (lf 117653516058676) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 8560054939110678544396) (lf 136351858475160) (lf 136351858475160)) (lf 110016824868412175078228012) (lf 3539313)) (node (node (lf 7969822190145161576584) (lf 860288693024784392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 129206509461643) (lf 9003074038853966594068) (lf 129206509461643) (lf 129206509461643)) (lf 138555110105330) (lf 1116971880478474256))) (node (node (node (lf 729663413244969092) (lf 1116978477548601372) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 1004418178912763974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126021967331803290) (lf 8707908135768241799218) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1958079)) (node (node (lf 80999653353768227677749252) (lf 4295393324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 7453313342881852227592) (lf 29140480991253) (lf 29140480991253)) (lf 7986815079) (lf 3375425)) (node (node (lf 46732801155093) (lf 119853210615860) (lf 46732801155093) (lf 46732801155093)) (node (lf 1523868) (lf 9002956940865608237068) (lf 1523868) (lf 1523868)) (lf 16040943791) (lf 89619861667856)) (node (node (lf 10537361557) (lf 1062972117002059788) (lf 10537361557) (lf 10537361557)) (node (lf 1679501) (lf 7305712384087305895972) (lf 1679501) (lf 1679501)) (lf 2039929) (lf 83566373699608))) (node (node (node (lf 1220741) (lf 136347495268392) (lf 1220741) (lf 1220741)) (node (lf 57727112224777) (lf 134155385634932) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389402653) (lf 9003074058645175894072) (lf 8389402653) (lf 8389402653)) (lf 3195139)) (node (node (lf 918820095555379332) (lf 131948912050220) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669479) (lf 1098997065461956616) (lf 135802102669479) (lf 135802102669479)) (lf 7047274537) (lf 3457359)) (node (node (lf 10268893331) (lf 136347495596096) (lf 10268893331) (lf 10268893331)) (node (lf 1441222253865320480) (lf 9002749779680795328532) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16175177961) (lf 10939269172)) (node (node (lf 1826977) (lf 1004396186398179364) (lf 1826977) (lf 1826977)) (node (lf 131955221430416) (lf 8707755005684329529380) (lf 131955221430416) (lf 131955221430416)) (lf 136905641107641) (lf 83569326522392))) (node (node (node (lf 1122313) (lf 1116992771199516712) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 6272559592575707807752) (lf 59926403964941) (lf 59926403964941)) (node (lf 942183) (lf 1099008065946943596) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 1187857) (lf 117654187327532) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 6272631652368769122316) (lf 31339772715033) (lf 31339772715033)) (lf 16040960235) (lf 3473761)) (node (node (lf 101715094462601) (lf 117654187327572) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821735768159698950) (lf 972878684514353172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315731) (lf 684626311150501904)) (node (node (lf 4362346521) (lf 1004400584578973734) (lf 4362346521) (lf 4362346521)) (node (lf 5704933397) (lf 9002812839971183280166) (lf 5704933397) (lf 5704933397)) (lf 16980598971) (lf 1116976278525181976)))) (node (node (node (node (lf 286739) (lf 85767544537116) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608610) (lf 118760075051058) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 136354006220952) (lf 8707908131370195288106) (lf 136354006220952) (lf 136354006220952)) (lf 2105591)) (node (node (lf 11476770955) (lf 138546787287080) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 8560036922513145774088) (lf 32439284441139) (lf 32439284441139)) (lf 15906709733) (lf 3326251)) (node (node (lf 12013707411) (lf 138546787123252) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 7748461250260765179916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 139104127590605) (lf 3342709)) (node (node (lf 10537361555) (lf 1004392886252634124) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173263995018) (lf 972868789983297572) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2023543) (lf 79171280011280))) (node (node (node (lf 2483101701) (lf 981870487116922908) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 122610043666506) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8389402715) (lf 8707755016679445807160) (lf 8389402715) (lf 8389402715)) (lf 8658067553)) (node (node (lf 81000834017453136196747268) (lf 6442876972) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 8707691939896383438856) (lf 64325255864357) (lf 64325255864357)) (lf 16040927463) (lf 3506497)) (node (node (lf 83418980840616371454885892) (lf 1117024657037197364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16912957596) (lf 9003056020057410568204) (lf 16912957596) (lf 16912957596)) (lf 8855513644349823500462) (lf 89620398735384)) (node (node (lf 10805813389) (lf 1004393986301149204) (lf 10805813389) (lf 10805813389)) (node (lf 12322920488879339913230) (lf 8707664933691781955620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13872528070710259417144) (lf 927825091356852248))) (node (node (node (lf 4764803079) (lf 4295393320) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 6051162634893771505672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12839492371139302883356) (lf 8560235117180634153034) (lf 12839492371139302883356) (lf 12839492371139302883356)) (lf 3293443)) (node (node (lf 5301723143) (lf 981896874993221676) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 6051198665889813790732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136905372803303) (lf 3277139)) (node (node (lf 12282159251) (lf 927853679867445324) (lf 12282159251) (lf 12282159251)) (node (lf 15369609349) (lf 6567806583544469602324) (lf 15369609349) (lf 15369609349)) (lf 1974505) (lf 113260637044800)) (node (node (lf 1826971) (lf 1004411579561197604) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 8560199067492894195748) (lf 50033618231379) (lf 50033618231379)) (lf 136904835801273) (lf 918817891967991832))) (node (node (node (lf 2751602697) (lf 6442975272) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 7453151213295266594824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892581) (lf 3490073)) (node (node (lf 1224996691971784712) (lf 138546787385388) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 7748371178268217606156) (lf 35737953542169) (lf 35737953542169)) (lf 16040943819) (lf 3162467)) (node (node (lf 119307817394325) (lf 136347495694420) (lf 119307817394325) (lf 119307817394325)) (node (lf 126457663250566) (lf 8707754996888236507156) (lf 126457663250566) (lf 126457663250566)) (lf 2007157) (lf 9297843639466133225488)) (node (node (lf 6510092321) (lf 1004413778718703654) (lf 6510092321) (lf 6510092321)) (node (lf 12618104422856248672278) (lf 9002839861568947552294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099) (lf 927825092565123096)))) (node (node (node (node (lf 1204357) (lf 85768349941788) (lf 1204357) (lf 1204357)) (node (lf 11074289796) (lf 1099000916571226162) (lf 11074289796) (lf 11074289796)) (node (lf 1794139) (lf 8707691962986127622194) (lf 1794139) (lf 1794139)) (lf 2056439)) (node (node (lf 13624369291) (lf 136347495694376) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 972870987127537672) (lf 837769598262853778) (lf 837769598262853778)) (lf 16443613413) (lf 3326259)) (node (node (lf 12013756563) (lf 1117004865827602484) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 9002839847275296391180) (lf 12550758555) (lf 12550758555)) (lf 1957999) (lf 3449251)) (node (node (lf 12550627475) (lf 1004400582834143244) (lf 12550627475) (lf 12550627475)) (node (lf 5167996941) (lf 6567806592340562624548) (lf 5167996941) (lf 5167996941)) (lf 16712130803) (lf 918813493921579024))) (node (node (node (lf 9463472261) (lf 100059182366760) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1044957723190165586) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107602973) (lf 9002920936257845018680) (lf 6107602973) (lf 6107602973)) (lf 8657969249)) (node (node (lf 86321394720901) (lf 1116992771199516716) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796951) (lf 972888579313844232) (lf 31339772796951) (lf 31339772796951)) (lf 16040911047) (lf 3457353)) (node (node (lf 702645114753925252) (lf 918836585008037946) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516151) (lf 6567779561946705330196) (lf 516151) (lf 516151)) (lf 1657395039200723052) (lf 10939531304)) (node (node (lf 270351) (lf 118760074805268) (lf 270351) (lf 270351)) (node (lf 13893165199) (lf 7748461263454904713252) (lf 13893165199) (lf 13893165199)) (lf 136905775456473) (lf 83569326489624))) (node (node (node (lf 11208302727) (lf 119852807651368) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 7453115184498247565320) (lf 129204361715851) (lf 129204361715851)) (node (lf 778327) (lf 8707908148962381332554) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 11745239183) (lf 113255335444524) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 7305577262904345001996) (lf 1515577) (lf 1515577)) (lf 131957033582820) (lf 3424599)) (node (node (lf 14429905047) (lf 8043744298613848326220) (lf 14429905047) (lf 14429905047)) (node (lf 1867908) (lf 6789203541226405904404) (lf 1867908) (lf 1867908)) (lf 7852679219) (lf 136350381572160)) (node (node (lf 1564815) (lf 122610043355172) (lf 1564815) (lf 1564815)) (node (lf 102158438002440724053245970) (lf 9002956954059747770404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9187586568371679461560) (lf 1134990677303001112))) (node (node (node (lf 684626317392527492) (lf 112155823800360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 6125057697579801018376) (lf 11745419407) (lf 11745419407)) (lf 1925351) (lf 3490079)) (node (node (lf 88520417976457) (lf 95663954493486) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279119897) (lf 9002749775282748817420) (lf 66524279119897) (lf 66524279119897)) (lf 15772246187) (lf 3342691)) (node (node (lf 101715631349897) (lf 1135026961187078234) (lf 101715631349897) (lf 101715631349897)) (node (lf 22012559368) (lf 9002920916466635718676) (lf 22012559368) (lf 22012559368)) (lf 112434676557187077582258228) (lf 702640713149677584)) (node (node (lf 303139) (lf 1044940128051331110) (lf 303139) (lf 303139)) (node (lf 119311441748119) (lf 8707908129171172032550) (lf 119311441748119) (lf 119311441748119)) (lf 14020102025499227619436) (lf 981868288093667352)))) (node (node (node (node (lf 1335431) (lf 8043699236229295472668) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 122610043519032) (lf 1368103) (lf 1368103)) (node (lf 138003407855771) (lf 9002920932959310135346) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 24740957921293) (lf 95661806960684) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 972875385174114312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443547813) (lf 3359035)) (node (node (lf 1220629) (lf 119852807913524) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 7748542315054057996300) (lf 138001260109979) (lf 138001260109979)) (lf 16175194343) (lf 3391869)) (node (node (lf 1286173) (lf 1004418175020449804) (lf 1286173) (lf 1286173)) (node (lf 13758980237) (lf 972870989006585892) (lf 13758980237) (lf 13758980237)) (lf 16577880279) (lf 702645109048705048))) (node (node (node (lf 10000375941) (lf 5637505064) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 127558315868264) (lf 57728185999399) (lf 57728185999399)) (node (lf 8389402709) (lf 1062968271664152632) (lf 8389402709) (lf 8389402709)) (lf 17249050865)) (node (node (lf 7526974222789667537028) (lf 5637668908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 8707809033486695284744) (lf 101717107957927) (lf 101717107957927)) (lf 15503777959) (lf 3260747)) (node (node (lf 85772108734596) (lf 1135019264605519936) (lf 85772108734596) (lf 85772108734596)) (node (lf 1564847) (lf 7748371182666264117268) (lf 1564847) (lf 1564847)) (lf 16175194349) (lf 10939531308)) (node (node (lf 1319067) (lf 1098983322371915796) (lf 1319067) (lf 1319067)) (node (lf 16174932113) (lf 9002839860469435924516) (lf 16174932113) (lf 16174932113)) (lf 141303956283609) (lf 83566373732376))) (node (node (node (lf 11208417415) (lf 138546787024936) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 8707493781512778776584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1827023) (lf 9003056058540317540434) (lf 1827023) (lf 1827023)) (lf 3440913)) (node (node (lf 11745222791) (lf 6443139116) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 8559955859918876213260) (lf 66524279136309) (lf 66524279136309)) (lf 1925227) (lf 3318163)) (node (node (lf 10330428900450345598984) (lf 1117004865827766348) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6912925767) (lf 8707664924895688933396) (lf 6912925767) (lf 6912925767)) (lf 16443662547) (lf 112156629106755)) (node (node (lf 2214830097) (lf 1099000915631702052) (lf 2214830097) (lf 2214830097)) (node (lf 133055269986450) (lf 8707908128071660404772) (lf 133055269986450) (lf 133055269986450)) (lf 8255135803) (lf 83568521379864))) (node (node (node (lf 83572548509830) (lf 1117004865827602472) (lf 83572548509830) (lf 83572548509830)) (node (lf 16174669969) (lf 7305649318299359805448) (lf 16174669969) (lf 16174669969)) (lf 1089999768121016482) (lf 3260709)) (node (node (lf 1187977) (lf 1116992771199516724) (lf 1187977) (lf 1187977)) (node (lf 66524279021593) (lf 9002758782482003574796) (lf 66524279021593) (lf 66524279021593)) (lf 62129722466349) (lf 3285391)) (node (node (lf 6789122479188201341064) (lf 860277697908342792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99740291233316286277107722) (lf 1062968269248233492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139104933028083) (lf 819734300642836496)) (node (node (lf 1351843) (lf 1099000915765919782) (lf 1351843) (lf 1351843)) (node (lf 135804116164759) (lf 972878685990748202) (lf 135804116164759) (lf 135804116164759)) (lf 17249050869) (lf 85764860084252))))) (node (node (node (node (node (lf 155653) (lf 1134992876326158364) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1004411580500721714) (lf 29140078370853) (lf 29140078370853)) (node (lf 136903762043033) (lf 8560235099588448108586) (lf 136903762043033) (lf 136903762043033)) (lf 1007727)) (node (node (lf 5033517067) (lf 119852807913512) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 9002749773083725561864) (lf 16107552912) (lf 16107552912)) (lf 7852630117) (lf 3326247)) (node (node (lf 5570453523) (lf 6442975284) (lf 5570453523) (lf 5570453523)) (node (lf 16644513944) (lf 9002776796880513089548) (lf 16644513944) (lf 16644513944)) (lf 139104396091627) (lf 3178869)) (node (node (lf 7969822190145161560200) (lf 1004411577682149384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1053962173398221003) (lf 6272640672762163413028) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136355885498596) (lf 79168327221264))) (node (node (node (lf 1089541) (lf 1134992876326518812) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 122610043633734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224371956382669815962) (lf 9003056040948131495986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1827007)) (node (node (lf 81000833945388945089052676) (lf 112155286732844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 7748461248061741924360) (lf 64324987412517) (lf 64324987412517)) (lf 7047274567) (lf 3408193)) (node (node (lf 83418980732527781374738436) (lf 131948912312372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2064570) (lf 1044953870201847820) (lf 2064570) (lf 2064570)) (lf 16040911055) (lf 89619861864464)) (node (node (lf 10537361549) (lf 1099000914021089292) (lf 10537361549) (lf 10537361549)) (node (lf 15906480269) (lf 7453286336677250744356) (lf 15906480269) (lf 15906480269)) (lf 70926621122665) (lf 819738698689347608))) (node (node (node (lf 1351813) (lf 95661001654312) (lf 1351813) (lf 1351813)) (node (lf 57728185999369) (lf 1062977070374420584) (lf 57728185999369) (lf 57728185999369)) (node (lf 8389304397) (lf 8560199086184591867974) (lf 8389304397) (lf 8389304397)) (lf 3252619)) (node (node (lf 3154255887) (lf 136347495432236) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669463) (lf 8707908112678497615880) (lf 135802102669463) (lf 135802102669463)) (lf 8121098345) (lf 3490127)) (node (node (lf 10268893319) (lf 119853210615872) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 6789149498030877360148) (lf 581699) (lf 581699)) (lf 1974509) (lf 5637570595)) (node (node (lf 1269911) (lf 1004400584444756004) (lf 1269911) (lf 1269911)) (node (lf 16107815056) (lf 9002902910864219226148) (lf 16107815056) (lf 16107815056)) (lf 141303956185305) (lf 1116976278525018136))) (node (node (node (lf 1677795335) (lf 112155286831144) (lf 1677795335) (lf 1677795335)) (node (lf 59926403915789) (lf 6567707497755597504520) (lf 59926403915789) (lf 59926403915789)) (node (lf 942187) (lf 9003074085033454960744) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 10035172900632860393480) (lf 119853210615852) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 6567779557548658819084) (lf 66524279136297) (lf 66524279136297)) (lf 16846266603) (lf 3490145)) (node (node (lf 119307280507017) (lf 119853210615892) (lf 119307280507017) (lf 119307280507017)) (node (lf 118211393151111) (lf 8560117993903508357140) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 684626311687372816)) (node (node (lf 6509830169) (lf 860288695038050342) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158293) (lf 972878685722312742) (lf 64327135158293) (lf 64327135158293)) (lf 16846315707) (lf 1134990677303099416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85768349843484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 122610043469874) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 136354006220952) (lf 9003056036550084984874) (lf 136354006220952) (lf 136354006220952)) (lf 2105583)) (node (node (lf 13624254603) (lf 117654187327528) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 8707610875103090622472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443580645) (lf 3391789)) (node (node (lf 14161191059) (lf 112155823800372) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 972878683977482252) (lf 12550824107) (lf 12550824107)) (lf 1135039063399416036) (lf 3252619)) (node (node (lf 10537361547) (lf 860278797688422412) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212746) (lf 8560036937906308562980) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8121147479) (lf 1116971880478507024))) (node (node (node (lf 1409392645) (lf 9298140883638609985564) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1044957722653294666) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510305309) (lf 9002902921859335503928) (lf 6510305309) (lf 6510305309)) (lf 8658067521)) (node (node (lf 81000834017453136398098436) (lf 100059853537324) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864341) (lf 9002839845076273135624) (lf 64325255864341) (lf 64325255864341)) (lf 16577798375) (lf 3522881)) (node (node (lf 83418980840616371656237060) (lf 918834384642506806) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2064540) (lf 9003074034455920082956) (lf 2064540) (lf 2064540)) (lf 1974385) (lf 89620398997528)) (node (node (lf 10537312397) (lf 1004411578487455764) (lf 10537312397) (lf 10537312397)) (node (lf 13893198023) (lf 9002812838871671652388) (lf 13893198023) (lf 13893198023)) (lf 136905775554793) (lf 83568521183256))) (node (node (node (lf 4765048839) (lf 112155286732840) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 6124949611188743929864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12839492374437837766684) (lf 8707809069770579001418) (lf 12839492374437837766684) (lf 12839492374437837766684)) (lf 3318163)) (node (node (lf 5301985295) (lf 112156629106732) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 6272559594774731063308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136905372803301) (lf 3293523)) (node (node (lf 14429642899) (lf 981896874993287244) (lf 14429642899) (lf 14429642899)) (node (lf 1867980) (lf 8560054943508725055508) (lf 1867980) (lf 1867980)) (lf 2105585) (lf 117658683621440)) (node (node (lf 1237135) (lf 1004413778584485924) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 9002920925262728740900) (lf 50033618214931) (lf 50033618214931)) (lf 9445854497302812360920) (lf 83569326587928))) (node (node (node (lf 2751668233) (lf 131948912050216) (lf 2751668233) (lf 2751668233)) (node (lf 11745452199) (lf 8559955857719852957704) (lf 11745452199) (lf 11745452199)) (lf 1925349) (lf 3490077)) (node (node (lf 1224996691971768328) (lf 819750793317351470) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023605) (lf 972867688861040652) (lf 66524816023605) (lf 66524816023605)) (lf 16040943787) (lf 3228003)) (node (node (lf 101715094446217) (lf 138546787385428) (lf 101715094446217) (lf 101715094446217)) (node (lf 126458200121478) (lf 9002902902068126203924) (lf 126458200121478) (lf 126458200121478)) (lf 66528305913909) (lf 702640709391581200)) (node (node (lf 10805813401) (lf 1004418176765280294) (lf 10805813401) (lf 10805813401)) (node (lf 12618104422856248573974) (lf 9002902911963730853926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9298289549712696230074) (lf 981868287690965016)))) (node (node (node (node (lf 1335429) (lf 7600977378459460927516) (lf 1335429) (lf 1335429)) (node (lf 15302172834) (lf 1004411580903374904) (lf 15302172834) (lf 15302172834)) (node (lf 6107586635) (lf 9002839868166017318962) (lf 6107586635) (lf 6107586635)) (lf 2056431)) (node (node (lf 13624500363) (lf 138546787385384) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 8707628889501600137224) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1941733) (lf 3359031)) (node (node (lf 14161240211) (lf 1135019264605519924) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 8560181039900245147660) (lf 16845856939) (lf 16845856939)) (lf 7584211023) (lf 3539321)) (node (node (lf 14698111123) (lf 1004403881369075724) (lf 14698111123) (lf 14698111123)) (node (lf 59928551710733) (lf 6789167521225479897124) (lf 59928551710733) (lf 59928551710733)) (lf 16712130791) (lf 79171280175120))) (node (node (node (lf 10000343173) (lf 4295327784) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1062972121699680338) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107537437) (lf 972892980581646392) (lf 6107537437) (lf 6107537437)) (lf 8657969217)) (node (node (lf 112710479126669) (lf 102260219002924) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508531) (lf 8560199052099731406856) (lf 65424767508531) (lf 65424767508531)) (lf 16040911015) (lf 3539273)) (node (node (lf 85772108734610) (lf 112155823800384) (lf 85772108734610) (lf 85772108734610)) (node (lf 516143) (lf 6789140490831622602772) (lf 516143) (lf 516143)) (lf 1657395039200723048) (lf 136350381572136)) (node (node (lf 221207) (lf 122610043224084) (lf 221207) (lf 221207)) (node (lf 8781650092016033906830) (lf 972878685588095012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775456441) (lf 1080947480969150488))) (node (node (node (lf 13355786375) (lf 6442876968) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 7748263089678137262088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 778319) (lf 9003056054142271029322) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 13892722831) (lf 113256140750892) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 7453151215494289850380) (lf 35737953558581) (lf 35737953558581)) (lf 136355080093924) (lf 3473751)) (node (node (lf 1253401) (lf 963882476886474828) (lf 1253401) (lf 1253401)) (node (lf 15302492292) (lf 7305712375291212873748) (lf 15302492292) (lf 15302492292)) (lf 7718199347) (lf 112155823800355)) (node (node (lf 1826959) (lf 1044940127917113380) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 1044953871812460580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445854497302006923448) (lf 819738699360550936))) (node (node (node (lf 684626317392527492) (lf 981896874993221672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 6272631650169745866760) (lf 16040452263) (lf 16040452263)) (lf 1990887) (lf 3178789)) (node (node (lf 9731940489) (lf 918829987938271278) (lf 9731940489) (lf 9731940489)) (node (lf 35737953443865) (lf 6272640659568023879692) (lf 35737953443865) (lf 35737953443865)) (lf 1941613) (lf 3178861)) (node (node (lf 119307817394313) (lf 1117024657037197408) (lf 119307817394313) (lf 119307817394313)) (node (lf 50033081294923) (lf 972892978165727252) (lf 50033081294923) (lf 50033081294923)) (lf 112434528969722038816768052) (lf 9150287701274697891856)) (node (node (lf 319523) (lf 1062954526560845862) (lf 319523) (lf 319523)) (node (lf 119311441649815) (lf 9003056034351061729318) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245805) (lf 1080947480969609240)))) (node (node (node (node (lf 1204363) (lf 918820092333621276) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1044940129259290680) (lf 30239724216359) (lf 30239724216359)) (node (lf 138003407790235) (lf 1044953872751984690) (lf 138003407790235) (lf 138003407790235)) (lf 2023647)) (node (node (lf 42333143965709) (lf 95663954444332) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 8707664918298619166728) (lf 31339638579237) (lf 31339638579237)) (lf 1876133) (lf 3391803)) (node (node (lf 29138736029715) (lf 6443139124) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260044443) (lf 8560199054298754662412) (lf 138001260044443) (lf 138001260044443)) (lf 16175194319) (lf 3416479)) (node (node (lf 1946329101) (lf 118760074739724) (lf 1946329101) (lf 1946329101)) (node (lf 15906480331) (lf 8560054952304818077732) (lf 15906480331) (lf 15906480331)) (lf 16577880247) (lf 702645110390882328))) (node (node (node (lf 11074117765) (lf 117653515894824) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 129756869156972) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510256157) (lf 1098997068683182136) (lf 6510256157) (lf 6510256157)) (lf 17249018097)) (node (node (lf 918813498284261508) (lf 117653516058668) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957911) (lf 9002956938666584981512) (lf 101717107957911) (lf 101717107957911)) (lf 9076870068535266164902) (lf 3293515)) (node (node (lf 3691192343) (lf 113255335444544) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047669792) (lf 972867689397911572) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16175194345) (lf 131952334995500)) (node (node (lf 1319063) (lf 1099000914557960212) (lf 1319063) (lf 1319063)) (node (lf 16174915729) (lf 7453376408669798318116) (lf 16174915729) (lf 16174915729)) (lf 141303956283577) (lf 819738698689380376))) (node (node (node (lf 13355901063) (lf 100059853537320) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 9002641686692668473352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1585337444088922144) (lf 9003074072938827055186) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457297)) (node (node (lf 13892706439) (lf 131948912214060) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 8707529812508821061644) (lf 35737953558569) (lf 35737953558569)) (lf 7315742795) (lf 3375457)) (node (node (lf 84122774184073) (lf 1135019264605683788) (lf 84122774184073) (lf 84122774184073)) (node (lf 5839052807) (lf 9002812830075578630164) (lf 5839052807) (lf 5839052807)) (lf 16443662515) (lf 113260637192270)) (node (node (lf 4362346525) (lf 860280998456541222) (lf 4362346525) (lf 4362346525)) (node (lf 133055538421906) (lf 9003056033251550101540) (lf 133055538421906) (lf 133055538421906)) (lf 16980599027) (lf 981868287690801176))) (node (node (node (lf 83572548509828) (lf 1135019264605519912) (lf 83572548509828) (lf 83572548509828)) (node (lf 1425552) (lf 7453223270889304653832) (lf 1425552) (lf 1425552)) (lf 1876069) (lf 3309861)) (node (node (lf 1319057) (lf 112155286831156) (lf 1319057) (lf 1319057)) (node (lf 136901614297241) (lf 6789167508031340363788) (lf 136901614297241) (lf 136901614297241)) (lf 68726792233005) (lf 3457393)) (node (node (lf 7969714099905612644488) (lf 1004392885984198664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99740291233317385788735498) (lf 1098997066267262996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104933028069) (lf 79169132494864)) (node (node (lf 1368227) (lf 1004411579963850794) (lf 1368227) (lf 1368227)) (node (lf 9076798002144061571270) (lf 8707691958588081111082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050861) (lf 819740897712603164))))) (node (node (node (node (node (lf 90119) (lf 85766202294300) (lf 90119) (lf 90119)) (node (lf 55528894308389) (lf 1004413779524010034) (lf 55528894308389) (lf 55528894308389)) (node (lf 16644776150) (lf 8707809052178392956970) (lf 16644776150) (lf 16644776150)) (lf 115457138689183988937637950)) (node (node (lf 9597722763) (lf 6443139112) (lf 9597722763) (lf 9597722763)) (node (lf 1966224) (lf 6789149491433807593480) (lf 1966224) (lf 1966224)) (lf 7315693605) (lf 3162411)) (node (node (lf 10134659219) (lf 131948912050228) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 6789203536828359393292) (lf 1531963) (lf 1531963)) (lf 139104396091621) (lf 3277173)) (node (node (lf 6107144219) (lf 122610043125768) (lf 6107144219) (lf 6107144219)) (node (lf 981897982156300426) (lf 6789149506826970382372) (lf 981897982156300426) (lf 981897982156300426)) (lf 138554908754148) (lf 79169132527632))) (node (node (node (lf 872488965) (lf 8043744272225569259548) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1099000917913403462) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510305365) (lf 9003074055346641010738) (lf 6510305365) (lf 6510305365)) (lf 9445859000902036996286)) (node (node (lf 81000834017446539126980612) (lf 5637570604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 972878683709046792) (lf 64324987412501) (lf 64324987412501)) (lf 7047274535) (lf 3440961)) (node (node (lf 83418980840616371656237074) (lf 136347495694388) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16912957596) (lf 1062968268711362572) (lf 16912957596) (lf 16912957596)) (lf 16040911023) (lf 89619862126608)) (node (node (lf 88521223348365) (lf 1004392886789505044) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695823) (lf 972875387053162532) (lf 1695823) (lf 1695823)) (lf 66528306077753) (lf 83567179005976))) (node (node (node (lf 1105927) (lf 95663149137960) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 1099005867393450088) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704884253) (lf 1098997069622706246) (lf 5704884253) (lf 5704884253)) (lf 3260675)) (node (node (lf 5301739535) (lf 138546787123244) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 9003056017858387312648) (lf 100617327796375) (lf 100617327796375)) (lf 7584161833) (lf 3162451)) (node (node (lf 12282175639) (lf 1117024657037197376) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 8560036929110215540756) (lf 614467) (lf 614467)) (lf 17248952553) (lf 100066497396790)) (node (node (lf 1269903) (lf 860288694903832612) (lf 1269903) (lf 1269903)) (node (lf 16107798672) (lf 7748542328248197529636) (lf 16107798672) (lf 16107798672)) (lf 141303956185273) (lf 819738698689445912))) (node (node (node (lf 22541666230281) (lf 113254932676648) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351139264859242508) (lf 6789068426640514777096) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 942115) (lf 3326229)) (node (node (lf 1224988445433233416) (lf 131948912312364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 6789140486433576091660) (lf 66524279136281) (lf 66524279136281)) (lf 15906726091) (lf 3514795)) (node (node (lf 119309428007063) (lf 1135026961187029076) (lf 119309428007063) (lf 119309428007063)) (node (lf 126458200178887) (lf 8707691946493453205524) (lf 126458200178887) (lf 126458200178887)) (lf 16309182643) (lf 684626312492679184)) (node (node (lf 4362346513) (lf 1004403883113906214) (lf 4362346513) (lf 4362346513)) (node (lf 7852433429) (lf 8560118003799113007142) (lf 7852433429) (lf 7852433429)) (lf 16846250203) (lf 918817893310365720)))) (node (node (node (node (lf 1106053) (lf 918820090991345692) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1044957721042681906) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 136354006220952) (lf 9003074050948594499626) (lf 136354006220952) (lf 136354006220952)) (lf 2105567)) (node (node (lf 11476787339) (lf 119853210615848) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 9002758780282980319240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1908965) (lf 3506479)) (node (node (lf 12013723795) (lf 981896874993221684) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 8560117989505461846028) (lf 12550824091) (lf 12550824091)) (lf 1080994218402152652) (lf 3375481)) (node (node (lf 12550643867) (lf 1004393985764278284) (lf 12550643867) (lf 12550643867)) (node (lf 1679437) (lf 8707610890496253411364) (lf 1679437) (lf 1679437)) (lf 8121147447) (lf 918813493921480720))) (node (node (node (lf 2483134469) (lf 1134992876326617116) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1062972121162809418) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603021) (lf 972888582535069752) (lf 6107603021) (lf 6107603021)) (lf 8658034785)) (node (node (lf 86321394720907) (lf 100061195714604) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 8707754990291166740488) (lf 64324987297813) (lf 64324987297813)) (lf 15638257863) (lf 3547567)) (node (node (lf 86321931657363) (lf 1116992771199598646) (lf 86321931657363) (lf 86321931657363)) (node (lf 532543) (lf 6125057704176870785044) (lf 532543) (lf 532543)) (lf 13577380161132323242088) (lf 100066497314856)) (node (node (lf 720662262378037388) (lf 1004413777510744084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040714443) (lf 7305739405685070168100) (lf 16040714443) (lf 16040714443)) (lf 136905775554777) (lf 963853888912687128))) (node (node (node (lf 9597689991) (lf 113254932578344) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 6272523563778688778248) (lf 102816082649227) (lf 102816082649227)) (node (lf 1826911) (lf 9002956974950468698186) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 9731956875) (lf 1117004865827602476) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 6567707499954620760076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1117024664621465828) (lf 3342675)) (node (node (lf 12282159239) (lf 112156629172300) (lf 12282159239) (lf 12282159239)) (node (lf 1671300) (lf 8707628896098669903892) (lf 1671300) (lf 1671300)) (lf 1990771) (lf 10939531328)) (node (node (lf 1564823) (lf 1004418176631062564) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222141603906) (lf 8560235096289913225252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9445854497302812360888) (lf 1080947480969248792))) (node (node (node (lf 84122371432583) (lf 136347495432232) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452175) (lf 8707529810309797806088) (lf 11745452175) (lf 11745452175)) (lf 1990885) (lf 3408159)) (node (node (lf 79724190736521) (lf 918829986595897390) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638497305) (lf 8560027917512914272268) (lf 31339638497305) (lf 31339638497305)) (lf 16846250187) (lf 3260771)) (node (node (lf 119307280490633) (lf 981902372954128470) (lf 119307280490633) (lf 119307280490633)) (node (lf 1035945575865442438) (lf 7748542319452104507412) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 68727329169461) (lf 702640710196887568)) (node (node (lf 10805813393) (lf 118760074952742) (lf 10805813393) (lf 10805813393)) (node (lf 119311441748167) (lf 9002920926362240368678) (lf 119311441748167) (lf 119311441748167)) (lf 2072701) (lf 83569326850072)))) (node (node (node (node (lf 1138823) (lf 918820091528314908) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 1004418177973239864) (lf 125355399856260) (lf 125355399856260)) (node (lf 138003407855819) (lf 972886383109128242) (lf 138003407855819) (lf 138003407855819)) (lf 2056415)) (node (node (lf 1155085) (lf 1135039055815114792) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 9002776794681489833992) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906676901) (lf 3424567)) (node (node (lf 14161436819) (lf 113256140750900) (lf 14161436819) (lf 14161436819)) (node (lf 16845856923) (lf 8707754992490189996044) (lf 16845856923) (lf 16845856923)) (lf 7449731119) (lf 3187075)) (node (node (lf 12550627467) (lf 1004411577950584844) (lf 12550627467) (lf 12550627467)) (node (lf 7315496973) (lf 7305676355290286866468) (lf 7315496973) (lf 7315496973)) (lf 16712130775) (lf 918813495263854608))) (node (node (node (lf 11074084997) (lf 112155286667304) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1099000918718709842) (lf 57727112241189) (lf 57727112241189)) (node (lf 8389353501) (lf 8707809059874974351416) (lf 8389353501) (lf 8389353501)) (lf 8657838145)) (node (node (lf 112710479093893) (lf 112155286831148) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 8707773004689676255240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781959) (lf 3162443)) (node (node (lf 83572884127876) (lf 112156629106752) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564859) (lf 7305649324896429572116) (lf 1564859) (lf 1564859)) (lf 1657395039200706664) (lf 4496719916)) (node (node (lf 188431) (lf 1044957719029415956) (lf 188431) (lf 188431)) (node (lf 16174932173) (lf 8560118002699601379364) (lf 16174932173) (lf 16174932173)) (lf 136905775325369) (lf 1116976278524985368))) (node (node (node (lf 11208351879) (lf 131948911951912) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 972854494452875272) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1827035) (lf 1098997070428012626) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 11745222795) (lf 117653516222508) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 7748299120674179547148) (lf 31339772813353) (lf 31339772813353)) (lf 136355549880550) (lf 3490135)) (node (node (lf 31337759285257) (lf 981896875395989580) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 972875385979420692) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 112156629106723)) (node (node (lf 8191210140627507527822) (lf 1044957720103157796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133055538446547) (lf 1062968270321975332) (lf 133055538446547) (lf 133055538446547)) (lf 9445854496202495295672) (lf 9150404799263056248856))) (node (node (node (lf 79174032212100) (lf 112156629106728) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384938639) (lf 6567779555349635563528) (lf 131403384938639) (lf 131403384938639)) (lf 1892515) (lf 3195173)) (node (node (lf 9731940489) (lf 837769590141796404) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023593) (lf 6789149493632830849036) (lf 66524816023593) (lf 66524816023593)) (lf 68726792478765) (lf 3244397)) (node (node (lf 119309428072601) (lf 122606687084582) (lf 119309428072601) (lf 119309428072601)) (node (lf 99739700883462732043010058) (lf 8560235087493820203028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 112434676543674628493180980) (lf 79167790317584)) (node (node (lf 352291) (lf 1062972118746890278) (lf 352291) (lf 352291)) (node (lf 135804116164807) (lf 9003074048749571244070) (lf 135804116164807) (lf 135804116164807)) (lf 16980599029) (lf 1116976278525444120)))) (node (node (node (node (lf 1335435) (lf 981870486714220572) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 1099000916973879352) (lf 56628003282983) (lf 56628003282983)) (node (lf 1126021967331868874) (lf 1062968271261499442) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2023615)) (node (node (lf 42334217707533) (lf 100059182432300) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 9002812823478508863496) (lf 31339638579221) (lf 31339638579221)) (lf 1892455) (lf 3506491)) (node (node (lf 29139004497941) (lf 136347495596084) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 8560235083095773691916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175194287) (lf 3383707)) (node (node (lf 10477894764999764770828) (lf 122610043158540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758980237) (lf 9002776810074652622884) (lf 13758980237) (lf 13758980237)) (lf 16577781943) (lf 702645111196188696))) (node (node (node (lf 1155205) (lf 6442811432) (lf 1155205) (lf 1155205)) (node (lf 31338833158153) (lf 129757339123820) (lf 31338833158153) (lf 31338833158153)) (node (lf 8389402701) (lf 8707908139066776682552) (lf 8389402701) (lf 8389402701)) (lf 3162371)) (node (node (lf 918820095555379338) (lf 119852807749676) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669491) (lf 1044953869933412360) (lf 135802102669491) (lf 135802102669491)) (lf 1908841) (lf 3342667)) (node (node (lf 5838675991) (lf 6443139136) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253865320504) (lf 8560027921910960783380) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16175194345) (lf 95668450885678)) (node (node (lf 1319055) (lf 860278799299035172) (lf 1319055) (lf 1319055)) (node (lf 16107815116) (lf 972886382169604132) (lf 16107815116) (lf 16107815116)) (lf 136905641238745) (lf 83567179038744))) (node (node (node (lf 13356032135) (lf 100061195714600) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 6051198663690790535176) (lf 24741897609229) (lf 24741897609229)) (node (lf 843877) (lf 1062977069904658536) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 13892968591) (lf 136347495596076) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558553) (lf 9002677717688710758412) (lf 35737953558553) (lf 35737953558553)) (lf 7315742763) (lf 3408225)) (node (node (lf 101715094462613) (lf 9150666036628746534988) (lf 101715094462613) (lf 101715094462613)) (node (lf 56630687948871) (lf 7305739396888977145876) (lf 56630687948871) (lf 56630687948871)) (lf 16577880275) (lf 131952334995552)) (node (node (lf 6509830173) (lf 1004396186532397094) (lf 6509830173) (lf 6509830173)) (node (lf 1089990970954113170) (lf 9003074047650059616292) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980599019) (lf 83569326686232))) (node (node (node (lf 1138699) (lf 113255335444520) (lf 1138699) (lf 1138699)) (node (lf 1966254) (lf 972867688592605192) (lf 1966254) (lf 1966254)) (lf 7315726437) (lf 3326245)) (node (node (lf 1204243) (lf 113254932676660) (lf 1204243) (lf 1204243)) (node (lf 12416630936) (lf 7305676342096147333132) (lf 12416630936) (lf 12416630936)) (lf 110016824881924623630630988) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 860278797419986952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 113813212455051) (lf 8707908119275567382548) (lf 113813212455051) (lf 113813212455051)) (lf 1135043461982863588) (lf 918813493921382416)) (node (node (lf 1400995) (lf 118760074985514) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061571222) (lf 9002839863767970807850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980549869) (lf 918820090991149084))))) (node (node (node (node (node (lf 155659) (lf 85768349777948) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1004418177570586674) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564376728) (lf 1062968270724628522) (lf 14564376728) (lf 14564376728)) (lf 2105595)) (node (node (lf 10403029131) (lf 131948912214056) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 972868788104249352) (lf 1466419) (lf 1466419)) (lf 7852564517) (lf 3309867)) (node (node (lf 10403094675) (lf 136347495432244) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9002812825677532119052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 139104396091597) (lf 3309941)) (node (node (lf 6107389979) (lf 1004384090159480844) (lf 6107389979) (lf 6107389979)) (node (lf 1053955576194228362) (lf 7305658340891777351716) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 138555110105316) (lf 79170474704912))) (node (node (node (lf 1409359877) (lf 963856088607408156) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 118760813355082) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510305357) (lf 972886383511781432) (lf 6510305357) (lf 6510305357)) (lf 8658067569)) (node (node (lf 81000834017453136398098442) (lf 119852807651372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638464533) (lf 8560117987306438590472) (lf 31339638464533) (lf 31339638464533)) (lf 6912794663) (lf 3473729)) (node (node (lf 83418980840614172431630340) (lf 138546787385396) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16912957596) (lf 8707908114877520871436) (lf 16912957596) (lf 16912957596)) (lf 16040714415) (lf 89620398538776)) (node (node (lf 10805813397) (lf 860278798225293332) (lf 10805813397) (lf 10805813397)) (node (lf 12322920488879339945998) (lf 8560090981101837107236) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872528070710259515448) (lf 918817891967893528))) (node (node (node (lf 2617319431) (lf 100059182432296) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 5460866824533992112136) (lf 58827831894059) (lf 58827831894059)) (node (lf 8389304349) (lf 8707908146763358076998) (lf 8389304349) (lf 8389304349)) (lf 3285391)) (node (node (lf 5301723147) (lf 112155823800364) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 9003074032256896827400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8121032745) (lf 3227987)) (node (node (lf 14429659287) (lf 8043708269816829296716) (lf 14429659287) (lf 14429659287)) (node (lf 680003) (lf 9002758786880050085908) (lf 680003) (lf 680003)) (lf 17248952553) (lf 100066497658934)) (node (node (lf 1564827) (lf 1004403882979688484) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 972888581192892452) (lf 1728595) (lf 1728595)) (lf 141303956054201) (lf 83567179104280))) (node (node (node (lf 1677860873) (lf 5637668904) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 7305577260705321746440) (lf 1433647) (lf 1433647)) (lf 106994141370981130044981282) (lf 3424537)) (node (node (lf 1224996691971784716) (lf 136347495694380) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542185) (lf 7305649320498383061004) (lf 35737953542185) (lf 35737953542185)) (lf 15906726059) (lf 3539297)) (node (node (lf 88520954912905) (lf 131948912312404) (lf 88520954912905) (lf 88520954912905)) (node (lf 117661570228358) (lf 9002839851673342902292) (lf 117661570228358) (lf 117661570228358)) (lf 9224480056519836713138) (lf 684626314640162832)) (node (node (lf 6509830161) (lf 1004411579695415334) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 8707691956389057855526) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 9150503878454858579992)))) (node (node (node (node (lf 1138821) (lf 981870486714056732) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1098983324385181746) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16644776088) (lf 972878686527619122) (lf 16644776088) (lf 16644776088)) (lf 2105535)) (node (node (lf 11476885643) (lf 131948912312360) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 6789167505832317108232) (lf 133603213631667) (lf 133603213631667)) (lf 15638241445) (lf 3162419)) (node (node (lf 14161207443) (lf 112156629106740) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 8707691942095406694412) (lf 16845856947) (lf 16845856947)) (lf 1135037413930598604) (lf 3424633)) (node (node (lf 14698127515) (lf 1004396184787566604) (lf 14698127515) (lf 14698127515)) (node (lf 7315497035) (lf 9002758795676143108132) (lf 7315497035) (lf 7315497035)) (lf 7986667575) (lf 1116971880478572560))) (node (node (node (lf 2483200005) (lf 3490021416) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 122610043732050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8389353557) (lf 8707773031077955321912) (lf 8389353557) (lf 8389353557)) (lf 8658034753)) (node (node (lf 112710479093899) (lf 100062001020972) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 7748542312855034740744) (lf 1499191) (lf 1499191)) (lf 15638257831) (lf 3162439)) (node (node (lf 86321931657349) (lf 918834385984782390) (lf 86321931657349) (lf 86321931657349)) (node (lf 516155) (lf 6272631656766815633428) (lf 516155) (lf 516155)) (lf 1657386792662171752) (lf 10939269160)) (node (node (lf 270359) (lf 1004418175557320724) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 7453313358275015016484) (lf 13893197967) (lf 13893197967)) (lf 136905775554745) (lf 981868287690604568))) (node (node (node (lf 10134560903) (lf 117653515960360) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 6789032397843495747592) (lf 129205167055019) (lf 129205167055019)) (node (lf 794719) (lf 1062968272872112202) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 9731956871) (lf 1135019264605519916) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 6789068428839538032652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1117024664621465828) (lf 3359063)) (node (node (lf 14429642887) (lf 1135019264605585484) (lf 14429642887) (lf 14429642887)) (node (lf 15302492292) (lf 9002776801278559600660) (lf 15302492292) (lf 15302492292)) (lf 7852679251) (lf 131952334995520)) (node (node (lf 1826967) (lf 118760074936356) (lf 1826967) (lf 1826967)) (node (lf 102157552558725185994768402) (lf 8707809048879858073636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9445854497302812229816) (lf 1116976278525083672))) (node (node (node (lf 84122371432581) (lf 138546787123240) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040452267) (lf 9002677715489687502856) (lf 16040452267) (lf 16040452267)) (lf 1876131) (lf 3440927)) (node (node (lf 1187983) (lf 981880382318608430) (lf 1187983) (lf 1187983)) (node (lf 66524279119913) (lf 8707601870102859120652) (lf 66524279119913) (lf 66524279119913)) (lf 16846250155) (lf 3309923)) (node (node (lf 119309428007061) (lf 1135024762163822678) (lf 119309428007061) (lf 119309428007061)) (node (lf 7047012361) (lf 8707773011286746021908) (lf 7047012361) (lf 7047012361)) (lf 112434676557187077582389332) (lf 702640711002193936)) (node (node (lf 10805780625) (lf 122610043371558) (lf 10805780625) (lf 10805780625)) (node (lf 135804250415315) (lf 1044953871946678310) (lf 135804250415315) (lf 135804250415315)) (lf 8389566573) (lf 1080947480969510936)))) (node (node (node (node (lf 1204359) (lf 7896125283639350624284) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 118760075100216) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410684874907) (lf 9002902918560800620594) (lf 120410684874907) (lf 120410684874907)) (lf 2056383)) (node (node (lf 42333143932939) (lf 95661001654316) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376418857106) (lf 6789203534629336137736) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2007269) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 1117005965339246644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 9002902897670079692812) (lf 102816351084699) (lf 102816351084699)) (lf 16175194347) (lf 3219847)) (node (node (lf 14698373275) (lf 1004413776973873164) (lf 14698373275) (lf 14698373275)) (node (lf 1679563) (lf 7748398213060121411620) (lf 1679563) (lf 1679563)) (lf 16712130743) (lf 9150503874056812068880))) (node (node (node (lf 1122437) (lf 113254932512808) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 127557845901416) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510256205) (lf 1044953873154637880) (lf 6510256205) (lf 6510256205)) (lf 17249050873)) (node (node (lf 702640716170477700) (lf 113254932676652) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 9002920909869565952008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577781927) (lf 3244363)) (node (node (lf 85771907383428) (lf 1117004865827602496) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564855) (lf 7453223277486374420500) (lf 1564855) (lf 1564855)) (lf 132507192107241) (lf 10939269164)) (node (node (lf 86441664369572614215221262) (lf 1062972117538930708) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893214353) (lf 8707691955289546227748) (lf 13893214353) (lf 13893214353)) (lf 141303956283625) (lf 1134990677302902808))) (node (node (node (lf 13355835527) (lf 136347495333928) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 8559919828922833928200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1827031) (lf 8707908153360427843666) (lf 1827031) (lf 1827031)) (lf 3326221)) (node (node (lf 13892706443) (lf 119852807913516) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813337) (lf 972858892767887372) (lf 31339772813337) (lf 31339772813337)) (lf 136355549880548) (lf 3178845)) (node (node (lf 10330428900450345598996) (lf 9298140910026889052236) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 5839118407) (lf 8560090972305744085012) (lf 5839118407) (lf 5839118407)) (lf 16846332147) (lf 112161125564492)) (node (node (lf 2214830105) (lf 1062972118612672548) (lf 2214830105) (lf 2214830105)) (node (lf 119861130453138) (lf 1098997067341004836) (lf 119861130453138) (lf 119861130453138)) (lf 8389615707) (lf 918817891968090136))) (node (node (node (lf 83572078723204) (lf 1080976068271767592) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959233624260750) (lf 6789140484234552836104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990891) (lf 3227941)) (node (node (lf 1187981) (lf 100059853537332) (lf 1187981) (lf 1187981)) (node (lf 66524816023577) (lf 8560036924712169029644) (lf 66524816023577) (lf 66524816023577)) (lf 68727060930605) (lf 3342701)) (node (node (lf 119309428007049) (lf 122608834625599) (lf 119309428007049) (lf 119309428007049)) (node (lf 99740291179273090748661770) (lf 8707809040083765051412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 112434676557187076642734132) (lf 79168327188496)) (node (node (lf 417827) (lf 1098983323579875366) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 9002812842170206535722) (lf 118211661586583) (lf 118211661586583)) (lf 16980599021) (lf 1134990677303361560)))) (node (node (node (node (lf 1335443) (lf 85768350105628) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1004413780866187334) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126021967331868826) (lf 1098997068280528946) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1958111)) (node (node (lf 42334217805837) (lf 102258474123308) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 7305739390291907379208) (lf 64325255864371) (lf 64325255864371)) (lf 7449944167) (lf 3350935)) (node (node (lf 29138736029701) (lf 138546787287092) (lf 29138736029701) (lf 29138736029701)) (node (lf 16980074653) (lf 8707809035685718540300) (lf 16980074653) (lf 16980074653)) (lf 16040943823) (lf 3441023)) (node (node (lf 86322065875085) (lf 1044957718492545036) (lf 86322065875085) (lf 86322065875085)) (node (lf 1941709) (lf 6789203550022498926628) (lf 1941709) (lf 1941709)) (lf 16577650871) (lf 83565836828696))) (node (node (node (lf 11074183301) (lf 131948911886376) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 134154915668084) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510190621) (lf 9003056044246666379320) (lf 6510190621) (lf 6510190621)) (lf 3187075)) (node (node (lf 918820095354028164) (lf 6442975276) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 1062968268442927112) (lf 101717107859607) (lf 101717107859607)) (lf 66527500754985) (lf 3440975)) (node (node (lf 5838921751) (lf 131948912214080) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 8707601874500905631764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1974511) (lf 95668451147822)) (node (node (lf 1564833) (lf 1004393987374891044) (lf 1564833) (lf 1564833)) (node (lf 13826097296) (lf 8560181053094384680996) (lf 13826097296) (lf 13826097296)) (lf 136905641238713) (lf 83568521216024))) (node (node (node (lf 7305658333200028598407) (lf 100062001020968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 6124985639985762959368) (lf 59926403964965) (lf 59926403964965)) (node (lf 942181) (lf 1099005866923688040) (lf 942181) (lf 942181)) (lf 3178773)) (node (node (lf 7600842263877932630150) (lf 138546787287084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 6125057699778824273932) (lf 66524816023607) (lf 66524816023607)) (lf 7181262891) (lf 3440993)) (node (node (lf 119307280507029) (lf 113256140800078) (lf 119307280507029) (lf 119307280507029)) (node (lf 47834057990151) (lf 7453313349478921994260) (lf 47834057990151) (lf 47834057990151)) (lf 16577880243) (lf 684626310882066448)) (node (node (lf 2214797329) (lf 860285396503117862) (lf 2214797329) (lf 2214797329)) (node (lf 7852433491) (lf 8560054953404329705510) (lf 7852433491) (lf 7852433491)) (lf 16980599003) (lf 1080947480969347096))) (node (node (node (lf 2885787659) (lf 113256140750888) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 8560027915313891016712) (lf 16107552912) (lf 16107552912)) (lf 7852597349) (lf 3162407)) (node (node (lf 3422724115) (lf 5637668916) (lf 3422724115) (lf 3422724115)) (node (lf 16644513974) (lf 972870987395973132) (lf 16644513974) (lf 16644513974)) (lf 110016382146554406048989228) (lf 3506545)) (node (node (lf 7969822186296669536392) (lf 1004393985495842824) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129207314800843) (lf 9003056024455457079316) (lf 129207314800843) (lf 129207314800843)) (lf 1135043461982863588) (lf 79171279978512)) (node (node (lf 1466531) (lf 122610043404330) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 8707755008982864412714) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606975724) (lf 85767544438812))))))
set_option maxRecDepth 524288 in
private def p20086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198e080802f055a0f8c6518c9d024d151e36c86628423151c29e8624807700ec10846658d3e199266dc04318ed33661f283e1157517ae23884730bd5335e235846d0bd531c625c8c7099ab122425780c0868318a419681e90681334e24284dd03ea01fc665824919a3323c3394ccf842a197a662c0c10c6e189265fc5b30b8a1892347c0830491085638a868e830707e401f821482ff05fc0dd8182997304541ee42b586620ad2632c32d18c932d604583849963063c0c58384818317742ed8478817b02f400780c0845707ec1154cad81160e1a638c1fb18e1322635486e38dca1b8a37ac03b18ed1ad62ec8187060d19fe28b86248c8f115419a85e90c490d3e020834e8c87159408a82948c7f119c65c850087eb120410640ed81da123461b420b8212041e01c81ab026d03b62498c3907ea124c61c80ed154a041c5f18047094a126c5d9824103e21ad4237846b04be32245fc820b04ae19cc133863f0cfe08821fac0ed154a041c5f18047094a126c5d9824103e2125c35a83f5185a30ec23d846f08da31a4339863f0cfe1ba41118647055e15446688295181d041e0768aa509362ecc12086b508f6124c61c810718d219dc32186f507ea30b424b8c3b0bde325a619c0f70175041e237846b04be32240838bf88bab178431245d18baa18242e846b5805232fa342c6390bfd0fd61fa80ed154a11ac1cb838707560dbc6134465998219da1fbc24118d10fd60768aa501162c2c012809317f232c424b8c3b08f6126c2498bb31872090426e8c690cee190c37a837d8bde0e5428040ed892e30ec237846d08d2285c0768015003601f41be846108c611942a785511866303c24d8493176630e464486b5185a024c0458bf9161600b465a86730c7e19fc342824b195a0c145f18299046a0abc111804b184e0dac1fb83f505991ad635a80ec86fb0df42498c3886fb0df465f4cbd88d20da21bec0ed0d6a0df265cc6f30e2a1ba21bec49701da322461d847b185a022c585802d06fa2f8c65686850c7e19cc65a8ccb0546303a656c0ed185a024c5fc84dd191207c403e801508de11a4124826704550df6076808b161600b40498bf909ba32240f88015001e11ec23484a5046a31a4339863f0dd2119c1a18c2706d20df41a64647868a136c23340ed892e30ec65c846f197a2ecc6628037004233440768b61005e124c61c81f108f6333c6568bf904be083c33c86470e0a3332668c54f0aa230cc08a8c0e999f32f45d980ed16c200bc24b8c3b197233140f8847b041a19e43238705092630e4666c5ef07ca15d2076c497187632e465e8bb3198a11bc01b80210212303c2a8847b092630e4076810b18660f7c66440ed942e286466580ed1615332e0f8802d04c6083a664c6790c8e1c142f78574998f136c27f4cc588de0ab41518b61181e00cc0848020997b11bc01a821081db03c40d5810501da02da65cc46f001a084465e8bb3005a32e45854cc3816e067c0d281d499831c2c37a4cbd997a01441058be29973013c026800d142e286465c40f1835203c405b4cb981e602dc0d481a303a9082e0f98497187611ec237846b0936124c5d98c39046a082c106825f054632e45fc4cbd997a32fe24d8bb2997b005c0228053184e124c61c86730c7e1ba4342867f00a22f8c0f984a30686003424b8c3b08f611bc236823504460abc65e8bf909ba097c2338551181e0a64182824b00fe020c5858c2d01e60e761ce80ba997b11ac2378053184e128c0288be30ce618fc33f804503e608d4110826704ad32ee0f58320997309641858c0e995b11bc2348235195932de32387050ae932d62468c3703e211ec237846d08d2285c50c8ca318d22d841208235008204245528be3052e0a5402882c504560c3401080d503aa069c0b381309967167c0a882ca9963098412e8c39092a2eca657c0f900e932b65f1826b0455322612f826317f2022458546b5892630e426d834509362ecc24b8c3b08f611b403e801b19122c2c1c982630bde325c379863f0d6a0de4208841307b630ca644c00f191132ae00a800f00e932a635a87150ce5329e0b3815b03a932961f181010251328e24382ad041d32862cf815107f9327e0948c9d8cf2198637c8660993716ac2db8624842700f41a74139891e084a099c139002204ca03dc089016d01e603d800d00f132662d885c30c49325e26d838f0a0132562788093070d324e044810784d6095a082c107020a0752637c4590a4e0eca341c1ff18dd193e327868299231c5435a46af8c7e1aba647c7150d0932360a381d48d93191c3644c8b891e31da644c3a10699321e1bb864b0d0d1c5e28086b50e2a1bca340c7170d0132162468c7e99070e84640c49706a531fe1d0834e98fb152426846bb83f20842325c64b0d7531ee24d848d15d931e638a867e98ef07e410b465b8dc2053637e865a829305340a4802098eb050c0a0802098e7177c0c7841e8187030c0744c7180ba08b2496c32d0681161e08482948b03161c236858090c324b417582d305ce2182496cc71125a0b544364c7185b20bbc42d47d58faa31c417882d90fa531c63ea892d05ae1f823eac2eb05a60ba43ea4c6f8212156c14a4c6d83d605140c04c6b8316063c1c44c6983e2082a633cc6718d200940148ac898d3319c52e802d148d319e013802b005e2922632c1e9067d) (ReplayFast.packedGroup 6 0x10d4218896a9b17130c4474d8982a210026c3c58b0b4d043e089810f03a901de01b80769a2318b40f18d109b0b0cd40c681d49b07010409a4d81925a1a6c3514d2183d2348226bc55b0b05135626a846909ad35fe0f38d419a8203a2321c64303260a426bec047044535e603381588c87190c6bc82929af713bc12c4d798ac6107a6bbc109052135d60a883fe9a93005c09846bf9a921afa324c6670c9135ce32286869ae300cc0278020881305bc2044d6f806e0d326b6c6670d4a0cfa6b5c14502f935a60b681329acf126466d4d3584ae094c2788d349acb1b4436f466b8cd61aa26b1c6cf0db6113a6b0c189031600826afc1d5058a09da6aec4970b05356e0548d598a02195c37b43a78a2a0e9a6abc55f0c4935562a886709aa731ac1d94d518c3209da6a7c4e704a9353624b8350991b115c6464d4b825e04b40104309848a0c22302c6051a931b441f54c93992614c26a3c1e700ce34462278d1102b1351601e834c9a87019c0758d418cb6113a69fc1cb02f134f61ab858f027e0faa69dc145059534e64968d2901cd34de65185309a6b065c2104aff95fe098c6034d33837a072c0bd4d31828a0b32697c4af1a5b01441154d2b895e08aa494c493069524960bb8078923b34a4496491789720daa488c48504c6332c483c4650a0114d60cb85e9084114be29a86010a5d215e0ed878f8c6624b238fc857120e247448889250c6a07a449686a90cba1c7c3c7892900d203a406283b5122d24a6142871f923a244449283bb120e07a442b8635125a1a9c3778929076e1c7a694c65d0d51247649284371239349e0f48d258c6a24b4691c6a90dc6113a690c6351259347e01a8c7699ab05fc0a282fe99a705340744ccd8916134a661c6ef0a65328e355870099271bfc22746698cd21aa2645c04f00e91c7e48b871d898a144c29946ff8dc61bfa38dc0f900f11c662578cea8e2b072c0c047118d1219ba01fc03f1915013e026804f03a91c2e322864c8e0b06d407446fd802a01c237dc0c501d11aee01a86ba8df304542b2829684eb0ce413a46f18072330a372c48319990df6241837c8cff177433f46d983f63352331c1f10cc51b0e1318cd28d1f137c34746ad805e328a1fac1f107e903c601880f086f707f4649420783e2081a124c1f504910cc61a2837a8187079406142b786620ada111c1f3044508860f9822084d30ccc1344377868a0dda106c1f1041908260f88208841f07c4107428d83ee0a3219fc32d067d0cf6196833c86770cb419d43d1868e0f421b0c34306c10f361a383cc879f0d1c1e743a788a60e9a355c6ad0d5506de37281b68cd71b94335469f8dca1b0a32ec6e50cb919a6372866880171a7c005467d8d3e19f232bc69f0cad1a4634f86908c8b1b6432246558db21952365c6d90d951bbe37e86fa8d831bf436046b18dfa1ac2368c7110da11bb638d87188d371c6c34d468b8e361a2a367c71d0d9d1a6638e86988d271c7434946eb8df21c1235bc70b0d6d194e38586528ce31c5433844518e2a1142362c7150d89181638f860488cf1bb423346e98dd6119a338c6e908cd19be37884668c9b1bbc23341b78ce206da324c66f036d002e326800a8c8b192400546418c8a002a31ec6410015114631e800a860f0cbc1834309865e0c221f4c45107d10fae22883ea8753114c1d44375868a0dd21bcc34506f10f4e1a383d29a1707f46854ceb83f633aa01dc1f90075319631a8c6499bf137c66f4cb98aca32e2665c48519951ad619786b4827307e409c4c7f807a31fa68ec48d06a1346e01f86ba9a3301041a64277867209da1d9c4590765094e0fe825284af07f412b425583fa095220ec4550839161e0ff858685930cdc16442cd866e0b32167c337059d0c7619a831c845b07ec116422983f608a2117c1fb045d09660fe8258852307fc148429583fe0a52113c1fb044d100622b840087ff115c1ff43fd88ae0ff2165c33705950a660ff8298852707fc149429783fe0a5a12dc1fd04b50fee22b83fa88471154211441f88aa107a210c4550841342617d8d089a2f125437a4ad783fa2b5a68ac4990305328622b8ca08c8707fc3214cb3866e32ca642c03d1909344e0208c809a231b7c333c7110ccd19b633681b69a1f06840ea46d58916133c239857e8d2f1a5c37286d48d2b1c4434a4d0d80aa0752685c26d011a095a281c5030a0a11e213ac62504ea075206cc05d09720db206ac0d901aa0082684c3370b2e05141654d078912134a22dc1ef02f1113e227845a9a0b00dc1a84d0388ae101228cc4af09a5145e28c851708f10b1e19b8145058d340636f870f8e221c3a67fc051006601c267ec2730a7a09f267dc49b19b533e630486110bfd33de2b2811507b133d60dc81c302f11a2634f868899e707040e7817899e3010c1a94cef802e01c2676c457081133ae028822c896f115422b83d4896712dc2598624851707dc1454ce983d605e233fc6390cfd339e0f78180990f119c111864f0de12b5e278809304b1085e0fc8499042d23e6292852108f1092e0fa807f04951f56585815515ad1f3e130807f0726321a172c7d50f9e0b9447b82f711f10b9616e82e5120d1f3e3ea87cf0f8a0b7c3e34ce58c22181c2e94ce3866a155c2ad831c990f0d1426f8c8719bd33860dc81c302f5337e0fa8083049533760dc81c30301)) (q (ReplayFast.packedGroup 6 0x1914106469784820404011855305421a5c10681530ce6318436287cf87a20f3e1f38406800b11b423d80230022001454183cf1506098c45243cf84c60a8454e83cf052e2a34182830b046a334454a43cf854e0a5415c8aaa800b11b4235847b08d200440068005079e0e4c5e58dd706de2f0a1e7c10106de2f0c1b4836b07560e941f38bcb0102136c1bb86b90d920f442a98bab074a0a5c182830b173a1f3c1d58bca800b04040118011001e00341a381f104c609046348d930ce63244362864505422f24002804700922fac1b4836b074a0f9c1e883cf08c610441c48bed17e70e4c1bb4beb9856305c5f98bea97db30c460c8bed17e70ae414a4bc98d8a31e40118011001e00341a3845100fe02045e48295052e0abc1b78bf306d60f9c1e883cf08c21044111838917da0ae46184bf3861630025e4c00f001a30641c48411079e0f9c1b58b4b86de305a322c67b0a8e049c0318d9f10e10d66236846b08f6008c0088347169604041ac8c6317b6317c5948ac504c619146658d9d179119160f8802300220a841538dd9184630fc15c829717e60c2c1198047181619146344bc98202008c0078ccb0cf6151c0938153080e0f9c1e784110712314c1c9890a86b3153c1ac8c5d17a62c8c331c1f104c60ab46d586ac86b30404235847b08d2008c008800f001a0d645ec8ac3164e0ab45e4854f0202008c007800d07a20f4c1f3841106d60e246238c51009202045df43598a9e0404236846b08f611a41a3866318f6295c0f882ad1ae60f441e983e708220dac1c48b1316360d6420285a109b636e42334d73855a2f2636686650cfa049c035820c977f0ab40f8854f02020d1c228800b0cbe1c0c36681270ae60f440a98ddc8cc704041a3866314fe2efc15282ab174e2ed414a829705720c141858b8b173607cc02384dd04c201fc6b9824a977f198c53f854f02022efc1e886c50e061b925dfc6630a9e04041a383e706d62efc0248ddf0ea60d646ed83d308220e245e4808109b61c2a6edc6cd0d8a199438181270ae6054c6ed4ddf82020e4c5e483890822101c1e981530d9a199409346638a9e04040f88263055a198c35681530ce619e436286eb07a215cc6eec3e71bb716842054b4b96fa2dfc59e8a6b15b2377413182a30552376c5ab8b63052e0ae4182830b168a2d2c1198cd189ba31a4668824a9bbb153c664ccc91995376e151829516ad37661508295184536262cf8d889baf11ac23483ab06d200541c347178102136c1c9871706ed19d6340867480e703cc0394dd5866a0c826e9c0f70179353e2a48d4e9ba31aac3894dcf98f208826e6c4dd09fd372e00a80ba9b9316fc17f4dc78ce619ec33c86c50a8e1bac1e98ca5086a15d26e2c5a50ae5370e1318c689b8313741be4dbd88260de2232c46509fd00d601a8337067236f26dfc00d08d20d426dec22908d2089c0068350817f06ac05f44cd8b7a13326ddc4df0e22337a6b1c2551ac6094a6dcc6eb0ae51b6e36d88468c8b01fc3224db7801a005c09a4db58bfa1612037c33500dd36ce149829108e6005c1174db180fe029212dc4f10126096a6d7cd9d07a136b601482a307e936ae12286e49b5300341a94da789be0dda6d2c471070d368e209881888a7114c06581b68d2f03fc15086969b430e94070852b0781367e339867b08a2151c04b81289b3b1b2c33d46458c8a19ea6c9c02f054e055434b4d6388e200541174d57890a083c2328c96869f124c1cf834e9a9f03dc1404c9d8b42103a63bc0810cf6195405449f7875632524f9c0f900e527c61f689ed80a60daa4f1c081015115f61a184a30ce1134e24585bd0afa11cc26949df891a0d2a14cc1150aca0a624edc03706a526f60208d1c934f194c052498b87460d4a369c33506721b4a4bec3350672353a47ac07f0151194e329867691d70cd419146d38112094a34bc127193a0fd2159c127193a0832122c6eb0cf100d667d89bd18ee0cdc19c803511d60cd447a8cfb137a227412289db04aa094c273808913e6098c4c542b1892e3412037c5fd064500d64f6833700de0bf41688cfb137a1b4c01a85c902ee100c4f8897d04820dbc427858f027e364c34b83ea80df1b4c01a81cd0c1e06fc30e89e30db601bc2e6848d06a20a0c020817885071234682406f93c633ec4de806f047e08f44f8897d067203e4061c549050501be4f18337066a01bc6bb89df05660ac401a86db13da00d442486d30b7a05b420189f112fa213c42981e90c6a0dbc6b183ea80df00d44f186db19f626f436981cd037e05e40be85bd13e208fc4298d4d109218d419c884300c201bc3bb80c30cb6365236dc6db05b60b843e346db8f420b7442446d3806a0cdc38f82ff13c60b7c1718848806b183c19b861d0da6277c63b89bd006a27dc152829f134e278c0c182fd05fe123c36d4c778da6277c19b829b0546278c4fb82ff0b8227b236dc16f0b9500d636989df039a06fc19b8d150932269c63b829d006a278c17e82ff0b8205ea10bc035042d1b4e19a833705260a446bb846d0ab600444d38c7713ee0ab44de46cf80a2089a360c5631aad0e9e06583a68c03031436986cf0d821b6c1d486011b29366e0ab86670dbe113a20fc1970bd2107a694cd29067d36662ce82ce9b2f18d46cac1e7089d364e2c7813f056d364609e858b07d1363e22088889b1b) (q (ReplayFast.packedGroup 6 0x92c54a84dd00fe09243388267043a12741ad424b801e13c431e4123833623d454a830b15ad025e64f8cca800b0d741cf800480170f4c362865e800b0cc42a7835d006e010c0088347000a11cc24e80971502002c2a780230dca092c383400b89060a9453a8297060a0c2c53981f50015025e2a782ad012e121c15681f1020200dc011800f001a0d1c1ba836d158612bc2568a8b155a012c3208081072e2ad2002c331000a00dc0218023001e00340918a8106ea31f4561436d87c6153c08086eb0cc21b241b64375890e0ab41f1854f02020dd4339867b0cf21b142a386eb06db0f44093857307ce054c2d0840b157d048e198854f0cc6120c198835d071a00dc0218023072e29ec04084db033617bc209837907c6153c08086bd0d72199437586c9024615bc1e881530b420f9c2058a7c8663010401b8a6f06ba0f7c1cf8a6d008600dc0208a5d04c6153c24381f1071a00341a3839714d2020426d85ef06fa104c31f86f3093a0cc21aec00506950cc61a38c910d8a19c419883cd074a0d741f3836d14cd13fe1e384fe8c7b0c2c12c44ff883a104c1c8894a89eb139c28743cf89ce14321bac2ad03e21ab41fa825d046a2a4c545826b04ae11c4115410389e20e22002c03d006e010c020849709260d24246810300090d6e1158a8c8207003c01183e102050d6629583c483ef136c1c9837703ee02041c980a48207040c1ef8b7e8207040c1ef8a6e82eb05d40b281d4820711ac23d810306b20f7c27a435986b20f7c5c0435986b20f7c5a043598726136c040824104c631a4339867b0cee324432a8cc106ee02940fbcda109fd040e1ef8adc800b11ac23d846900460044007800d068e0d6400281f702062b6c5648add03e2153c1ad86730d8a0dd456984db0ce2128c568836b07ce18f21bac38908220f341b783e706d62b421adc24108da11ec6d68c69159a097c3278aca820711b4235847b08d20f3c5c08b3f02060dbc5b441038482153c1b4836b074a0f9c0818b590cde0dd43398b6f0d8a0d6c1c441038482153c0818daf1b590dd604082410cde19cc648839108260dd2337cc6904ba2d34327c30b052d0f3e23483cf1682153c1b78b3506d20dac6eb83a507ce2cdc1bb86b90d9218f620983cc89eb2dc41c383ab097f0dbc5b543cf84820e5443843778102136c5f9435b88220f320fbc47b068e29b452e8a6f148e153c66481f108da11ec15182a914c6299414a829705720c141858a5f14c21294005c4dd0e22018a002c46d08d611ec23480230022003c0068101000a153c00581f7150229241ad86cd0d8a1a243818377054a29d414b83050616018c53943779502153c372435b868e0f441e983e708220dac1c48a7914f6128c04084db07261d4c1ad870a83ef153c080834703ee29641bb83d308220e242098a5086ef0ab40f886cd0d921b1433e870307ea1ab42ba8573097e13d423341f7855a153c0fb86cd0d8a19f438183f5098e15ca0fbc1f70a9e04041e883d307ce10441b58389155a2ad40408abf06b62efa0fbc2ad0a9e025e6d58cca801711b423d846903ee002c04b82ad04820834125867a812f153c080847b08d2025c1bb82a5079e092e2a3824a86ef11ac234864f0d8e1adc1bb839317460e1c1d5863c86ef11a41b78ba106d2375c1d28ba30102136c1bb464f87a20f9c1b5863d86de2e821e7c7070a9e1b9404bc54f17520a9404b87070ae6168434086cd0cca092e0cd8ca4812f153c08085470d96049c1e88bd502a60f3a005c47b08d218f400582430476025c5db86911719025e2a7810108da11ac23d84690496025c14b424b88da0a5204bc23b04860dbc1a380970d0e1b2c1e883d307ce10441b583890c9d025e1828063012e0ae4115826b1725002e234847b0c7a153c080846d08d60d1c00582ab052a0a5c12586cd07a20f4c1f3841106d60e241b7864f860a2eb45e08bbb05720c2c1c98b87172a1d4c25282611b75092e18282af0d12193c337809705722edc031830b1725025e1828b8d00c60c2c5c1406389ba0984125400b82020d1c03187070e12151c005406388d211ec31e854f02020d1c2b985a10d021b34332800b994a049c031890b0e86025c00546818a9e04041e883e706d61014322467586de2f02322c36f177918f6080834703e20ab4120864483ef153c080834703ee18f433a82411b8e083233ac6750d02090c11d8ae515be1a4615c822c8ceb153c08086cd0cea0f42340c3470a9e18f408086650c9e049c0aa8ae5052a0abc15c8adf0cdf12946be463d855a0aac14a829715de2b9415782b906162b7c57081f3094a08ec02384dd190d07de0fb82a5055a2b8a0fbc54f02020d1c31e823b04822b7c5718aef045a08ac0fb82af04d60a2c57082150d221374381866f097e15ca31ec54f020218f4093865f0cc21b1433c83d107ea19d61f3836b06de2b9a31ec54f0c7a2c945758dab041918f60a9854f02021f3c3628703193a15ca002c10108da11ec2348023002200340028af114b6090431e8b070aa60a8410686730d8a0f441f3836b06de2c5a31ec10115e209046c98b111656090414a8297055e0ae41858af916061294023825f044619d46344005820211b423d802300220d1c0028bdd158e07c41208d9318821a5c6128295052e0abc15c830b17ea3034252804700fe088c340863c8c8b) (ReplayFast.packedGroup 6 0x10342d085c113f2082c2b9437b93de0ab415389f9131a2792157c2b905fd0a3607c871113ce0a2e028803700e9085e22b845501fa04041ee84c0842b17f4285420b88ae11542a78551098232e4064412789be0dec4fd40c988ae116410b4077894612944f780770946129424e8983024e279410582a70191082e03b84a3094a12f400489ab130e175435c829b0416280a093c4bd042a12744c180770946129409389f90b82125c2c1855b14060a84064412780ee0ab4064ccfb0d7101de25184a5093a12f406489ef1306279c03b897f024e08564c38451051901de0bb8076824f128c252870713f212744c189e701921984250849f08ba118422b844d08aa009c67d86b912ea19cc33d8679042a1b142a386eb0516049c26082af07ad049e08083e307a2049c1e985730aea04f42d185d70c0925d6120820c8e0f128c08c84a5132a27ba157c01704590a2e15782b9140603fc145466188ae11644bb80d912e90916122820c89fb0e84689447f998213f2064c4a3094a03244f74217940603644f040c9842e11fc08c8cf30191130622b845913d60364510447f894a128c50984bd020d085e0648a130d96128c3888a21148e11fc52d8a43020212944f2845d02a6049c33085470cf21c1c52f89f90982083410b86b894bf11742308dc494b7128c25283e3056227e2521ccfb005e1ae2509ca130192073c30d82cb0946129424e8cf30e2233ac4f34a13894a128c25e8119001228ac2ea498388ae11641b2497f88ae11644c180d912fd041e4c381090012041c2ea49e588ae116450980d913c928ce1208dac80f706ac03d45d588ae11642ea4a25846a09044bf4a23821200e409a46b988ae116435c4a01892236d2228c5c108a101de028807682d705ac0798cfe93930ae41494987801228ac4c3438b88aa1164045838a931f263c3a189969357346c4d549bf852a0c724ddc2e91ada055a4dbca2d082628ca4d5c0090076261a4d4c4350e0711044b140098e0600224cfc26304ba28024a8cc9106ed0fde24083f6928f120463446b9894a128c326c9bf01b227221e5c45708b236a41b3400994860f2c00489ac88ff115c22c84a5094626a406c89aa801326ec021847f0722115c22a8459133e26bc209854f07be19344d584a30012136c4db839f12a20d5c4a3464d88ae11641b2836708d21274006835300120e7c26d89b689ff00441a843cb94860f2c085828d148218543068455145e0f7c20984ff073e17fc4da8a3c88a305bc67643cb851a28a21afc3cb06be1142325c0c51afd0026209834504961ae432586c90c9a00241e949ef88ae11644f780d9144527e622b845913f20364512428d8c1a186c14680c89487245c5214a5188aa10c421d8954948f115c0b68406948b139c2854a439366265624b8d05132a032251cc481005a083a518c109052d28ae1d08a2a8087010c51c498b807a124c4c54a2b88b2283607b83be8087010c0a980c893ab34042d446ff84c223d2021c99f14621bfc522804309e61c0c51586150c1a11542ff83df082626d62f78964933f115c22a83d7096e004423683508dff125c37f8a391a0a245c4caccf3131b17046814917892e1fae02083508e23115c22c854c8087290c249804318fe267a021ca43008612443818a2b073e1c423e7c0950382072422a8119033606b420983e110391c461c8809508ae07040e4845506a6344c00889b5035a0f5c0cd8da314610a360b785cd1a05010e521804300560a344da4043948a010c37f860d08ae186c51c816f0b9a1012146c703148a042c51883df145618541cf84fe808702543818a2b08ae07040e48455136a06b40cd83e519f6275424382ad008604ac518854719721c1c5068551051a1c442ba479b84c237023a9c45510462594215896a8e230c14388474388aa116404984f107151c462f683248e170424384c55b052d1c0e1cb86888dff28e4064c457080d031e06380c908a11bd60e081c9092a345c0d6449989321bd2366c30b06451a4622a86908d97115c22a8cb88d8f0c2c190469783ce031469c46918fd61fb4215879a8d13115422c8383070a1a06235800f06a519be22c83bc8ccb190419f46638dfe14ca327c0f70509190666186a68217115c22a810a8c7f156425b410b82160f5a31ec2ad041917564ca80d91319125624a81828adf115422c855389ca0e0a2a6c05306cd102e41183cd885220721bac05d122d0db631d85d2866318e42ea428d81fe15441528127199e0a32110c04b0441092e04083911b79087613186ac82470974549406380c60a8c1528a5c80c7298c1568a7480870204080819b0722104c094865f19221b141bc800b88c60f4a002c037078e0cc466c8043006e0014541833106ba0e340118011001e002c2a68553153a092c10e8ab707362b1c0918651191e0a5c182830b00c5092e131825d158e2a54273863c843b0cc40cd80810046002c231835d071a02a43288c911b79018e0318a94801700dc002824b152a087455b804315060cc408080230022003c1b6819b0826002c094436d85422a74185829706b711dc12c424b806e001410e8ab700862a0c198835d071a008c12e81010336104c47a83d30d8a194210ec043006e001454181f1066204041ae838d004600341a3839b158e098c242819b012e0a8454e81230ca21954647867b18d2)))) (q (q (ReplayFast.packedGroup 6 0x29c411c8a76950b2a1411f823115112a165428aa697172e9c1218237047a2e2a5d3cba5170a08ec5da4ba5848208cc5f24a85846a2a122bac5510ae92e8e2a78574974312a45c3c48909a12dbe5528bb304662f8a5b4c40f080a051c200495d898e13144ae4b5796ae08ec1208b8296af2e6c1198bde949b293412f8a4895e7097c5794b5384ba3022091ca5902462a0257fc25f15fd2cde59d815517652cd663a8180920f098c48349778aca25da58bc48504192be626e826100fe35640524307951e097c53b419d860e067242bc6310cc51906319864110ad2b86215894a8cd705e40bf814708090676335819c87af043c1eb4a1389021982298c6330a6127be3188c928a5b18cc2968ca30f1d198612e89ee860f19ac0f081db0f39088e3168661041506ce0d983068097012c111444f83d2113a4bbc11507b518860f389d481c718b40338d47036a038a30fc6210c3e186416781d512ee188430f810d14252b4e319833e95a3130c1e545838b0617fa566cb3f054a2ea255bc55b0529298e1518b588cd707a40ee81e30f3112c6258836483af2ef453e836f17a506763ee81d71021021e0ed8a630cd60672042c087010a0752559c111061a0a42556c05706d12a562758256952710fc4384a8d811e075253dcc6105522f5253cc01506d129a6275825494cf12a42684a6383b60cfa530c47308ee14a252fc2e90e3d148e270850c8567148c15943fb8af217fa08ec13b03c60b5c08e414f87fa0fec0a7836894b70b7c0534a51828a0bec6734a47854a2e92521c4c3098e20fa51ec5590b0528ce0c781ac9453037c0ea48cf83ba1dba34dc4370872233a0a5c3ff02960fea1d4c0cb027e0ea2336c69b0cd91c1e17b870687530d5c2c783a89443288417b82eb0f7128863de82f11141287e185825493bb18b422749878036005c06f46bf82a20b3a1e8c3cb07a20dbc03143e9827e0fa220ec1e303be1dfa1e5c3cb13ba10745ed406380c6261a20ec2a5055a2e9a1d4c6bf0751052e0a583da87bb006c0c583dc8327108420e819307b1286e318844e93bb0f2c59e43d187a22772324c8df087a231a0abc64902ad284e08881d494072b0c559839314ad27fe0cb819107b527ee0a882cc8d27373c33940e383ce113c32d80e28443129c11042b78d260ada4fcc11112ed27d608783da93df00b44f78db0800300b400089ef8ca631a24f5c5c909a9018e100806314de0a8454e49e999520de24f3c02f18d1279602c822c93c30a9459749dd97862cd41528ba0904b021c41249d58c5a19c24d5c05d0455205e02c8816931b15ec195487b89ee13e443d498780c62a0a2d4c33f1ba216a24c1c93f0e22259a194c18f065125fe02d83f306d525de186829692eb18b40f1844e8f9f1f3c45882d31185209e1748832904b068c05b468f80721a3a40bc2bf04591bf600786fc8e271c3438986930d560adc0d7833e90270c4412c470783c21c1a3e7c2d905d622aa08ec11d1b351c460f487068263041409847078c6a1ae66918c648d5b1694630468f835604c400d80b68ce3275422740ab8b82103a053c58d0b5100060558001014d1986680844e8c9b022405d44fb907e21dc27d88948c0b04a400380a88baf005412b4097805a025a2eac1df1a850dee088837a8b4712044ba4453805a370a198c335066108760f8821c86670ccc22945a18856363226cc26109b10fde01483f68ae7111452841f583ea1a3a2b7c1f10d5913fe08c89aa89fb115463944df86460cac0c6831c89b301fc26e82488983041409b44b78b3e35d2250c4a90956189224fc2a705562a0a24ec05b06cd126e0e181bb0359117625883688817015c0ea43dd826a06b21e8c3d105460a845b543d196a60ab460b43cb8796308c1568b5687970a8c1508b7e871700d411a823114350e16259822d028634321bdc1c9038e0d7e3608296868f116406981d4868707840ab42b38a3e11e2146c4f70c4e14c2125c08904b1085e30586130bfd085631b85ca841718b46c34153893633c207fc2ad054a270a03bc077068607040e4845508b212f407f863f02a626745178009005604640d6819b042a082c10b8a290e860e142b789ff00fa28f40fa8261072a02a440c881306be194210bc4130722206210ac4bd00121f3c1cb8a288417115c22a8817104a109c4134153807a320a093c02f193e0832083c2a7105d03fe07f8497097a1fac4c340ff8232265206cc40b103d032624884e7042901ce018805100e5002e209800b049501ee03d846d096e125c06c407b823201ec064899501b30f941f08a348193115c22a84ff07ad01ee03d863f07ca290203dc3e1145d01de03b8cfb08ae11643264077897a03fc4c380770216130203bc4bd01fe00242ea828d12fe12040f88077068e054c4fc854f00f6279c06c86710ce628cc08380c881b313641c58127143d01ee07f845708b2036403d84bd0012175424983a3079501ee0a989f90a9e0d1c25e80ff00121754146897f005212040f8807713ea082c338867300f60fda105c4d909b60e2c4f4415381fe12f44c3800909fa175203dc4bd01fe261c00485d5007227d412f89dd01ee01ea07fc0ff02a60f8426041538c7e0f944fc40ff81fe27bc1bd815281ff040407f8217098215940644153851a25fc12080290902083433c86eb08ae364c15989e502a6) (q (ReplayFast.packedGroup 6 0x31a24eec1ab016d198e30886070b9d129e3188c730a26198a025c4a70095273e262853293632ea41208bbe8c030d5c3008d3c84d318d46cb8c8904d1266e06e8c6e91df351466448ed85f635aa475c1eb1b09227e0f58a32882b189420a825a814f16340534897994e06b240ec427087e10dc40e4889896a16544f6421f872e087a42dc43d086e22223b0c2e905ae216a271c4e109c6189239ac08514510bc617888488d7f2dec59d82a316a91ab631b85d28d2b18dc2c246618c32182c2e946438af215ec23c45a78d5a31721aec35d06990ff60a3859508060ff229dc2e311ed14060f389dc884305144f243a387461dd40358760874701a4033879e86a7167c35f425b8ac20f6a123c54909a9087e6eb83ab06a600340078da506d108261c68d6e83a3165c2d341b183ca026434a40bb8c6e14ec68040a988d611dc2c2406f99f602ec51b806f1476273c054899b0da627f412f803d090a350c19a8321064606ac2f689b1005e31a433b8cc10a02325c1c68a27011630ca05dc0a9190a266a054c06f147602ec4fe807f19f6273c1318d0f005a06c433d8655072a02a20d8ccfb139e01bc51d8035039a07440df81c7066e35442298a3f046228dc6e48a16817701bc51d8cfb139e098c01684851a86343c19a833904b6289c1918081072617b46ad406f80de33ec4e7406f80de0ce451f81b1017608241cf88ec841328fc0d880bb090e25f44fe8035066e0ce469c88eb1146227428383a304360a044cd80e10cc102ee51f81b1090e25f44fe803503e60cd419b80bb1a7222a444f8735113a109c123821f0436229c10486430ce6355450440bb871a25f44fe84930c2e071c19c889711e20974213899b11de00f421084e5017614326a8c1b11995350e19a833909ba136c4fe825b144d06c619a8337036134e64be89fd04ba262c4cd4d0f833237520d8c2ad054626c46bb8a0881d7041409a813702be343a072c0e5036203aa546ccd1080e17424fac46908e616122ebc229044e11c42eb495d8a2627ba43cc0dd0ac227d243bc253011a2a322c5c1e10b15194e4ae8879098621da107c02d041e194c0504c0d83fa3032666c59705951d9e242846508a51c362de8ccc8ce307840f287668753051419b83a88a2b051419b859f07531894167831906f50ade28a83a8814f18b426382e30436029c338870d035e0ada5d1c5bd080909162438245174534de24485410a1534a608083e307a7153c1e946938d2631a2691c3390a4a189268bc1eb02f5343624b834a9a07125c1a8801308f134060608624884707142114cad84d626aa05dc08b195a0ee405d4cff8c7616542e5468d806e1a32679c1f504ce09fa2d1c2ad0b4533c600b83d899db324436b406d80da339a675c4db06f10ffe20183fe87d7286c6b283ea8257032c09542b38af215ec15944b9866e165c31241038126040a02ec05d0971336626584c908f133462ca85cc999f262c664cd19035932a60bb816f07a1327e3bb80670f4112e625c83688ec701ac0348762993b0c4c6bd4c938d820a4a643c06900c515862b0855d0c4916662cc86250ac21002641c5570aaa189250cc5e10639285e50c8a1703a91ae631981e90d7131f62c9859108f131ee19f81b50d4a199c63d40e983ca03a22d3c2fb1a6103a669480e88b1704f42c5862f067e1a9433386d10e1e0d0c6c883e30b4d31ee0ef8d7898e718c46ca4b918c6e17fa571cac9054a2b8a4f0c9e1172131862bc8214946f00d44e78235146d0ffe2ca83fe829f11a4236814f02960f6c00b836898bf0d9425884b50c49160e23584770b05314e67081ac988f04bc096833901aa07540c58d4a8b0717742c14c4589862152606c1fb04ed24b6009801900e90e9e6a882ce80af015c1b3426983ca24b2095c515074e04ac134491d828a05e22acc55907a91a7e28985308d2b2474075468d80a601d215ac4e30a1506ce35286a10d2a1a640d982b48183132c26480c0867b0514181412b8d3e1a3203bc077008504963198d370679000e09580030249302e25684d09803122423884e3197e133a5fdcc5f06de3112266c4a909992fd61d68c94901f10ec212880e97e7131429745398a72148a2d1c0290b45114e242845293f7167c4fd49ab897226aa5f8c3391abd2fb6293851b04f9215e42b8a1a974330dc5d9823517c514de29b8ba0974f2e9c11f823917112e9e5e9823117dd1f9e5d38bed0fce24da5f6c2f505f21f5a5c9c26317252fae5f4823517711f9e17987e696a72f645a98b268a5312a42944be589263412334c1590cd20cea219c433087e258a5e5c19b0252001c0514aff95fe2f2a579c48f09a129ce5268af314e62d5a525ca570472292a545ca8b176e2f945404a8b97d62f941188a8a97d72aa41198be697cb08f411b8b8c97bf2edc587825d17f52bce1318af297332af4543823514f929ce1308ba8949b29cc5264af384662bca57fcaff173209845754a7384c2098c5394bcb980e2c9412e8bd497172e2c5f88bd904662b0a5c5cb8b150208d45454b8b84822e2a298c5310f1d2f26298833a978720cc388883c8a470e7c2914531994614c2041c0831b4d2efe576823315ed2ef611e823317d1148e24985229777292c11a8a5697532bb411d8ade974f1e9c43c82f710c52e2e5c6823b17b12a2617a82e3115529c65c58a8514fe) (ReplayFast.packedGroup 6 0x232c49882890e8a270a065c7450189031e043855b140103164e584131399021e3a382130d12021c49a82e710e9021e109868908aa255427988cb0cde03140d780870dea0c7c49a893106761a8435186990d161ad443a8287040603fc1848264810f084c344845712a6031409f892f08aa255406580c70fca19bc28284590aa6232c40d887519b6080c4e589c708260bec4e6893512b21b2c31780ff0612021a062c2130d1211544aa80c5019706140c3881b063e24c2062c6890426031c3f2866f1196032c49a80c503b6206c37a8745023727443a589a481971a24109866f0a0a115422c855312aa232c22b887519b6080c07f89cb1972104c39d40c5865a11644a4844d06761aa419981b7018a23ca063c5ed08aa084c34489550eb21d5422c89491196115c4a9866f089a04f4197881b0dea0c7c49a8931065a078417485d9030e032c4798157023e046c07f8121050e112c35a86d70d3a031c0db415788aa25540c381e1065a115c4a9813d08b225242268157018b031413c8794865f1a242b943098a820022065c32f019619b4184468988aa084c3a687410e921a2239bc1c1039204e401d84ff03591a2639982130c2a183422a868902a61d444e585ff0c7e344c4e6873713491d263a484251192080c43947498e92231a3a8c1c10392333a3a7c0311b9601d23a6c90d084a242a3a5c16f138d1d1e10984550e821d1c4aa4749840621c23a3c95b085e25323a0c741087210944ab4745840621d23a0c94f0852252a39eca0b0542274239dca35055a273239bc41307c2252a07fc0ff14220a844ec4733842611543998383870610ec57043839032109440a42138cde116422a82130706150c50687368427150c1094739801a372a109c6890e6e11ac10947378e6e26841c88a2c8e6f0e541c789968e6711542b9881f103610b4414457388aa15cc092894c8e630d341a5800d19791cbe2938459067221e2267c23f047a280a1c5c38b099d1cb63148d4687d3163c1f4472b959a0ab4531472995b60ab4577472589ae042434181d102690cf619e82ce8e470ab45a8472184c22f72389c13d1375102e245858480b7016c20544f1812613c412b458d843212cc257807681b7036c010447588aa326c67c862480bf11d425784ad00be008228ac1c90a29039e31780e705be163438946fb8c32182c2e64671895e134200fcae315e1004e00f8013026915fe5b18235166511be237857e8c4f2b7c3138b8c8cd30064133827a8cb32b7c313c261170515fe23a84d08a73078433444cf806a274c11c89c4899b2bd411a8b0c894f071c51442e38b1a0b8a227c48b099904ee09d8a84886718d4227406d828601b20ffc1e90ce107e62c88c6082b3245c4ca40d584ce006406a414d80562f2a09dc23d17490496222843281cf18bc52d40718b7e15fa00ec7371a4e1ce200cc01d0e9a189c39e801d0eb600640fc81fb0026049413c85490e4a1cc406281e500e20254073814d00ea1a9c53882d1067501c609d801d03f6189c09282790e621524038801903f207f4009807514e504ee00e81fb0c4e049413c87310a92150c00c81f9002601d45c5412580e2189c39e801d0eb607fc0fd875d0a260a1407c80f70e6204ec0f0872b02b2049416882db058e1d1a0acc01d0e6207e423781fb08ea07f42688a72827718cc313873d003a1d6c289807103f207ec0fe878f0a621a9c53986ef1a8101c639c801d80e2189c00e80d1181a144413c813b0e761cdc3188d210d4e1bbc4e7413b80e2189c00e80d1181a07ec0fe80f701f209e40fc846f08ea13445398539171501c6693872e803b007439081e71a4a1cba00ec6270e7a07fc00c81f903f6004c00e8071094e29c416887110e461d2439481e700ca1bec32c866702b204ec09e874506a61d2a00ec01d094f12f42a48d270c4e1cf43918749094e1d3a00ec4cf03fe07e40fd892d14e20b4438887410e4600740b785c1190d00760fc81fb125a29c416887110e46079c313873d0e9200743a7863118e6144c5bd86e118de330a393cba717411c1e11b8b88899f133c0ff81fb0ea21cbc39987110e0e0b4416f8727058e1cb2267c46f08ea133a3a8c6270e7a07e40fd892d14e20b4438887230e921d444eec1e70c5a01a45bd43ff828e0ffa00ec1fb03fa189c28e8277039606f439b85430a921cbc0fc801d002624b45c5817b13ba29ca6a0c4bd0a65286650c83209a7303140744d0f97ce30f411a8bb69a032f8c11a8c368ccb0784179866499b307fc0fd81fd038607141d34cc9802611bc1a84bbb93622eec524473f839609da39ec0dd0a4e3032313c73f0c4e349439e46278e7a07a439f45f18c4e13dc2f844cf8a92133a644c52104ed31be11d824117111f36135827c8b731f3427b87d08b5b16b42dc86249867186430585ca8977164c25d4c0f8bc6179c66c41dd8862111c21d897083b307740ed81d90f252efe4428d8f0ffd1996319866497531aac5694307860e2aa25a4c58f16912dee0628d40949b360435a4123949a048a140c63b05012d560f08ad296930f241f4462185ea1c42171c4c705c6188259dcb2f16920a8c5a74343827a0d0a51fc2ed05f21c7a51dc2df0e2128de31580e894672ee45fe825d162128a60e48624944f098c5854a098a860a12164c597059127f660782a318751196014848508ca))) (q (ReplayFast.packedGroup 6 0x16b61168d610292046a2d2c6110c0e17322ccc03d0b1f0e84326458d83d632322c0cc7d026115d6249839f0a190fce1f98366810b05c40b080848ae705c40b0811a8adb058c0b9811a8ac32bb42d28af08ab307b40c681ac8aa7245440589230a9f144c320450f8f9e227445082df0e3d141e0cd85058cf6140e01585470caa181227fc19b161113d6243802f0c79139624284871701138e2738a1e89af187430785ce8983136c4f444b996da0ab45e244b38e522caa250c1b70529059e0b384a1162a09745ff44a184be098c57e44678a7a299a209c419094d0d1618d825882530cd4607811e801704040cd802b0016197c09440078906136c1a284130a9e1ba423386b70d92001a24cc6bf055a0a8460f445586420704195419f95ca066c599416795ce2f041308b94817300e40ad8167010a115405c819f009d12560de8d3e891f0cdc0a2811a88b307b40d9442383de034408d437f86fe179421183b288af0c2c37c44558cd2021401c8d4b017111466b78d1902f5113606a8276889709ac278442f80b2015408d4429862e046a20ac01b02691026047811a856b122436c82b487af2cdc53e43d38aae072202dc861108e1c7c16f88488013002402d40bb801202ea1e6c0090b590f260048c928753002439a439b8012225a1c2c00909c50d7e004841484b7002412d4343801223aa075c00901d50cce0048c9882eb00240ba4331801221da197c0091a450cb600483a8861300241eb429980121662144c00906bd0a1e0048c46810b0024042427580121582132c0091905084e0048c5e84230024645420b801230020eec0090971076e00484c083ab002465341d380120e120e7c0090941072600482108383002419841b780121b020d9c0091b09043e004810e835f00246b8418780122fc2027c009009d06160048274830700243784159801219fa0abc009096504f60048cbe8263002466241218012326a082c0090209047e0048624823700240ea411983d6126c0be410b85320e5c29a40ff8012067c09840cb8012016c1b440c7843604aa062c9a71471021e239846d09a101ee480835711f901de0068d4880173244362800a80e31c2c0d6400799d6001c1e94043890e0a8c2ba40098012031c0e981cf0382072424b807101fe042c0bd808700f6010c4c289b302aa285c2df8cfb09ae1cf40624043808601dc67d80ca810f0024043869080f70024043845500f5042e15880c681ff245c06340cb8432289411d897a80f71ffc442842b110501c60ac80c68013031c22b807b07c200245d184970fd626ca004c0c700f60f84038800902b20e844ce407b818e18fc24b807b0fd626ba063c60d0c2a031c06585fe818f021c07f80c70ea503fe22a81dd01fe1094217882c81ff11540ee882b087220a2063c08708aa031c1e6881e818f11544d440c5810e115448d891908562022043c1c90382021c51581ac810f021c09080c5021606ac08c86150c1a11544de80090236031c3f58497092617fc4d189b51341031e06380fe8237042c08c8009133226240218455084a0f7c4ce89a300ee125c2288041043208d44c9872510a20a6c4c840cb873e01c2062c0cb1236032c08d81190356042c22a8963010e03fc0638d3709ca04f406240c78012031c03880090736265a08dc0cb08aa258c08581ab0232021c03886150c1a246c49e811f0bfe141c24a89670c66046a09ec2031109046e22b896103061fb4442820305ce046a08fc5fd1a2a03fa065c10b03560464043845501960c7c4de84ff001226641ef899d134617f422880ff132604f449040cb821606ac08c811f019626644de8008827b046427f80091312268c14d870b1321047e22a842f124206ac4a181870c56115421789210ada04640ab811f08ae11544b6811903061fc40b7899d030a290208fc1d3039e07040e48993143a00242de8a16810f021c03881c103920e840d64087827a021c08c81ab0216047c45488bf133200240d78a1505ce20f20d7c1af11ce172451741af8ad628bc2288a34830f0b9c44641858b7e00220c1c1e10e25055e22b8581143a1024520413d810e11542128d271179021e22a88d7027a237c46c80710382072422c88d1117218d404381ad012a02cc34b8786810f22e422b88d5114a236431a831f116617640f48087115a073c30d811902ae0b2c1438a4c82af115c46a88a50c6a17640f48087115a0b4463286a50d42199c387869906861ad43df82fb11ba1cdc10582a3023504f621488d8823f115c22a88e111c60f2446c40cb88ae11544b78971079225aa043c58f05a60a240d9833e80e31a24109890f027a01c4043873280e3115422b811f197201c4109868912aa232c22c80ff196a032a09ec0710c2a183409e411f80e21854306811f027b17fc3a341218306123c27f411f88aa115c2ac8733010e01c422a82130d122554465811f01ff03fc0908743133e275c13089c0824326dc13180c4823f1ccc043845504261a244aa8459196a031408f8413140e06ac15089ae823f28140d582a1135903fe4d089891332097c209898e818f104c4cc40878382072468a8499035901c610986890cde021c24880c70e661bd408f807108ee17f428740718eae01c407f892e823f18540e4831f09ea0c72038c4910c4618540e7860d0c360b2c16782190b1a01dc281807081ff) (q (ReplayFast.packedGroup 6 0xb6c4584373806a260411989c486af2ecc61b82411549031601680c485f30be446182f30f850be617a82f90f790b761ca8b10836720cc3cf82dd1061039e11e8231150d031e45a8d27119500760738639018e00742a1853f06420cd42f081c10c3606cc10ac59f0809055e01a8156803b031c0738639003a07bc1dd85430a7e0c8419a85e10366051422841b385fe16ec2ff401d81ce0024181801d03660bf2063c0e70c72002413c81ed07720c7c063830305fe0eec077853f0a92123c1bd821506a626ac14c4215831e32c4168830305fe051430e8215107a239c46988cb11c62384263837306ae310a10ac711116a109c45e40c787720b4413c8009042a133c17d816f08060eec07b889f0bca031a267c21501ce07b431c827905fa03bc29f81dd0bbe176c10dc337080e054408d818913f2096c1a989ab1b11085607381ed001200740d982fd01f203dc077868102f60684037811a83670cdc2cb80bb042a07e42fa857b0a2e1a42073c1b30655029e05388bf113620f445788e70436131c07340a78e2222ac4618833014e2262063c8cb113620f445788d3018e238a0d9c4cf064607bc07b80ef03661a060ae849a8c3b26ac6cc8364899f0eec181832b0c7607b407b853f0c3a16d468c834b035a133c25346598f7a01ac41946498ab20c8a30ec5490c760bf42cb8d0d0b95179638888bb1156226415b88b68a7b18ec29e85b30251178e34d864880170f84005458b87b6362228ac7b110d20b7442f44cf862a0c9c0c78cd6896f17340bb821488b710ec21c880288630e0c4aa894d0862206a1c1c81d070510a621487fd086e1ffa214c43b1525106617b858a8013150c0044401947e100417382ef0fc1100638f82f905ea1f1a1f9c4cd15c90cc663e8128865b0cd408d405b90c2016a18dc25f04c62c02188c5e3166906463878123047a08dc32c8a8a82572afc11e8bd480f7293c53b82631551002607b819104f21524095800907760ee407c80ef0a7e03ec67d863b03ba165c68c8311064201ec1bd81ac8623070418a81ad065501ee0918aff1a1a165c19b832109360b3c10c805d00f6059c1b7833083230024095863b04f214fc35281dc801303dc00440c786e6031a004ccfb02560eec1dc800904f203e407780fb024614fc2a4863b03220bf457f84030e620d341a5835d02ce0044236836f07b20cb20c8c1230e1e0fcc68c8d0d0b9a334430e85910b260d9420082950d7e0644149400981f2152407d853f01de09e4095863b07760ee4340833500120bf420c831102ea0c6c30d40098d0210a437a825500123464686840199a20f442004429866a0c5c36044198b7613bc12b800f19010c461dd80f90a9209e41dc812b0c76172c2c98cff06ca1a04114861d01f6095417e80ef06220c2c08d815d07a210045c58713136231bc206c26317a51006427884710860adc42643f3848608f45a983d795da09845cd433186960d341ae846d00220cb41f883db0832046a196cb1d179a097460142139126349c43740098db20cd4004831b04260f3430d8cd0801300241f9811a84ab34342e8412b99f603ec2a5853f0a9203bc07c827901ee0eec1dc845b066e09541eb848f0256017428a8331065904ae07c80f707720eec13c80ef0a9214fc2a580fb08b609541eb848f15fe0a64202407b82ce0f4419185df080201ec69388f1124224541b9812a880323ec693890e8533051419b859f1b120a6408f811308010f5e2078afe86631844109425587ae095419b86a506221ad2161c35300ba12da12ac33704aa0cc427782c287af0cdc1eb848f028a3374198842908090f5e64a86810852103438587e7099e0f5a214c33708510f5e3858d190e4a17941eb87128e4b1c943d043d78faa098c1eb47258f4a0bac3da471394fa098c52a44cf899e1ba65e9824314f910a60a884291965116e1dd86e905fe116a200c1c3080210641ed453b90ea349c431445b81ee1c3c172845b0e25016e02d871f05ea14ea389c40515fd1c3e5ef870f04c22e4a387cae504be2bea385cc39144e2eca374c27907761ba222dc0f9028e346422d46f594e20e2c3788d630636089a340c2550d02094a378ca710716055c11446e9869a003c12b846b06951b6612a825308e229e2320c6411a751b5e04788128d970c2c14984770495186604782588a1b122428645e3807205fa23cc31d0bc611e2305c6190c16173a311c62306611b262b686fc8d4b13bc35246c182361afe08684a08d6f33d418e42d78ef20b5c3af46b582360b0e161811e8d4b0c4c12a427584ea0f62351c00906d5089e21782268d4307b40d6469d8c220c3c167469983260f52165c611061e0b2a152cbb9173e0a94599469780620842058c2670032068c05886148c6b2edc31a8b648d2318dc0ee468b8ebe0b743bc468982ae08b233fc2c1023d126635f8499148e2f5a337c40f0cdb334420345e783c61d9223cc5e708f117962f28abe8ccf09d432fc10f07b119062ce859b08f118fe1338019067209341888c75023518f664e861a89db13b408f4635854230422ddc5af0b76047a1cdc1eb0735189618883208a13142423c46238622046a2fbc5f70bf6047a30dc5b50b8e047a30ac33918ea108a1d5c3ab1961183e63e85cc8c1b057c0b4811a8c0b160428545e582aa2de22eccc4107ca2d920c8c1910235) (ReplayFast.packedGroup 6 0x359c098813981da2ecc2a18c3918fe289a098c0b30182359c064c0ed176631fc585826304ba30e40648bf8824304c4132840a81c70ce413d40c18166038c6b38121027203041d18a7d047e152455e40c1824218ec0608a710cc233940ab81dd045209ac2a1849718fe2bfa060c1210cd204fc2ab80c1081504fe2d58373039104e66b38009024304e4073823d047e048455e413994fa090c11b8bd317120486245867081c7038c0598d67024220bc42987a10eee019c53e81390cc2339409f863b03ba1b6a09fc06710aa18c42ea826304ba2afc0648a908273019c4178d6714fa01bc24585b70b56119c2a4811f10aa0e143188abf04c61752090c0e30cd202cc090866119ca10040ac87b10ebe04e43d9863b03ba1bc209cc1e719ca19842b48c730dbe1b7437086d10dda1bbc09c87b70d5a15ec34885890b2a31f43d587a30f5a34f41f4813f07d62d243d483c706aa0dfc3d7413982720a320accce50cc215a420e82e910d213dc24884d70c760772090c0b301c616ac334806f024213240ac848b00de0f4c2c24121891601bc53380870e7a0482071c00901c620bc42987a110aa078c3188a1b0dc21b9c37786ab09c61984672834110b21a4436d434186822122271c00910aa12f4297853309f2144c42583b71099038e05980e30802138c3d88d270f49138e67286610ad20ba443484e309ef1a4424844e385d200240f184d790d621bc50d84f70dba27bc37681398c0617c2071c06f0b5616dc004848b14ce047c043873c816702cc09c80e305db03b466d83570a322dba071caa518760b5c0718c390a8603b466d8bb3187601bc37c82ad13fa2d840848a23161609745fc8a4509c60c2c2fd826f0511038e55282d701da336c5d98263161603dc3478b61055a1c7c42987a101c61dda16bc3a31082002452184d5186d04e617880b38c16174426b852d016630ec55285d102722ecc3058663172230e42f782ed001218ec1d181dd04be098c5fc8b0b0d9627f43b182d685db03b426884af16de225444986b910dd09a62f78aa88257123460540b38ba2135c305852d0166198c20085d102722e4413482d702561d8c56085ef0fa20bcc48442d790a61ddc42c87a10c52019c2ea8a7d04c62afa134c663172202cc20085d1027229ec134820305da29f45eb85ef00d21da2134c5d10cc6135c14281c90b2e124416b851504d21e92296c541095502ce331860b0802135c2e8800909562e4430585d109ae002425581390166142c09585b905e6242427b89048a17214c69388488167174409c84bd016629ea13ec70714f902ce004832b064602cc17682e70cda13dc3ef40b3801209f405983b715fe14b418587cd05921242255c6d90912142c26884ab0bed14b63db87b30f621ea43d284f703d2144c29647378c760a1237cc4d50e7630da14bc10d052d100637c8737080113ee2a4828484fb21ec27d427b84f6002413e46b596761ad415082ad17ed1c962cb8724881b2c8c2068c5c8e4b23e4392474b9b1622423a4cbd516f20a8460e4125824a207a3a3c48718c51d1618983228e4b1c9409847438bea073a2f5c1a90346046a086c10d0bd5041608281348b97165c2e5469588d211cc34a46f18f460b4c3d246b593c22e722f9c6b50de112461768760870b12441c285f30a151c9611284ba865b1c94196474190921c44429473d8bea1612209c413099d1be645087b905e620ba29ac5350df10cb63e482f311f50a4e55b855b02230444086832d05251cee38f84c7188913a627483888e6f0bb417387bc8e6b0bb417382d50fa51cce31b85cc8e4b0bb417387d689db298413244e989d213b2200c8270f3d0bc6200872505e20bdc52f42f185e221b2394c69105f91c762fa86108d130774344471383ba0bf237ac4ef06891ad626386b512891bc635a886a8c1f18dc307450d837a0eca13cc20b0a1906ce13c81b28db311c423584d084f309e445582e10f791b0629a83268c23184430385ca8d7f219c38888848d6b1314261886c8d4b004467741298c7604a2143c1eb050d02c60e686be815b02b4058469b8c661c72213c563084d0dfe28f837e88470ce421141578432055a340c2630ecd13860f58c528417138410546478c8e1f7448182ed10d119b617382ed0fc5191e32382e905ce1ec2323c7cb05e6214a30ec56513fe1be22c0c5810c86135a2f5c11102350ade440887d10ba0adc4224195803606544df45e58c76173228bcaeb07262f1a267c10f04b5123e51087c314be230a0acc1590c85116628b811e884310840f7842f084608aa05fc039017d0bbe17782271185109e187829287730cac22c832284f30bcc16d87ba844f0b9c17a871e84370bcc38842158e22239a053c7110f8100765cc8c6f17de08cc5e9400980120be410d85490a9603ec29f80ef01f2007413c8009044e029c0a2891d091e339c0d0832b064208540e040a78772029a113c227066e0514684891d071707741658329836e28c2113ccfb044d086e2a4854b01f614fc07780f9003a09e4004821b05f320cc693883c8437086c17c840f19f60d5a10dc4270652165c0ee85cd0bea155c19583230c8e086a194c4cf044f0e2c53886f1044e08a42d285f5062a0ca42f544cf9ace19b2213c5d106da33946b385970de10eee50c832a86e700d41b98237046225e21dcca891186))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a18dcb5306360f5a250c493079d0c6e18d8b52841b083458b874683ff2b1453582ad14fd045e0ff8116887b07fc21e81df0f25126612f8b02887b07fc08b87dc844b11c41128d9904b21cfa08bc1e70bcd02de3348021022e02da210c421094110e624c874087071674197438187060e0444941c7838e246c4938443121d071e0e3890b0872244a0e3c437087a247a08bcd61022d06e626581b8800f0e3c00340ff838e03fa248c54913d511d60fd85ac866318dc23a41b98c760cc2003c3df000d03fe0dc80fe891f18dc25b40d981b21684381896488ff039c08f40a7814e1ef21eac9410e2225a2087c97707aa0f6c1a98271021d117e04c88a288b702743b6444792e61c444a243ad83ce233a166c3ad059910c6086829087df27e40d6435597f62b02187c3f107de0d52089c11300410af615e830f023d108619a82908707116c5df4149857236ca092c3830842049209ac415026a052408482ce81b70aec15e8319094e046a06bc0d701b50cf619e82fe882b003c20a431982360c6414b43eb87d62b4a092c383024a10c21fec3fd19420bfa210c431085a1114414441d90ca078c4ae441391fe1c4448d44098b0e0a540a0817a87f32a0c5ed823b171d0fae651852e8223044414a43e981ba31c44cd42eb9492090c5764227844e0baa1e9ccf90b990f1e0d08cf48763035413d438583d619aa1c0c44710010dce3c0877905b21dda1afc7890136201a19cc7950132206a193c0e30c190c4613d853f04ed032e1d880ca85df1d0c38642eb90662104175882e85bf023420440b588fe19da057c0b5015e31d2166c3ef06bd0b26462871111d1094619c87fd01321df2111c68b0ef5076e03387a4837f1e1438887888357019c69c418391261c4443741818bc20c82098c2c900d9047655582ad14c9032606482a9053e29d2064ca9d05362a0a060c00d06d501b6064811d0db5011e1fc865e807301741664001800200e41a7817e807f01040ed4039808e0a140008181007e06fc023803918da01b466e817f1a3606ac1c28ce50ba20304330812f03d609ec0e78c0d0c7e185412883230d5a15ec2c98580807306fc01c86610ba20004036818319ce09ec6068321065618dc2bd81308307011c1424039808e00fc000828519ce051401c883d108220fc419883105be1ae201cc001008e0a140bf8d1b007203dc57f403984f6099c00c8001008e0a14673814502fe346c01c83c6812718fc190403980da05fc01c808903de0c42023c1bf00020604036803f02fe33740048669064e060c28d822303d616340978b351a36011c2e8836d0b260ed435183b301260e0457f86430bc620f2111c223000205fc68d8183064e00fc57f83b505dd060e1938009037e000401f817f008e17443308ce50c760db468a81dd0b2a060c02381bf000205fc2e88223025e3532111c047037e0db42c986610ba20024334827b131a0dca023c327001200040c0806d007e05fc66e83d318da163468d804715fe20f44208775107220c441d882f03ce0b642b58222808f00040bf8d1b007e31b419381bf05ae09ec02d82670e162a9461b8bb317c630e423e8029094a011c34943d3800205fc68d83d3064e00fc57f82f887a700040bf8d1b04f609ac1938001007e1b1c1638385870a0f1e02d870a870b20f44208833147620c20c1caff03050c9e000817f03560c9a1bfc83d086e20e2193c009074202f20dfc1bf000206041c242ef907a1fe421f8834837f00040bf81bf025e34720dfc247037e122c33181cd97220caa0dfc0010fd605fa0c0c1bf039a06020c1c83d106220ec3ba8601106d00e60fe803901121b4c63a818280db06f438a403f86fe038c000817f007e17446728d1514e201b4060ccdd18da07ac0c081d30d2a2792036c27b007e00040bf837f0ba23454538826b19ca19840718cdd01820a14528806d0d061a2418e8637064d030613d803f000205fc1bf85d11a2a29c41358ce50cc2337431d81dd0d060c74190403f8002038c66e82ef000205fc01f80c0870b150429b84aa86ff00040bf8d1b048e04fa1abc357149d0bbe257842109f5089e11382ef11410dce190832b049e16021b4cb9715d209845e7425184a209da1abcb0d04822b921aac413023503060608b6e86830e7c49442cd93f60d9424e84b505990ce604f809d0ed5037629380dc85db0ed41b4413f86ae1ba411f813e84cb191453e40dd81ba09da11bc2651496090c11b8af685c309dc13d42d784d6175a146caf10e422e7213ec0f70b3109965868a4f04762bd20e7c28504f603bc13b41c999f612343388a8a82b315dc22f8570827f08f455e413989f22532098cce50cc2174c0ee859318fa27941278c888243093c13d411d89221bc2073c26f1529032639a80c90f8e0b6c3e240c985e60b8447b40c181ce09f2059cb4304662992037cbbd1771012e2db85ab02410006000804b091e2a9417682d68097000417880b31ace04e40644001818202cc6b38131000203b45528bb3186e0e8c01483f706de038433d8c27043e31fc32a8c2d161602041c880a4800304c4060800100120e8c5524001816616ac2db848b026203046b384d1095e2dbc25684af1ace20bc41e879f107e18c40378aa517662f8c61381cf0052019c1c28c39190a12145858c69072a19cc0008c79023a012a098c0c10166) (ReplayFast.packedGroup 6 0x1cc12e807786122c1a039ccfb175601cc54e805904d62fdc13383f70ce6323c0fa8c1906de087c60b407399f62eac240805904d62fdc1388267141e03fc12f80a500e62c1c26c8395191e19cc3798453098a3732039c05103f600c403980f302d605840b88077016e044c08d40a581fe014402c826b17ee099c05240ff97ca3092052cc13006732bc67d8bab006200cc5838b5b054e1b0a02cc0591846029438d8059184607ec4d58c1706de2a7469686cf08d211c43208177183d030e2cb8732814b2a744d58b4a80b301646a78b0680b334ac02c8d2f153a12bc1148a0f010a0e341ca8c250a82341c13c8ccc810b030c67d8bab01fe3094131802904d602145fb8687191e01fc32a8673014a01a422940c3818633ec5d580ff184a00a40708cfb1756098c0c480a50ca2323c13d808584ce09ac0424189810201fc60c844b17ed03fe2578541170d021626c8bf680ef021437e404d80ee013400680ff034a013a065c1a9019617aa078c031104a32ac078821080bf07140c4805e81830d2c1a6846901810e0624686708497092c36b81ac86c70e5c68c4345805a31dc0bc433f806605f2023c04702350cb601082fc864b03e4000428781ba0f0a0a3c1c5031a051a088c15b050d036e06d8110862b00841e24079801201e217bc02105090b9e31482e70e590ba637081b519a50b9e0da8d7e83bf0bcc19f40e983be019c31782f718f603a2105c20b0c09001e2528006842b327423f4205865a218c3d382e9109504c609882f083ff2b2c56d825f159107e61c08bbe81cb196c07241ef8b8a151426a4179805a31a203ac3bd00120efa00bc011002e01d20b7c04d01bd059603380a6821f239438888c0819f13bc12b40cd900e349c40240ad857605bc08d408f842a230a010c0e3011e02b407c81650002023c004802108de059406681ef021e1382066c08f019a033c6a58d3282cb0084047800909aa17241e380ef0c1a1a82075c6d5081616dc276402181f203dc075802101de000404781ef021f05740fc40eb811e008409781ef01de03aa010c08f09c2023c0108cf50d4100860108403011e07bc00482d105f6170444f8559035a0c8c0c58ab3021e0edc67d839f07a62e4464e83d10826059c45384251151043e13d85c70b6a0ef42748bed0c7a0fa2010c1ef004233540bd402183de19ac0b2808f03de03bc13d834302360ee417f81890042101408787090bf217d40ff8352821f0bfc2cf800905a2023c1d383b704f6063c0c580ef03de33ec1a08217021e362402e817904ed043e087861d08ee0f2c12c831b096100860b281ef01de046c17f808f07720d0c168827b19b2023c0c4818b001210141de859f17da17dc173899b07da0d8c1d38021004634341a5835d08f611ac1a2825904090b9e0c7818918d60eac23b858a815b02b413d41f98342046a0a3c61904ed024e242890708a5023e07180f90126023c00040938012024c246835114ce1354007813d193a0c92049c0f903de051c1cf82e7011e07bc0bd814519c234cc13d826700320bfc13d832b01261c740fc8349172223e42dd414783de023c228827b028e072c1a5846d0cbe070c23486a3102e11ac1a6800f00120ef406e899b04b2107c08140938656024c0fc84088123171c2da83b30c36024418a43d386ce36fc1b243a78be6111c1eb4345963a0e5462b4205801213540708653163a300c62c820518ad0cf6387831b047208fc313408f81f2023a186c8851a4e219a184c3a11a89023e07b808e82f305bc19e412594da090459f408f82f20c240778009011e0c240bc830d09ce34dc4be812503de19ac2d885370bed0c360bc830901de0024186808f862616c42e180e304f61b64306826f011e0d1408f431380121352186c179061204940f7866b0b7a170c19585ff06260c820bcc30902f207f600481cd89ce15d20bcc30d01c60c2407781cd02f2183404780e70dea0f320bcc30d03de0734092891d02f207f41db8d0c83fb0c2416b8403093a038c0fe827b04de0f3425d84ef0c860caa0e6c30d024a16940e6430d81c60c24077812503de19ac312860c86130c2448b8309024a03bc0f7830c86b718dc1e9431793f6074420243098612038c0f782e781de00fa16ac2e705aa22aa184c12503de19ac077800904f6099c00c8309065611dc23680870c1d0c5620d84e8861b247467a829307750c2648e8cf502220eea0ffc2730cfd05be047831706b60a5a092ccfb02ca09ec2118321032e0c3418a832b04ce00640f780ef01c6002409284030b6a171c30d85c106120cbc5f685210bfe159c28483bc824b05bc0b2827b08460c840cb832b061a0c54312849101de0b4400482ff074e09cc16084a70bf20f540ff83b7024907fe1958321062a09ec13982ff0582129c2fc80e30bee065c186862505a2002402e83bd071a12d425981fe896b0f443a044b38e22203a1eac3d508262b444c144b191521c4445044ab86ea09dc06e84b087f333e419541678636048c1b78166812709ec04983ba86ab097412f84b2855f2a6c54082a3158d09961aa8265055e2f4a132c26505462a641b78c14864b12343388a67039d0abe1518c1a840b17bc57c41ff98ce002426a82d101c2111c25583cb03fe0abc1868b5717762e2c19285ed15f2081424183f88957154c4814447898e131422343d78e22)) (q (ReplayFast.packedGroup 6 0xe5c5b8839f170200a46428add008a139402c407d93be00a2022c029050629bc2468045046619c45a34029811200a4537807d16e20e5c6b7407d805229bc67d8b4117ca2e0403e84530ce632441318b7f0902022a03ec02914de03e403e4059872602042298059098101f60148a6f19f62d045bf823505162d1a02cc4db0726098c1a28435012500ee24086bd192219f43798947098a331a014cb7f008a00ec56e8059170233ec5a0802900fa0fdc3398c9106de2dac1cf805d043e12841d28b7101062d3a03eccfb168201645c0849300762b74022825d169e0e7c1e7405980762b745bf8cfb1682098c23e824107ee19cc648836f011a2daa01dcb7f00762d0401e804501ee012c2cc898b16e22d3c5c0825f07ee19cc6478cf280a70e341a640458162014c5a78cfb16820114537802906de32b45b54053808a29bc2a48b7f00a62b741d0803b168200a41b78b6b00fa26aa029c543170215245bf84dd00a60984028854317020114537852b08ca0dbc1c980a916d5014e058804514de0904028ccfb168101165f2820919f62d041418b7f00b201445a3823500a62dac2518045090214ac5c080bd15ba00b434082630d26137426d8267016d02f602c800907421ce205bcb4f09e22dc2054c21f16e101f60588009017a1d3c13889b90bd629bc03e80a9016d01f6120836f16d631c403e882e816f150c5c040b18a922dfa054c25f010a2d3a014c02901130c2456e4029968e022425f80290476251c3398c9109020d045c0808d843e2dc4045c39309b602041a28093086a0de2044c08915ba098c12e8b8100e62d3a044c08913162e02044c0f704be16645a7407d857e0b145b3829b0045015e1cb89de809f0dd406e80570955012e045839c80630c44142401583d6008419a818d020e0054018804b02f60d0c0be804f0b660bdc33481290a36147465580de809700c40838015004219a4025817f0a7a0bda025c107006200540e5804b03d623b40c6802102c21c64331860b00fa0c7413b8281016101f6083804b02c2182c01880210cd20a1409081b8809700c400a81eb020e16fc0be817f11da072c245818d066a00843348293063e02a44fa858508f2012c0438cab0a3a095a018c10703d60054476807d02fa05fc2e88ce50396022408c80210cd200c4057864c81130634089407d83d600540c681ad00fa00840f5818d066a1a5a03ec31f020e005468b8141028634cc0f588ed031a022455b807d063a184c4fa822d05c101f6044810703d600544768d1702860cd44fa822d04f609bc03e8c9d0b7502260108285020e18440468089002a07ac476818d066a18ec0e9801c811b041c00a808d1a2d022608380151a2e0224046c03b0935022608380151a6607ac19a8021011a30cc0448737016d0226083808d0c2200540f588ed031a0c7416b8088811b041c00a81eb11da345c0a08ab7063e02244fa881681130bdc08380151a6609ec28e827700fa0b4421c863b066a16bc10a4015802a04bc096815d07620d0a00ac12f025a041c0c6833503d60084334816b002a05c4088808903a2165c69782810ba5022619a818d02e207540f58107025a04bc0b580210cd2035c00a811101120c7c04681770cc6303c0754177832a137c2ad855f0502173a0b8c107000102362e88ce519c60652044c1eb066a0634083812d025e05ac044808d073600020b5c0210cd206bc59a411385260c72083c18d066a03fc096812f0762183207fc18d03d603d618481ac81e7131443340db84de14a205fc021060502960108009014a1e9205ccaab05462a5a05bc1b701b50296435841d10d1028631782f50b510216135827a80ff09dc22681bd03960cfa03ec01b001e0934226407780a2016601b8cae806716fc26a402399f62eac0198be1004608d4611823300b1008e0118076809b0e846b74023804601f46b78a9c804701fc6128395009a33ec5d58485004619dc660867319220e5c60c8081192e0d1421a8cea80fb33ec5d5804d004619cc648802d0cf6195433b8cc100fe309424281f71832087c03e8c1680ff008c33d86550ce633ec5d58543009a0e7c2498be5079e2a745fb8029010a038407b8b0700fe0d3c050819b16b502165f28a9d0a860e7c24983cf17ee32444c58b0707820e9403e8c17043e3064041c391010501f61b789df1845008e67d8bab0046308c2a4807d160e114c6128085039a2fda042c085182633ec5d5807d160e114c612802d04ba081c1a782a716b502160118c230922307a03ec023190a308a011c023009b33ec5d5804d160e09741318bf7184a01ce1cf85430941013667d8bab01ee16645fb825f13163092011ccfb1756120450783f7128e05e44f38a9d00462c1c5ad80f5074202e402689f2806701cc611803300b30a0c54e403380b2283c0fd827300e6308c257803300fa30940428b070c9e01cc2a48c2280fb1504244820b1a0d00ce0398c23095e01641358bf704e6099c5078033160e029454e800100fa30942a08d07056a0cca03eccfb1756304c11e8029090a097c26e8c690ce6323c0fa8249183201f41cc80bf020e2d6a019cc1300b209ac5fb8267016e2a7402880f300663092079c073184603e42a08284816f01cc611805904e6283c0308001048e0ccc0428c250a820ad2042c07318460e54042407380b209ac5fb8cfb1756) (q (ReplayFast.packedGroup 6 0xe5c67d80b3000e0f940254007816604041f18007055a066c04b4007976a2e145d781f3000d012e04a84ff1762098c0f4400b806e02cc1588027069a2f9461a8397185e002c15686bb176d009e0138aab006e02cc67d8bb901f2012c0be858f0261012e67d8bb9005e2f9462081d5006e0a0c07c828b17d206444f386730cf631e432a806f1862087c0258c2b16220b74110819b04ce23d42788bfc80df2f946208cfb03aa2ee414180f9051606444f3867719820e3c0d18cc707420d62013c02719f62ee2013c2010166009c0658c3f190a1234588817d0336015c618839113c6195c37b89df073e31040ea8059198e047403740cb987602cc24082410226087c61881a3074231fc234897f0196374a0d1cb1102fa066c1c8834482fb2c441008a3304c601cc620413197fa0804519825f13163102089c36f185502ce67d8309159e2ccc1a08b65016601645af839706822d945998309159e02cc02c8b5f043e2d744ef8b6302260dbc53240b382621524059413196c6044c0d140b3891a19c414180b2823b14ac338411396ca35bc1cb8b5f01f20a2c089805919f62cca089ccfb022502ee05d8055023902ee53b849f14b901b61788131001219a412680bb0b2e01b2098c2d1050a07b418f824d04f6021c068817d070204c2126c2f1003218dc1688a8c84772034693881a83232fac61f41778b4a077207bc02106060bf42cb82bf02ee0ee206dc0f717da036a07bc0f70649036e00480db19fa093407780fb0c26008411d832d010e187c15d821709bd043e4728d27118103de5f680f70922094c67e800901b612a45798511170e03e425e8009021e215c69388c1032221aa087c0210012191c3878bc3014e043c33288be84a70084126819d0012113c07b80ef042e26f424d83b8849b12a40048b8681cb039428042498a7e023205ac48509ea17bc05a42458a2e2f52119c67908c632da0aec02f09ea19ec2a386730d8a0ab41228d29086a329202ac2a700a904360ae811f003608cc08640ad815a0a4a11dc5bf060508d65d98c3916160164616423384da094a114c55b1aba00662bc857b003208a42fa816b05620002114c5f50af215ec0ab801984f6099c00c88f882bf003c1ee415d84de29a20adc15d02b6057c000422781d222fa10dc401044e086c01a82d510660b4c418421b905e2284200822705b600d444e417b8b4a05ea0d1c24114c9032e0d180ca815302a4269421980d621d210ac35f119508462f6832a83d30874156850481e7098c1fb40a183ca028206bc0f301ae221401087ab03c20024443878f0d5204e6371843281af0024079802101ae1fbc10d896681af0084079813901ae0bcc69387ec827307a40f087ec81af03cc56986a70dde1aa437180d708661a6c4af83b702722fca06bc0f31072002446d863300421efc06b86a90dc610cc46c40f380421f64004893f127a078c45c82111276144c0798856842300843ec893d03c6002449f83b7126613e450d86e10dde2fcc433420d8a9200ca0c0c1810bfd082e0ff826104c62cba103c3f5041907d612e81f483f7066c59c41df854a077c01482a10045077e151872283ab12142418bb883a7014403e825d04c6074a088c11100520f7c5b941d3969a0f8460241d187e60744118823f15ed0746576823915bd038e0718572820b038c08241cd81c61b22065c0e30195011e07180468373038c16f40f181c603c20dbc0e3042902b607180ac8123038c048403f81c600fa0d7c0e3086106a607182bc834b038c187419581c60b320c4c0e3065102a607180a8830b038c13a417d81c60a5a086c0e3021905ee071868882f3038c267417781c617da0bac0e30c4505c6071856c82d7038c2dd416581c610ba0b0c0e308e9024e07180928177038c05d415781c60f320a1c0e307910506071825a827b038c199412181c605d208fc0e30511046e07183468187038c09e408d81c6047a045c0e3023501c6071866680ab0aa40144035826a038c01a85970bfa17dc29b80c2806b05140e88d0905f6165c0108055002a0a3c165832b0d2200d467e80c2806b19a42bd82b3006a0f0a02ac0e3028a074468482fb00420c8c190863703d602340e2805500e2184c0908289002e2472038c0e30c6e165c33481dd02ae06142ff808b0a3e0ea4038408d81c618dc14b808d07f5030e17d80c3026b0cac094c01506450486071838a80cb1f5c032886282332294454843b084a033427e88a6822f038c01081730421028626380a0822715fc5a1411187ca0f8462a4107802e0f6a00fc6b506aa0a3400f82610e5503ae682846913e101261c6804902a62bb2024c38d0092346456c404981be087c589820109e60e346b78a57009234341ae834d06962ca458e800f002211ac23682ad070e0f641d283e7020e13d42b780eb1775041e33986790d5e1bac1b084610dc903ae225831a81bf0e3c06f83951635037e1c68d4481bb03dc3264059890a016206dc4eb01b5035e0f081de811b185c04640cf819e34d205ec117087900d60048669043200d431c8458816f07a40ce8021075902c619b87248027004c09a40a98bf20bba049c5df066102362b183188117190c5c8408985d23442041cca904c901f603e802907c22c8203ec3df07ca2b52028c05116820f845e8405187be0f9459c404582ca06fa014c05100fa) (ReplayFast.packedGroup 6 0x3b41688009003a047401d80fc803b03b401089df00c602443088c3301f2010c17e807501a6054c00e82bf077103f643a86b910c5024605f80ec80c7008420780ed0b8e343468c80031a8a018c03a8bed01221a8407e40ed81f200040108407000601d4069815313be0084076899b0a4e103c1a6834b020e0034007846908d60e2401d80f914e203ec135822d1966362420b818681db03b468689df00420024207834d06961bec006800f08d211ac12b822f039d03b6686800300ea034c4ef8021196605446c481150aca103c1ed86fb0766105c076413184521b32096c1db0ef5047e10082630c6a0a9c14d8b588117022c1ab41198fc611043cc4095812a083405480ca81ef02a41068000812b02a41068283122e05fa046c0d519d101f61f6808c80c72824004806303fa073c07780f680c70024291401f803e0a12028c05104c601f200fc063003215242a1835b0c6e0c7c184853f04f6007c06a818905fa02540af8132812b00641ad80d505fa068413d8cf9008210540aa8012803f33ec2a1801904f6018c2a486850c220d6c49282d10bb6177c2ee8637063e0c2429f83ef049606b400f81c5080605e4027816719520462031c0190a92150c342861106b6249416885db19f218dc18f83090a7e06ec0de81eb034e0bf408f82cf010a33ec00fc01f09620254091401f803e0e8c031411f823e272400d8c9d006104ae06a84e080bf07146a9402f895a017c0d686a1005d03ce0798142823b21ac693888e81e70a4407981ae82130a34131849881d305742e8811a811b0d941b3847319e1022e175823f047a295a024c049164d01fe0848d8301aa04da023c07f023a04aa011c1df00460aa4098403b861a056401d8437085a21a444685df031e13f40748009004207b444787b1107a09ec27c81e101a2022c023812d0c6e02342888530825b1ec4434811b0832222c1f88151025903a60c785df071a03a40f588ee81d31dfc43487b101d2046c00c8a09172105660ac815b088a22120adc80102b30e34214412f876a20da096c2e50602005a089c32102b20caa06ac15b025a04bc0f5827b01aa044a0aec5a7002d056667c81c082ab09c40b28160822f045c38d405f8386017a0a6c497147903ce00480f281230714048405f8316017a099c525044901c60d28070808f15740234131853e0aac5984029816600a411f8239165900a659e82311689008e0148023053a077a095c45f0f19047608e807e824f026c3c5809f0ee5047604d809f0f05046e4488d2710d9044e0d0808a820b1f5c10287110fc9002e29d89df0a9635bc29f8105020e002c000840f1ade34641a6834b00ea05fc24a800d002211a41d98405032a3624116410580120412085c1230e1e055404b410793be35bc0838d0d02a63464001834b069a11b40068011021618dc31d8315080e071c1e8829513f201d41e2815101d9042e2d286fb03ba042c0bd8a711095042e21083d0820f277c12a410580061a340004101804204cc0f6810481fb060419540cf8542033c54b40f38a3a146c4c340f1868203aa076c0fb023503ae67d870e819f156c11485848137026c04e80cc80ff08ec22d80cc80e702dc0ec8810802f03ac552807701e22ecc07680eb154a03e400b8d0100e6033c4ed40178cd2152438d824708ce1b6400b8cab04fe1cdc63e81b700fd01ce0398543050e09fa078c0eb154a03b468f40eb80c20002067c397074208d2065c71b000102e605c8a768183192419540b5893633a204bc20b03fe2cfc12e8b4c812b1d8c64f406f801204aa029cdab09e900ee42d889308862212001cd451252277c68c8053007634341ae8c5b18ae000c6b78ab88007054c5e7824102a62f3c58f8b7707ca066c15684f50cf6151c32a8003043e312c1c880670299014e1f680c0807735bc68681531a8a0d744ef8731074a0d2c234834d001a0dac1f68095001e11ac23d8d1909e600ec574821f178a0e4c02881fb047617bc38b894f06d20c7c12c403b9a1a054c6a2835d13be1cc41d2834b08d20d34006836b07da025468c8c67043e014c0378263007631245578b6d097203cc1f2850680df014c58e807d00dd00ee131837707261af433e803b043a2dd204acbd118b22c8455d80f3043e19cc4a88c4c80df054c5748b2115aa294c10f85ef055a09042d18b190cf2136c37580b509860562029c38f072a087c58c40438e520c0a017c50d0785002e0a98a70800f001c005804d19f62b92005c309001602cc100800701f20a2c14181d116120f840ae82b1004d002e059800701f20a2c1418be50562009c005802f0cf21bac02683e50bde010c582897719ee35bc4fd810a805f0ab4017820701e21332005cbe506122c3a003c0f905160a0c5f280b3012a00ac00382b1004e002c1008487055a35bc682838d072e11ac2368053187a2f9c68785d9187230bc1fa819b01d619cc1a28127185231e438780fd04421b5c68583db04ce0734067405381660ab4131821d0cf6014c1f2850280a7066c059400b97ca002c025ccfb176d002e67d8d6f072e001c10482b1004e025407c828301662ed40cf8baf07ca17bc0408d0508da002c35283db082233ac67684488017341423680070562025407c828317ca002c4118cf9091e208426387fe8017227c0834007806e014c158800b01f20a2c14180271ade)))) (q (q (ReplayFast.packedGroup 6 0x24ac032823b001200d2032c05b013222d2021c10500b624d40f38065015a24dc3f38042815b041402d8935003224e410280668113022400e40198c6e0d0400c801f0301014e15680528157032405c406580ca016a033c06705cd02062428ccb04662442039c32304f609c434e405f802a007c191401b8a960922004c08101aa0d040f5807300120c2431c81ad0036062c05580750a360dec13d82ff026602b4095872f0b060ff44f6805e815b01cc18480090c7202ac03a851b05fe03540f581ad080a000c14c40ab80e618e41da80d503d60c240d68009010209ec17f851d06f602ac202835300ba0a62055c0d503d601cc18481ad001209ec31c851d068204ac03b8583028d02961a084b10e3e1d04263840c8103035407f407381aa07ac191818d01e9018e04080b700c601ca036c0a50476233404c806c80c70794031404d81be3172007c00f0099012e007804a808b003c02240a9801e04b200fc00f003d0296007812680e7003c0394047801e011a051c00f042900c60078030813f003c05e409b801e094204bc00f06e5025600783388127003c1114089999202ba043c00f037d020600781d880fb003c1d14079801e1dd2038c00f0ef501be007879480db003c3cb406b801e1dfa031c00f0ee1016e007879080a3003c142404d8136027c3b8404b824e094404d809f05ea1dba022c0bd011e06fc0538045044e010e0448974806f0c245274035828a001c0464033801e0f12004c009009500be0f5805b0c7600540794007802e086c00340178d76005c158804d0066152403c8543001235bc01a802f0df60ffc2f285d10b4a0ed42c8816302e605b401b8cfb1a0a0e5c5c8869908d6064c028804303a603640d68147056d010e0dc80431a1618fc12c4051867a1b5c08b4043837205bc0ba40178086016c00b404b803e04a2021c03300f234c430482c70086150c0198079009a0c5c57f4043861632ec185810c806700241454017809a005a017c07911120ed41b684030a99005e078801708d6341200bc0791a161b5c0b88016800f01e406a8006804b22d4466862111950086020807e803b035405a401b81aa227a008c4270bfd003e007804101de0402007ccfb002200741d0839f076e03e4004802f00363534054800d001e059c02e845d039d003e00d80110042103c6a6800f01ce32740ab401b806600bc012801d07420e7c1db80f90042002400d870f0216025c08485ef07ca010c036804b0fba1e743f987e90a9e12f4261835b0fe9012e69387d880871fdc69387e2803700741d0802f004a0e7c06082170086181c2ef8c9d0036050402880d6808700741cf801100422e44207403384f603e400e839f07420094008802f0922008405580bf0b8e03ec06883b701ae014403e807104de059a017c009021e008410d8bc3014e131403583710d661ac435586e116aa22fc0f18a1a802701ac0534011803a0e5c00483250026036c0378313005e021c06185b30022052c2ef86c080230c94009820d03de347400889bd01b6061408880d680270c9401082fd0066004c020801d0692332419283a1076e008418180c1045215e416183d3016209ea019c0130082007419283a1073e02fc3088b910181004e01980d7003a0d441928d4d072e0edc308846d08d20084196859700861a640888db700260404068822a808732841618535029d00ce05f8324804b009400e83b70042002408e80a51a4e1ec443f81e10d3d009601282d1003a0e7c07c80090392009400e839f01f200cc561823d19f62f62019c0f9003a0e7c012823f048633ec5404025804a0074004811d076e00840218033014a2f2456985130d5204e443f40438f621ae43d2403383c20292012c04319f6007401983a1072e0e7c1c680f9001203840318b8b004a2b0c52c8a81156a020402580c5055e0ae4196404b8f9a048a012ccfb01f200741cf8063076e2e2c02e80250cea2f62012c01d073e0e840218cfb00c6024c01280f9171600cc1cb838d01c209046318c51090e020402581990146194464780850636302410781f519be0a8c133830502923082025c01d073e018c12083a119f603e45c58021033a09ec135831b0095024e5778241164d018e021801d001227ac1cf80f9157e010c031802f891a002400e84d1062616cc1c081ef01b60e841cb80f90fd600bc00781b7039d018e00e80db06260e7c010806300d61e643ee81190856024c3ed40638042067425e83eb0042002403587110fe5012e0108009021e14bc3808ba90cb1010e00e839f01f200240258c3d0702010c67d8a8a808700741cf804b187a03e41d08b0f072e30bc019838d01c22aa401289bd0085012e07c801d073e2aa40198c41076e12f402580e906de30a403e8c3507be1afa025c0f9003a0e7c0258aa8806700741cf80f900662aa404a8c3d00c6012e120804a80c700741cf8033012a30f4025801d073e0e8458780f9155200941c680e1122e02cc0cd8397185e020405186550cf60fd44a3811f026203aa019ccfb001200cc0314091824a2df2031c021003a02ac48b83a1073e03e45bc8bd5164a2afc62e819b0482008400e80ab073e083462e838d07422c940708cfb17aa284c6038397189e020448b80f918ce028c32a867b01de03ec1fa80ad0e91010e0408c410166066c05186550cf613d4025401d9a1a) (q (ReplayFast.packedGroup 5 0xdc6b7851b001e0c2400e854b009206cc00240499a1a05dc2074047806e002c0a98d6f001e0c242a18d19008e022c1ca809103360332023c0370076002a01bc037001e011417e800905a2011c0668033087e22fa023c2110e220064474404585a20bec03e80870032029c1648067117e28dc0da853880830cec354865d0e2214e4382806e804b00cc11d871110ea01bc0348024806f0b440078045001e031c0078009019a1524184854306fe10fc05188e7098e012200ac21b0009004e3898302800b00140098bc2801f003c6b78cfb0612150c2a48036801f00540208c9515ae040c2f48197075e2fd44fb854b0a92112c00d85890096014c007816b0b960bf46b780090136011c1018cfb03ad003e18180090136018c03684c713aa003c04a4053824216d4207404b9ade33ec0058a71007500560208c951ade2b5c08185e9032e0ebc5fa82d10002012c31d813d03ba112c67d800b14e2027404d80150125012e6b782d10002103c19383850136012c03682f5006501060208d6f05a2014c1848549089608dc01d405385a2002a020c053006635bc020871110e9014e01d8d6f00830c242a4844b19f62eea012c03312b221d4037862f03620092003c71b0012001a01ec711043100b60048089005900de0b3800315fd00b6004808c805701745568276800b00141a08aa8800b001467d8a76800b13cc1008037000a00b407b8081151e00b40158917016500ae01680f7154e13cc10080370612293c0158aa1072e00f451c867b0cee19546608058805700b407b8aa709e6080401b8309149e00ac01ec497019d00ae1c98a390cf61954015402d8612293c2798201006e2aac01e80b30ade19dc660802d0f362a3a016c4f3040200dc0028081040200f405d8aab0612293c01684f3006e015c1348d57154100f60208aab0612293c2798201006e001424281f1137a017c553813b147219cc03f8081152e2a3c2a884dd0d86099c4d5857d153d00de03d827d060d001601b8485005a114c02986730cf619dc648865519820014640803d0159016626e839506fa00ac5558d1301650016229867b0caa0014547804101660e540154053872e0162002c00500a6293c1d080dc80a70014029805980b22a82029c397190200f6555820109e60d8c13480b301760e540324005808200f40598a4f01562aac0028aa308ae2a5c2a88052815b07dc55040ab807a293c02c8aa1072e3432040c085027501961f280808057066c01586fe80bf01fc055405b881e032a021cab114aa0e4c55f40338066006449c89350086110411d40438066017c0214033926a016c49b804310c601a417180e50066) (ReplayFast.packedGroup 4 0xbe404780870016028445f4013801e004c195800505fe0c842f0801b0b3e00542028003065618e41da800505fe0c842f0827b0706006c2cf836505a20c242a180a515fe080c312826d01c6075a00ac003001e004c1958639076a001417f83210bc209ec1c1801b0b3e0d942cd853f03520b4418485430e82005457f862504da093c0718d0301050056002840480270014181400f800a0024181400b8e22021c4ee88b6800b33ec0198007003e002c2a4853f0c76001409a8013001e04d4009827b00ba013c0158a710062165419782fd039601ca007c033000e1524184854302ce003a009c0850e8a004c538400f8066001c00a804505f9002e00c8005001e002c10986471a4e18a443280a90c9601c2007c00f003b000c003802c801f00640fc400b8306002c388862b10fe1ec40d5806a801721a43d2806700e100161da80038006003c13d4003800615242a18005009a33ec00e8d6f0016090401d401d8612150c1224003800600740128009006700641954025804a000c004801c804b000c1688024803b041400182d1006600f4019809f020a000c1688040800735bc002854b0a7e00744ef80031a1a346403a83b3092a19ba00ecd6f0001003e0028003133601d2005c3090a86010a002c549006e002c01d804702a600dc6b7813f00ea))) (q (ReplayFast.packedGroup 3 0x1aec00b80070e4e00140088002800f001400585490002005c00380cd0d7601840018d69001a004608d8079107a18b4325812e801b0c240e8819b005100062a4800b19f629c4285800b00020034009801101aa05a401087eb007e11ac0e28d0b0775003600280031aba35340a684730aaa2da400682ec8023004c00580050a9233ec538811b0612150c011801105b201542b080151a6200d41fc40158a1e025c01780990ff500460058cfb0176008c00985490006150c0598027055a2ed41b78bad076a152c01c801d00220caa009c00b001f001402d400b8a9233ec00282d10006003c19583210bc20ed400d85890026) (q (ReplayFast.packedGroup 1 0x3c0018009000a0bfc00082c104f6147422a400384f6000c00e80010a86147404283210656044c2f0891704521ada001c0770003002c2a4800100c2) (ReplayFast.packedGroup 0 0x510016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20086 : (runProg 6 (evenMask 217) (s20086,get4 s20086 0) p20086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h96 h98 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5069 u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z6344,Z864,Z864⟩,⟨Z2241,Z7460,Z2241,Z2241⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5292 u84 84) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z6762,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u49 Z2545 49),Z3500⟩,⟨⟨(R u1 Z415 1),(R (R Z5536 u90 90) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6943,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2778,Z3832⟩,⟨⟨Z616,Z5982,Z616,Z616⟩,⟨Z1913,Z7172,Z1913,Z1913⟩,(R (R Z3014 u90 90) u106 106),(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5176 u106 106),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z940,Z6580,Z940,Z940⟩,⟨(R Z2345 u110 110),Z7630,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3261 127)⟩,⟨⟨Z268,(R (R (R Z5329 u86 86) u90 90) u96 96),Z268,Z268⟩,⟨Z1296,Z6821,Z1296,Z1296⟩,(R u49 Z2596 49),Z3614⟩,⟨⟨Z475,(R (R Z5577 u90 90) u112 112),Z475,Z475⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),Z7026,(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,(R u127 Z2847 127),(R Z3982 u84 84)⟩,⟨⟨(R u94 Z703 94),Z6096,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u98 Z1963 98) 104),Z7218,(R u104 (R u98 Z1963 98) 104),(R u104 (R u98 Z1963 98) 104)⟩,Z3071,(R (R Z4923 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5206 u84 84) u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z986,(R Z6688 u44 44),Z986,Z986⟩,⟨(R u46 Z2364 46),Z7687,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3319⟩,⟨⟨(R Z299 u86 86),(R (R Z5370 u86 86) u96 96),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1376,(R Z6877 u44 44),Z1376,Z1376⟩,(R u36 Z2657 36),Z3684⟩,⟨⟨(R u79 Z539 79),(R (R Z5736 u96 96) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z7052,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u88 Z2898 88),(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u79 Z746 79),Z6176,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z7263,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3113,(R (R Z4948 u86 86) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5245 u84 84),Z141,Z141⟩,⟨Z1086,Z6733,Z1086,Z1086⟩,⟨(R u49 Z2515 49),(R Z7848 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨Z353,(R (R Z5404 u86 86) u112 112),Z353,Z353⟩,⟨Z1402,Z6902,Z1402,Z1402⟩,(R u113 Z2727 113),Z3761⟩,⟨⟨Z599,(R (R Z5839 u106 106) u112 112),Z599,Z599⟩,⟨Z1791,(R Z7113 u44 44),Z1791,Z1791⟩,(R u113 Z2955 113),(R Z4735 u86 86)⟩,⟨⟨(R u15 Z764 15),Z6244,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u46 Z2143 46),Z7331,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u127 Z3154 127),(R Z5010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5108 u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z6430 u44 44),Z886,Z886⟩,⟨(R (R Z2291 u106 106) u112 112),Z7486,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5297 u84 84) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,Z6776,Z1236,Z1236⟩,(R u113 Z2568 113),Z3525⟩,⟨⟨(R u65 Z440 65),(R (R Z5541 u90 90) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),Z6976,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2796,Z3849⟩,⟨⟨(R u79 Z645 79),Z6036,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1922 u97 97),(R Z7183 u44 44),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3018,(R (R Z4795 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5183 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),(R Z6612 u44 44),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u46 Z2351 46),Z7658,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u63 Z3267 63)⟩,⟨⟨Z272,(R (R (R Z5336 u86 86) u90 90) u112 112),Z272,Z272⟩,⟨Z1303,Z6827,Z1303,Z1303⟩,(R u113 Z2621 113),Z3618⟩,⟨⟨Z484,(R Z5584 u90 90),Z484,Z484⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z7035,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,Z2855,(R Z4078 u96 96)⟩,⟨⟨(R u94 Z711 94),Z6108,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z2002 u40 40),Z7225,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3096 u44 44),(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,Z6714,Z1046,Z1046⟩,⟨(R u46 Z2373 46),Z7805,(R u46 Z2373 46),(R u46 Z2373 46)⟩,Z3325⟩,⟨⟨(R u15 Z318 15),(R Z5385 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,Z6884,Z1389,Z1389⟩,Z2678,Z3703⟩,⟨⟨(R u79 Z550 79),(R Z5792 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u98 Z1757 98),Z7069,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u104 (R u88 Z2904 88) 104),(R Z4522 u96 96)⟩,⟨⟨(R u79 Z750 79),Z6200,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,Z7269,Z2084,Z2084⟩,Z3117,(R Z4970 u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1154 u24 24),Z6740,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2525 113),Z3437⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5414 u86 86) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1406,Z6911,Z1406,Z1406⟩,(R u113 Z2738 113),Z3765⟩,⟨⟨Z604,(R (R Z5848 u106 106) u112 112),Z604,Z604⟩,⟨(R (R Z1814 u97 97) u100 100),Z7143,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2965,Z4750⟩,⟨⟨(R u15 Z768 15),Z6264,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2212 u44 44),Z7342,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3166 127),(R Z5032 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5144 u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z6448,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2295,Z7576,Z2295,Z2295⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5308 u84 84) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z6788 u44 44),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2572 113),Z3561⟩,⟨⟨(R u65 Z449 65),(R Z5557 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),Z6981,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2806,Z3861⟩,⟨⟨(R u79 Z656 79),Z6052,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u46 Z1933 46),Z7189,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u127 Z3045 127),(R Z4850 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5195 u84 84) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,Z6664,Z972,Z972⟩,⟨(R u46 Z2355 46),Z7666,(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u63 Z3272 63)⟩,⟨⟨Z284,(R Z5350 u86 86),Z284,Z284⟩,⟨Z1344,(R Z6858 u44 44),Z1344,Z1344⟩,(R u113 Z2632 113),Z3656⟩,⟨⟨(R Z506 u90 90),(R Z5676 u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7040,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R u15 Z728 15),(R Z6150 u44 44),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2010 104),Z7232,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3105,(R (R Z4933 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5230 u84 84) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,Z6723,Z1065,Z1065⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7815,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R u79 Z334 79),(R (R Z5390 u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z6892,Z1394,Z1394⟩,(R (R Z2696 u84 84) u100 100),Z3719⟩,⟨⟨(R u79 Z557 79),Z5802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),Z7095,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,(R u49 Z2921 49),(R Z4546 u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6216 u44 44),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2107,Z7282,Z2107,Z2107⟩,Z3121,(R Z4978 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5278 u84 84) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1161 88),Z6748,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2530 113),Z3465⟩,⟨⟨Z390,(R (R Z5427 u90 90) u112 112),Z390,Z390⟩,⟨Z1410,Z6916,Z1410,Z1410⟩,(R u113 Z2745 113),Z3774⟩,⟨⟨Z608,(R Z5865 u112 112),Z608,Z608⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),Z7151,(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,Z2988,(R Z4764 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6282,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2219,Z7395,Z2219,Z2219⟩,(R Z3199 u30 30),(R Z5047 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5160,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z6476 u44 44),Z917,Z917⟩,⟨Z2340,Z7611,Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨Z261,(R (R Z5316 u86 86) u96 96),Z261,Z261⟩,⟨Z1287,(R Z6813 u44 44),Z1287,Z1287⟩,(R u113 Z2576 113),Z3589⟩,⟨⟨Z459,(R (R Z5567 u90 90) u106 106),Z459,Z459⟩,⟨Z1492,Z7010,Z1492,Z1492⟩,(R u127 Z2837 127),Z3874⟩,⟨⟨Z671,Z6080,Z671,Z671⟩,⟨(R u104 Z1954 104),(R Z7197 u44 44),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 Z3056 127),(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z6680 u44 44),Z979,Z979⟩,⟨(R u46 Z2360 46),(R Z7680 u44 44),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u127 Z3292 127)⟩,⟨⟨Z295,(R (R (R Z5366 u86 86) u96 96) u106 106),Z295,Z295⟩,⟨Z1369,Z6872,Z1369,Z1369⟩,(R u113 Z2636 113),Z3666⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5724 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7047,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u104 Z2888 104),(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R u79 Z742 79),Z6166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2066 104),Z7237,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3109,(R (R Z4938 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5234 u84 84) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z6729,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7841,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3394⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,Z6898,Z1398,Z1398⟩,Z2700,Z3756⟩,⟨⟨(R Z590 u44 44),(R Z5812 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1773 36),Z7105,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u113 Z2946 113),(R Z4607 u112 112)⟩,⟨⟨(R u15 Z760 15),Z6232,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7290,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3140 63),(R (R Z5005 u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5283 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1218 88),Z6755,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 (R Z2540 u97 97) 113),Z3493⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5519 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1414,Z6931,Z1414,Z1414⟩,Z2769,Z3823⟩,⟨⟨Z612,Z5962,Z612,Z612⟩,⟨Z1896,(R Z7165 u44 44),Z1896,Z1896⟩,Z2992,(R Z4771 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6292,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2231,(R Z7429 u44 44),Z2231,Z2231⟩,(R u94 Z3216 94),(R (R Z5057 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5072 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z6416,Z875,Z875⟩,⟨Z2278,Z7476,Z2278,Z2278⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z5293 u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z6763,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,(R u49 Z2546 49),Z3506⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6945,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2781,Z3842⟩,⟨⟨Z617,Z5996,Z617,Z617⟩,⟨(R Z1918 u97 97),Z7173,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5177 u106 106),Z35,Z35⟩,⟨Z941,(R Z6584 u44 44),Z941,Z941⟩,⟨Z2347,Z7631,Z2347,Z2347⟩,(R u127 Z3262 127)⟩,⟨⟨Z269,(R (R Z5331 u86 86) u90 90),Z269,Z269⟩,⟨Z1297,Z6823,Z1297,Z1297⟩,(R u49 Z2597 49),Z3615⟩,⟨⟨Z481,(R (R Z5581 u90 90) u112 112),Z481,Z481⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R Z7028 u44 44),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,(R u127 Z2849 127),(R Z4006 u96 96)⟩,⟨⟨(R u94 Z705 94),Z6100,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u98 Z1969 98),Z7219,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3082,(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5208 u84 84) u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z990,Z6704,Z990,Z990⟩,⟨(R u46 Z2365 46),Z7773,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3322⟩,⟨⟨(R u15 Z308 15),(R (R Z5371 u86 86) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1377,Z6881,Z1377,Z1377⟩,(R u36 Z2664 36),Z3686⟩,⟨⟨(R u79 Z543 79),(R (R Z5743 u96 96) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7056,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u104 (R u88 Z2901 88) 104),(R (R Z4393 u90 90) u106 106)⟩,⟨⟨(R u79 Z747 79),Z6184,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z7264,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,Z3114,(R Z4950 u86 86)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z5259 u84 84) u96 96),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1095,Z6735,Z1095,Z1095⟩,⟨(R u49 Z2518 49),Z7852,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R Z375 u40 40),(R (R Z5408 u86 86) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1403,Z6904,Z1403,Z1403⟩,(R u113 Z2731 113),Z3762⟩,⟨⟨Z600,(R (R Z5843 u106 106) u112 112),Z600,Z600⟩,⟨Z1809,Z7115,Z1809,Z1809⟩,(R u113 Z2956 113),(R Z4737 u90 90)⟩,⟨⟨(R u15 Z765 15),Z6246,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2146,(R Z7338 u44 44),Z2146,Z2146⟩,(R u127 Z3163 127),(R Z5011 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5111 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z6432 u44 44),Z887,Z887⟩,⟨(R (R Z2292 u100 100) u106 106),Z7487,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5299 u84 84) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,Z6777,Z1259,Z1259⟩,(R u113 Z2569 113),Z3528⟩,⟨⟨(R u65 Z441 65),(R (R Z5552 u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),(R Z6977 u44 44),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R Z2801 u86 86),Z3854⟩,⟨⟨(R u79 Z646 79),Z6038,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1923 u97 97),Z7185,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3024 63),(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z6620,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z2352 46),Z7659,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z273,(R (R Z5341 u86 86) u96 96),Z273,Z273⟩,⟨Z1304,Z6828,Z1304,Z1304⟩,(R u113 Z2622 113),Z3619⟩,⟨⟨Z485,(R Z5599 u96 96),Z485,Z485⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),Z7036,(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,Z2859,(R Z4106 u112 112)⟩,⟨⟨(R u94 Z714 94),Z6136,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 Z2004 104),Z7226,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3099,(R (R Z4930 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5226 u84 84) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z6715,Z1048,Z1048⟩,⟨(R u46 Z2374 46),Z7806,(R u46 Z2374 46),(R u46 Z2374 46)⟩,Z3326⟩,⟨⟨(R u15 Z320 15),(R (R Z5386 u86 86) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z6886,Z1390,Z1390⟩,Z2684,Z3704⟩,⟨⟨(R u79 Z551 79),(R Z5797 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),Z7079,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4530 u96 96)⟩,⟨⟨(R u79 Z751 79),Z6204,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z7271,Z2096,Z2096⟩,Z3118,(R (R Z4975 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5265 u84 84) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 Z1156 88),Z6745,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2526 113),Z3456⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5418 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1407,(R Z6912 u44 44),Z1407,Z1407⟩,(R u113 Z2739 113),Z3769⟩,⟨⟨Z605,(R (R Z5849 u106 106) u112 112),Z605,Z605⟩,⟨(R (R Z1815 u97 97) u100 100),Z7144,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2981,(R Z4751 u84 84)⟩,⟨⟨(R u79 Z785 79),Z6272,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2214 u44 44),Z7369,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3175,(R Z5037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5157,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z6460,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u46 Z2300 46),Z7577,(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5309 u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),Z6791,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 (R u98 Z2573 98) 113),Z3572⟩,⟨⟨(R u65 Z450 65),(R Z5558 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),Z7006,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u63 Z2814 63),Z3864⟩,⟨⟨(R u79 Z657 79),Z6056,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1934,Z7190,Z1934,Z1934⟩,(R u127 Z3049 127),(R (R Z4855 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z6668,Z973,Z973⟩,⟨(R u46 Z2357 46),(R Z7673 u44 44),(R u46 Z2357 46),(R u46 Z2357 46)⟩,(R u63 Z3273 63)⟩,⟨⟨Z288,(R (R Z5356 u86 86) u106 106),Z288,Z288⟩,⟨Z1345,Z6860,Z1345,Z1345⟩,(R u113 Z2633 113),Z3660⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5718 u96 96) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7041,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2884 u24 24) u40 40),(R Z4246 u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z6152 u44 44),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2029,(R Z7233 u44 44),Z2029,Z2029⟩,Z3106,(R Z4934 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),Z6725,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7816,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u79 Z335 79),(R (R Z5393 u86 86) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,Z6893,Z1395,Z1395⟩,(R (R Z2697 u84 84) u100 100),Z3721⟩,⟨⟨Z565,(R Z5803 u112 112),Z565,Z565⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z7098,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R u49 Z2932 49),(R Z4593 u106 106)⟩,⟨⟨(R u79 Z755 79),Z6222,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,(R Z7284 u44 44),Z2108,Z2108⟩,Z3122,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5280 u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1162 88),Z6749,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2531 113),Z3488⟩,⟨⟨(R u88 Z391 88),(R Z5477 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1411,Z6917,Z1411,Z1411⟩,Z2753,Z3810⟩,⟨⟨Z609,(R Z5869 u112 112),Z609,Z609⟩,⟨Z1873,(R Z7158 u44 44),Z1873,Z1873⟩,Z2989,Z4766⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6286,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2224,Z7396,Z2224,Z2224⟩,Z3208,(R Z5051 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5161 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z6482,Z922,Z922⟩,⟨Z2341,(R Z7624 u44 44),Z2341,Z2341⟩,(R u127 Z3258 127)⟩,⟨⟨Z262,(R (R Z5323 u86 86) u112 112),Z262,Z262⟩,⟨Z1290,Z6816,Z1290,Z1290⟩,(R u113 (R u98 Z2577 98) 113),Z3591⟩,⟨⟨Z462,(R (R (R Z5568 u90 90) u106 106) u112 112),Z462,Z462⟩,⟨Z1493,Z7013,Z1493,Z1493⟩,(R u127 Z2840 127),Z3875⟩,⟨⟨(R u46 Z689 46),(R Z6082 u44 44),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u98 Z1956 98),Z7199,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u127 Z3057 127),(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5202 u84 84) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R Z6682 u44 44),Z980,Z980⟩,⟨(R u46 Z2361 46),(R Z7681 u44 44),(R u46 Z2361 46),(R u46 Z2361 46)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z5367 u86 86) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1370,Z6873,Z1370,Z1370⟩,Z2645,Z3668⟩,⟨⟨(R u15 Z518 15),(R (R Z5725 u96 96) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z7048 u44 44),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u104 Z2891 104),(R Z4302 u86 86)⟩,⟨⟨(R u79 Z743 79),Z6168,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2072 104),Z7257,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3110,(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5236 u84 84) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,Z6730,Z1075,Z1075⟩,⟨(R (R Z2479 u40 40) u44 44),Z7842,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3395⟩,⟨⟨(R u79 Z344 79),(R (R Z5400 u86 86) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,Z6899,Z1399,Z1399⟩,(R u49 Z2706 49),Z3758⟩,⟨⟨Z593,(R Z5813 u112 112),Z593,Z593⟩,⟨(R u36 Z1774 36),Z7106,(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u113 Z2947 113),(R Z4634 u112 112)⟩,⟨⟨(R u15 Z761 15),Z6234,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7291,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3151 127),(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z5284 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6756,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,Z2541,Z3495⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5533 u90 90) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1430,Z6934,Z1430,Z1430⟩,Z2773,Z3829⟩,⟨⟨Z613,Z5964,Z613,Z613⟩,⟨Z1897,(R Z7166 u44 44),Z1897,Z1897⟩,Z3002,(R (R Z4773 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6316,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2236,Z7432,Z2236,Z2236⟩,(R u94 Z3218 94),(R Z5060 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5077 u86 86) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z879,Z6420,Z879,Z879⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7477,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z6767,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,(R u49 Z2548 49),Z3517⟩,⟨⟨(R u65 Z434 65),(R (R Z5539 u90 90) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6959,Z1447,Z1447⟩,Z2790,Z3847⟩,⟨⟨(R u15 Z622 15),(R Z6012 u44 44),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1919 u97 97),Z7176,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4788 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5178,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z6600,Z961,Z961⟩,⟨(R u46 Z2349 46),Z7632,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u127 Z3263 127)⟩,⟨⟨Z270,(R (R (R Z5333 u86 86) u90 90) u106 106),Z270,Z270⟩,⟨Z1298,(R Z6824 u44 44),Z1298,Z1298⟩,(R u49 Z2598 49),Z3616⟩,⟨⟨Z482,(R (R Z5582 u90 90) u112 112),Z482,Z482⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R Z7029 u44 44),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,(R u127 Z2850 127),(R Z4034 u112 112)⟩,⟨⟨Z708,Z6104,Z708,Z708⟩,⟨Z1977,(R Z7222 u44 44),Z1977,Z1977⟩,Z3086,(R (R Z4926 u84 84) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5215 u84 84) u106 106),Z88,Z88⟩,⟨Z1025,Z6708,Z1025,Z1025⟩,⟨(R u46 Z2366 46),(R Z7790 u44 44),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3323⟩,⟨⟨(R u15 Z309 15),(R (R Z5372 u86 86) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,Z6882,Z1381,Z1381⟩,(R u36 Z2666 36),Z3697⟩,⟨⟨(R u79 Z544 79),(R Z5750 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7065,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u104 Z2902 104),(R Z4426 u96 96)⟩,⟨⟨(R u79 Z748 79),Z6186,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z7266,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,Z3115,(R Z4966 u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5260 u84 84) u96 96),Z158,Z158⟩,⟨(R (R Z1102 u24 24) u30 30),Z6736,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,(R u49 Z2522 49),Z3420⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5412 u86 86) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,Z6905,Z1404,Z1404⟩,(R u113 Z2732 113),Z3763⟩,⟨⟨Z601,(R Z5846 u106 106),Z601,Z601⟩,⟨(R (R Z1812 u97 97) u100 100),Z7116,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u113 Z2958 113),(R Z4740 u96 96)⟩,⟨⟨(R u15 Z766 15),Z6248,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u46 Z2155 46),Z7340,(R u46 Z2155 46),(R u46 Z2155 46)⟩,(R u127 Z3164 127),(R Z5025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5139 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,Z6440,Z888,Z888⟩,⟨(R (R Z2293 u100 100) u112 112),Z7488,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5303 u84 84) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,Z6778,Z1260,Z1260⟩,(R u113 (R u98 Z2570 98) 113),Z3542⟩,⟨⟨(R u65 Z446 65),(R Z5554 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),Z6979,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2802 u86 86),Z3858⟩,⟨⟨(R u79 Z647 79),Z6040,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1924,Z7186,Z1924,Z1924⟩,(R u63 Z3025 63),(R Z4817 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5189 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z6624,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z2353 46),(R Z7662 u44 44),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u63 Z3270 63)⟩,⟨⟨Z275,(R (R Z5345 u86 86) u106 106),Z275,Z275⟩,⟨Z1308,Z6854,Z1308,Z1308⟩,(R u113 Z2623 113),Z3620⟩,⟨⟨Z486,(R Z5606 u96 96),Z486,Z486⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7037,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2881 u24 24),(R Z4202 u84 84)⟩,⟨⟨(R Z719 u110 110),Z6140,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z2006 104),Z7229,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3100,(R Z4931 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5227 u84 84) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z6716,Z1063,Z1063⟩,⟨Z2401,Z7807,Z2401,Z2401⟩,Z3327⟩,⟨⟨(R u79 Z328 79),(R Z5388 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,Z6888,Z1392,Z1392⟩,(R Z2694 u100 100),Z3706⟩,⟨⟨(R u79 Z555 79),(R (R Z5798 u106 106) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),Z7080,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106)⟩,Z2912,(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R u79 Z752 79),Z6212,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2104,Z7280,Z2104,Z2104⟩,Z3119,(R Z4976 u90 90)⟩⟩,⟨⟨⟨Z172,(R (R Z5266 u84 84) u96 96),Z172,Z172⟩,⟨(R u88 Z1158 88),Z6746,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2527 113),Z3462⟩,⟨⟨Z380,(R Z5422 u90 90),Z380,Z380⟩,⟨Z1408,Z6914,Z1408,Z1408⟩,(R u113 Z2743 113),Z3771⟩,⟨⟨Z606,(R Z5853 u112 112),Z606,Z606⟩,⟨(R Z1817 u97 97),Z7146,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2984,(R Z4754 u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z6274 u44 44),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2217,Z7376,Z2217,Z2217⟩,Z3177,(R (R Z5038 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5158 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6472,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2338,(R Z7600 u44 44),Z2338,Z2338⟩,(R u127 Z3255 127)⟩,⟨⟨Z247,(R Z5311 u84 84),Z247,Z247⟩,⟨(R Z1285 u90 90),Z6792,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2574 113),Z3575⟩,⟨⟨(R u65 Z452 65),(R (R Z5562 u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),Z7007,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨(R u79 Z658 79),Z6068,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u46 Z1944 46),Z7193,(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u127 Z3050 127),(R Z4872 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5199 u84 84) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,Z6672,Z974,Z974⟩,⟨(R u46 Z2358 46),Z7676,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u63 Z3274 63)⟩,⟨⟨Z291,(R (R Z5364 u86 86) u96 96),Z291,Z291⟩,⟨Z1364,Z6861,Z1364,Z1364⟩,(R u113 Z2634 113),Z3661⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5721 u96 96) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7044,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u15 Z735 15),Z6160,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2059 104),Z7235,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3107,(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5232 u84 84) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z6726 u44 44),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7836 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩,⟨⟨(R u79 Z340 79),(R (R Z5397 u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z6895,Z1396,Z1396⟩,(R (R Z2698 u84 84) u100 100),Z3722⟩,⟨⟨Z579,(R Z5807 u112 112),Z579,Z579⟩,⟨Z1765,(R Z7102 u44 44),Z1765,Z1765⟩,(R u113 Z2940 113),(R Z4605 u112 112)⟩,⟨⟨(R u79 Z757 79),Z6224,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7285 u44 44),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3123,Z4989⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5281 u84 84) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1174,Z6751,Z1174,Z1174⟩,(R u113 Z2533 113),Z3489⟩,⟨⟨(R u104 Z392 104),(R Z5509 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1412,Z6920,Z1412,Z1412⟩,Z2762,Z3813⟩,⟨⟨Z610,Z5890,Z610,Z610⟩,⟨Z1893,Z7160,Z1893,Z1893⟩,Z2990,(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6288,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2229,Z7397,Z2229,Z2229⟩,(R u94 Z3210 94),(R Z5052 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5173 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z6492,Z924,Z924⟩,⟨(R Z2342 u110 110),(R Z7625 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3259 127)⟩,⟨⟨Z263,(R (R Z5327 u86 86) u90 90),Z263,Z263⟩,⟨Z1291,Z6817,Z1291,Z1291⟩,Z2594,Z3595⟩,⟨⟨Z471,(R (R Z5570 u90 90) u106 106),Z471,Z471⟩,⟨Z1499,Z7024,Z1499,Z1499⟩,(R u127 Z2841 127),Z3881⟩,⟨⟨(R Z692 u30 30),(R Z6084 u44 44),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u98 Z1957 98),Z7201,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u127 Z3062 127),(R Z4917 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z984,(R Z6684 u44 44),Z984,Z984⟩,⟨(R u46 Z2362 46),Z7685,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3317⟩,⟨⟨(R Z297 u86 86),(R (R Z5368 u86 86) u96 96),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1371,(R Z6875 u44 44),Z1371,Z1371⟩,Z2647,Z3670⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5734 u96 96) u106 106) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z7050,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u88 Z2892 88),(R Z4326 u96 96)⟩,⟨⟨(R u79 Z744 79),Z6170,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z7260 u44 44),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,Z3111,(R (R Z4941 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5240 u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1082,Z6731,Z1082,Z1082⟩,⟨(R u49 Z2509 49),(R Z7846 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨(R u79 Z346 79),(R (R Z5401 u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1400,Z6900,Z1400,Z1400⟩,(R u49 Z2707 49),Z3759⟩,⟨⟨Z594,Z5814,Z594,Z594⟩,⟨Z1782,Z7109,Z1782,Z1782⟩,(R u113 Z2952 113),(R Z4710 u112 112)⟩,⟨⟨(R u15 Z762 15),Z6236,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2135 u97 97),Z7292,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3152 127),(R (R Z5008 u96 96) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5285 u84 84) u106 106),Z194,Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z6759 u44 44),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u49 Z2542 49),Z3496⟩,⟨⟨Z406,(R (R Z5534 u90 90) u96 96),Z406,Z406⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6937,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2774,Z3830⟩,⟨⟨Z614,Z5966,Z614,Z614⟩,⟨Z1901,Z7170,Z1901,Z1901⟩,(R Z3012 u106 106),(R Z4775 u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6330 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2238,Z7433,Z2238,Z2238⟩,(R u94 Z3221 94),(R Z5064 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5084 u86 86) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z6428,Z885,Z885⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z7481 u44 44),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5295 u84 84) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R Z6774 u44 44),Z1235,Z1235⟩,(R u49 Z2550 49),Z3524⟩,⟨⟨(R u65 Z437 65),(R (R Z5540 u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),Z6970,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2793,Z3848⟩,⟨⟨(R u15 Z634 15),Z6032,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1920 u97 97),Z7179,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R (R Z3017 u90 90) u106 106),(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5179 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z6610 u44 44),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u46 Z2350 46),(R Z7655 u44 44),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u63 Z3266 63)⟩,⟨⟨Z271,(R (R Z5335 u86 86) u90 90),Z271,Z271⟩,⟨Z1302,Z6826,Z1302,Z1302⟩,(R u49 Z2610 49),Z3617⟩,⟨⟨Z483,(R (R Z5583 u90 90) u112 112),Z483,Z483⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z7034,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,(R u127 Z2852 127),(R Z4054 u84 84)⟩,⟨⟨(R u94 Z709 94),Z6106,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2001 u40 40),Z7224,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3094 u44 44),(R Z4928 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5222 u84 84) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z6713,Z1038,Z1038⟩,⟨(R u46 Z2367 46),Z7794,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3324⟩,⟨⟨(R u15 Z315 15),(R (R Z5383 u86 86) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z6883,Z1388,Z1388⟩,(R u36 Z2667 36),Z3701⟩,⟨⟨(R u79 Z545 79),Z5791,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7067,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u88 Z2903 88),(R Z4454 u112 112)⟩,⟨⟨(R u79 Z749 79),Z6188,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z7267 u44 44),Z2083,Z2083⟩,Z3116,(R (R Z4968 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1129,Z6739,Z1129,Z1129⟩,(R u49 Z2524 49),Z3434⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5413 u86 86) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1405,Z6908,Z1405,Z1405⟩,(R u113 Z2733 113),Z3764⟩,⟨⟨Z602,(R (R Z5847 u106 106) u112 112),Z602,Z602⟩,⟨(R (R Z1813 u97 97) u100 100),Z7117,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2961,(R Z4747 u112 112)⟩,⟨⟨(R u15 Z767 15),Z6260,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2189,Z7341,Z2189,Z2189⟩,(R u127 Z3165 127),Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5143 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,Z6446,Z889,Z889⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z7573 u44 44),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5307 u84 84) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z6781,Z1274,Z1274⟩,(R u113 Z2571 113),Z3553⟩,⟨⟨(R u65 Z447 65),(R (R Z5555 u90 90) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),Z6980,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R Z2804 u86 86),Z3860⟩,⟨⟨(R u79 Z648 79),Z6044,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u46 Z1932 46),Z7187,(R u46 Z1932 46),(R u46 Z1932 46)⟩,(R u63 Z3037 63),(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z6656 u44 44),Z969,Z969⟩,⟨(R u46 Z2354 46),Z7665,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u63 Z3271 63)⟩,⟨⟨Z282,(R (R Z5348 u86 86) u112 112),Z282,Z282⟩,⟨Z1341,Z6857,Z1341,Z1341⟩,(R u113 Z2624 113),Z3642⟩,⟨⟨Z496,(R Z5621 u112 112),Z496,Z496⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7038,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u15 Z727 15),Z6148,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z7230,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3101,(R Z4932 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5229 u84 84) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,Z6719,Z1064,Z1064⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7810 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3328⟩,⟨⟨(R u79 Z331 79),(R Z5389 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z6889,Z1393,Z1393⟩,(R Z2695 u84 84),Z3716⟩,⟨⟨(R u79 Z556 79),(R Z5801 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z7081,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,(R u49 Z2920 49),(R Z4542 u96 96)⟩,⟨⟨(R u79 Z753 79),(R Z6214 u44 44),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2105,Z7281,Z2105,Z2105⟩,Z3120,(R Z4977 u90 90)⟩⟩,⟨⟨⟨Z178,(R (R Z5267 u84 84) u96 96),Z178,Z178⟩,⟨(R u88 Z1159 88),Z6747,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2529 113),Z3463⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5426 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1409,Z6915,Z1409,Z1409⟩,(R u113 Z2744 113),Z3773⟩,⟨⟨Z607,(R Z5859 u112 112),Z607,Z607⟩,⟨(R u36 Z1828 36),Z7150,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2986,(R Z4757 u96 96)⟩,⟨⟨(R u79 Z789 79),(R Z6276 u44 44),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2218,(R Z7389 u44 44),Z2218,Z2218⟩,(R u46 Z3194 46),(R Z5039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5159,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z6474 u44 44),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2339,Z7604,Z2339,Z2339⟩,(R u127 Z3256 127)⟩,⟨⟨Z256,(R (R Z5313 u86 86) u90 90),Z256,Z256⟩,⟨(R Z1286 u90 90),Z6806,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 (R u98 Z2575 98) 113),Z3578⟩,⟨⟨Z455,(R Z5564 u90 90),Z455,Z455⟩,⟨Z1490,Z7008,Z1490,Z1490⟩,(R u127 Z2834 127),Z3868⟩,⟨⟨(R u79 Z660 79),Z6072,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u98 Z1951 98) 104),Z7196,(R u104 (R u98 Z1951 98) 104),(R u104 (R u98 Z1951 98) 104)⟩,(R u127 Z3051 127),Z4874⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5200 u84 84) u86 86),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z978,(R Z6678 u44 44),Z978,Z978⟩,⟨(R u46 Z2359 46),(R Z7679 u44 44),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z5365 u86 86) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,Z6862,Z1366,Z1366⟩,(R u113 Z2635 113),Z3665⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5723 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7045,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2886,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u15 Z741 15),Z6164,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2060 104),Z7236,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z3108,(R Z4936 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5233 u84 84) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z6728,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7840,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩,⟨⟨(R u79 Z341 79),(R (R Z5398 u86 86) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1397,(R Z6896 u44 44),Z1397,Z1397⟩,(R (R Z2699 u84 84) u100 100),Z3742⟩,⟨⟨(R Z588 u44 44),Z5810,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1770 36),Z7104,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2943 113),(R Z4606 u112 112)⟩,⟨⟨(R u15 Z759 15),Z6228,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7286 u44 44),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u63 Z3127 63),(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5282 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1181,Z6752,Z1181,Z1181⟩,(R u113 Z2534 113),Z3491⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5510 u90 90) u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1413,Z6929,Z1413,Z1413⟩,Z2768,Z3817⟩,⟨⟨Z611,Z5918,Z611,Z611⟩,⟨Z1894,Z7161,Z1894,Z1894⟩,Z2991,(R (R Z4770 u84 84) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6290,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2230,Z7422,Z2230,Z2230⟩,(R u94 Z3212 94),(R Z5053 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5174 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z6572,Z935,Z935⟩,⟨(R Z2344 u110 110),(R Z7626 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨Z267,(R (R Z5328 u86 86) u90 90),Z267,Z267⟩,⟨Z1292,Z6820,Z1292,Z1292⟩,(R u49 Z2595 49),Z3613⟩,⟨⟨Z473,(R (R Z5571 u90 90) u106 106),Z473,Z473⟩,⟨(R u94 Z1536 94),Z7025,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 Z2846 127),Z3883⟩,⟨⟨Z702,Z6092,Z702,Z702⟩,⟨(R u104 (R u98 Z1962 98) 104),Z7215,(R u104 (R u98 Z1962 98) 104),(R u104 (R u98 Z1962 98) 104)⟩,(R u127 Z3063 127),(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5205 u84 84) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R Z6686 u44 44),Z985,Z985⟩,⟨(R u46 Z2363 46),Z7686,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3318⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5369 u86 86) u96 96) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1375,(R Z6876 u44 44),Z1375,Z1375⟩,Z2656,Z3683⟩,⟨⟨(R u15 Z531 15),(R (R Z5735 u96 96) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1629 u30 30),Z7051,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u104 (R u88 Z2895 88) 104),(R Z4354 u112 112)⟩,⟨⟨(R u79 Z745 79),Z6172,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z7262,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,Z3112,(R (R Z4945 u86 86) u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z5243 u84 84) u112 112),Z139,Z139⟩,⟨Z1083,Z6732,Z1083,Z1083⟩,⟨(R u49 Z2511 49),(R Z7847 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3412⟩,⟨⟨Z349,(R (R Z5402 u86 86) u106 106),Z349,Z349⟩,⟨Z1401,Z6901,Z1401,Z1401⟩,(R u49 Z2719 49),Z3760⟩,⟨⟨Z595,(R (R Z5819 u106 106) u112 112),Z595,Z595⟩,⟨Z1783,Z7110,Z1783,Z1783⟩,(R u113 Z2953 113),(R Z4734 u84 84)⟩,⟨⟨(R u15 Z763 15),Z6242,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 Z2142 46),Z7304,(R u46 Z2142 46),(R u46 Z2142 46)⟩,(R u127 Z3153 127),(R Z5009 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5288 u84 84) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6761,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u49 Z2543 49),Z3498⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5535 u90 90) u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6941 u44 44),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2776,Z3831⟩,⟨⟨Z615,Z5968,Z615,Z615⟩,⟨Z1911,Z7171,Z1911,Z1911⟩,(R Z3013 u90 90),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6332 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2240,Z7459,Z2240,Z2240⟩,(R Z3224 u110 110),(R (R Z5066 u84 84) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20086 ok20086)
