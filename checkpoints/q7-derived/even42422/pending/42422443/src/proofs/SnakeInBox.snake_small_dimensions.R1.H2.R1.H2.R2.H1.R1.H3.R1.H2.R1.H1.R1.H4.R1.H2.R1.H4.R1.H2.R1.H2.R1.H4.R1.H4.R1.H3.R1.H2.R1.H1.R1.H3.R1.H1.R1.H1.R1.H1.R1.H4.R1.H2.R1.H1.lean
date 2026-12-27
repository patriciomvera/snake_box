import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 828753594659684388) (lf 90117)) (node (lf 303139) (lf 119859854639194) (lf 1098989367538090058) (lf 303139)) (node (lf 118211393151111) (lf 13825065032) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205353373736) (lf 1098993770618060882) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3162451) (lf 127550328799268) (lf 11476770955)) (node (lf 15772115115) (lf 119856431841296) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 9298240000213807661152) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 5369102344) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10403094675) (lf 89619861536784) (lf 945859281344233520) (lf 10403094675)) (node (lf 7852154901) (lf 981901273039798296) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278219) (lf 860290892853379092) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872496543863466164280) (lf 801717702841630732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 1080956280485314600) (lf 7305793459875714990136) (lf 33537050976269)) (node (lf 103916399648923) (lf 116559507521576) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 127556167467056) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 909808493555744788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335435) (lf 3440943) (lf 103358119936036) (lf 1335435)) (node (lf 96218610196615) (lf 954842291477086224) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 1080983764853276744) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 882782497342062600) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094371930116) (lf 3318163) (lf 1062940778772693030) (lf 1206980094371930116)) (node (lf 25841409253391) (lf 963849493148254224) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 12818186248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 101160438923272) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 1080953530431176720) (lf 1098989367538040880) (lf 117108525670547)) (node (lf 31339772796967) (lf 7600842270470639566876) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 12818186276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 846753699786522636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 1008913531129298998) (lf 1098979471933440056) (lf 121506840682637)) (node (lf 8389107771) (lf 837765196256067630) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 1098983324385181746) (lf 1990819) (lf 1990819)) (node (lf 1056881) (lf 7231952420594004721684) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 1044932977064558628) (lf 10000375941)) (node (lf 31339370061863) (lf 6420223621556246741008) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028331806795) (lf 131955623329876) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091627) (lf 990873288056143880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3309929) (lf 882798990016774186) (lf 13892722831)) (node (lf 7583703087) (lf 819747494782369816) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 134153237331976) (lf 16443416787) (lf 16443416787)) (node (lf 8389566579) (lf 108857020432392) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159239) (lf 117658683621400) (lf 6936804531906789441586) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 127550328922148) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 9002902897670079692812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 117658683621448) (lf 990895278289190972) (lf 188431)) (node (lf 1441222253529727008) (lf 8855392014166615818286) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16443613413) (lf 909834889686761540) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 990895278289027108) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 9297942718657935556624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523123217) (lf 138554572243056) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194287) (lf 127550328438792) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 97861903990832) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 100063611633688) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248573974) (lf 909804096918732812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147507) (lf 666609713080860684) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 10940022812) (lf 8560181060790966075442) (lf 6107144219)) (node (lf 8120639513) (lf 8855220874082240544808) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 9445872510601273245884) (lf 81369229459476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1318945) (lf 16107462768) (lf 8560235113882099269700) (lf 1318945)) (node (lf 11953940565910645915652) (lf 123157516910646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 9002920916466635718676) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 91264834125860) (lf 155659)) (node (lf 1368227) (lf 1135030262339436640) (lf 1098999263142838352) (lf 1368227)) (node (lf 1035941177349128326) (lf 15033172040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1062970465587028060) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476885643) (lf 3293523) (lf 1044950569250865188) (lf 11476885643)) (node (lf 15906349227) (lf 138548129792016) (lf 15906349227) (lf 15906349227)) (node (lf 102158438020456222074355730) (lf 12818571300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 129749620228104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 756694357259911184) (lf 1098981670956531760) (lf 14161207443)) (node (lf 3825508373) (lf 119854821228568) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357895706) (lf 909832138022010900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 76971182948364) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 107214061240366) (lf 8560172056890246201400) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 131952670539816) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 134153237332016) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 1044916484390125588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 5369102372) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 79172890460176) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 1135039055815114824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 81366276538376) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3473761) (lf 7231952430489609371686) (lf 86321394720901)) (node (lf 11142328842320922066958) (lf 8855446040869469945872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132995625029) (lf 107758515421192) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 1098979471933243400) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 1134996725959720976) (lf 129749620490288) (lf 116558702747794)) (node (lf 11437512781245968695334) (lf 783712105122873372) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718605909) (lf 105015977410596) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 1044912086343614476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 12483584058) (lf 9003056044246666379320) (lf 121508719730829)) (node (lf 8389107741) (lf 1080959575597318190) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 891817741928415288) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 8560117993903508357140) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3473729) (lf 882806686598234148) (lf 1105927)) (node (lf 57728185999399) (lf 8855193839290336739344) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 123159664394326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 91262015537160) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 3309933) (lf 9002812842170206535722) (lf 13892706439)) (node (lf 7583703057) (lf 92367030124568) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319253) (lf 666609717040283660) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131093) (lf 1098989367538040840) (lf 8121131093) (lf 8121131093))) (node (node (lf 13745439023113) (lf 131952334995480) (lf 8117396152626348228658) (lf 13745439023113)) (node (lf 3825655849) (lf 131951865233436) (lf 3825655849) (lf 3825655849)) (node (lf 123709890928797) (lf 134148203995172) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 8560235083095773691916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 131954482479176) (lf 9003002003250161090620) (lf 1319067)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3440907) (lf 8560172037099036901396) (lf 3440907) (lf 3440907)))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 107757508788260) (lf 79791760605864921497911300)) (node (lf 15570641062) (lf 7896044212248988041232) (lf 15570641062) (lf 15570641062)) (node (lf 62128917192777) (lf 8265105228598277226574) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 828753594659684360) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948684) (lf 3187075) (lf 846777889042399280) (lf 9731948684)) (node (lf 1089971177395601554) (lf 116553870278680) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577650887) (lf 1044912086343999500) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 1044932977064804402) (lf 10537361547)) (node (lf 1515702) (lf 819747499211669544) (lf 1515702) (lf 1515702)) (node (lf 1843297) (lf 105015708942384) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 1098959680723779604) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 16912769148) (lf 8707908145663846449220) (lf 6509830173)) (node (lf 125357547602052) (lf 9298167919530025418806) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1098987173548294214) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 1062930883168305172) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 93461709930532) (lf 1204357)) (node (lf 1368103) (lf 1135039060579942512) (lf 9003002015344788996178) (lf 1368103)) (node (lf 57729259987013) (lf 954876376337989704) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033566376) (lf 1099005860212703327) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1155085) (lf 3490135) (lf 1099005860212703268) (lf 1155085)) (node (lf 15839232170) (lf 8043735258429244735504) (lf 15839232170) (lf 15839232170)) (node (lf 133605361361107) (lf 134153237332063) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 891810587452260360) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 107212047974416) (lf 990899676335603760) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 1135030259721961496) (lf 7852236837) (lf 7852236837)) (node (lf 121510733373595) (lf 990873288258060308) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 1062926485121433612) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 8560181064089500958776) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 954855488033030184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 882810542271004722) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 6936777493816350752788) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 129749620228132) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 702640711539064848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 119860592590926) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 801722100888010760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3162467) (lf 846767994779959334) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 9298239956233342550032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 111057050353672) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1044938474622779400) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 107214061027352) (lf 1062964968028782640) (lf 1237015)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 108858027065380) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 6936804511016068513804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 1080966176089964602) (lf 8117450201319434911804) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 119858445107246) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1098979471933562936) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 7305757411287486660628) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1044936275599491108) (lf 11208351879)) (node (lf 57727649128485) (lf 783705504831881232) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 123159932829786) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 101158828146696) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3441009) (lf 8117450191423830261802) (lf 26939175854093)) (node (lf 7717969971) (lf 927837185984806936) (lf 7717969971) (lf 7717969971)) (node (lf 16443416773) (lf 105012756086796) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461525) (lf 134148203872264) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330320810210796666888) (lf 138551552344088) (lf 8117414167024857743410) (lf 10330320810210796666888)) (node (lf 3825655833) (lf 8855392004271011168284) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520860) (lf 1098983323579875366) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527037) (lf 9003074034455920082956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269911) (lf 14227767331) (lf 891820483728162884) (lf 1269911)) (node (lf 1630403) (lf 9298239972726016966702) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1062957277017636932) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 7748524305053594992660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885787659) (lf 3359055) (lf 909835981346619428) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 927820693310603280) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078771784) (lf 8855419056655101018196) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946281) (lf 1044926379994693640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 3416479) (lf 101160438923312) (lf 1204243)) (node (lf 3825623077) (lf 13825064984) (lf 3825623077) (lf 3825623077)) (node (lf 15101255893) (lf 105013292859412) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 7748299120674179547148) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 89620667629596) (lf 9003056040948131495986) (lf 14698111123)) (node (lf 1531963) (lf 927833887450136616) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 107758515421232) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 9002758786880050085908) (lf 974943) (lf 974943))) (node (node (lf 270353) (lf 1080977173353726030) (lf 945864778902536262) (lf 270353)) (node (lf 47834058006599) (lf 116560715481146) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1062960569982378058) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 9002956945263654748180) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 990885382684229668) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 837748699420622864) (lf 9003074078436385194076) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 1135023662652096584) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 76968229961736) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 882796790993518630) (lf 9887580933094851559428)) (node (lf 15839232140) (lf 9298113855443775946768) (lf 15839232140) (lf 15839232140)) (node (lf 120410953375891) (lf 81370235961352) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1098976173398310920) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 954870333050617872) (lf 108857020432432) (lf 46731190542357)) (node (lf 11363716799950966112292) (lf 8264898035527627112476) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9224371956933029675210) (lf 1098983322371915796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 765688905688498188) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 9002920936257845018680) (lf 121506572230797)) (node (lf 499771) (lf 100067235512366) (lf 499771) (lf 499771)) (node (lf 1990891) (lf 105015306485810) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 8560090972305744085012) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 882803388063301668) (lf 4630618117)) (node (lf 26940786663461) (lf 8264843985735028801552) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 138552290541646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639371844329750628) (lf 891794094777597960) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301985295) (lf 3424615) (lf 9002920926362240368678) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 10469212184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 127556167467016) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 945863679390810120) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 13086818328) (lf 1098999263142838320) (lf 5838675991)) (node (lf 100617327796375) (lf 954848888547246108) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406669852) (lf 115455096930340) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245789) (lf 9002857861673805905932) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 1335368) (lf 8117459208518689669180) (lf 778273)) (node (lf 1564855) (lf 138550143057966) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1044940129527726140) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8117414150532183326740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 891816085010481188) (lf 13356032135)) (node (lf 31339370061833) (lf 7895990169053459496976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 131956428636256) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 111055640756232) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398541) (lf 3539313) (lf 9003074050948594499626) (lf 44533509398541)) (node (lf 63225878437907) (lf 100060390408216) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470204565) (lf 882810539720867852) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 1098999263142838280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330428900450345582600) (lf 878297595318222876) (lf 882803388868755506) (lf 10330428900450345582600)) (node (lf 991289) (lf 1080949680529866780) (lf 991289) (lf 991289)) (node (lf 794719) (lf 860285396771553322) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 846758097832935444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237135) (lf 14631067738) (lf 9002920942854914785348) (lf 1237135)) (node (lf 11953940565910847266882) (lf 100063611781174) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257863) (lf 108864469598278) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 9002902902068126203924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033517067) (lf 3244369) (lf 990902974870536228) (lf 5033517067)) (node (lf 12550791339) (lf 79172890853392) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298454544) (lf 9298140915524447191126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722695729) (lf 101158828245000) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570256915) (lf 3408255) (lf 1098979471933243440) (lf 5570256915)) (node (lf 4094058517) (lf 15033171992) (lf 4094058517) (lf 4094058517)) (node (lf 1753300) (lf 105013292957716) (lf 1753300) (lf 1753300)) (node (lf 66528306077753) (lf 9002677717688710758412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 846777890384609336) (lf 8043618171440365453450)) (node (lf 11585104750433446281258) (lf 1080956277062434856) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 843877) (lf 12818448432) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 801722100888240148) (lf 2105591) (lf 2105591))) (node (node (lf 15100813469) (lf 117660831383638) (lf 8560235114981610897478) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 12483231802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 990907373118521426) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440927) (lf 9003056024455457079316) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 846767993437601828) (lf 155653)) (node (lf 319523) (lf 1080987066810892384) (lf 1044950569250865232) (lf 319523)) (node (lf 127007486173319) (lf 14227767368) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 1098993765584724050) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3195219) (lf 129749620490276) (lf 13624254603)) (node (lf 102816082649227) (lf 123154966773776) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 12818571272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184944) (lf 115454224236552) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013707411) (lf 107212047581200) (lf 990895278289027120) (lf 12013707411)) (node (lf 4094107685) (lf 116556286296088) (lf 4094107685) (lf 4094107685)) (node (lf 67626072694859) (lf 882810540257738772) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417144) (lf 828739301008506892) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51129237020685) (lf 1080971124227833896) (lf 882806687403638840) (lf 51129237020685)) (node (lf 138001394393267) (lf 117659019165736) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 127550328922160) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 81369229557780) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3506479) (lf 107756703318052) (lf 1597579)) (node (lf 127005338443943) (lf 963849490866044944) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532530700077023240) (lf 1080987063388209224) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726091) (lf 945832893064773640) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 3375457) (lf 1098969576328527910) (lf 86321394720907)) (node (lf 61026049810471) (lf 9298122862643030704144) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 105015306240008) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 990893079265738760) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670533) (lf 1080971122617221136) (lf 115454224498736) (lf 117108525670533)) (node (lf 30239992635415) (lf 7822203199355556839452) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 6375735332) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 882782497342357516) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 1080963977066709046) (lf 9002956965054864048184) (lf 103914386137229)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 860290895269298232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056865) (lf 828743700665794580) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1062947375842476068) (lf 13221601413)) (node (lf 26940786663433) (lf 6715371526736136437776) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523139599) (lf 14228062292) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177963) (lf 1044916484389896200) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3178861) (lf 93463857463338) (lf 11745222795)) (node (lf 62125695688721) (lf 92363808899096) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916693) (lf 134148203995144) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 945864778902454280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 117660831105048) (lf 7231952437086679138354) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 129755190755364) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 9002920912068589207564) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 119859854393416) (lf 1044938474622943292) (lf 778263)) (node (lf 1441222253529661472) (lf 8265105211006091182126) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15906676933) (lf 909834883244310596) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 882786896194338836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 1044938474622779428) (lf 40134926016521)) (node (lf 128105521160359) (lf 100065222246416) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 16912449656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 129749620129800) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 1044932977064558640) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 12482723864) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134471) (lf 945832893937762316) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 666609713886167052) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959644179) (lf 13087506460) (lf 9002902918560800620594) (lf 3959644179)) (node (lf 66524279021593) (lf 819747495990444072) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 1044928579018416170) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 990873288056274964) (lf 1056891) (lf 1056891))) (node (node (lf 2214830105) (lf 16107724912) (lf 9002956971651933814852) (lf 2214830105)) (node (lf 125908377182341) (lf 131953610063926) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1044943978019749958) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 945837291111841812) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1044926379994693668) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1135030264486920288) (lf 1099005860212703312) (lf 1400995)) (node (lf 1035945575395639430) (lf 16107044936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 1098999263142862940) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3342675) (lf 1044956066809085988) (lf 13624369291)) (node (lf 15906201741) (lf 927820696129224720) (lf 15906201741) (lf 15906201741)) (node (lf 120410953392339) (lf 107764958093380) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 134148203610120) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 891820483057057840) (lf 12013756563)) (node (lf 7852204069) (lf 1135026961187029016) (lf 7852204069) (lf 7852204069)) (node (lf 121510733439179) (lf 105013293219860) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 945832893064970252) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 8707746009480191049784) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 11275272232) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 134148203995184) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1062930883168043028) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3391797) (lf 115454224236580) (lf 1089541)) (node (lf 127005875364007) (lf 1134986279256260624) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 138546787582024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 747678904554258440) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3490145) (lf 7305739406784581795878) (lf 9731940485)) (node (lf 96218744414351) (lf 1008885489422041104) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 108864469516296) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 882808885621522440) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 1135014318145765392) (lf 134148203872304) (lf 116558232961156)) (node (lf 11437512781245968695318) (lf 9297942725255005323292) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398294557) (lf 107764957872164) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 1098955282677366796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 13087752250) (lf 9003074058645175894072) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 113261375242286) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 105015709139000) (lf 7047258181) (lf 7047258181)) (node (lf 141304157569248) (lf 8707691946493453205524) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 891813885987192868) (lf 2617319431)) (node (lf 57727112241161) (lf 756683910288834576) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 131955757547606) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 93461307228168) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3342701) (lf 8560118005998136262698) (lf 13892968591)) (node (lf 11216124826914795094032) (lf 837765192095219736) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832804037) (lf 1004384090159480844) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 115454224498696) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619751945) (lf 131954482479128) (lf 9002839868166017318962) (lf 18143619751945)) (node (lf 3825655833) (lf 10469965852) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218653) (lf 860285396503117862) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653501) (lf 9002956940865608237068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 10939727944) (lf 8707908141265799938108) (lf 1319063)) (node (lf 614467) (lf 1008901982096457774) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 9002893894868871446548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869319544422404) (lf 3195211) (lf 1044942872669356068) (lf 79791760605869319544422404)) (node (lf 127555698237606) (lf 8264979093723850162192) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750363153) (lf 8265123242996786741326) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 882796790993436680) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 3219847) (lf 882806686598234160) (lf 87970662170764)) (node (lf 1089973376418857106) (lf 119852807815192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430036119) (lf 1062926485121916940) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 7305577262904345001996) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 1098976173398556722) (lf 12550643867)) (node (lf 12416630952) (lf 837761894499958824) (lf 12416630952) (lf 12416630952)) (node (lf 70925010313297) (lf 105015977410608) (lf 70925010313297) (lf 70925010313297)) (node (lf 1007727) (lf 6936723450620822208532) (lf 1007727) (lf 1007727))) (node (node (lf 2214797329) (lf 16913031292) (lf 9003056050843736145988) (lf 2214797329)) (node (lf 1026937276495052932) (lf 1080963974181027894) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243913) (lf 1098987168514957382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375389) (lf 1098959680724140052) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 828755793682972708) (lf 1335429)) (node (lf 30239724216359) (lf 138551552344184) (lf 9003056058540317540434) (lf 30239724216359)) (node (lf 40136939708425) (lf 981901273039798344) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1099008064269221996) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3539287) (lf 1099008059235991588) (lf 15944059559947)) (node (lf 15839084684) (lf 8265096187314162008080) (lf 15839084684) (lf 15839084684)) (node (lf 120410819158163) (lf 105012755791880) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 97861903990792) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 10939924496) (lf 1044942872669356080) (lf 1220629)) (node (lf 7852236821) (lf 131949449314328) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139035) (lf 1044940126843371540) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 1098955282677268492) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 1008913530592428078) (lf 9002902921859335503928) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 8265123222106065813544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 882803389875388466) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 7231925398996240449556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 134148203610148) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 85771570872336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 123159127523406) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 828743699054886920) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3228003) (lf 9002857875967457067046) (lf 1171471)) (node (lf 1071961176664260774) (lf 1134986279257047056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 12818448392) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1098981670956531720) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 107214597963800) (lf 1098993765584617520) (lf 1677910035)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 111063492804644) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 828739302619283468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 102265521111098) (lf 8560172059089269456956) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 123156980039726) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 882810542942093372) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 7453331363877431509012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1062950674377408548) (lf 13355835527)) (node (lf 31338833158153) (lf 95667175669776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 131956025983066) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 103358119837704) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854089) (lf 3457393) (lf 9002902914162754109482) (lf 26939175854089)) (node (lf 3959840787) (lf 1008901980485435416) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 76972189679628) (lf 14295802005) (lf 14295802005)) (node (lf 1135041812513980628) (lf 990907372917112840) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598996) (lf 878294296783290396) (lf 8560136024794692288562) (lf 10330428900450345598996)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 1135028616763703452) (lf 1098969576328912934) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 81367081975828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 14228414548) (lf 8560181070686570725444) (lf 1269903)) (node (lf 1663171) (lf 1135002771931463726) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118569510) (lf 1062957271447494724) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 8117459186528457113620) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3490127) (lf 108857020432420) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 954842291477479440) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12396644407632502259728) (lf 981901275053113428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856913489) (lf 1098969576328445960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 3539325) (lf 990893079265738800) (lf 3422724115)) (node (lf 3825623061) (lf 14227767320) (lf 3825623061) (lf 3825623061)) (node (lf 15034138836) (lf 81370236092436) (lf 15034138836) (lf 15034138836)) (node (lf 16577650871) (lf 8117234002149041668108) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 107212853674012) (lf 9003074055346641010738) (lf 12550627467)) (node (lf 32439015923739) (lf 954855485617012776) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821469) (lf 108858027065392) (lf 17248821469) (lf 17248821469)) (node (lf 909407) (lf 6936741465019331723284) (lf 909407) (lf 909407))) (node (node (lf 6509830161) (lf 1135020368882270286) (lf 1044943972181082182) (lf 6509830161)) (node (lf 47833655336967) (lf 117660227125306) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642281) (lf 1098989372571549770) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 8560280123490093989908) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1044928579017981988) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 79169669234704) (lf 9003074085033454960744) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 981902372551442504) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255266859) (lf 76969035268104) (lf 8255266859) (lf 8255266859))) (node (node (lf 1206973497100812292) (lf 3490139) (lf 891803990382477350) (lf 1206973497100812292)) (node (lf 1433647) (lf 8043744265628499492880) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 122605478772744) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 846777889042399240) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893637) (lf 963859940119330832) (lf 1044943972181000240) (lf 1677893637)) (node (lf 11363716799950966112276) (lf 6862972507520915324956) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191345281055680184474) (lf 1098959680724262932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 9002776796880513089548) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 107214598111286) (lf 990893079265935416) (lf 88521223348365)) (node (lf 4094124061) (lf 8855256906177794457646) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 945860937054306354) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 8707664924895688933396) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 891810587452260388) (lf 2483200005)) (node (lf 31338833174565) (lf 8855139796094808195088) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 117661971955796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441600868458) (lf 909808493555515400) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956875) (lf 3506535) (lf 9003056034351061729318) (lf 9731956875)) (node (lf 3288719401) (lf 981870486713761816) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 127550328922120) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 990899676335603720) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 1335320) (lf 1062977062656868400) (lf 5838921751)) (node (lf 135801968418983) (lf 1008892084880998428) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 120959097602084) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245757) (lf 7748515293456293724172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 589891) (lf 8560181066288524214332) (lf 221207)) (node (lf 1564847) (lf 8265069182209072152622) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 1098981670956818492) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 8560136008302017871892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 891803995751956615) (lf 3342661) (lf 909830483788398628) (lf 891803995751956615)) (node (lf 57728186064937) (lf 8264925050528321617936) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 15033368672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 5369004040) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 3277173) (lf 828760191729549360) (lf 44533509398537)) (node (lf 92487031319406406267060242) (lf 12214255640) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9003002017000365523092) (lf 882782499154460684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 1062977062656868360) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 837759151358033948) (lf 8560172053591711318066) (lf 1269787)) (node (lf 8120639513) (lf 9298239962830412316700) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 860288695306485802) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 882786895388770324) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 14631329882) (lf 1044942872669454404) (lf 1564823)) (node (lf 11953868501719538221060) (lf 116560447045686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257831) (lf 945864786217418822) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 909808493958610964) (lf 3490065) (lf 3490065)))) (node (node (node (lf 80396297311661228071944203) (lf 3260753) (lf 1044946171204288548) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 113259361976336) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 8855446081551400173658) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 103358119936008) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5570453523) (lf 3506559) (lf 882808885621522480) (lf 5570453523)) (node (lf 7852236851) (lf 16107044888) (lf 7852236851) (lf 7852236851)) (node (lf 1835222) (lf 81370236190740) (lf 1835222) (lf 1835222)) (node (lf 13872528070710259515496) (lf 747674506507878412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 878304193193394216) (lf 8560136028093227171896) (lf 1286173)) (node (lf 11585104750433446281242) (lf 92367030386728) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876645) (lf 6375997488) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 828743699055116308) (lf 2105583) (lf 2105583))) (node (node (lf 15100813457) (lf 1135024766928781398) (lf 9002956972751445442630) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 138550948364346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 1044950575089516626) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 9003074038853966594068) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 882796790993436708) (lf 90119)) (node (lf 352291) (lf 1080987068958376032) (lf 1062964968028782672) (lf 352291)) (node (lf 1035945575865442498) (lf 14362001480) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789388457) (lf 1044956072647655516) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3227987) (lf 134148203872292) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 131951059927056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 105012756471820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991998988336) (lf 120952453464072) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 1044938474622779440) (lf 14161191059)) (node (lf 4094107669) (lf 981902372551442456) (lf 4094107669) (lf 4094107669)) (node (lf 67626072629275) (lf 882786897200971796) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710125199416) (lf 846753699786424332) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569877) (lf 1135014319756378152) (lf 7748515317645549535288) (lf 51131384569877)) (node (lf 103916399583387) (lf 119858042454056) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 129755190755376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 945837291111579668) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3244337) (lf 108856349163556) (lf 1335443)) (node (lf 100616656707719) (lf 1008885487810838544) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1135030259721961544) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 990868890009567240) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3408225) (lf 6936777503711955402790) (lf 9731940491)) (node (lf 11142328842871013457934) (lf 8265123208911926280208) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8929206034056095482002) (lf 105015708942344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1044936275599491080) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771907383428) (lf 89619862323216) (lf 120952453726256) (lf 85771907383428)) (node (lf 65424633258023) (lf 8264925057125391384604) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 105015306240036) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 76971183046668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 1135014320695902262) (lf 9003002001051137835064) (lf 121506572181645)) (node (lf 499741) (lf 11677532206) (lf 499741) (lf 499741)) (node (lf 1876069) (lf 882810542673657912) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 7748461254658811691028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 1098976173398310948) (lf 13221666949)) (node (lf 57727649128487) (lf 756683907067609104) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 138552693194836) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 1062930883167813640) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706443) (lf 3195245) (lf 1098971775351783466) (lf 13892706443)) (node (lf 3288670225) (lf 11274616856) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785989) (lf 134155384815624) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 1044943972181000200) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905047) (lf 119859854393368) (lf 7305739413381651562546) (lf 14429905047)) (node (lf 1515577) (lf 119857237147676) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 129749620613156) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 990868890010124300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778255) (lf 123156241842248) (lf 1062952873400860732) (lf 778255)) (node (lf 1441222253261226016) (lf 8855401021365870575662) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16443547845) (lf 107764957970500) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7748515297854340235284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 1098981670956531748) (lf 40134926082057)) (node (lf 12349415590) (lf 8855256889685120040976) (lf 12349415590) (lf 12349415590)) (node (lf 53331750412305) (lf 8043735292514105196622) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 134148203511816) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3506553) (lf 1062947375842476080) (lf 87970662170764)) (node (lf 837769598262853778) (lf 1008908577555300376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650899) (lf 990868890211549196) (lf 16577650899) (lf 16577650899)) (node (lf 8121147479) (lf 6567707499954620760076) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 927848736091652124) (lf 9002920932959310135346) (lf 6107389979)) (node (lf 12416630952) (lf 100066832859176) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1044916484390027284) (lf 1056887) (lf 1056887))) (node (node (lf 2214830097) (lf 1335416) (lf 8707854102468317904964) (lf 2214830097)) (node (lf 125358554259650) (lf 12214796342) (lf 125358554259650) (lf 125358554259650)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 990873288056635412) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1062940778772611108) (lf 1106053)) (node (lf 1466531) (lf 131954482544752) (lf 1099008059235991632) (lf 1466531)) (node (lf 8486466157489704943750) (lf 983112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 1062977062656868447) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624500363) (lf 3359063) (lf 1098999263142838308) (lf 13624500363)) (node (lf 15906349197) (lf 9298086833846011674640) (lf 15906349197) (lf 15906349197)) (node (lf 133605092925651) (lf 115461539487826) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 828760191729549320) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 107757508788272) (lf 14161240211)) (node (lf 7852204053) (lf 1080987063388209176) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139091) (lf 945860935041040404) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 990868890009763852) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 13087653934) (lf 9002893914660080746552) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 138549740404776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 860288695843356722) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 1098959680723877908) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3424565) (lf 120952453464100) (lf 872488965)) (node (lf 6715398561535624495238) (lf 6420169578360718196752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 116562057658446) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 765693303332175880) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279629) (lf 3514795) (lf 828753596270444582) (lf 10537279629)) (node (lf 131403384971431) (lf 9298167898639304491024) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 108858027065352) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 891816085010481160) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 89620666875928) (lf 990907372917112880) (lf 954848892909928580)) (node (lf 11437512781245968597014) (lf 100066027552796) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605853) (lf 107758515421220) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 6789203536828359393292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 1008908582051905594) (lf 7305793462074738245692) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 116559910174766) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 1044940129259290680) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 9002839851673342902292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 101160438923300) (lf 4764803079)) (node (lf 31339370061861) (lf 9297915697060171284496) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 14362280022) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 3221520392) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 846770193803214890) (lf 7600842263877932630150)) (node (lf 1466419) (lf 95662343831576) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 105012755988492) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582389332) (lf 120952453726216) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31337759285257) (lf 10939727896) (lf 7231970451485188653106) (lf 31337759285257)) (node (lf 8120639543) (lf 138548935098396) (lf 8120639543) (lf 8120639543)) (node (lf 139103053717661) (lf 860288695038050342) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 9003001976861882023948) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319055) (lf 13825761358) (lf 9003056046445689634876) (lf 1319055)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 7453376399873705295892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3244363) (lf 1062957271447273508) (lf 1138699)) (node (lf 15570763945) (lf 9297996761853464100880) (lf 15570763945) (lf 15570763945)) (node (lf 62127843385361) (lf 1008919574282502222) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 891803990382395400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10738606222) (lf 3375485) (lf 891813885987192880) (lf 10738606222)) (node (lf 8929061901273685835922) (lf 131948912115736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 1098983321835044876) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 7453151215494289850380) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 1080953531236483100) (lf 8560280139982768406578) (lf 14698127515)) (node (lf 12416630952) (lf 102265856147496) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450695200) (lf 103360468844592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 8560036929110215540756) (lf 1007711) (lf 1007711))) (node (node (lf 270361) (lf 1008919579315667022) (lf 9003074065242245660740) (lf 270361)) (node (lf 1026937276495052932) (lf 12482838586) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 1044946177043005514) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 8117513229723985657876) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 846770192460890148) (lf 1597573)) (node (lf 56627600613383) (lf 702640708586242064) (lf 9003074072938827055186) (lf 56627600613383)) (node (lf 57729796874311) (lf 1080980466318344264) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 1099008059235991647) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944059559941) (lf 3359067) (lf 828753594659766310) (lf 15944059559941)) (node (lf 129754989936780) (lf 8855391997673941401616) (lf 129754989936780) (lf 129754989936780)) (node (lf 133604958691475) (lf 76972189384712) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 990889780730806280) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946329107) (lf 13087408144) (lf 1062957271447273520) (lf 1946329107)) (node (lf 7852040213) (lf 756690504137375772) (lf 7852040213) (lf 7852040213)) (node (lf 138003407855819) (lf 1044916484390510612) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 747674507178983436) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 1080971124630487086) (lf 909828285167910968) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 8855446054063609479208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 891817741525762098) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7305712375291212873748) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 828760191729549348) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 131955220676686) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930667) (lf 846758097832804360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3309923) (lf 8117450189224807006246) (lf 3154255887)) (node (lf 1071961176664260750) (lf 783712100156669976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 115455096930312) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 891820483057057800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 107214866432024) (lf 1044956066809086000) (lf 1677910023)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 111057050353700) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 9002839847275296391180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615890572) (lf 1135014320964337722) (lf 9002893916859104002108) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 131953073193006) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 882808887433527356) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 846758099175309332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1098979471933243428) (lf 11208417415)) (node (lf 57728185999397) (lf 7600842263873569800208) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 14630715482) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 107756703219720) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175837705) (lf 3482023) (lf 1098971775352045610) (lf 26939175837705)) (node (lf 7718002739) (lf 1080959575597105176) (lf 7718002739) (lf 7718002739)) (node (lf 16443416725) (lf 860285394758287372) (lf 16443416725) (lf 16443416725)) (node (lf 138554908754148) (lf 1044950569250865160) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428896601853558792) (lf 783712100156727324) (lf 9002857882564526833714) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 8855446047466539712540) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232471708) (lf 105014769352746) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104127525053) (lf 801722100888141844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564827) (lf 14228676692) (lf 9002902928456405270596) (lf 1564827)) (node (lf 1728707) (lf 102266795671606) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 8560181044298291658772) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885804043) (lf 3178833) (lf 990900775847247908) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 963849490866438160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716465226540187664) (lf 9298239993616737894484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 70926084186217) (lf 1098971775351734280) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 3359103) (lf 1044936275599491120) (lf 5570207763)) (node (lf 7852204083) (lf 14362001432) (lf 7852204083) (lf 7852204083)) (node (lf 15034138836) (lf 860278798225293332) (lf 15034138836) (lf 15034138836)) (node (lf 66528440393833) (lf 8559955859918876213260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 7231970454783723536440) (lf 14698111115)) (node (lf 67623924949035) (lf 963862685005971496) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304993) (lf 111063492804656) (lf 15101304993) (lf 15101304993)) (node (lf 14093889000144529899614) (lf 8560054943508725055508) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 794657) (lf 116561319755860) (lf 1098987168514834502) (lf 794657)) (node (lf 56630687883271) (lf 123157785346106) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 120959097602128) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 97859890708516) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 9663873040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 1080981565829988424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 828739301008310280) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094371930122) (lf 3244381) (lf 91264834207782) (lf 1206980094371930122)) (node (lf 26941189349415) (lf 8265105194513416765456) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361344659) (lf 12818087944) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 882806686598234120) (lf 8255348851) (lf 8255348851))) (node (node (lf 5704458261) (lf 963877532305375248) (lf 1098987168514752560) (lf 5704458261)) (node (lf 11363716799950965997588) (lf 783712101901647900) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9224371956933029675162) (lf 105014500835364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 801717702841729036) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 12215148598) (lf 1044936275599687736) (lf 103914654638229)) (node (lf 8389107771) (lf 819750797746552878) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 990896933328093234) (lf 1925283) (lf 1925283)) (node (lf 1056889) (lf 9002812830075578630164) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 97861903990820) (lf 4630683653)) (node (lf 22542605918217) (lf 702640714760290320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 119860995244116) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 81369229328392) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3178857) (lf 9003074048749571244070) (lf 9731956871)) (node (lf 62125695688745) (lf 1008892084880637976) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804051) (lf 129755190755336) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 1044942872669356040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 1597464) (lf 1099005860212703280) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1080949679992668188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 120952655151140) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8117450174931155845132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 1597512) (lf 9002902924058358759484) (lf 221199)) (node (lf 8657510449) (lf 927837188803641390) (lf 8657510449) (lf 8657510449)) (node (lf 16443580645) (lf 891820491177246788) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 8707709960891962720276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 103359462211620) (lf 22541129293831)) (node (lf 57727649128457) (lf 8855220860888101011472) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 138553498501216) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 115454224138248) (lf 16175194343) (lf 16175194343))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 846774590507466800) (lf 82208726765350394861289480)) (node (lf 102816619585683) (lf 981884780365135896) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 891817738975625228) (lf 1761367) (lf 1761367)) (node (lf 138554908639444) (lf 1099005860212703240) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1946378259) (lf 878304192388087836) (lf 9002893911361545863218) (lf 1946378259)) (node (lf 3825541145) (lf 783718698971414568) (lf 3825541145) (lf 3825541145)) (node (lf 778327) (lf 882810541734133802) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 891794094777729044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564815) (lf 15033720928) (lf 1098986069003206724) (lf 1564815)) (node (lf 11953940559313576148996) (lf 117659958689846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 7748542319452104507412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3293521) (lf 115454224498724) (lf 9597722763)) (node (lf 15772016811) (lf 116557896908816) (lf 15772016811) (lf 15772016811)) (node (lf 50033618231379) (lf 1008926171352268890) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 107756703318024) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 909830483788398640) (lf 82814444134824463330082835)) (node (lf 3422855189) (lf 983064) (lf 3422855189) (lf 3422855189)) (node (lf 1835220) (lf 860285395295158292) (lf 1835220) (lf 1835220)) (node (lf 113643749955258445950943288) (lf 765688905285795852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 92369916067880) (lf 8707709980683172020280) (lf 51129237069837)) (node (lf 11585104750433446215706) (lf 1134999473396187176) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942181) (lf 115455096930352) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 846758097833033748) (lf 2105535) (lf 2105535))) (node (node (lf 123156108116112) (lf 1008926176385433690) (lf 9003002008747719229510) (lf 123156108116112)) (node (lf 98531217821732469624815622) (lf 8043744288718243676218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 1044950569250971730) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 765703198936973348) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 891803990382395428) (lf 155655)) (node (lf 417827) (lf 123158389522528) (lf 1098993765584617552) (lf 417827)) (node (lf 963883583311200390) (lf 14630469704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582820) (lf 1044956066809110620) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 3277139) (lf 990907372917112868) (lf 13624270987)) (node (lf 12684976269) (lf 9664659472) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 105013293342740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 127550328537096) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 1062952873400696880) (lf 12013723795)) (node (lf 7852236857) (lf 1008926169741606936) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357961242) (lf 891817739512496148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 8117450199120411656248) (lf 51131384569869)) (node (lf 138001394393259) (lf 123156577386536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 129749620613168) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 990873288056373268) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3309873) (lf 111055640854564) (lf 1597587)) (node (lf 127005875314855) (lf 1080943082922508304) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 131949449314376) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1098955282677071880) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3440993) (lf 9002812839971183280166) (lf 10537246859)) (node (lf 11142328842871013425166) (lf 9298140877041540218896) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1744981) (lf 107764957872136) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 1062950674377408520) (lf 8255332403) (lf 8255332403))) (node (node (lf 954848892909928580) (lf 107212048367632) (lf 127550328799280) (lf 954848892909928580)) (node (lf 11437233557518980268054) (lf 8855220867485170778140) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332555816989) (lf 105015708942372) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 990868890009862156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 107214866546746) (lf 8707908139066776682552) (lf 121508719730837)) (node (lf 1024061) (lf 1008901980485648430) (lf 1024061) (lf 1024061)) (node (lf 7315726437) (lf 882806688410271800) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 8117396136133673811988) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 107762072780933) (lf 3440961) (lf 846777889042399268) (lf 107762072780933)) (node (lf 31338833174537) (lf 92368640737296) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 119861129461846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 1098959680723648520) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3244397) (lf 6936777505910978658346) (lf 11745222791)) (node (lf 7583703081) (lf 954855485616750616) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785941) (lf 860268902083624972) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 1098987168514752520) (lf 8121131109) (lf 8121131109))) (node (node (lf 963870385950048390) (lf 123158389325848) (lf 828760193340211250) (lf 963870385950048390)) (node (lf 466999) (lf 123155772080156) (lf 466999) (lf 466999)) (node (lf 139103322218709) (lf 134153237332004) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 1098955282677628940) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960966120767406094) (lf 123158389325896) (lf 1098981670956695612) (lf 10551960966120767406094)) (node (lf 565315) (lf 8265123225404600696878) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 945863686705791044) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 8117450179329202356244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 891820483057057828) (lf 79790579942186610048679940)) (node (lf 127555698237606) (lf 102264245534736) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434513) (lf 8265096221399022469198) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 91262686642184) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170764) (lf 3539321) (lf 1098976173398310960) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 589848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134423) (lf 1044940126306500620) (lf 14430134423) (lf 14430134423)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 954870333855924252) (lf 990889780731052082) (lf 10537361555)) (node (lf 12416630952) (lf 8264961092519480180776) (lf 12416630952) (lf 12416630952)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1062930883167944724) (lf 1056863) (lf 1056863))) (node (node (lf 270365) (lf 1597560) (lf 9003002007648207601732) (lf 270365)) (node (lf 116561454579844) (lf 138550679928886) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 1062958370959122502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 1044916484390387732) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1098969576328445988) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1135039058432458864) (lf 8560280157574954451026) (lf 10773348921001831055364)) (node (lf 44535120453701) (lf 16912449608) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582760) (lf 1099005865245966440) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 1062977062656868388) (lf 7453250302387237781643)) (node (lf 12617859212) (lf 7896161305839299887120) (lf 12617859212) (lf 12617859212)) (node (lf 118211795902611) (lf 127556167467103) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 882803388063301640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 945863679390810160) (lf 14161436819)) (node (lf 4093943829) (lf 123153356161048) (lf 4093943829) (lf 4093943829)) (node (lf 138003542139083) (lf 945837291984273428) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 1044912086343516172) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 927848737299611694) (lf 891813886658396216) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 8855364989270316662824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 860290894866645042) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 6789203541226405904404) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 127550328537124) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 6862891436130552741904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 117661569302606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 81367081844744) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3539297) (lf 8560118003799113007142) (lf 10537246853)) (node (lf 131403384971407) (lf 1080943083460100112) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 111063492804616) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 103359462211592) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558702747780) (lf 107212852920344) (lf 1044950569250865200) (lf 116558702747780)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 108864469516324) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 9002812825677532119052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 1008913531397734458) (lf 882808886426894396) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 117659421818926) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 1098983324787834936) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7231970434992514236436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 990893079265738788) (lf 4765048839)) (node (lf 26940786647049) (lf 6715398548333900709904) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 138552827412566) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 97859890610184) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3375473) (lf 9002857878166480322602) (lf 1187857)) (node (lf 3959873587) (lf 11677319192) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 76972189581324) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 127550328799240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84626873552489231146975240) (lf 13087211544) (lf 846774591849726002) (lf 84626873552489231146975240)) (node (lf 3825655849) (lf 9298086840443081441308) (lf 3825655849) (lf 3825655849)) (node (lf 1008927827197329564) (lf 882796792805621798) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664527069) (lf 9003056020057410568204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 13826023502) (lf 9003074060844199149628) (lf 1564833)) (node (lf 1614019) (lf 1080959576134516782) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1044942872669577284) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 891794095449096212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3293515) (lf 1098986069003108388) (lf 1006739467)) (node (lf 1400875) (lf 9664266256) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 91264834125832) (lf 1974385) (lf 1974385))) (node (node (lf 10738606220) (lf 3391869) (lf 909828284765110320) (lf 10738606220)) (node (lf 4094107699) (lf 8053653528) (lf 4094107699) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 1098955282677751820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 666609716033650700) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 9003001997752602951730) (lf 12550627475)) (node (lf 1515688) (lf 11274879016) (lf 1515688) (lf 1515688)) (node (lf 106390194929471084095471648) (lf 107764957872176) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 8707610881700160389140) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 1080977171206242382) (lf 9002920943954426413126) (lf 6509830169)) (node (lf 1630279) (lf 1135009369000837178) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1044946171204460618) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440925) (lf 8560235087493820203028) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 891806189405683748) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 783705503086870544) (lf 9003056064037875679324) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 116556286296136) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 666609712007053320) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 846767993437683750) (lf 9887580933094851559428)) (node (lf 129754989936780) (lf 954842293893496848) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361377491) (lf 105013292728328) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 1044932977064558600) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1946361877) (lf 927848735286345744) (lf 1098986069003108400) (lf 1946361877)) (node (lf 11363464596172407341076) (lf 92369446043676) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 138003407855771) (lf 1062930883168428052) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 9002758782482003574796) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 107214061633582) (lf 8560199078488010473528) (lf 103914386186381)) (node (lf 1548349) (lf 1008898683561574440) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 909832140035276850) (lf 1892515) (lf 1892515)) (node (lf 1056893) (lf 801722102901522452) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 846774590507466788) (lf 2483134469)) (node (lf 1384489) (lf 7822122127965194256400) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 13825409102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 882786895388639240) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3342691) (lf 9002902911963730853926) (lf 5301739535)) (node (lf 1071961176664227982) (lf 85766739034136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 120952655151112) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 107757508788232) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 10939334680) (lf 1062970465587003440) (lf 3691192343)) (node (lf 135802102669479) (lf 10469572636) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861204) (lf 12818448420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245805) (lf 846753701128798220) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 589859) (lf 891816085681651772) (lf 270359)) (node (lf 1564859) (lf 11677925422) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 909830485197799484) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 882808885621522468) (lf 13355901063)) (node (lf 57727112224777) (lf 7822203192758487072784) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 138553095848026) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960495) (lf 108856349065224) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361882121) (lf 3506545) (lf 9003056036550084984874) (lf 44531361882121)) (node (lf 63225610002451) (lf 95665565057048) (lf 63225610002451) (lf 63225610002451)) (node (lf 134705007206549) (lf 860288693293219852) (lf 134705007206549) (lf 134705007206549)) (node (lf 138554908754132) (lf 1098993765584617480) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10330428900450345598984) (lf 783712101566103580) (lf 7305793456577180106802) (lf 10330428900450345598984)) (node (lf 466969) (lf 9298167905236374257692) (lf 466969) (lf 466969)) (node (lf 1826911) (lf 93464864096298) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 828743699055018004) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826971) (lf 14362894422) (lf 8117477227315245695044) (lf 1826971)) (node (lf 1613893) (lf 12214403126) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1098986069003329604) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 8707754996888236507156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885902347) (lf 3211601) (lf 1098987168514752548) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 1080943082922901520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771728) (lf 981902374564741206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 97859890708488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570224147) (lf 3383707) (lf 1062950674377408560) (lf 5570224147)) (node (lf 4094058533) (lf 14630469656) (lf 4094058533) (lf 4094058533)) (node (lf 15034138836) (lf 860280997248581652) (lf 15034138836) (lf 15034138836)) (node (lf 70926621122665) (lf 8707529812508821061644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 7305757431078695960632) (lf 14698373275)) (node (lf 11584825526706189451290) (lf 1008898681950765096) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1153045214564941984) (lf 111057050353712) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 1008923977362178134) (lf 8117513257211776352326) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 131953878499386) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 134153237332048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 101158828245028) (lf 1204363)) (node (lf 100617059377319) (lf 927820693310210064) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 1008926169741606984) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 846753699786227720) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 1044926379994775590) (lf 1206980094170578948)) (node (lf 26941189349391) (lf 8855401004873196158992) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929206034056162730178) (lf 6375637000) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 891813885987192840) (lf 7852679251) (lf 7852679251))) (node (node (lf 5704491029) (lf 1008913528579162128) (lf 111056043720752) (lf 5704491029)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 105014769303588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 828739301008605196) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 13087719478) (lf 1062950674377605176) (lf 103914654638221)) (node (lf 4094124061) (lf 8855274920576303972398) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 1044940128856637490) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 6936804515414115024916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 990889780730806308) (lf 4630814725)) (node (lf 57727112241189) (lf 9297861653864642740240) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 123159530176596) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600868452) (lf 945837291111350280) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745239183) (lf 3211625) (lf 846770192460939306) (lf 11745239183)) (node (lf 3288719377) (lf 1134992876326060056) (lf 3288719377) (lf 3288719377)) (node (lf 14295916741) (lf 129749620613128) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 1098986069003108360) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 113262784528408) (lf 1099008059235991600) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 113260167282716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 127556167467044) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180221) (lf 9002893890470824935436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 113262784528456) (lf 909830484191166524) (lf 778267)) (node (lf 1441184869865881632) (lf 8265096203806836424750) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638241477) (lf 891820484734795844) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 9002857866071852417044) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 945859281344233508) (lf 22541666230281)) (node (lf 57728185999369) (lf 783705508053106704) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 16107110512) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 120952453365768) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 882803388063301680) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 1080963973643681816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 891789698409218060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 1099008059235991560) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 107212853280796) (lf 8117459203021131530290) (lf 3959660571)) (node (lf 8120639529) (lf 95668786282536) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 882798991828877354) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 909808493555646484) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627507527822) (lf 15033983072) (lf 8117513256112264724548) (lf 8191210140627507527822)) (node (lf 97926681115941660810297348) (lf 119858981978166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 990900782491205702) (lf 16040911015) (lf 16040911015)) (node (lf 3490067) (lf 8707773011286746021908) (lf 3490067) (lf 3490067)))) (node (node (node (lf 10403029131) (lf 3342673) (lf 120952453726244) (lf 10403029131)) (node (lf 12550758539) (lf 117657408552976) (lf 12550758539) (lf 12550758539)) (node (lf 50033483997203) (lf 1080987063925211232) (lf 50033483997203) (lf 50033483997203)) (node (lf 62129454063665) (lf 108856349163528) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 131952334995523) (lf 103359462211632) (lf 10134659219)) (node (lf 7852154917) (lf 16912449560) (lf 7852154917) (lf 7852154917)) (node (lf 1794139) (lf 860288693830090772) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 76969035464716) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521677) (lf 11275624488) (lf 9002857885863061717048) (lf 51129505521677)) (node (lf 103916399648939) (lf 113260972589096) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 120952655151152) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 1335331) (lf 1080983768276009050) (lf 9003056051943247773766) (lf 1335331)) (node (lf 127008023109831) (lf 9298167921729048674362) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 1062964968028889170) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178789) (lf 91262686642212) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7e2c986d49027238c4094891915a2242419c8e310654d76330868ea6b709e41c65359899e04a29abc5c307d94d5632086470b454d4e0ba812e8e1f083438a870f05d94d4606380c300510f7e1e383dea69f15643d1856ca47305cc91c44a187aa12829a6c3bb017e49c29a5c15f03154d2625991dea3c312ec25991e0a68f05d405d81dea68b16ec30647f5909e1fd25b4c1f516d14d0e0b2870d08fa141a9a0c715071d15c62ac8570a67f176c306533d8cba196c2d148e191c62382560c35f06c20d4c560533b815a06ca99cd339030a061c70b53399c82060471253378bb6182299acff523ce12c49084ac98ef21dfc3ab44a18d7612821a7cac9069d4cce3d2864b0eb14cc688b8f8d096244ca250c10f09412da62ac87a30ada4b0c1e14ae187a618bc2d14391876e0e4240ec84110392b261ae835116d10d3e570834f15914cbe08284a28bc7178c2ef878ca65b09e41c7532b87aa041425053298e2a0e4295dc7a525754c9e1ea84a08f8b22843e2532587a217642045121a23a448421f912aa64747548ec843f23b9233e10485db045d207e467881ea64302d4153531f8b0a08743de88b687270edc1c9531d876e1c541c9531b82d606c298cc7910d8a1cc298bc1f7015a03aa15bc3bb056d4c562d585fea6270acc988c6690cca168a1edc3c707b54c3e102807104ed4c3620f85ab07bd387670e8e7901ae3c7a70ec0d901b63872985cc5318c2149462c53098f261cc2983c03926054c16102807904ed4c0e2d883e090b3228442c53018b821d4436a52ff8ea64bf626686d68e4316442c98720a493179492452fb823e062a97cc655058602d415252f78f2e0f023b0c0ad014e1d840288028a5eb0f1c2d883dca5e7035c54152f180e24a72977c8870ffd4bb60fd92d0905301e413a40ef91d220a2074c0ef039a03a2854c0c101cd40168548253048e4012854d0a9047a41228f6d2ed0b6e16cc8f652eda0da16bc83752eb849e090c80252e9a04608f484c44a5821e1292973c7c110a54b9601983dca5c70cbc92452e180524944170833ea5bf020c21b52dd82da05a421b52db8aca494c014816703bd4b6642192d791ee207a96ac8a50fdb23c43f652d38e221c3c2d152d1817e03b2967d029213a08f47404231841208c2966c083087149261049248a59716f430445458e2615143ae52c982c2142222bc5670196115a963c08308754b1638b84910a394b0e42588ab915a22aa960c1f507894afe386816506f54af61db871d2577196c3c652b98ac60edc38f878c87d301141f441b58d76043c17441b3836607240da52b78ba2013c1fe52b5847a4ace10792b180d24abe40087c191d61f02956c6610d254aae3d2875688eb108423a52a9841e4a9e31d92a5918e200a951c88d11ee1f8223ac0d70cee11d2950c257041d4a7e392863ca53b00b406b809aa537094410752998b1a161c20452978c2e18e294ac6190c714a4e1ee863d25232154463c8dd118d4a2e0cf819703bd20569458814a51f1bcc0a2833ea51b083c2fa863890d321a4945c8e910a14a2643488e90ffd4a1e2da803d09760f82942c68b0d121e32941c6b90e3e0baa940c183014149fe09c86e524fb055c93dc70324f31f9c45688e4a4ef135409452758cbe1a4a939c1cd03960adc3c28340a4e3198415b526f826e1b9c196870324d720bc47b88de825f1c4c28e4129825e0044094469787a649aa31fc5db04c60cd402a82328c7718fc2bd863a8d231a443bd8696a4db185c31e526b8c5e023421c52698b4619b4356878ca4cf15fc2fe5223820203fc0ef44578cd6115a15ac3bb05691d860c8819b014e077c07f92228ebf1d7c3bb8760a447082405880290322066c9115243841a490a408c56708ad1ef63de8810a4cb203c431c8a110c5233e47b88ce90bb23a443447af8f5e21721f5c3cf07d5221e47488148f6b1ed444348bf8b960fea3d9c7b3117d217e3d9885ea4c70f3c26983e690df21b446e88848f731ee440d480d91d620321f5c5c507d513661e785bf07d10fae26c83ea85630eec15847b98f7221ba40bc80d11d6205a930c4d324bf0f3c1f54f0f9e0e16fc787480b91d2202a92ec3cf07d1206646e8818a4b717342ff5259820a130c09652578e061b3292ac8a90fb323543ec5253827e050c0145251828204f4014524f8ac6030405e80290926147428d862b0871493605a82bf01c5492e34985bb0d29492602c8232a48f20e447b88ec8dbb040c17446d78dba162c36b524586b20d1c1ab8ae0a487040c35882e8a48305a40b6843aa47f082400e8595046948f60e681d3036148ee1978368841f080410751418412164c16f8234924748c48a0892320ca0bc48aa52398efa1ddc13f8392a46348c418382ef06064112917d22f060e0c0c819523793b611f44eb52358efa1ddc0b5839092470bd418590369217242c4ca82bf124548ce81082ff21b945068a09231a4620bec1889034a463415417b914aa45f407c18890f8a283411c8a082ff22fd472e8e5867d0cee44128e5d1070cfe472a914d229245648b6604846f14dd48ae234845f186548a662c8a8508d6302a913c35706b2253a485c2c10592242a912c051244701540ef4a5f85820b2452f5221808204b290fd21f244200b40188ee0a443487c71480371c2d487e01780350076386290ec1f50781) (ReplayFast.packedGroup 6 0x4f9e1d193e68fbf04dc0ab47d98fb21f7aa09c167024206baa08c7d31195503e3d3940d8e2a1d72a05c105098604aaa04c6eb0f19501e32c8446a80b1c641c894038d6a1e32a00c65905494ffe3d98800a7db05ac9f653fd8072027a9fdc62d05094fe638e8392a5d302d432a92e8a7ef09e49dd81d326394fd60af839b03194fce1d4879707851f563ea80e0a7e302d415f80e08adf14cc3ca856ea7df09e43bb877b0726074c9dd53ed84f24fae9dd93e98f020e4a9f3c70b06f94f963d48576a7c722e4422539d843e0d040ec9270837b02cc0de939ca7c307cc03093678ae24d9c0ab53df80860f9a9eec80910b54f6e05580e8a7b30f049c38156a7af49441a053d5817211229e9c71f0a4105760ae818aa7a31a449e7c28d01d14f3632485a2a79702ac0528028a793162c17453c7857e02d49e153c5808202c29e1c3c3272a03829dfc719277d4f0605e80eca77f05bc1718394a773195416093b8a77b02fc9ddc27905694ee69cd88d90d094ede39987f58fea23ca9dac1fb2767030407653b182ca1c341be53af850a0a4a9d6c0bf262d4eae2ed8230a753170c1f253a783f2152c2bb53a580c6038a9d1c5e50815039e0e980e68a13058429687090a114e86952863ca73f04640c5539d86fa09bc15a539b83ce4e5a9ccc84b115615c29cbc7a107854e563ed884aa72702fc15a53918f460f0a9c7d2d503194e3605f9382a71716f4306538991761a1a46cc84d11b14e1e3f3884a88470fc421147dd8fba038a3eac8710fa94e1605f82792707198415a53818cd60ad29bfc4f108154df632c82a6a6f7176430653798b7e0f929adc7b510ad141e3848506a68f22e44525343849640ba996c84b11564d3a989c81d0ff14c363db87f6a60716ec30452eb838e22ca974c0e10d0a1f763ee88d8a5cb197c22c52e18cbe1a32964d0230b6a40ca95dc53326ed4ad62578f7ea53f38a42598e64a537030c15852938cc20aca940c83906f549ce08786bb05d51cd645c8734a4df0244074524f8e6216bc399476180821d82926c0bb249d2b061dc92e091fb0f1c94948fb87764c4a47cc031256923de97592e88adb1e6c2b648f5806a4a02478c5af253d23be1aa926e91d70edc9ad48e98ac64d1a471c55b26852376019930c91b71c4495d43ed87a60fb246ac3bb26590d3e560834e91a70f1c98148cd878e4b92414c61d105122fe2ad92c8915b073c93948a1879222fa44dc5ad253509ce102827284ef081413b4275840a09d2217c3cb085d213e0f8924c8adf15642b743f787920fda1fec3c907f90876101821c8433080c10c421b8406086a10bc203042d10ae1e5842a84e3081413842db840e0b6a1eec3c707b90f661e383d887c30f1c1f04485879a12121fcc3c907f10fee1e483fa89030f342404489879a1222241c3cd090514262ad8508888f157c223484d909e213241bc84f106d1fa642787e88fbb213c3ee41c7915a071a07ec8ad01f91fce45687f290e722b44394841915a226a3edc8ad0fb51f9e45687e6801721040054809908220223e9c8410fa51f1e42087c68f6f22843db487d914221f23e8c8a10fa1222645088889177235446945d391c6174a416c8e31059223e471888e917323c4477489791e2225a41dc8f1107520ae478882a916323dc45847bb91ee1eea44ac8f71129223647b888c90e323dc438483991ee20e2417c8f7105d22de46688da913f233444f489d91ba227243cc8dd10f121b646e886c904b237441247cf91ba1f3a43bc8eb10ed1fee47487fa8f5b23a43d6488191d222023bac8fd0ee922d647c8774916723ec3ba48b191ea1dd22e9c8b90ba51ff645d85d28b0b22cc2c247fb916216123fcc8b70b091fde45a8584838f1ff40e347df8ff6071a3e4c7f9038d1eee3fb81c681fb1f7c07e407b8f9201ea005c7bb00151ede3db800a8f631ec400547ad8f5a002a283c55b0a0d137e2ae84de89c3157427044498abe1122214c3cb085110b61e5842c884f0f2c2134487879a121a9bbc5590ad94d5e1e79356a6a7158c9a9534f83ea4d3a9a0c3b7268104be2b1812e95c3082c5705329876e4ca2997c3d5265d4b8e2f292e2a5831e8c96053058c3a4c1296ec3d325b94b7e1e992de894b1aec25252c787a64b1a943c3c7250d4a0e1069282a59b0f4c96652b787924ada1f4c3cf07d14b162b192c4a4e30eec938537580864972930c5bf24c1498e022926285670eec15942b987760ae222dc56708b514662b1851887cf0f3c1f343e5879e0f9221bc3d3086d10d61e984348dbb083436e44558ace1152229c56708a511662b38458867b0ee419e434187720d021a1c3b90685127e1ea849e872b0edc1ca438f876e0e3a1c6c3b7071908ce1048232845f08241174235841208d2172c20d05c90ba610682e8845b0824116440b87a2102a277c56509dd0cfe1dc833e85db083417642e7841a0b9a175c20d05d50a161058284881b0f44206440987a21022202c3d10809101e1e8840688730f4c21c443b87a610ea251c3d5094514862b185208a3b158c28e451b8ac6146a28fc5630a3d49061e992408aef15842bb41b5841a06d2947c3b9251d4dce02184d88c7f082431f43eb808a0faa9b8c5bd0da94dbe3308694a6db03b49b5c05104614da60a99367914e1f9647187e4a6cb04140965363807a0f7a9b0c4d50dad)) (q (ReplayFast.packedGroup 6 0x1a943cc8671116622441ee885110b61ebc3e383fd296a01aa6fdc4191bf5547620c94b3900e37ee42c88cc9b8b172c20c804d006237ec10787ff100e20043d787c50f66228403485fd08ce37126fdcdfb083223326fdc03127b91f562e58419009a1ffc40388010f5e1f143d988a100d601a42fe81eb016e19e433887d49bbf0edc1dd8ddb8c5e02341424d978cf217f2683c8cd0772216c42987c70f6601ac2ff835b06d236ba66ec7b311420ff435486a70d4a01ac2fe85ff0ca652d43cc889111650cb667a951b065a16942df85c50b860eec1dc8587045e08dc11a83b70b12005c2c5801905da337400683e71b2e341c6978d9505fe37a26cbcd3f1c1e356617f8d9e9a0f0edc1dd82851a0e347c6b282ff1ab1341e6838d471a4a134c1808cf09a0f08142e583c90062341c6d08e13097e1864700820f0d5252ca683c2ff09a60c5467e4cdd9982327417f8ca2865b0cb41f483e509a2325c64e83151981208e52982c115090cb6683855d19ea546c1db878b03ba073c0ea83b907760fa49ba925d07ca00340078011097e132ca8e8235035a16442c985db08760bb422d8d9719ba37ec5f68ba517ae301c59b8c010dd204ec0b2870d03ce196405c9525104620d445982a7077a0cb266ec1cf03aa06b46ef8ddb19ba54a62808b449bf70fc420c8c311bf614047024d0787ca33d4a8d81db03ba073c3c384bf09de2bd49ba8c0500c2039453f4cdd99ba341c0c18ddeaa4f03d434f8484a55f4abc10755258abe02e40e3485f90be1ec2a91c07101f654841074d979a1234cc17e8d96aa431edc403551f899615daa8ec78303aa12fc265851caa370ee41dd95198bca016411a55178c464b1aa8ac0170161544e3ff8807100621743e888c70856026c2338638aa23507c0c5550f89c6102aa86c073100e1f4404f43f78b960fdaa85c50b258d542606b8068aa0f01e430e842caa0b17141f25503876e0ee408786bb05d949860229260aa03231c31b4d1d8e46193a67accf51a3953fe2d386790c7153f635882e6a9f701c404f54f9834a04a26a6c01f0255352e3e7880299eb33d46a582f129e63532a7bc6af29eb16f436c54f387720da2a78c1a5244153be3aa83b4a9db10642e5804d07f94c5620885cb26294cae271932aa9d7138ca74c5d90815539e35480fb090953962648d51820a04aa67ac3b707720b9ca2f86b119ea0c546a8546b8caa51aaa71c3a725ed538638588b0a9bf20bc42153c38f4207c416493c2a7bb4f7410754dd8b26102424d54db84160824159449b893613baa01c6b92805536637382cf069a0ca2a6bcfa323420c54826544780524d44a2354d58b8a4dd2a69c7a929a307ec2bb54cf8d9e1b4498854cd856a0adc13e82230b45532e32a846d05861a1aa64c6250c9d501e05c9406a98f1de43c2868ea98b1b9409c84e0a98705dc38f851ca68f1e549a354c1817602f40145395a72a0f12a5fc15f0e160deaa5ec3af263952ee3788342a9731e8ca5bc1f308d615c2196c6e902760cb20c6c533031952d609c86e509bd52ce40487f89db744ec76d824f211d52c6129902ea95f16e41ef53b787464edaa56d4ad295e414412790f4a95f097412b901ea95b39e475282511ca152ae2b894a7106e22baa54c4c109dd1fc645d87f0a71f07a40b08527271e4dda086c3550219529e1aa81370dce0cb2a52c70b0ca622c2a51c14509dd2afe2928abea94307bc0ab53678dca1bfa086c13726cd0426086810903bd527e24584faa93b2bfc2998ab8a93704dc09c8bdca6cf1e6c0f79366a93307b41d3879706ae0f02a4bc3b702d6077aa4ac53f0aed524e0b58392a92301843ef548f8cd6032c22c548d833a488aa45d45f124552261be9487907621129c8c1f5272152160568298a907316c62f8469181952060b59328a8ff1ac436c531b8a9607e498d547d83e24be43d092d710860f12a0bc1610a564bea307c60f0b0e18423f7c16b282d1f6609d86e9038e20d41954229818e08a415b47c98fb20382068c15f03ca1fbc0c480d101aa1f243f2814e8fdf1fbc3f587e50f76034c0a7547b8b821b52a3cc04b043951563359454a8ef0ac4a3ac1d9068551ce0308156a8e30a2c9c0546f831651b60dd814ea8d70b0c34254698fce20d241fc83f0315519e17f8e8aa8cb316c2998b4aa8c71e1415b546182ce04840d652bf859e4afaa2fc10305c94d1e9bb93470e61517619588370ee9516e15b822104520daaa2cd351056d515e1ea83d30a3506f632881bca8ab032c15b545380320492a28c6cb023e3fd2a27c51f289b074c408483f8fe620fa9dbc15f0e164edc0c6544b8fca1f22a24c7f50e61511e13d82b4a88b084413782b2a887074c28f5441843e0acc158878503b20d021a4c2e705ca042c962421384260d2484a538181964e02a1fc09b287b1f4c42d415d8f6e206a08ac11502b950ee33082b528730a2c9565425a84a0992a1bc1f927c950d60219356a867488c0955405876e5012a06c64b281950c60e980eca85f1f9442383c4a85b192c349542b820604aaa14c1770721509e2c485990db15096076826d017a180c11a85a30dda2b02a0cc27f28311f563ea8446a8470f0ca10c18d283f1fcc42553a78f4e4e9aa0ec7a50c964ab2a0dc7812775506616e8028a82f09e498e40a981524b6a9f3c15f27cd50560b381690051) (q (ReplayFast.packedGroup 6 0x335ea798cd69a87142c9974d3b8f3a347e1e08d038fb21bfa67ec8df0e0533b617780d319da364417e8d0299db33b417780d319fa335417e8cc69a1b4fcc67fc7bb108533f668f8cff19fa12dc25d8d9d1a1a3682694c4e308b133fe17e94f305e233fa692c1e72845347e2dc803f1a3e33f41f0885b10123492680c0fb1a0134962dc803f0772083c178823706ce33fa68fc2fd0b7200fc1dc83e110b620241078309046e0d9c6c64d0d876e06a43a983b49a031aa42434ced85de034c6768d8f05fa3402676c2ef01a633b2684c0d319e30bdc6c84ced85ee0c3c67e4ca38c3218f25cec79d0dfe0f143ecc84d11cd18de3ce83c485df034c6518d25199a012419083b907760bbc69482871a3e348414e83591739034e06987d9199a34ac1db83b907760b94a2f82e7003e33c42c986990b32162c35882851a8e347c6768d09076a06a414686371a761c946a14d099a8e34ac67887230c6f0a346a186191a120f1c024820311921fdc31b85cd0cde181c69f4d0990b24a1a676cd4719e20c4c69447f99016086a3ecc0d30fb216d469547d981a60edc1dc94fd1a8d034e16680d30b7216dc3fc40d39aca384c95280d319da4a947098d6501a60c5466340d381a653cc18a87d899ef004400f80b08fb30edc1dc83091b5d03e61f092910c71034e1db83b91a260b9ca818d0d1b4a4bf468c869f095e0b3467c85991be633dc2c58593190e00fc024820304720a7410787ff1006221c4058881104a20a468492c70c0e13fc337848709020b2c64b800701f207c406987d9042d36961db83b929fa0d146d28d1899db4bf46764dafa9fa36ba982c41d1b794bf61db83b929f9384e1db83b928bd37ce1db83bb05ad35961db83b928be4a94a8183b7077235946868df3095e53f468c4df3807e37cc1ef885b1012226c67c4df38836342a6b2d2a5007e01242e69503076e0ee41dd831505ca0b9c078801f0d321664358828519da359470084b11be6226c6c44df3878e012410187ff11021fec24386190c3a13fc70995171be54a9616683b70772517c3fc83151a054a3630c88f09bf714042164de98842172c02685fd00d2119c1fd4de3a54a18e26efc421253a035c00280689bb319fc2fe4c93992600cc0168cd89927329c01c8c929bab1f2c42e842a9b9b1abc9934dc78b7a134492f4da586160c5467f4cf58d26181a196c413083a3762024ccf5065a36940244bd986a20d845ec4da59b4a0ee49224dbd80660f7c97380689b530a641478625050936961dc83bb119e098c6d283b90776233c1318ca51a4e00fc11b951b1b52104c2dc8dc49b47218c3fb4d9b8c3a4c4c9824815902a0f726cac0330f8e216c1ee4049865a01246adcd5b0b5a16ac6954d5b9b9a16e469f4049865a012467a4d598b22193a699c7b30bf534be2cc864e99bb49e40a9481f858651ac40f9320997b188c96642d58b821d3c369404985aa012265cc04d00d532263a792fc85b3166436a42d5aa360edc65c82d91b7a34ac6c882d50792080417b82fd05e237546d98c891a0617043a88d33076a329c26481a3051200c40268dc719b2548c6ae46a780e2548216cd51b05b234bc65c8d251a7e10443538ca3a9e6349a353c3b705ea0bcc1778d4719e234a43a883b502f6068c1448ccd1a3e00e41ee943d29f50b6601f86a705b20bdc1788c891946337465e8289051a083c40387d1076e0ed40bd94f31ab653ec66b4d3387720eec36d8593046a341e0068019025533763a88cbda9e6368a651cc89007e546c6f48e0f0b961044660804d1a0d322611b83b919120d946d64c8984a2095c65042d99972546c6d082d91b3e322412b8ca2991300fc10784110b82201c42c83df094e1b6436b86af0e9e366c2548d9c8d4f00fc65c951b05fe0c2c6c68d951b3e10441038237041e201c40088590f660f7c3649314840f0ee41b34049809232e416a82071ab234fa103ccb92a360ee43538d2f1a86349435082f51a4e3274103823706cd1a9e65c951b05fe32f46ca42d59a560bfc6c842d185a210e2103c033191210442e58207078e1a9c6998ddf1a3e18643fd885125e9012602482d52a360b643fc8cb91a4a32f601f8ca304ae54741074cb9876e0ee41dd8caf85ce0b942c9801904690b661db83b905b11fe61db83b91baa53f46c846a5850a0a4216ccd9529fa37a216ac3b70772383ca7e8d9e809301246e682d519710b5e040828485ab546c6f184131a7e00fc6c0824f19b90b4621e83fa845b01c404d404985ae0b646538cbd05a200fca8d822d046e012465587af082221441ee422d807e546c65584111b890126a8d83b9077608b41178049002e16446558caf0872104421e88a085a300fc1e382d5040e185c16887f70ff2161442c8809118e4a341ee42d5aa36172c65542d1876e0ee416a82d117a90b6664e82d7aa360edc1dc83bb0d4a08dc12b822d045e34ac6978d430092005c2c885c90066107c1428d1f05ae34cc21c843d11421ebc42888cc85af18641e38207076e0ee403c83dd10a21fec3d682d905ae2f52352d51b0d4a36f4697803f083e37169ee83dc99bb52cc10746a59b8a34ac6448d430d4e1a9469946a78066172c20c804d0792081c30b83dd10a2216c42987af0ff61f1c66e46a5806632242e58419009a0f241038ddf1a3e18646fd88c10fee17f42ff86a90d4e) (ReplayFast.packedGroup 6 0x17ae06b80a0812f12cc2f5811d023e019c00280968bd7035406b912a88eb486c23a85ea8c0301cc04d45eb9e9e3b7489e80d501d21a445424475a27a19f490543fd8b1616946d783cd0f62162c2c485a50b0e17ac1fe87d50c023da47f082570872083c21e880710fa11d47f546018b1216942c3880d1ebe10ec21c84ff1bbe10f434f85871b4a18044618ccb1191377e12e8f529b4b10f445e88c119971ebc44087d1200e3d7420584dd1ec21224004929c8c0316947b084210cee18ec3618600901b095c10788070f8a1f444068ddf1fb5217e0b68520901b095c10788070fa21ffc44087af0d3e10ec21c84ff087a401c4068005000e4a7424484dd08163f3a406c257041e1ffc3d7843d200e13fc40387c511021a7c406848909ba102c7e784212a11203612b820f0ffe1ebc21e9007100e1f442558009253a3f3c12b820f100e1f4494e8563081611346858fe50a2213ac40647d59ff63d9c7ef869f04ae4a8421d84390ffe201c27f843d0f5e22043e290071fae102c26e8fe90912108406b800700d10ff61fe8ffb1ece1f542bf885f08fd331e06a809a90bf3d9c95088010f661ffc405825710be3bec4e8c31f05d1217e7fd825710be27442ff485f9ede1be470b47d5a5421ffc42e82010d3e01cc1e687fb0b963f5c204843d085511fe17f8f9a87fb1f541fe885d11860fcc7b043fd8c2e01cc1e68fa9085a10f423e847f08123d742e58419009a0ff44db885e8fab185c0398257041e1ffc403880310ba1f44463842d253a027c31e84ff0a5205ec39185531fc917ae2c485a50b0e0f3477b8ee11df2080412b869f1b4a12ac3ff88071006200477987af0f8a231c3d985eb1dd6172c6f487fb0c2e1f522f5cccb198e102420584eb0bd63bb421d8511089a20360ef857509f917ae77783f38c2e19dc31c415d8b1216942c3802b0022003c00683cd02ba0fcc40685eb1dee3b8477c82010d3e36943ff87af10ba22047878eed0c2e1fec2e58eeb0812102c21e84dd090a00242154f0f887610e427f843d0902401c26e840b1dd5369612b85a5041d17ae2f58da49c2f0ba41978faa9b4b300c4e8c4211fd11a9e1bf82ea8bd716242d285871e1e3d847878feb04ae083c40188c70ffe08041e6869f0d4e17ac6d289d08bd7185c3fd86390bd6300a4e8c69f04ae083c40387d10ffe22047e6840b09ba1214004809b01aa3e02353c69f04ae083c3ff88810f5e3c3c21d843909fe10f42438481000e137420586a71f9d20763928536901b0f343d8ce451c52391c70b869f0f611ef6175837106fe3c4471647b18402162c2d282ff06220c2c7188e351c660ba4175832f06e20dfc7158e2d0b9a18649898f1087e7162c2c485a50b0e00ac008800f001a03d43d8869f0f7a0c547318e190626394c1f9888b103a0c0472782eb06e20dfc7888e4a87e70f34242848709ba13fc205843b1cae39642e580730c2e300c4e883f326191ef62c585a5101a1ef418a83011ff9401e2e58419009a0fea7fecf0f20793ea6039861708551ef618a87bd0d3e03d42c585890b4a161c18993c905d6092c12f8da5079a3ea440d8889090a121c26e84ff081610ec7fe4fa99f520cbca5647bd8b0e169418a869f01ea162c2c483cd06260c3417482eb0f7a222c242848709ba13fc205843b1b4a3ff61b8904b20b241c4197837f200e405c4e885cd1b351ef61b8831f103a1ef477d8fa9065e414c8238f1106fe404a7d4c371201a3c44801837f1ff93c4630c930e9b4b1064601480d8d3e0f346d2880c9dfb0cbc1194efb8b9a51e26d2c31506260c3417482eb1e223c14781831f065e0dfc77d8efd04061734125804b0c324c7a406c301062a3c023d8c58b0b4a00ac00887b11e26389c40682fd1e5d20367898309101a3cd26a3c4210cee17f2406c25705d20c7c1978f170b9a012c10e8d47041d1ec607a858b005600441e68da521263b7c1008257061246ac17e9173061e0ba417591cf063e0cbc1bf90bd21b217340258071043a20343d84da58b16169401580111b4a39946f9c2fd061e3a647598f7505d639cc1b8837f047e37cc73a4f7586120ba41978ea89b4b162c2c485a50b0e36948428f0f8842300a6d2c0f500560044007800d0402095c10783090ffe217444082fd061e3694002804b009a3dd4204840b087a137424284830b0613fc21d842b1e1d3dd68c991631dea42da787d19922ca42e477ac32f05d13696440880b0f5e00ac008800f001a0f343d6807100e6369417482eb063e300c20c8ef50816137424284830b0213fc10e843b21720cbc8cc4ef5a1a60dfc8de4da5801e00348b2843b087213fc21e848309ba102c8b186a7883222820aec58b0b4a00ac00883cd1b5e03d40ae90911e9e3b74100802b00220bf418783091b4a45c48e691a9065e0bac85d837f047a012c86b86a7041d0576015801102ba0c54847415d8b16057418a8f0e82bb03d41e683151cc20c04189830d2082418c82882e905d60cbc1b8837f2016406c101804b0c3201c40ae930e9c4301cc30b930c9b5f3fdc7fc8f651c863bd417f8311061636bc7cc8fbb1f520bac197837106fe3db47ba823d1be7186410792ef261d36be17f82e91f31369617e82e922e1367637994a29b1f0ec498d4d8d806e00c47104cd784fe05cc1c64cd599aa0bc466b4d658472083a6a3c80d1001)))) (q (q (ReplayFast.packedGroup 6 0x2c2a40cc5270a5a2c423fbc0b928011ef61d9875c8f6f1e8432981f108ce0f149c488488def101c202800d0b0e497235ac29d0435135e3a784d70dad18f61978364894b0f54252462f8ac2159427d46118c4610d22fdc6e502721e741b083c5108e1f9444788e102ae140e27084190e050ff638f8177072503e630b85b101f10fd602c93a2842b2aec55f8abc81cf09746cb40998392039a003c043008a0044007847b1186129c1fe869f042a001c71480f50afa0c4c72984cb1cbe060c1fa82eb0d72026472c8439087613fc28e848703924904442889d1cb642a45198b3708d614e204cc0451c52132c34f84a70056109404c43f59cbe11ec1bf94c31c9610ec72c85010c3a121c437862e86930cbc8a082e8800f0ff418a800681ef013c10d400787fa01142be83fd008a001c1858e32800f003c0228215000e0ff42db869f1186129c0158011001a03dc10787ff1102121c27f843b1c76140430842718cde347207bc23704e23bf407b42718b260ba419780f787ea38aa003c3fd008a00ac00680fb01ea38c400387ff0b6e0c2c719820f046e38bc44d82391c8638ac2ed8efc800f003c022821501ea03ec718800707fa230c0088887101621744408311061638d471980f71c8a1ef42c98271087638ec30b863c84e31a7c2538097008a00ac008800d08f613fc24084dd081638e42658e4129861c941728daf063e0cbc7218e2b0b9608fc10e40f781ea01141fe88c3042a0c2c1888e3510ba1ebc00780fb1c62326c64b80f7000e002404b801108f609c43aa874b1c82140c71d84390876530c175859328060d2432f86071c85140e665862e869310e421e844b1c7a38e420a88a084e30114719880b110e326464d8c971c6216dc100869f012e00ac008800f001a0f3423d864f051209c43378e2d1c5e164c35a86b9250a390c44d825110021ecc3db87fb0bf6187430d86f71c76140c21d84cb1c56530c19783488f6f15fc2e682751c560a6c19782348caf530c28e816d0769161618f821684e30a2417582e91c5a38bc1b8832f04e20a7471545038436087432b86e728b908561fe88c3008a00ac00886130a06085407d80f51c6238a471d85850ffe217431ec62f0c23132c72045858b6e166418582e91c660cbc715820f07eb08e4717421591860ff428185990c261a7c25380450056004400683cd0b0a38a471d82010b6e01cc1fa87ff0afa0c4418582eb05d238d4719837106fe0cbc7168e2b261e083c6cd881b042a1eda1fac5910c260f3444087fb0f5a121426e83f51b49161646183fd062a140c309869f1cb21844442886d0b0a18be0398dfa8c23129c24385010b09140e00680110056011404b84a70a0516162658e5e8a07140c2bec57d05fe0c04714457d9c620c5472745038c5e188c2cc85910d3e0f3417582e906e2140c7148e631c9603d4186820500e23c44728881b065e22243db8e49090a013c26e840b1cad140e31786230b22184c10083150b6e0c2c7228e2d1c663c441978887103238ac3ff8585041e173411b860d1c850ff604b8045005600440068e471cca15f476f85b30a061ffc10783fd1dba08dc99f8e7304723a2a281c0451c8e03d473288c3094e15f476f830f1d66140c7648011001e221c44082fd1d32184421d84ff090e1a646ef46118b3218bc1758e7506e23c422bec5031d9239940228e4701ea230c2538011001e188c21d84ff0afa221c44084871a02160c34c8e99061e3acc1448e75261e0dc4175457d9186003c2818ec90c4610ec27f8e650402011472380f51982331425380970056004c008800d079e0f343ff82fd061e3a64759928305120ff43088e751dba15f403884871116002c31e85a30d6a1a8e94286068a0739940228e47061e3acc2818edf00e6230c04b802b0022003446586110af61fdc3e5885d085a140435147f78056230c0228e4700e61fda465c0730ffe201c44387d1013e05ec0c18ed90eaa0a2473a861d261e0dc41da461185fa3a646608cc507fa083c76e82370c221a2434594031d163dd411c8e728a0701cc0228e471cca230c04b802b0022003418785030fef027c0c186a389963b6231ec5db0bb239cc0278ec68a07185c2d980730402330c1e687cb0fa61f4442e88cb100e3ea421686390c7a0ff410785010a0619bc3c9865326123b7411b860b11da172445886a30fed37a603986172a25377e175837106fe3c4473a409981ea396c72c8e5f00e6060c2808487111622143e9886d113a026421484650a7136be2db860d0c0e08dc33792a89b4b102c71c4ccb8c3a0a2471648c986fe0cbc17248c3812e0f92406c7130a311f562808c3c88eb1bbc2d143fd8b5a083c17e8309046e08fc74c8ea91ce60cbc7ba859304650fce311843887c718bc21d415da7fe083a04bc043008a00ac008800f001a0f5c2d2858b0b8a170c1f185bf02ba0ff42598475012e3b7c94f8df31c4d025e006800f002200ac1fe84b308ea025c1f98f508b030ecc14c43f38966169478982570b12083c40087b30b0e0fcc2c08d471e8d0fce12b820f0ffe1ebc40387c510021ecc3ea8f410816137440188c7110203d424484ff08763d0c1f98f468fab37a47a34097801a003c008802b07fa12cc23a8097210a10843d8c0d701d229ba04bc00d001e004401583fd096611d412b85a5041e201c3e287d1012d) (ReplayFast.packedGroup 6 0x527ea4f84fca8f351e41075555806238b420c804d2561554e0ab92790dfd55460a28340aa9f1b2c31d4eb3899e3aca3fcc7f90ffd553636187049b8b00fc6e25501aa02200aa3cd4790ffd108e09d8422aa9707cc2b8925501bd03de2e880f6aa93087c1b45547a3063a84209918eaa57042ca95554383ce0ea497b4897912e2112a37c0371a9608b2944c037013a352e6a5820e829f045c0a7457d8afa391c17e8e9882b30564721442da51210b20acc2fd1d2d05560ac81b702a915be0f285330ade550c45388a501aa1f943f6946eaa8b06ec0c555438a6615bc96a818ea63f2ac454a931f1475550620480c705614f66a9c80590cd642da857cae706c2303281ac4fd09f612f42774beba06a0c047ab4b138f3a41da56fcb1306b60d3456f4b1397d60d2c5894245a15e3a941228e68a15f097412190ae9c9309641208e48a0ef07b49ec503b89960f9a7aed0771eba0c0481d553f9fae13eaa9ecac3022e2c52a9dc177072954e602c8230aa6f39241228e60971f2e3c5bc527b8dce49ec99655358096508aa99c57d1cc953763ce81ed29b954c60f694b290cf396c4339068a8a31e043bd9450aa5f1b149b34c758d8a31d2a96c05709d6102aa95c38105d5548e0f786e7026e1e6c2b888a70fca20cc47095229ddb00bc7765523a3a6054c18086fe9fef548c33f867d1fed548e7f486791fcd3b0608e86c90639096e760825aaa431e4436286feaa3b07b422e945a9e133c2406a8e5aa99b1e6c0f78570a7e34124a668e50902f4a44469421b902e086a431c80f10c64ada839d07327e1544e26593deaa13016420453f1a7e2423aa81c1fd03bd537e2788404a0e719f433c908090cf104c839442387e2108c270888d10cd5376a5394df07815336209904aa97f12fc6ce530581b64c12a5ac02f1ca952ce1e08abb9576211aa58c1ed28b54da69b48570a9470fc4270549582a652460dd8188a8fb07d4a2d5479910e20a2a35c1d901c951769a792c32439516e3d19399243951462a38756a88f1f44300543d899a13f2050c6e70e05027605080010139508e0198d9500d122a605f82b08d0322a445d8680a8031b1462f53f58d8a0d648bf53f3855a19b29f8c67f21053bb60258e311dda01a29f6c41b25e94f8630b88fca79322c446f86fea78f0b0c2fe53b98b16161c1978efd00320bb23b0c2090ec149360e9924c9b370f2c6cd53a3a9b6511a9c4d31129994d5e063945aa5d30b0c9744ac18b3e2b0247ec5b111f93ade0f88eb699ab034c66a4e4b8b5e392a6a3c5a71a8d17ae01685ea81cf169c073481f8caa207a0c6c1e903194cb60f59490a6571e849dc532183e24f1a98fc53528a14c6e23593e0a62b00dc107531380720f82987c5b124d94c26164947ca60f0eb49f652ef83e24fc22b6c5590ad93b262dc8ec89d8b05047624fd78de63f5a716c0311c593bee1258efa9b1b00fc6c6449b8dd6126a972c3a3297d4b66261932a8fdf0ebc3f752a983f25252952c1e727e515be0f4856ea5430f1c9834829840a20a290ec7a324394a7e06092e4a487004c00a933c84b752b4126825b1cc1486e038861904e947e6285843aa3e716f499f51db8baa175c3c651cf8a86473a8e9c6e70655474629f9436a39f122c8e6c16d0a3946f6184830d1cc946ae3c287810d7a4cf28ccc5950b1a181a761d199084210547615199a3f2105c76a50d980ae101a869c1d1039606b285ec019027e537285bc5dd081141c602981dea0b34164541846118654166235845d14f54036806846b08d22a12806ca8308da3162762c22506813b06a568ebd84b2097ca584eb7857e0efc96c93209d6b3ad475b900d08323b1275bceb51d823adc20a8ebc9d6b3ad480690591d893ad67608eb4a0b3403421091d09d8b3b148ed500d883a4032829d0530822103c9055053a3fe106c8fa501ba07a42141808f60a02f405c17e831522d5405e7f582ff1f2d3e567ca82ff05fa3f627cacf95062a458a809d01322e20c547cc501385fe0bf47fc500d883e104c8f94ec58842105c8e94ec19d8a3b3c2088ec09d8b106c2078ec4a00f012411e823919413ff6a0182ea8acf159c06081de9fbf07b40a94fdb84120f442f292d29faf1304a5149439282250c2d14fcf83ce07c40f68a149f9b22744424fa9859e0c6a7cdc69504d2197411a4f759fca41fc18a92089edf198c2d14f5f8116144421d4f518ef61e043ab40eb83f603aa7a1c1e727e93d063cd93669e1f1ac477a4ef78d621b52779c23706dd3bbe4318806972b0cbc36e4b8f972a11745c74eed90161efa775c1a3024921963e388648fab12a43ea4edf865e0b9a6ecc5ad04a23762764c03f07b93ace0d381289ceb0d5c72cc1531c9f4e1c1e04e4b8e4a1b3263ac6c918e904b600f812c91f3012c47c4e458206049244dc037113538eea1e809e9c631734025824b043538b62d692a09c2f16b410748dd879a12bc46e4dfb83ea1e8c99683c49bbf50f41ee45ff8b56107c12b85fe9b5f01149ab4d018a0234026d2c6b11b2f040c1754d1d865e490a665c04f0ba20fea662c36324fd326e30b88850f6a21b442b842d0002234a64bc5c326e92c462e18b0b89960f9255fc6b105d52aee47087028f6f0b243db48cb91721cba450d3e30e5d222601f93dd07c1206e1a1836890330114269812a842b085440c8b070a66)) (q (ReplayFast.packedGroup 6 0x1a443028ae517fe58c40fd80ed017a074c2f48263068a534c29181fb0cbe196c96680a5015602b4048865d0f021e141b48343041a3e54ade852109f25814b19896592ca2514497894f02c250824b2d63712be25a44b995e312c958deaf08a132c6b1e5c83b5633841a168c17093caac631e14ae68209041a206c1324b3587320e941d38b34ac3b3a6c8be917522ee45fc02685af2609573658784fa97ff072cae64b0f8f0a13bcad483d526792b9607486910c0a4dcc32f865b259a029405580ad012219741e890b72a5a101402c95650036006427180ed0b4607240fd84fd04ca0d143c0878506d204941a186b105be136c142852305220e5cb0e945d0f3a2b9483b8b4695cb2b9455e815f161d2cc61cc8bff07562cc28cad19f1d42460c8ca8fa3005e03e2587cb0f157a50863ce9420ac5f04e472c54a989fa13ec3c295a9295213bc25f85c7267958b61058292ac5319b4b129628ac2358446114b3d967a0b0458e541f98160b045d2418f874a55cca0f818eac571754b14c5df04d1589e2dd95b896b32ca41608b58ac4358845aa56258f161e043c4877b23b656e4b11c5890cd958861608b24ac3f11744de561d9696316c3d1945d271e148c28f8c54ac07517490e8523108e3d444709602ac371b447a856198b62508a9fac3a727e9585e0f383a52ae6507c0c4542183ce0e94a10957296370e941cc8b1a96670e941cc8b3296b72d6c1609615874a0e9c5954b5b874a0e9c5ad560d8f161e043c4877b2c19584e3138438a3cf479c90b841123f931fe63f82c1179558461608ba6ab7b1e14ade560f8f161e2403fc07f00fa077aab2c0530811137e37283f12aca138223dc47b09bd58362f18234ac171b94adf5431839250c2b04c211055152a6a5484faab7b13bc1ea865f0f161e243c2933d24a642f4ade5607899a12f48d556058a8e534ab01c6bf0e0151ae0e5946a8a070d84281560186c2575aaf3d5e70fc157fe24b91aaabfb045c0f187910d8a5752afdc1310685406e36786bc8feb1c2429681610fe90636299901b031957e609c86e52b630d6cad855f78dca04e466eccdd0e0557d629d8491298556a6ad484eeabe7117461a54ab8d9e13f2776c1ef2b02229c470879b026e52ac776810cab6b150cada55f18a46136aa3bc20b04120834a3b5417874a505aaf7c7851d8a4a3c0a290b71f2a13ba737ce6f049e4022ad6d0172a66105c7ae557383ce56b2829d0532ae557b61048264abd7125c35e55e983e611942b855e782c21eeaaf2c5930b3219b2af1c79d0dd157863ce9077822e0e949bb450382721b940f6879d07524bdc83b8847111e2384281537783c64ddc1e055df839615daaeec79d25f5576e2908697072957660a284f8a5f707b41d28e59078206ec42587f325f5575e08c81ed075214d497b9377908e212c3f287f326ed1fd60c587f52631575609b86e72b09574e1d4870b02be4f9c39781890b6651baae8c6d51245573e19f833d028208c2ae6c1d901d9571e3c0878505be571c1a14d0386c252643628d02914b1e4445255cb846a0992452c1e9114957260af839f25f5571e0e88394ab8b1b3c3ab55c382325612ae0c04102495516104820d067922961d588a4a6ef55140a948a58a661b144529376ab7f538438583a311da1cc2aded4c103bd56ee2048d9c907f4b941d1815f107d56e62ea8606a56300c49588e2c9edf199c7b745058a0a111a951c1eb254556be0a295af1b3956de1ab8e58ab6b12448e655b3a4f23f7aab7d4cf28a11ba6374956e9cb307b472c55b1823a1b24ac255af8d760d0aad6c3a50781396608b83a51cb156ae10f82689ddb3bb40504f95841a0f5435d85a299fb3e54a9946e98dca223467e44238dd2108aad4c48d09f91c16105820911511c0638287650e01569e3a986d6ab4b1b9438155a3819a077a452c8a7114a238445c86ff18571da498c4c1998561b2460c55a18a420744277559f8e12058439887f5031556761088266ab371c2c1bc4f9b81da02f47cd559996de11745bf5597908e211447088b92af952c61b094b0ab2b1064224557d8d8a55f2ac9c4bd0a41562e27d958b09f9564642694989ce3094411c8e708e6b1e44a4c83a70d8a1cd2ac7d19d231e10448c1558d897e13ba829d05323d610548ea558b89163672805c25d0486093c80555099d6a542413455898da25142951c0612545561e08b958599ba1bfaac1cbb308ca2eaa591c117023a2c8aac0c79b0ae155fe0a28342a9db404c7ae84192a652d4608b811d16a14b56362920a9ddb3bb49b45041843e099a80dd2d526ed3e5612e824f1f29404e8098f959f2a41048485017a02e406a432c04d29da219403455338afa54caabec72f0ed21bfa820c301062a4102abdc1f70acd4a8e09c956f2546055aabcc53307525172abbc353014155d63bd8576aae7414c8ee556f827255ba767cecf04ba094472d557183a20d0a840c13723a53b3e840824f1d9d55be1f886e509c155b60f794aa9f2b404c7b24f5d9f2a3d72ab5c53d0a3d55a6134821f2acf0da4136556583821122834ce5b20d2107c84046818be21a02ab1c45d28f9558601f83e087131e2c3c4878506860e240ef555f8dce0d5438146818f3e1a042b8555da896054a727c1ed022e0e947278154aab74e1c0aa47358e6a2112aacc6e7026e49f2aabd54904d1) (q (ReplayFast.packedGroup 6 0x98c1de84f916b20a4495792432c824cf401180b0a55f58f4367945096b302049578b58922f247448b89271222578c481554b839215da7cac389077a13ec63ac65f0cb618142ea8785103654542044c27857e24c24c4c2bf13112d66302963e90370da40a28d9d1f2a206a5a8c2c11241296615f8b9a871358948cc96270baa181c2c78a5907122d42527c2c1149d0e260fc877b014e02bc131878506d2494440d8389052206a42bb43898cc60b5ca0c80c907112d4652c96252332589c2ea86070b1e162c6148c2704c6029c057878506d213f427d925116a2206c0148b590242043c14881a909b52d4606492531553100402d4a598bd2589c1318c290baa181c2c5954b14b22ea41de8a5f068a1e043bd8785142e0da40308aa92b121d6427c8cf7075e0514175881a955307ac1648b5b2c962aa42788b51025231d4723564b8dca52caa4ac1e3022e525252cc34501220ef43c0877b0f0a297c50b8a5909e20da45e7814506864c7c3ac8cf7075e0baa98fc129058228ec98f96038f3a148c83b554bac4e17a404883bd2c060d1452f8a5b1752285c98dc79b00c211ac98d81c12a95580e1a283bd14be296c50b8bcf0582592c51d83a52c05592eb2282c12af228eab24c46f2c8f0afc5da564594c20b0455852af802a02c25d4c2c917512f3e52e8a2d0f422f1608b8e590376585a54fc3a9296529661de8a5f068a296454f8139058228ec3ce8e5894b329745168a590f4258ba528ca5114ed2abe5548a9f14b1296e5578a5a95530afc5544aaf85922aba554c2c91789296e52d8aa8953f0b0454f4ba7857e2e9a5e5c2bf15a52f2615f8bca95af0afc56b4aaf857e2f22528c2c114a1297e5578a5f057e2f3a557ca5f155d289e957806a942f289c16482c1142d2b56ab98a3a944f289c15f8ad4ac87590c15f9614ac870e9451c4a5b8582296a5a8c2c916a159060098021016158fe1b4877b0f161e243c091db0f0a082c3148081271e168c16f963503a2206ab1ec3b52b8e0da2a8ac00d2a2958de67b82ea97530afc5d455c58f021decae256118f161e24149826d04d20da419a961103bd58a60d884cf0355587e4ef961f139d56863c087852b412d3e3ce8e4f27ea2d3ab08c3852085578630286490d2156f62e0864e8f7b1e043bd854b0f7951960609316a84b07ec85452d58f420f028a7c293208702249c74f9ba87a1d72640c79d078131fe63f8b4d073a2cba63fd57907362fea63dd46518c52d568e38681a2d60bdc8424495a0ba453c17f91c6877b03a41de878b0f021e243bd8785015a02ac0528bff2862125432f865d0c961924942937504da09a4a848345041256a4ae694d303f6148cade8f9b09f20cbcb0389392c6e257a24ac3bd051a1e04145943107262ffc056861f0f1658a4b13856704da09a40f081fb041213ec27e84950c9e1a042c685c30b8231fcb088eb52476112c20084e30a424f2c088811320862d546408c7b16661fd2821d0430be2578496a44958412199c30f864d284a0f442008f6f2c1a58cc24a93ca8d0350c43c58bff077a187cb14856703f613f427d962704d20824136834503c20a343c0828b072602b431986510f0a193c2c68369247608949e5848f022213bc9ac844b0a3e1a04599930b28b91a06a0f84690d0258ea193c137064d10362ee840ca38b471433c91c2ac770b045db504385822f327b3cf670602410a5acd41916b24e3a935c6b105d1028637380a124d60ca2b1cc0c108a952ce3ce94b2a03702f402d44958f021e1424a901aac6b1e041438391271d58c602692b380624acaa98c79d2a61588e02a960cac430d6c452560598c214cc5a455e188d257761608bb29037098c40d538f8c520a127fbd23b04d130a62de95b8984f16fcadc4c15801e4eba5acc01f05d52cf62ee8404961302f40a0805a95db161cb1149658036005c006822524a2016a1dec9650f161dec1de81fb01d24f6c5ff943101da15dc0568567017a589485b8b5920763ad459e852326b22bb45848359184d2bb659e8aed16133fdc08b8b0895db30a4b1a8aec96b30ef40fd878b17fe50c42b380ed017a42dc4b296252bca1dec2bb852301d202b49ed87850a7a151c1f384f91d6a13bc59e932f0946043c5ac8c152c1a0d149474c15ac4a57943c587810f121dec3c28b590bc619b42c486d9202e404c33f8c15184e57745764b59903609aa584c2c115992b961ac835715f90ef63c284fb09fa03a405296050cc603041de8bff08aa13bc245843a877b5814331866701d2029405580ad09fa13ec4b2878107a2112ca96840109c650c429096312b724dcc2de858f00520ef43c0877b05221d6414285512bc20e421ded5b90b7a4dcc3c08521012213f41cb82872c422b941de835918fe2d641ab938f161158861d783950aa2578608184da95cb0e5c3c0877b076a1d5c291945d18fe2b94af09620ac631e043c2826904da0824b068029065e044493b84d30d7a171c7b7560581d22594b1296290b2216249ba9509283d56a602c90b6a84b1e14a12427f84fe0ed2586cafb05822b3a572cae51619509627795a907aa3dbaa10c82b10892b961608ad292d33b14560496581d2197c32d92cd014a02ac05680910f021a442f4860515ca2ffcb1894d303f6148c07681d312d2099410494252b7a0f5427c85212c0a489c4b2496981d2) (ReplayFast.packedGroup 6 0x6d432887850c0a1924ab38299052605141da826f06fe58241a149179312245a545c13719fd245e1de923f077a245c3cb818f2c5e2a842788a9694d72a2c15f8bbc922f245c5594a5b82521b5c7df4425a4e636720c7c90b0cbe0ef43c08a6b031e2f2c1de890b0cbe1e04535818f17921e7452d835b03d6587415f9643174e52645928bbb108e212cb0081170fca21cc5df87f5178e122c21280d901b651b4b0b44258ca2112422383ef084a56822b7c04f0439063e1de890b0cbe1e04535818f263e4c6a0c7c1f515ae299448b85330f2a0eac08b8357031e03642b74a6b846e48fc56a8aab144a1e745568a391f9e28fc64086c52c5e045cb0088471096210c4228a9d0fea2a4c41687f3107222e4552831b063a122c16695d314d605dcaed4ad5a47e07d451f87a30782212c4558a8715122d645194a5b857e2f32485c1b5077a2b5452f8a1717422f141d9890b14b607e46c7854b164e06c2485c1eb121659241ad9523149e2e7c1d9878102d6524c1c8820b05be2f3c14c539f80c2055295dc4cf09f92c9e821828e95ab4aec1de8a1714be2e841ad879d057e2c9c72780d515a94aee1648ba0978714d49cf4b598f224aea52cc5470eb5293e52c8a4e945f0e941cc8a2e947757bc50e41b5ab5228ec32f8b5903f206d41de8bc3286e31d40cc96252bb25712b12c22504d1588e0f6879d19022a2442388e10d8a4d9c53f550985ae0a423dec64b0f792f0e0da9566974f0afc5e6959117852d661de8b591476197c32e81b52c46192454193752a122e9ab11ca3b036a1a42b0ec0b7016a2eeab07cbc91555577e1d587f4ab5328ec0da95d72b51063e08b818eab5356a44c482bf06b257bc0488b1f0f3a5854aef9572abdf0afc56755df908e212c3f287f32929575e3258690ab9b09b419a8268ab8b1e2c3c4960f2b4556262a395892b8a4cf2ad4c3bd1476197c32e81b52bc24dd4a848a6eab231b143c881f106b2538ca48c7d926cd30ae615952094772d641de8a3b14b64e9c5e2cbc52c8e0b245e2c3bd142e48fc5428a5f2c8a2f148ca545b861e3faa8cac6c50e0256444734a3b877a297c51d8a1701222b525e7d62b23292b561ad879d15a928ee1de8a5f247e02443ce8a1714762f3a54ac2c915292f4646f952097830afc5e84a95857e2f0251dcfcf1475295e54a82c114ad514630f864ea7eb07ccac0531b86b24c6a98fc465057e2eaa98dc1f3057e5854a2d4ba383e60afca2d94e307322e8a5acc1b516b209b2536c1f5273207d453652fb94ce0e745444a6da8b6538c1cc8a6c96b32d640da95e106d2197c2b4826904120cd4ad495cc978b17c45284b9f85920afca2d8399173d2d665ac8bc4a32b187c5e9c64d0b452f160da826c96b30ef450b8b4f01220d145ac8ba1877a208a56ac2c9057e2f145934a598592296251dc2c115aa28ec42581171cb20e943f99490932f0afca3e83991741249e4cb8926969f26244c74b2988ca30da532c2bf1651263e1de8a8693130afc5db4917857e2f4a1c4c1032b810b8667b95c0836b4bec32d8785071206d476286052a8a299411b83bd0baa245c3448f9505c2489c99e84f918ea4c7c35882df28a20b5c1da829085c3197c20482e11312196c32f92cd26ea1e14aa2933d0cde13e42538c75263e33dc35882df2b8251441da919501b6587475483131c650b8698d84f918ea129c32f865b0cde1e14aa282bf131e4cf498f86b105be0b849ba92cd28a20ed4ae0919501b611845a78acea637197c32d866f15ae13e42538c7526ea4b3467b95c1232a036c5a581171c654bee48b8389077a1e2c3c4890b14be30a45d48a1704ca0d6c0308ea91ca20c5417f8e331d1a040c3b095c0922f29941c481b50bd20ef497d86890c0a3e5491f865f0f0a551448b933d09f22a1c63a931b263f1e14aa2877b067e581caef531b8d620b7ca2883b527e94bee1de923f0baa181c2c583bd2c4e30a4b128a6507121e140da8ec514be285c3ce890b0f0a5514048878b0f021dec98d928f09e2575caf18d9d08a257bc5e7931f05821d5c54a8a3b0a464beaaf7c0af014e07e496d55e3821e128aaebca170f021dec9548bcf263e525e29e8756a637297c50b879d155e13e437294511a065912945cea908264632532c389036a29947ca84faa47f0d5c1ac8a2894cb02441de8a5f14b629945d48a1706b64c6a532c3bd071229925cdd1dd23ea104c7684a6594a2296c6148a5f142e40341ad94b1209a0c448d041b58baa0e245cd8a650cbe196c34483bd0f121e1491f81b525154fd69fa8a88836b02bc05381f9286e15240d4819909f20a4410582d72c6a494c0da84ef2aca525a532cb9b07122992ae5d05914dd2e6e1c485e9077a285c52f8b9b2b96293a4c7c2bf1262263c4c88361254552ce37383532965572e3ce88ef255f0844132523fa47e0992945d5152b952e6e1b08ba905920afc3ce927b1735490e15f958329613e562ea86050cb6197caf74b59a6362ea2532c60504ca197c10495a92c465732527ca4f14c9206e36286c915310e265ac8389103613ec27c8c758a9250da40dc36916b20e2432f865b0c0a1a242ea878b0f121e1440d8f95028a55949458290947f0e9c1d28a3e96b30e241de8c7516b12a5e5148a3d1566575c54b4997857e265a7cac5d50f0a58fc1e8881a96b33e541c486050d12))))) (q (q (q (ReplayFast.packedGroup 6 0x367427d4a6d94da3a04893841f221929b6536841b084239f2536ce87083a444a535cbff286203b42b3956494370e6c50d4a65937229864ee846913c1296e1ae8ae694ab117c5bf4a3fa3063a8420f919c947b151c2bb45f58bee17d462f4a399f9210747214a37946e3ac4755841b1d5d28de51b8421083e46ba51bd1b3083a470a51ac04d0096426a518c6bb2bc528be01d8e36945b16dca374a2b8b6247b2514c4132231288687590ed082639e2457ca21115e444c207911a9443443488c8411224d287e5a4845f167d286e0af8d24943313f4ac684fa942b563c20d84152301265e1aa95d4931f31042988b4893131e7437083c492b307b41b0964a92af17c434349559fda12bc7e349298f420f12493c5b91b89247627784fa9217118c60046858f421a12465d2b51f0922be20a841b22151fd69cc92c08d071e8434147bd8f421a0c46c93968f1307d40f681e715791cd627e848f09f51b8e13c816b075a0e4a2f7c279075e0a422a2c989150d0ef61d9854486fb3aa406a8f348237046ca71431d8f161e243148285208602140ef42a9a3a606d60dd837a831f0b245e041338d8614bc9a340df81be57bc09940df969e0d840c7890b01be04cc15f87bd0cbe2ee45d28bab29324a8c4238baf0fca13c49cf811d175904ce1de8a1d01be242c0c787bd077a263c0998633286e148c39a8a8882670ef448a80df031e242c0da962d0cba196c0fc898f06c207b415481330dc6168c1de8c150f3a1ef432f878529c60e9c68188452c461da445c84f1217a4c640958523229e06b2154c18f1216037c3de83bd15110a5624b84f8831f0df4af7837d063a0df4485818f0cbe0afcac1864b13120a5492182a9074e26621bec3bd143a0ef4485818f0c9648fc543879d03da18cc544891505524beca7186c51a0621143b488ca8553242c324868901be197432d81b50f0205ac1d68391151a168c16f9566831f037c0da8581077a28ec0c782a9063b0afc5d942a9831e242c32f82a9057e560a154c133031e262414ac1eb2b0222bc42683611745063e099890b0cbe0ef454395cb247e2a0c3ce8a6c8267037c1d6892881bf0aa4af78133055206d406f890b0c9658b44ab818f052a0c74ac4835b03d60afc3ce8b1d16362c8c1e09387273d0c7615f8958852b0aa40c7835b03d61e741d2891d1901063e4c482a882670aa4485865f052a2b5c0c785ef063a04cc1cf8359057e2b4cab18acc863b0aa414a8c2706390a561be835b12ae242c06f864b077a07f43718295072e0aa432f87f5057e2c94590956316391fd648580df0c960df41de81fd12ae1b8c51f4295836a242c06f864b2c5a197432d878126660a549c7802312a91b8e48581b5147a1b8a18ec1b5063a242a1bec2a9036a037c485864b2c5a197c1de8785124e583c594837d132e0d149228ec5216e13ec7ca814529510df648583bd124e06d418ec0df0c9658b432e865b0f020ebc371895526650aa60da80df1216192cb1683bd046e48fc4ab87f5055228544818a29143256247e7879d074a32040af8a21108e210c364811f105a238441c9617063a1bfc38085ad0ed251bc1be42a98fea255c1de81b501be242c325923f2c5a197c32881ed131e0aa45168907146a28c45178c812b1202e4423884b146e1f9447088730d9204740aa870108425652154c1ed0c96197c50d8397022e08dc3c0877b0ca21e746408e591c9e41dc423884b1086070409a8523105a238443992d70eae1afc18e8701256217a42108419052609a4224826f04220aa452a4a1b8c960a623fac3bd121648fc32f87f5144a285450f8a1b074a558a3fac957077a242c91f865f0fea28e451a8a31145e54723fac3bd1216197c06f864b247e255c3fa81fd145628f451fc90b036a037c325962d0f021dec3ce8e5920ee04c429184fb0eae52ac58783d1267928f648581b50c0a0a4c9c780852c2128ae1de890b0c9648fc3c0877b2c061d724abc90b01be192c1d7892892ab52ac2d147f5ac1e28f45358a79074a5472371c64905311b863ec870082371f64a9040df82360afc06f8ace8bdf0afc55a418f857e2b42099c2bf1595046e1de80df142a28ac1d48fcf14521e440c7923f29c61b14423884511c222e4a9093670ed2288c98c84f10a6a288206fc7f5077a242c5198a650cbe19440f58361057e1e74595895512ae2c8458e80b70d8a0e9ca4c806108c2211c42588451a062c4c3f288e10fb621cc45c86e10dc604cc09a81550e02037c223957d023617bc7104929836a0a6248bcf3301aa3a823fac9170fea0d8415f879d2c2a55cc48ec84710961f943f98e4f01aa525248ccbaf09e22eb23fac917031e242c1de8237125229843c88a3f247e580452d83b51232244c3fa4919923258bc278891c8feb078c97b8847105a58043c8865d0cb6168c36281172c5e0c6c3fa82cd152613c436b95ff15212a4e54795f515352a36105828e94b71e440f192f7108a22e4421883910961fcc423882d151a1b1408b962f14b60c7427895d314d12a360f192f7108e20b43c887810d8a045cb178a5b06361fd427882cd28522a6a530d5e1121524a61de8a3f247e245c0f1818f1216197c32e865b125224ac5308a8d0f3a320405c81172c5e211c4258843154620b43f992d71526168c27886d710362a6418d9417059a57fc5534a939216) (ReplayFast.packedGroup 6 0xf4a8e855f0ab20f6c2d283dd10a621dc23884831c2216eca548e14890754742ac855f04ee346c01e83db0b4a0f74429887729210f6e13b8d1b2a3a00f42af855b0ab2120c70584b707b6214442b88530f5e227c43b853908e2060c0c2866f19de36ec2868e110cee0a3470a450daaca426c6f5448384ee346ca8e84831c0632442af85592a72214c43b84710cde558c70a86770a1a3842ab2c55f0aba0fe40268cc28a1b156c2ab8559180e302428685732345558e648855b0aae15742ac8c0718123014286853d0ae61394a28878caaa301cc214553984ee346ca8e84831c0600f464892f507ba38542d58e110ab6155c2ae8559180e3024602850d0ae6139494291a2890700f425883db26b6120aa8ed51d1bae1074661551d84ee346c6618421082e38446f585bf0bb249740068043081633bc27180d71c0654742419537894e4de2a8ec5bf0abe1564441887708ee19bc30344838ab6157407a8482a92311c433f8d8a84ef09dc6eb94911e7552ae1b09584a95319f46c5549184ee134c6eb52e198163004604889d8f524b82442c04d07f109c62af855b0ab2220c4428877113a11c413885369b5f134c6d742779a92330c13b946d2903157c2ac8ec9263e11caa39c47910f2200a9bbc55f0ab24ddaa36c0db1b1509de210841d1c2249846eb4163910e01dc13b81630f5935962dc8d649a5f1704697930088cb572c604846518014f3632193cc998b07ac02f8cc487c702341f154398cc21a5434985d926ca4e0422b8625011a10ec2b286610776492c57094030d564e6437587170d794f6602c93d8a85350a461f846b08d229f494f8c40a8534894620846d14fa5344060877b08b148963d4865f0aee073422c5039a44a08d27c9d039062a0bfc7c953f3992e498c0d653d98bca102281ccf5b060240e29eac5910b1218329d2d40305cd306660c86cb0d8a305a9ccc6b70d661e329cbc6eb0f1a1adc2775087896a12bc8435395988a1b1462153878b8649729bec0c305694dde764931f08e14d9699285d92aca016493853438bb608ca923c7910e164f9c9238730a6632b9c537805f16dd4c7e43c88548d571ab4355878ca637098c99f531983e21e74a4883c4a61b0b140f8846127492a8e090812326a129a6551839d14d14bee05c937ca5934e343d4943901d54ad62dd8606a5470f140e088470fca4842945c1f106a250bc9964bd38c8a2f4a071c1f101c5490e0ec845881c74e54071523f859224a2915c65f24271ea434a521183d651ca8f8d387125115c63cf85708d0f1dbc343457183e611bc2b84f019dc20c0478051e9804210ea727c1ad16c302446764a95893a1482524c3571c9d03ae05f80ea948329045b082bf1491295e54a8a56a36717843c651a3a3b6181a85bd0b70c1d2ea62ed826492af0e9c4ab4a51975229428c2d28b23254606209911694830b241608a40a29f0fd415b866b1679446e0f88b2096eb2dd45be4bef83e20f0a4abc39917dd235e3cc895691a314a423e921089bf194c3cc85f10d0e234446b888f09bd03869ca80e089bf21cc26f50bda21a449425b8f82a16f099484fc5db0c0d426e2ec8606a10317c43814a29945247aa821c5932ac92eae5d59111227212ec7c3500b896e443a5bacb7516f656445224fa58a521b0c99a40538816014c4084f95a222107c7424abb95760f127c0d111225a12c47c34f3b808a0f9a0dac847108620cc41c81b506553cd62a6875e9e671e043bb868e9daf472c87f4ecb8f3a1fd60fa87f49d8b1e043bb86929d87180c30292d29cff093c6134e718b86193a5d0cb6b07362c5250ad58f142a462420791908c5318a45d04acb8b722b2a54cc1a5153128f63d38a3c945718cc5154e678e2655aa72cc6892c4d38861aa90809be71bccad74d8f8cb24f5267fc6eb2179309e2d99314982b1c5cada4bcf8de6554224dc5e52a7104fe09f849a979b0ec4a404bcb806e37ca2efc5df27b12f265c085f518052c0e1ae835f16052f1e16382c116bd2b5656a8bc586be0d7457e460b8baa16fc3054bc1962e0e6c5b64bbf8c4e10d25decbbd245657ca5ded22b18b12ed615d8bb497774e1c1df4a1f943e2cda5c7c4b31e7528a690984b11ff1232e51488cb26612ca65948b8e97572eac7c684b51efd2eae25c84b7222d2e9e761920323e210647654ad790ee231431d48d991b224a24cacad713292e8e5bd836115852e862ef93f2973f39e487a824b21292d3e08c937696573a2412b903096532e1c2318b7e91b323643414b2196424e5a593d0f521d6107c73c4b23896a0f822fdc1ed0bf5242e4858c0a964323643424b1d809e4c32587c20b05212b5e8058e712a6d03e601980f895ab2b141ad8b8a95a33e847d684af1f492b361298e66959716c42d5908e957b16b42d985b923d12ad62ef8230956744fc25d8f8a955b4b242db85b9222d2aae55584bb0962468a555d18d09664612553caa71c6e38fc2578e46954f2a9c25d84b11dad2a9e75f84b31d712a7633b8e88953301042639364932b2a6474389951c992a6654c93431ffd2a6612b823d213d2a5e74382551c9928a6514933095273e047c38f7f0faa3e12514c4b30976443a4cac257047e399a4c1c995221a260c73e4995932a260c2078e7e932b28a47404983882e1074885497992f20b1c15d899492f3260c160897894f3)) (q (ReplayFast.packedGroup 6 0x108465f4097884e16fc2c5849f1bfa025c29b903b1c0d127e25f83e7002232ec99384170903138c6f24427884210542c3842709060f9c0068cad2a1e32d2213c09707ce109c81d8480890712fc65a44818a6e0c542698d10884f40ec25f8d3d0a6e34e206ec05d04ee109c2df85c301ba120c34886770901120e06e85c30b7e361c348867f090315742ac8c1d184613c49ef40dd8b8616fc06e8d450cee157c2ac92e081bb037424083e7008a0c5466444818b8633ac2ad855d094e12044408d5319c630142458c06890319dc2af855910ea11c206ec5c30b4a03746c384738abe156433b847110ee21f446288c10c7218ec2bf86c50bf1109e02e85bf0b8638343488d830cfa302a078c0f119b503762af85590cfe226c06c947280bb017413b80dd1a5a109c1888db4884f34b42dd8dcf0a7203c41468cda81e3157c2ac8473113635c206ec0dd00ba09dc29c855f0ab2374c21380f110ea330c23840f18b12217444084831b86542c0788dc8884f01742138cda88e7201c43e8cef08e5109e02e82770a72162c2af8559084e11cc43f87d31a5a00dc18a822d06220bfc6828d5f1b6a364c08186a6884f017467740dd80ba09dc29c80dd1b9e16ec6e98dcb0e4a35c42af85590cfa2b5c23843898082341206ec05d01ba09da0e2c1a30711037629c8dcb0abe156c2ae855901ba372434f84ab0902220c43b84710cfe35c206ec58b0a72372c06e8dd31a5a0714213849f19b603f42718d711b7e226c77783f6893f545c07e848b1805109e29c8d2d1b8635c42af855b0ab219fc238887510fa217446084270afe37620e2c58b0a72372c69684b91a0a4b646df85cb07ee1ebc45e8dd91ae103762af85590cee14dc2388dc910ea21ec3d7889f07ee369c6df84b925b2341202ec27700ba03740e243db90a2214c3d7887707ee127c6ff83db1bcd127e2af85590cee11c20e2c5390b4a0fe442887af07ee07121fccec907b212d469e41c58a72071469893770cfe35ca0e2c5a50a720f6c1fc9087038a34e21fcc03f26ee353c33f8d7c87b7138c07ec55d1809037602e82770a72162c2d280dd01fa00e46a783dd10a21ebc42e83f700f634e46988d350a16138c25e849e81fb09dc29c85a501fa080625781c59aa61ed442b83d881fb09dc29c805d01ba333c2c585890b4a157c2ad8d392a1634d425e80fd1a620fdc43087af10da2144214800107b903f62ae92d909c633cc25d8c3a81bb01742f482770a72171c07e852329024ddc33f85a5007e0f7442d88090c661db40dc81c50ece193471680dd06221f5c45c8733181d03f62d28539007e353c2c583dd2902214406c885d00f635dc18a8d7d1a8633ea03dc55f0ab6554202ec2770a72162c6b185bb1a922144442885d00ba32fc64f8483007e0f6c6588cb50a16131c18a8c9880bb214c43b885110ba16242d2855f0ab200cc6a78d41090611cc23880d701b601746678d392a1634d202ec5a500f601746e2407b862a21442d2803310ae22dc42d87c70ba61b04185806b047a0bfc41081c50ee60a9c41e855d0f5e157c1fc83110402217424185a51a9e221c1e3876d037e070c1bd863501fa002c03d861904e518d63b9877111ca1ff431a46c180be37122e9c1b903861f942e9830b02a5174e470855d0f5e157c1fc80330f8e1dcc3b8830b00d608f42e98635840216946a783c70b16362c36087fb0c6a35fc25394f919c64b6466f4d7f8ee21d9c92b46c18b061b0447e4d498b4a233465f8c9f007e4bd2442c857113e221465f8cb7096a369a442c8510f5e162c2d2855f0aba00cc6a78d49096a12ec6fc8d1125b222146f04d4990ae227c2d28d411b4e352406d8d7e9a833504a4080db1b0d358e29c85a51976358c70384b51a92036c6c14d638b4a14e40198d4f1bfa162c6b184c71a2a12ec25e8db09ac7157c2ad850b1bde2334428885d090610a4706807300f233a41458d629b63156c60944c7898e4cba6a1c4c71a85369e2ad85591039362e18a8cfa9a9f12bc6c54d419a9e35026c5c3df26b6354e2ad855d0d3e12026a7c5bb1a8935262af855908e64c7c1ec45398a72352420e841b1975352629c8dcf10f31084654448990ee11da078c69f0ab61574244848101e203d425394f11a0914e629c88791b7e105c6544cef81b235c229bc55b0aba1a7c25585371f9a1202648c1a526b114de2ad85590e4a12ac29b48798a7234b443c8539192237242dd8dd31a5a32a46a48cef19b53526018869f0ab6157406b8d490ffe201c44087d10912002404d4d49984e0c2c17f8237047a369c6c992e31a9d33be1888db50346570408182ff1b25324629c8c911a59330e33e8d709923162c96c8879862a341229cc41d081e14e42c585870ab6156464f8cad007e0f6c65a92d909c6326420584bb250e006442b9327113e12f440e8cb687b7156c2ae84af0d3e0f6c46945398b7632fa1edd35b090109de1ed8db104ee346c1848d488a1b01f4041881087b714341ed44838abe156c30b842687b70f6c2418e108a1b0f6c7088cc310fe20247168d4887b709dc68d8cc3005e54742af855907b608dc1318d8b1aa6036c025847300d21f1c43f43db998654742af855907b6218443c946d08e50f6e1ed8dd70b7e54742ae931b0c1a354c2ec92b71bd50fde2af855d07ed120ea8e85590abe52421edc2771a36) (q (ReplayFast.packedGroup 6 0x122461f84af096a37e2244c5590713136c57c8c5b02260d6c31c42bd907a04b41e9805d04ee372c15e8cdb0712372442985371ba50e262af85591866156c62889dd09c612642458497187e08043538388857b09dc02e83d3025a20f42af85591866156c628843110c2372c15e8dd30e4a317438987570f4a330c62c42bd8abe15646198277051234b46b893811abe16dc01b80d9176608b4a3787cd057a1222430cc8b1b9615644ee84730abe30cc2ad8c510aae36d43948c5d0e261d7c3ad92850ef631644308cdb030e2d1c8e6923d1a5121862af855918660a2c6b893812bb9214e6968311051a36d241ec5590aba1ff46244821a6ea33a23fec0010f6a1f5e2ae80fd189a2bd41b085d300c24ed453f47c7894e13e23dac55f0aba30ba3b9c3611b9e1b0620e85d28d4f12ec25c8dca8c731dc40dc81c30ece3372232c4f10ab611946398b0118260d842e98061276a2a4224fcde5081e373a1b1c06506c511d6060845887b7381c25a84b91b9e3454022925e86c70d8c2e9412d825a156c2ae842707b6311a213c55d0ab231221edc12d04ee14ec29e855d18761b2c627412d800201742ad85570ab20f6c09684270c7210d421d800f010e49746e78c8b0d4e116424f84748d4f155c3bd87810cbe468a31cc12d07b618d2285d5b90c0e176422c4427825a0f6c28584270c6b022c21d45f986b6174e3b881b903861d9c93e45398f0a112c277450b825a156c2ac849f8aea3142213c12d07b610d421384e3093e07743c58458893f109c27383db0aae077c04391f8884f04b41ed82770ab6109c2678435093e12bc61e449f8ab6155c64684751bba103c603447589d611340ef442784ee04b41ed842688cb157c2ad855918d613c463244278ab61564963843b010e109c68784bb18a213c461e44278b6a12bc6a987b510ae4c4c2da85571992321401e81df1a9e13ac2078cde825b0f6c00082770a16143c288812d093e10cc23284f10aea15cc29f84271bfa12bc6a987b510ae18d40008dfd191e0f4c02e85570a72174c92981df089a113c277939708e9174e13b85b5000200ac6a78471883a32ea213c3d300ba09dc2ab84710a7211cc213802b0ba6468c32f878c8ba716d46468c83083a353a213c53908e6494c09384ef02061764213447187a6017413b855708e212ec9438c0313a6214420784731102354c6468ddd08961e32238c5571a1e321c25791a313a6197c239878c88cb127c13b805d07b604b428883d30abe155c2ac85d3094e133c2a185f91aa6220c3da887710ae119433786390d4e321c4ee847708e611c2353c12d04ee174c25385f91aa61ed442b92868c7309dc2e984a70bf2354c3da8857099e000431a812c88cb000402e82770ab2131c2328635a50e3452232c6072b7211cc23245f98ba6150c26784a7093e09dc09685b50a22142c1ed83d3000201746fe8d0f007a18d42fc86072b7211962ec84648bf30f4c31a8c8d0aae17e4238c0cf08e118d62ac84e908e6377420789c488e3197c23884648bf319bc2af855907c24c7c23b45d384ee04b4285842f095e1564604841d196916968068c08893f0fdc13b44278d7a168a096c50f0a160f6c1e9800100ba09dc2ab8427094e2c2c6e78c8b1b9212cc682849f0ae614fc8d1812d0872197c3c684730a73004c0128126825b003c09644c794c2271224fc42708f3129c27e447189d61134a814427884e10bc2a0847088e7175c37585a288e3156462d82770d8a3172232d243206910be2ac8c3e884f143c1ed83d30002017413b855709e215cc1f28dcf1916468c8ed83f713a6197ca0485a287b709dc1ed843107ed0fe63d2869287ef157c2ac8c3309e214f46168c390d8630da1edc6270c56164402e83db07ee0f94337800100ba09dc2ad855707ee0f642b98607191e373c3c684e5187a12bc6fe43f78ab615642788c5087b7156c2ac8c5107b6189c311859100ba15cc67a43db8c4e188c315800100ba09dc2ad8557191e0f6427885730d1a1e3463884e51bfa0f942578dce87b3156c2ac8c5081bb4164232400184ee00042d480dd08e503c60218083016101ee2ad855d1835000606e800101e201ea100cf6f08a6116404180c9005103c607884a7275103c62ac8c0301fa13c4604407b8002017413b83e91a2e0c546a2400181ba09dc2d4855b0aba03c40008201007201ec6a783dd1be237fc42883d90f5e38241fb850b1bce138c623420181ba03c400082770b5208046758dff07b2382425e8c0309762a6468b43d98b5212d41ed83d8800309dc00084790c46109c01f80390b52157c2ac8d23199e19fc238887710a60f641fc84af2a1634e2213c2770b52157c2ac8d4f07ba214442987af10ee0fdc238867f0aba35cc2138d7c800316a42af8559093e0a2c00083dd10a2214c42e8877085e11c433f8d568003157c2ad8559000200fc2148d2310d619fc43b8470893f16a403d849f119a325224fc55f0ab2214c43b84710cfe334a03dc03900f621a41ee44798b52127c670803908f24c7c1ee447988f235da24fc28d1a6a0c446db44798abe156433f80d908f110be2af855b00f2187421740f181ba09dc69682ff06220c546c98db51a0a040c078848380823baa213c4e31809037602e841b084232a404bd25d26ea0f9464a80070905017613b805d0b7e170c06e80971c1a) (ReplayFast.packedGroup 6 0x112c54d8b0500f6018431c8c76889715dc0e494d102a2000435f87710372070c3b3855d089603f457a8061189a18e61b095528897000435f87710372070c3b3855d151e288c2608a75154204bca61836114d2112a24fc55b0aba0d84582445183861d9c2ae95b715e90b560bb871f072105463e3855b093e315424f815107b108062e085bd0d19054625380012a0a054424f820105aa32a42078cac85ab107420b8dbe84031dc42ad81b903861d9cad88aea82a305440e68577093e03040ee84a70002156c2ab845109d21aac3c682d50e721b4c2de868d040111c631c8470893f05440e684a70002127c2bb86fd8a7a1b5a276c3c50fb21bf224fc71702a21694276845308620f4c37781dd0aae000435584a700021564a8289dd0b4616f424f44ed8efe13b424045a5818207740ec85570f1a1dcc1e883ff000215644ee82710b8216f434685a48ee713bc28a8452893f127c60447178f0a05440ec845109de000435783d5089e197c33186670182074c25387732552399c6148717093e2b9c6068b372c02303a3b9c65f0ab216920a8c4a709fa129c00081510dad112eaa984212a6109de29a94491785054613b8001094e0544a8292a90d7e1dc40dc81c30ece14f41ed8577039204bc2718459089642bc59b95c315cd131e08c94aa84ef000425381512a0a131c13b853d0aee072409784e308b2112c60644c787b609de25386d70001054636084a70002156c263827710221154331865f07a2138c38b815118a91c5e2e2925f0026168a0a8c00118521c5c2ad81510be2314a0a8c0010d7e1dc42ad81b903861d9c6e786fb1bfa107447284b10fce054457b42778002129ca8282770e2d1c6e2de86d28e2f156c60346c18cce0ffc22c4277889611641ff82768897000432f844b1852127e24f841b082a36fa238c4711b9d09de13b8639883621e213bc45909d2131c00085570c72322c6e782770f1918e622c84e908f2129c26380010aae107431c878d04ee32ea353c195024d09de31583d30b7a09da31cc1cf191e15dc2de860705aa49d2263c4c70bf3156c62a44c78ece070c0dc855b0ee2000435886bf0bf2131cac28af6898f0d6c26345f98ab6047457b44c7868a4a3c1a68adc891305c4014448183a6113429043f783ee42a21c4c35524f509de8f485a28403301c540846d18a500062ac8001040206fe2ad8c50812f114c22a878500bb0764277400184ee025c1008001037e197c1ea805d0ab2109c2638480837f15742ac845309c63122000c3f704ee080404b805d0ab2109c1c483d10002204424481d314121c4c2904001812e1e0442f82770402109c1c484e907a210bc1b1865f0f02148c000820100ba1db40df81b90ab2131c5a38bf51ede1af416695c9073e4a043f543f787ee00022e9c45308aa1e04a21442f8a32146c3c0944c86c705dc9e942778abe15641008c328003080404b855f0aba156413b800106c631a46338c6f091615044064363907a017404b8201000209dc2ac84fd293e0d8c408845303a60f4428d84890a8228221b1c0010402527c27e8277012e15643c085190a823172000c201012e000402e855f0ab6155c2ac8c6b08ae307c5838c7d06c6174c5c988110ef61e043c5865f01be468c6c14277840209dc2ad8559085e1b1463e45d38ab2156c2af8c6b01822a9403085f8885f080413b855f0ab210bc3628c6c885f017404b8201107a1564217845307a22774244442f80ba025c41e8723000209dc2ad85570ef61e043c5865f085e122c8d185191bde37f42658d531b9e514464d8e0c885f08042174481892e3dba1fbc6cb04ed0f6e3d3848084031ff404b805d04ee174c3d3820107ee0f6c240c53d2a96399a1edc55f0ab6155c4ed8c3113b2114c40884e907fe0774969878c8403080402e84f107ca174c00082770ab60f6c6e7853d095e301c6fe840f09010fde2af855b2b72396432f8f5107ee30c22e9c20104ee14de36486cb18c51226229881109c60ffc0e982710a410e26ad0845284e31c5c38d85a284030804278800108ca14f429f8c430ee206e45798c4516820d8454f420189e2310c00084f1071201741f282710ee62bca096c65f1021025e096883d012e13c41004389982e1dc42af81b90ece304457483610e06174c473884d078a036c9da8a728403080402e83e504ee09c435384890d920e2460644898d922bf21c4c2770abe06e40e187670d9230dc1ab81530fca211c1e28389276a2a1a1c4c46d057e317c5db92250f5250e215ed63b18bd09c6000805d0abe30b46018c4315e650a41b083ff0ba6181c03094d314f9080602e83e5000209dc1ed8dcf1806310c57983610d81025e41e812d000209dc2ad85590402381c04b8dcf096a314461f848b0711025e100800100ba208409680010402381c02e82770ab2025c6fe84bf187e497c25c80451a29025e2af8559025a00041008e071866156c628843100ba09dc29b84ab1c1a30fc6a984d3111609c457c80971a2a1f4c03088f4840301742ac820126e6025c6048af900c203a4541420180ba0f4c41e8559025a000413b82bd040212242af85591866156c62889dd107a04b41e9805d04ee138c2458497187e3dbc25a845919ca03049798cb68403157c2ac8c330ab631444ee863909c612642458497187e080435384b50082344231cc5590913)))) (q (q (ReplayFast.packedGroup 6 0x31960b69456988f3ecc7dc85011f6d2afe55f9273021604ba5dbcbb7170d30ee7dd82fd22a530ce1628a8898630b145414c238a6a2d1a610c3b5053104ce1ce8132983b46848428303238d2c1e5838b889837306c188893c9837306c7b482fb1ea9306e17c8313208914563c685151821304e3a4873d0f1930469cc84a297fb0afc5ae4b5396a6291a5e3c6930d2a17649a24bb7962e55e45c6462d89c6136a1c3c62d070e0a125dac51509b51ed67c987b48c3f187c310878c972704dc1aa94a096a70afc5af497792120afc4bb4b1d80fe568a585c5871ab12bde2dc8af6960f0b245234b058eee1af2565d4552c262b2a580c2c7058a2a1216cc58905b12b2e34b82b2957b2af4565906d0b4e41aa57bc03f27ba0f7a56ed4550d2d2b5e8e591c495a3591c54243dd80720f72530c59914c1297616382bb14b9294e16282bb14a529761628a5c959b00f41ee4aab818202ec21c4aa58cc2037a550c29901020a4204ec5ab01b2027254fc7790f0a1a5254dc64b05212a663a795bc881b197c2064a91817e0ada461c8c307cd2a3e060812c94eb1bccabf4a73a1ce0bf47c647b58f6a41ba534c2810e3a0e52530c27d11f52896315850f0875288e1f19381086d28262c9858b0c0d276611988cf00a20ad24e9c5bf1615271617f8311062a3e4249ec93d05fa0c3c8aa493d9f7e0bdc7ce493b843e0ada47ac6e52101238e32f840108b11096212928e8db716242cc86da8fbf0d443ef48cd84ae5552462c29d243523061f58216917b12d4989489b834e53ba445c72307691aae31786aa8acb1594a0448858b26162c3064883894e04a45d5487f8b16193a43dc2c908ce2c821bcc26f06f121e60a286f3251e0d0c43bc21f06dd124e0b884930a351a1e3cc88471092238445d86870e0521d60248c9d04863482436c79702c214b4692486b87364e6c0af948890d31da41bd4861848e092c38143a1860240ca154c3a10551217e11d823d1cf1214e5669094907b2aac56845378a6e4e52410ca311b391ff61b783408ff324f449d80288fd707b4a1747d98c4610ea109c2bb04251f5e1608be28fa7335466647cd978e2ed45c447c78b2e163c30347b59f26457417e8fca813b106c6ef809c8ee7165c2c786088b3b16742c7864e8e2f16442c486068d5b0eec3d486610f1919a61ac83a70d8a0c6a2fcc5bf26f509ce3ce81392b66569210bcd6f0092329c121804b0e2e034c6c886691ba21ab46ae86190bf234ac2d98031041e1ffc443880b04e60b3c10b47178d5a19a404882928d5b35bc3568cd90e2e035465347178e2e35bc02482391a551dc62d98de3184d1c5e3568cd907760edc6ed8dc10cd237446958c27006e511c40346ad9a560a1c3568db28dfb007c00781248bfb17342fe46699a5619a41db83bb0dfa35743128285003e33c41db83b905c91bf6695839704de0a3c356c0911a1119a66b780491b660a246ae85f9194e012c121828d19b2324c10d8d2a8c731e2c0ee88108bf3012414e8d5c8ba707b40f88a248b4b2d046228533187d01c610280710f5915c61018b1c8aaf50fc46644eda70e1a3a263c79706b2565c97b421b80e2131c2bd8579043609d2263c20f069a1ffc2bf888704e90d363fc820e85530d3416786e70e162f4441788390551127e24d80cb27b1122629981e9268d11c62b892c3247d11960b681f90a7e06ba228c52911c510be05a87c887b3579c0a941c3877619a43c6417583ee02b40d840fda67a1a5203dc5d90809000607e800109e205d2000c0fd000201ec0dcd3a70dad01ee03d80010d7e1dc42af81b903861d9c59f8af1185a131c61b417580f61ed20a8c175091103f62af8559186601ee2ac80fd0ece070c0dc8771000201ec3bb81510aba312427e86bf239e10ba07ec07b0f5215741ec84f10fae03f462685f118950f66000845100f505462fc835902a20f620dfc5bd0c0d05462ad855d188e01ec3d4855b037e308403d87a702a2000423284f10da5119600085c50b7a11c20dfc07b0f4e17e40a880010d7e1dc43b384f10dfe1b4c47385c10b7a21340dc8767037e0f1433f8e0c837f000435f877103721d9c33b867d09d9054603d81bf0f4e000435f86b102a2119427886d688cb1dc42ad81b90ece157463c8c7708ca127c68f44658ab615741cb83a9073a2d4c91a8bfc889f1cc49f18c8088970d6cafe41bf8ab206fc0a8c44f00f61ddc00086af02a24734225444f80f61ddc00086af02a2473422784518f4e1b5a227c55d089613c42288b428897000435f87710372070c3b38559085f2d1c57c8c5b06b6561a0a8c001099a0542213c453090220420a8c07b0ae613f202ec05d08b101ee2ac807b02a2000421384cd187d109e2ac842700f606fa213c427089610bc27185d28897109c03d844b03a6113c2d2877f09ca1472225c431084e01ec00085590d82112c35689dd07a600042ac85a30b8a16f42388c08889701ec0a88559187e109c2ab848b0a3a07440ea85390f1a13a422c4427884e01ee000807b099a112c0a8855d1875112e03d8001099a054431c855b18e6304c58080010d7e1dc40dc81c30ece112c232463980f61bf4000444b86c21084aa9407b82a2534403d84f114fa01ec27881511806000435f87710372070c3b38af31886018431c407ba9a2000435f87710ab606e40e187670aba) (ReplayFast.packedGroup 6 0x4361e883d503a213bc0ea8563021a1dd629185130f1a19442cdc54113ce00bc4f589d513ae1e44361855d2c1504360f9859f0b1a00bc2a086d329a646640bd89eb13aa26f429a810c8a8315044e281f287131e641c44595826e0d54a25932c8a83276c0f993a713ce1e740178027003a008c00a89d512c61fe4295839b06c22d3a282c02f13a912ce3cc83d107aa3214459845d8dca1b9c50689d6887f1b9c4cf41f3805e13f20bac3d107a60f547ee8fe3087e3f42086c027079e00541e891e7024e12ca017c9e707a21e7c1e983d5012e36743ba859b0f36587c01785e91936533445388e12abe267a017c1752bae0f441ea879f1b3a1dd42cd859502ea15041e99199012e07cc22e80cf004e00740118015005e53343fc402f879e0f4475a88a310e2229c470879b1272266c4df813706aa1b9cab6955f021a1f9c430802f1dda21946c741f38f3615641e783d1245220dc4888eb5114607cc49c89c91386266c4df8871026e1b9c32980b70f7614144584837a99a4fd448147e783de4da23cfc4fb0eeb165427889d68b3716540ba83d107aa31dc4fb8d9d1342251c1aa859b11221e7c5028ca90eea25ac41b87e711ca1c0c2f889c6906f251c0f183d107aa36744d08137022e054a3bac9a10a8227f42ad8c770b3e009c1748bcd135e1c341678775106e3882448c1ed07a62a3c4f68355026e15044fe855b112220bca538211269a264c05c87bb02c205944b589af0a9a31f2448cc770fc2054c44889af022e0e6445248919122045c4b548918a9a0ec4495459b928e0f441ea8d9d13420d5409b854113fa247c0f5859b0fc24cb44e3459b923e329c2ad882f0f76166c8e98165059a2f344d7445d88ba32ec4e4445d88ba11a44f846ff87a20f4c65a459b92d6247c0b08ca70f7515062a08c668b2b326c09c835b0dca05d43ce81ed2c5e22941cb83990dfe211c45383c51122166c1b78595120e254c163896e8b2b0e5c2ca892b0fde25e22cac399072e167c01382eb12f648c416284d50b29166e0ba879d06b658bc372813903da229437f88a71122211c1e28399072e166c3d28aa5120e24ac325868f0bd2521493f89a700c2243a495c7a52819241e3d2940d12b91bfe1ad87e511c2054c18986fe914b07b43ce835b079e0f541e08e75108e212c08988e111561bfc35f84db1123148c2a68547269e25aa2cdc79d06b658bc26e8175079e0f4427d9199274e3ad44af4595a676243a2b6c1e303d6241a0dbc3d107aa1b944c84175836e284c4a8835b134a167c2c686d5004e0f3c1ea879d13f207b44ba856d09b6044c73a8fdf072e0e643f289b5108e05ac1e2817512560b2415f82c5142226644c28aa50dc609e4475877f05660ba491d939c8adb07b41ad89a50a461524505945d0ada229c3f288e102a60c4c661444f874e0d6490e41b7836e167c2c6859b0b2a489c227894f12661e44a9088df1122251c27889430aba229445894e11261229632a8659129631e449f48919266548446f879107a20f4c2ac88a5125e31944a287091162194432c8cbe889f24d4913859f0b1a1b541d39499108e1f94227889112e5113ea4c884711c21e5c3629367089d24d6913859f0b1a1b543cb89f892631c2449a41b7a44e167c2c686d5036e253c3cb8cd2912331944fa8a01140e1494a2e41b78b3e163436a87910d8a24c463789870dca4d9c68188e511ce24fc448884d29c606dca518ae6930f167c2c6859b0b2a113c4a184f119aa251a227c3a70d8a1e441e783d107aa340c0f686df0ed2113c29184db022639d409884ef13ad24c63c889311a061b94373898699ab0e9cb0f947c99a75264423884b0fca22ac4fc897313ea31945038a010a4a4d3a4fcc027079e00541ea817b20ee0494af849f5894e0f3c1ea89f509b613c408989f902723f7a499c59f0b1a166c2ca83d107aa1b9437389431b3a24ca667c26f059a566a632c54318c931de1e883d50dca1b9c63b43898be20e22666c3612a85329e05b80b5194d24d61e983d5126933263d48692998b0e8c9a549a587a20f5409c81371349330e3cd83d107aa1bfc7a089918dce26924c3c3d107aa261c6ce899090f7194c43d4cbf88a624fa65dc3d107a6118cb1c89be996f407c49390ea996b030422d4cb18f2e038a656c2391cd932a63298655194f27b46378992990702dc05a8c8293eb27d42a48972993f54445f74c9b804e007401180150ff120fe0f1883e9933521c97241d783ae1e3264ac80b0add324e0b5838c911316e44444c8f846e249a646d2830a31086e01b821a8f2b00c42d98de3041d06363ca818c991716e41074c878b6a36f2642c6550ca6320e4c68c6f139d27ee6ca806a8a031404a83456f8ba215ba4d2c9a51b3a27ea63ec3b102d605d263cc3d107a631aa4e2c53d18cd24f64e2893c8ae3185c2b84935928a0d8c49a4c77934236744fb4a0d9b3a267a488c911079e0f4475a479f98ee281c3cf8a0c98ef1e643cd8a0498e71e642f98cc498cf0f4c1ea880c92cf259c633895e98e33d3476c80d5227114fe29f8c6498df19ac1e883d30196116a636c1d1039606ba259c3cf07aa31b48ef84b31f8d31b61e883d518da10448fb84b11fa531b690784b11fe531ae32f845298cf24bc1e7890700c2319c6348ebb09623902634c4ad095238da633c3cf07aa38fc76984b71d71)) (q (ReplayFast.packedGroup 6 0x82c2909341053e0e644ad429f853e0e8a37fc0250026049214fc20b05220e9414f85210f4e53443a78706853f2584106820b0a424d0414f839b13510a7e14f899d0d0a0b3c382429f93ba0a7c3b7868506e61c1214fc76f0ada082437f829f0542425a37fc6850a422c3c325876f03ea15b410689e10caa0b042ac837521b913de27b85208ab3156410682090f464e444258843038e1bfc458476f8d0a148410582910c961dbc1cd89608edf15b410590bf05822782397ca7509f51a16106820b0a424d044d44297909222ec42587db0ada082c342829725dd1cb63cb8bef254a2412383c76f0e0d148629085a1041a163cae845218a4227a2383c56d0412082c3964521874e2a34383817b0f2e0d1410582910c661dbc290870b0e5e23cc426877525ed148629089a88edf1c142b6820d0412082c3dd4707868a0e9c3b7870504160a442b6820d04121c1c3ddd23305fe405414e90028e0f550c42288b90f2e18cc383872e8f3f15b4104820b1efa3dcc14e8f6a8edf0e9c2b685a10b1e082410586d50ede25c23bac1f103da2404056892c8e0f083410587070e160e3c4d4476f8d8a1cb688490b3053a433a382c56d041a082410590c721ba0a7485246ff8dbe57ea2a7c03929f50a5e3198091052d0c96048854e86470dd4191832525d51bee81e904d05e63d82346ca7509f1167e03180651201166e0f8887a8b1b0734aba456d93160e2638294db0412082c949878528ee009400d80210026244c4f0899d13ca1fe41c489b88ac711ac765454f8c6658b22a0c7ed108a0efa29fd1c920c20bfc8a845298e261d6a290c20d04160eb46494505815a2a3227bc20b15350ec6434832a82ef05dc1d8444983f215240d643f187e221c444684490ede528a011c023297112ce56e88a888fb0b741ca445d8cd6584a228c4e307e911160d28083278911066128b3b0a5a307a21fc5b90b5640ba1ecd3a90d1d0f561d38b4c87a748cc88443d18c320f3e01988fc87630834105871f07290e8eb208a8c836f29745204175828a1bcc81a415396022c1a099cfcf077d049e2dd864e823311bc974410da776074c47540b98f461fd2017c21f04c9009e42f885280474954427401d82c2343200ac0150046258a00ac10d1356009c0178c9b002a05ec09380b903de279c3cd801d079e0f441e983d506c627542a781190a623fb47e384f7095e36744cb899e817300744ef4097806627ea011c3a3021a26ac5e6801d005e167c01383d107aa04ca00ec027003a008c00a87f9012e0f441ea843f1b3a0e8c08689e7005e16344d589d508fa267c38a81750ab61b9c09b835512c6078c08c852b02c2054caae87e10fc620bc3f6832b03160b341cb93410722074427787850dfe273c05c82791319025e1e883d5087e36741d189e7005e025c2a589d508fa267c48a856d12c6156c09b8355190604641ec4097937a005404b83a3021a00bc013858d079e26ac4ea891502ea018409381b718d2046472041b7804e0054093896682eb1c543d383b10a9606dc5e64097887e0e8c1e883d307aa4e9c04b8174887f0e8c9d3843f088205d64e78963005e2754013801d004600543fc8127023205d2220c43f07a20f4c63c963913c624544de89e707aa17c42369199240510fe017844113a90e8e4f583a30a0a14a423e43a3874e12cc2cf858d005e1b4c21f850513ce1b0c1d184510a4211143c8855f07a20f5439888ed08ba22c2290c3d123e912ce384847d821a0f4c1ea89ab06c6276a228c5050b3e163401786d313ce0f3c1e889bd13d6273c3618c792332414a220c451246d10fe01789d508a210fc29080010b3e163401786d313ce0f441e983d513d6276c3c886c30e1212cc23e89d71b3a025c4cf89cf19361b9c1aa8441279112ce1e883d50a7e47ea21fc10d07a60f5421f89e70966167c2c6802f0da60f3c1e883d307aa4c8c8f189db08fa273c04b89d68a43167c2c6802f0da6279c1e783d30a4212cc8ec45218b3e163401786d307a614841e891ef0a7f103c4de452193ce12ce36189ea88a304341e983d5087f0d8c4d543a387a64802099c13305d107ce38a83af266506dea3f875a82673674279410d93ce06dc3c8870b0b3e163401785410da60f441ea8133021a14fc4ea89db0d86156c29481f31b3a275c37288d108a2226444a88410ae6238447684b311661bec39689e30ca217a4319868c84ef07ac4cb410d821a258a099c02f13ce06dc4ea813313bd07ce4f381b70552267a099c70b03ea04ca086c17b0b3e163401785410da6279c01383cf002a0f540868553036e276c4ea81271f4906de2a089ea821b1504086870b13d504360f9854113ce0f441e983d50746043436f877f0f0a148428c81d30a4609dc22d8099036e15044f3802f13d627544e789e30f221b0c2af8c852b7d0e8e1e983d50eee15cc28c410d8a82279c01783d107a60f5408694570a42148c3c082770dfe0e6c4f589d5139e1e44361855f248e1cc413788b92726263432c859b116a367421f41b781221bfc96486930c661e740f38f43276e1fcc0db89f31332157c32c88b284ef057c017854113ce009c00e8023002a27ac4ea89150f220e8c36181e504ee1fe2086c17b0b3e163401785410da6279c0118015021a02c42b189eb13aa245429a86c318e1158e1e883d503a213bc0ea85630ee9) (q (ReplayFast.packedGroup 6 0x249631791da924318bca01491b8c5e5232084c62f0211244e317940491b718bc46d47618c5e1d82484c62f2509240631792bc91eb18bc47a48ff8c5e488a3c6c62f0f19077e31781de8a830d1475e825b152d0c8e0f383a50a820c8a459c62f00ae1022004c67d0e61000e0048003013518262c986088ff717443fd46098b1618221b5c31f06d501ae01894af25ce00c4025823d00d51dce00694528e67090c9824731849e1e52396ca5b17451bfe2d5803d07c104560f681148d3707d4372811a8cb307b457c458f8b1e06b230eca890a4a2a022e7cb8d0a4a2e122d0c59f18ba31442968b468b3f167c5a685251689167e293853318ad163e64b84da8ae30b0458d456d87ce0f940069298854b02dc32c82bf0549143e2878bb48a130d6c8ca450783da0a8ca5982110bd209a223fd5e1120e03f43498603128511be3d2942c87f314f4a6843cb9ece0c5423f43a383da1e74aac432581ea12c424242d3897e4de214bc5bd1ded017e32a87bc80370a5c00d856d05360b4c1e5805e85a70a5c4bf859f13710a5e14b83692bd90a5e104820d14ea0a5c08c839704d217a41698937139625644e042d3803604641cb82d3124a24044ac891a85a704641cb82d300c225344a081f12c950b4e2b682bf00bd0a5e1a295ec83ff0c547c74133863e0da208ac1391ce90256870912b05fe40a2049ceff1e3a0bfc795405f841a0252010d0f9203e0bfc86d401b8036045414b401b8042024c00d81ff0266260402f8908826704cc0ffc58f0b2e181c1d141778a5a141a00dc0210b42006c2c782090b2e05dc04986d909e213442058607115e2654134897c82ef008404989e1122611bc4ee41338ee622ca08ac0210127197c08c85a10b1e4c041fc86d4804300840498912812b3934a338e768127273423089b880430084489805f8ada02d4161865502320e5c02f40799f1a3de417f8f5280bf446c19293c2804301e401089ef00be0a5c507892112da07942b686590abe23fc08c8397076a05dc3cb872d13fe4c844258843108a1c242968093012a1fcc420887325ae22e445887310e66045492785091b1e4bec2e7869b0ae1017e01089ef00f225b408c83af13620a5c0af892112da07942b6865902320e5c4a4835702663adc42587db10e654944278d8f027204dc02f806110c5008603c802100260b4c0ff43cb857625da169c64b016258b20ffc0790b42163c36a820d0dfe405a03cc91302320ecc4f4856d057e04641cb879726422fbc42588430fb621cc96b8839109e00b44e68119075a05ec1cb856d03fe501c6c787f725f60f2c03c861d009e26a4a7d870b0f96058c3d682d306f525be030953292d707540e78e4e80af015c8384969929606b24b3d517087618ac3ae45e38c5e178a4b2d065060240da4b1c0c9005125861ca81df05564daa44bc0af014e23aa283c1610a0e225caa146a38936115c9ec46238c46170c2ec925d001a003c205843b08e609c435144c9899253da1fdcda307f5257e07a848692bb165c2ed85d900b600a2212c42527b22f3a46bc5a311b6181a3eec1eb00c21f7446b495b876606ca431c8630add17762ee91b282370d6408d4015802a2f4a4a9c01528b1254600a8a6084e300541384473802a11ca0a8c01502a103f600a80fc929f005455140a9802a02a24a5c0152829251e00a8ec2928b00549eb4943802a4f3249fc015283124ee00a896492730054b194935802a3dba499c0152add24c600a9606925f00548d5492d802a533a495c0152745247e00a94c0922b00549c44911802a4c42487c0152795243600a9354920f005499e48fb802a23ea3b0c0150ec1241600a92da9207005496948f5802a49a2479c01524a123b600a924c91d700549294029802a00a22d1c0150b450ec64238843106620e41d848e58d2e288c5df937c91c73c0478948d18e4a18ea156c2ad052522f694b863b23b21c948eb43a187424072459c2091329229e32a8eb6914b04bc1da48998f021a520ebc1d503ad07a62c785970c1906360f4818c912b0ebc9fb4891872e306a436c3a910d921ee02486aa90bf08e442f48758f3223d2238c1f508e121c601f8d6490d302dc98647e38f3a1f8a040c0812c691e462d087908e0b123438244f78b4213da23ec16f08f9219601f8c8a90c3401c43a48538192238a41bc66112751fe62da88bc8d5b1344a8245d383ea174a2b0c5610d5905c60b88a94800300046bd47f5802a0a6c2b693508fdb16b45e547e78a5a567a3f1c3612c5d1eee0f18bc28f3f0d84a9847918dda25a23bac35720ed1dbe12b92b08e0b164cadd468586b63b022acc7912a9914861b08b128a0b08146cd44f78dda2b021bac1e316b10dce1aa932c8647079ca0b42a386a25372150c79d2aed0a7e1ad9522848f009c7ff901f048e393208cc4f7053e141408c82978ada0afc5a8856c8233082c1488633051e244c0f88209052e425c10590bf0e0a35b404881190f42278208cc56d05421a141ba82a306e60a5c14f8521064604644d18559274e280a08cc29f0a4215b408c93a713b90a5e14b8505053d1c1e0608810852f13dc14f8521274e0e64106820b0a424d042b6890d136226b415f81f10caa11bc14b892906b226ca1d1c20904d10a7e1d18707053e1c12383c3a30dfe1e7a14fc29f074615b427b896d05820bf481043a3841a) (ReplayFast.packedGroup 6 0x4d244aa4cdf8ad2337a02dc8eb09c6016a66fc5a50a5e14c45a648e996de0aec5d2463591d218d266ed36f0d2a1b84b064bb5928e1e32486c21f2699191e3d28bb48acb191c3d2890d1206159266dd3d90bb22f3c2024cd9a7824c92520ca410f191b86108804928622602227c6c50dc2113a5dacf9b18ad0e8608983a0898f0e9c26349a7804e407c72882432001217e5da820d072909063578110804f009c42f824f049a39a211dc9a7048208ea66ac9810461334e25e84cf027926864d0905c998727ac3939184997f079c1e247e18d5653d21f8c7810eb9097e20a8ec682af04e40ab83f10fc1095665f825520c6094c758425584aa097c7294cbfa2f6411c12b8e9a9977105c8334cb5a00a3a72654c431151d08be108822f0bc701242f1438f872605bc4cf838e8c6b00a41f9817082a3054431a4ca7932a2dba50dc79d143515062a094ac8da71aac36946ef807a3b822f3c6ef0bcd148609c852084272e945b7821317ad08ee814909d047643c264dd023222e0bfc86f4c8b876e077a642c8f71cf927e625b89f8947f28fc641cc83084210748c44c839d3a106c752417582ea13ea63ec4d10dad31e62c385930da531de20e85b9047a54d2638c3b90b461bb449095ce96ef02e45bb4c6f8b8a4972634c41f1d11319e8828e7b083e43ea632c2171942107c6c04c578f4a1d625ecce4d083a408a577c41d2c312b6672690250826408a1a9cbd915de0d4c56c4c51a042442418a8f7c8883167c2204c258f4a191c07e4c1f95fe2b8c1548ada983716ac2d39114982700f47a94c11867e30443bc87852495272e05c8c089363272c4d8830b1fd53046376833e97df1a2c492934497d715dc27d4bd383b218fc15b4bcba8ea49c25e1c6ed06852efe3d492ac94231aac5084b3b967609925dac5a3277e247a5d1c92525950a7e14f8c088e071e643814a2b8b6a16e451590928e3b0e5438c871c972716f435586d496b3020c22d4b51a6e633b25a7cf5d0f6a104ca994b3b8bb624da52dc73f129127b64f68ea692030edc3c6890114b52c7638c8394815313ec5e792448147028c0544b1b8e3e54ea589c7a50d1d2c3e355947a960f045caef4b0192824c9a14fcbd715ce0a7c6064add839e077407248998eee2262560c05708152a8e3bf838306851d363a0874c95371bb43c64a978efe0e0c19f4a7387760acc15a805114e52a560288232951b2fac82a4a738bc608ca4fcc9f92431298625b895494bb255425d93348c43188452dc7190b4529062b286ef0b45284e5438a1d0546298a508c94109b51c7638e85a2941f09c4af54a0d93ae136a505c4b109763d2a084c109264d281e7748ef9095e3bc23a6c74d0f19281650284b709724632502d18709764692501c4b51f4d28062ee840893ff27fc7e48e4308263f524ffc9ff083e104471c49ff9c6e10647e049fd9d42467420c918e8ddb1bc437685a28c5718ac3c649fb8e6a04424fcc4bb097247924fbc7b52a66107c809491b8c4a168a0aac11d02a921ee43d9300828f246c0ce8193028d27d639f874b0f19271e4e389f51d5a103c75549f5882e10748d649f3a51e13ea4f8c1372b6d27be4a3875c93db462c20e919e93d73a6c8ba841322ed27a68bc8e9b083a45d24f3c1cf03ba03b24f2c0ed03ba29aa4f1c77d0f161a3a316c1a103f213ec31684fc923b1cd448e49df93be3ac44f18eae93bf277c8dd84172385277e4ef89e3882a108475649df883246da4eecf3701b2035475749db84220124490833b0c3e168a4ebc5510aaa09c4ac949d59cc6420c210908e939f074c0e681ae939b41a44e68e55084241aa4e6c41b083a39824e5c9b11ec1206e40d8a8690ef21dc1b44147828e077a4e4d17f062a3e7a4d0c9a1238d271e8db8eaf082646ba437c7430d55140680a906120b640dc82f9065096a14044378d00938b0cbca8c49c3861a41924e0c103005126be392872b22110e864d783a0937f0c241869032937b26cc1a049b582a214724d9c7790f0a1a4a4d8c309061a42121c2c293070a0a624d7c31514e526b682590ab047243b24d4c4ef0ef21dfc3c287870d262522300d0f303063c7a2bdc6010af626a24d5c5b30b6e3fea300c0d9006e352c30049a981b201cc6ea8601806e1802216c6170859269e82690f1047242b24d2c22d00e21f2a4d1c3151f050906120824d2011268618a8fb4933f248417445178a2e075a4cec2710a3d266e18783111f1926663c68757076e0ed24cbc99706120bc47cb49979f460bf48a34993883a093c493499186a20d845f2498d93161a449b980e89317325c074496594d6260a09ec13d022124f623580b8850724f44b28f5882e70a0c0b993ea930f25e412782511db926162dc95609303015402881de8cc7074c96e92410cc611624bfc10f0d763bd24bec5a924b525ee2da936292ab25544bd8ff1096a3f124bdc4a909563f2a4aac9551fe91e6e3cd955f24f22e4a044c08903bd053e0f38357029d25e6819913d04ae3a2a21cc439086e18ac28e49618f0a178438384088c5f18bc4b040578c5e015a2eec62f0bb9235e31788d68c4718bc31149778c5e4e924bac62f1639187e317861e8a2b18bc28a49738c5e30424b8c62f182525b63179432838718bc0e149598c5e4e5a4a6c62f1ff9252631791a280ff18bc03f49418c5e4e6249bc62f2071)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b40fd93b319b203b405e93cf17fe50c44f3898b0c924b243d4860d2756175c492823b071a52ec1b4834f166a23a211dc05b01d202ac0fd80ed0232247c5ff810f09de016c07480ab03f603b408c891f015a4b24a6984f90a76133439082dd06d20d3c4d388e90896461418893f082e3016c96494d303f61ea46648ec50f16175432d80e901da263455580ad017a0b8c11d95e101be25944dc890f08fe24c40b842e380b607ec07680bd1992196c4c680e90baa1e2c96487a9041a243c11d95e101be11fc49c896505c62d4211dc05b199207ec3d4927519b226cc4c685d50bd24b249b6849d06d208ea225cb6316f62df458a844b158512765ff87fc891f303c6068b3715ce301c220c1e3160d10965be8b6b162a2b0ca9e883e84770d3c11d8b8d158a14245c541e986220bec81f4151867e5514479405b82a2016c0f4836f13e50bb687f905d04a2470a16fc293121a0a1215dc9b129ad05d62568a6123c50546397805b03d205d494f869113660b7c15d849b270a05d402d929f03d2197c397869113662a3c16f82bb09364e04677805928ca11bc762820d084a0bb405592c7121e0a1c0a8810f178a14746728523172d10960ba805b0cbe11bca3284d685db05d4a32872f0cbe11bc61042bb8bb20d045e7814108150856750824f209905d6506805b03d20bb43978425041a336c247933f0b7a4dcc0568ec5042a4ccc15d8bc519ca05d4ac58cf50882167c4f68cc309390aee76285bd2666016c05684d6842b07a4397842505da50c4506805b041a336c247888526e602b4143938d2756006417594bd09ae2f140ba958b19ea110410a859f18f62884032879d057528363978690884b1cbc0f482ed084a2436149837f0531236e5c88361158d1cbe074828b271a07a4052820d015623cc32486430dda016c1b783410e5e1a2434585db18e11cbe074805b06de02b4325854109ad144e115927089af2b545db42bb96320aec5248ad2893b0e945ab42ed80b60dba16fc32f06621ff202dc1e905da03a405580a500b604644798513151e0b7c24e86911366098c1a1449dabc202ac05288f30c86545c3768343044e0894a18894304e2243c24e851d027a135c35e42dfabc22a3c08c890d11b61a44301829115c20b7c6ed451383d20bb4506851304c61cba289c1e9141a03a428980ab014a016c08c88f3298e0d0c11293d914371e444874a0d83d20bb407480ab015a391491d851300b604641dc84fb09fa286c9b986030c0a0a4434b8be91b3a307c7628647052e283260fc1c914d52fa6271810f173f2c244874a1b9fee0bb246dc3b9247609a430186890d1624844a145138c9207a402d81190c861bb40748c97197a192c05580ad05da0ee427e8be92476391413486030d121a2c4a185131421016e17680e9051a07a427d805b14ea098c348405b83d203a414682ed09f61bcc1cb80ad01220d1448683b9041a48ec13486030c0a016c3d288db128e235c1d78a410d62037c7a8852328ba18c65a38bf51436316a02dc0e905da0a340f4923b04d21814301820d09f60a1c1cb80a5015602b41a283b507020b7c16e8383120e168c23f890f123e18c43c7885300b610e42918b9e8eeb1e743ba4b9fa8ba2e7c57c4be989f629d41048227044a25144a14b9f8eea2d1a4a2c4fb0e0a13f23c8c4fb0e6a3672176c1e905da190c32480e90156029414687910232250c37682271289109621284fa937b55144a242ed85da1a42247c0ab014a23cc4de42ed8c0657b40f480e9015602943c886050b462d9c05683b909f613f49478bcf0de6391411288d7121e1b5424782dd09b61094654855083d307a4176864b0f4a49d41b480e92bda02ac05284fb09fa23ac13293d92bc2575c23f848d13512d9e9b9826c91df0b3c0af83b0853f104c14f42eda48a07a41b4826504220bb427d80e9014a02acaf688eb09fa2d9c9b980ad0c0a180c2f489b31d8a2e7c9ec84ef206a527c260848d19ea4b7c23f89070b4631ec220859f042a1e3c31889ed11de0a1c6618be8973f50c40f4836904ca0bb407480a52bda13f49b980ad0c0a0304547929f2a324e349c2891514460a1c9628523172e27a45a84b9799c22cc25b3c0ab014a181430183690c860a2c146938d0232250c4758473091a13bca8c826482371b9c08d4789983e2bf2176d56703d30d3c07480ad06d21e241768b97283a13f444281e9119e17a432587a524ea11bc762865d120e191c9c5961b072e269c95d94d72b322d9a5cbd5d705db03a45cb934d173e4d0c00c85db271a0a1c9c28369110a183417685bd124533d68c3904f21e6466c4c98ea299cb411c874824f1d352e5e1a78cf519c927ae2eb85d909fa13ec47584ef091e2572474d0e913d623a25b3cb6729662e5a67acb9f119e0da44d34cf38216077a672c0e9015a3392678c6170e6108ee11d821299df09f49c649ada8fa2e1a11dc23b196a103c4d64b9f81d202b45cf4ceb874e2e325cfc3690a823392122c245173d33a62998c0e98ff31fc5984ce5869e2eda671c0ab051a1a2408c847f123e256449089410222133c27c4cdd8f5207ec66e826896a330345f68c0f05522f5a0b8c1710aa52c960b7890e93af0b9467f82e68a27275c28981d696332c9415d8b1891431e5c45092f693c702445a889e28a27144c2a84ce1966a517252ed33514ba) (ReplayFast.packedGroup 6 0x1a2402d89ef140a11bc48b8a349487016c63c8a3598ea13c453f8a89150e28742818a32940b245c53749ef81f2008c3d48689178e016c145929309ae39e451093308747016c00d89ee81f3099407c85e900b6009c5238b8b158a2dbc27c8061179e0e8c5b249ed928e4aaa28ac4e50a2927a653782bf1749269e60281eb2c9503e601389a701f2008c3d4869324ea4ab406f84f115ca2cf487890eb1cf243dc48b8a3515dd03e601184a70f52016c00d866f08fe1a4c93a92ad0b3213c406f8b3d259a260c85780f8934f008c01384f10f52016c95684d717162b145b785fb170525562668d0e92733ad4396472ba212441c39291028287050c39545d380b6135a054c40f1d8d008e054802280fb01f45ac4023804628fc2e9473380b6291a2e9c023048b09ac1228b6e8047174c02d85e90046245c32587328f37016c53740238ba6016c4d3828b04ca4a4c0118b6e8c8f023449c45d38d22191c3cd84fb179e0e5c2f4805b134e099448b85d28f37191c02d8287134e099494984fd094e008c4aa45d38ba6292ca598a428e672874543850915111cae0648aa881f343ac73c90f701f243ba323c2651d8a17a402d864709f62f3c399879b13da27a402d84d70e5651549b295468f37016c3cd4733a1d639e468190f08e571cac74e840f1d3e17649c58ea906223942395c4fd094e016c06d841d0e5632d4a1e8a4d0e4e4632395c0db00b61ccc65a9175230e1cac5264733932616c43999000940728147d08a031f59021e043843a8f374cc45eb8c0d15ce1e6c6044d178242064402b80289a2b54541184d118d9e1b442d1407f80fe02c25fecae717ae0a8c606495597fa25548754b039d520c5471948db9606236a687c6ab0e3534368a1904905fe4632684c2810b452ff65fe8a4484b3093412c8e5a9a0b04844954b5f801a102a011cb87148e2d7c56280610045340e20e933080a7014c03d4cfbaa02083a67ad175124e411a5b8ce1b000e3a0a2cdca4516e2166c5bc4cefa7b233ba66cc10705d12b062ec8ac0998748bc6618cd92211094e22c80c92755091e8148e8104a643c2013c247134e009c72449179c3a245c8784cf3924a168a677cbcf080a43642f08340857319ac06582b899c74fe42d149d98bb62762670c5bb267d233eae788ce99bb07b44944c87809a321a66dc31122f10bd617a901c939327248234cd986164082664c10705d5330e91790e88d4f133c3534ca9926a114a64fc399074e2fea64acc2f186e17ec5784c8b981e0ea459b4c71899e534261dcdfb181115ce188945a897315cc25c8552803b04e400e4c218f5e332a60fc11f023a2ae25f4d48727610e06198838103bd224618882f722b90a0e448828287ab0e941ea4915922a418a5e2c7430e6e2a3a5ded5bd176f1eac30f4b9787c6115a474c1d111d12c660cf819703bd2b1e2c3935e94bb2c647a9495595ee407a083c10719e512e6138878c82eb29744aa84b902e9189e1498ac7053110d6313843497233dfc2548f8496fb49ac35889658216041c64582e68beb25942fa8b890be22e2a59cc62708752a661878b3885b32a643a782d896730bf486e47e783da1f9a574d02115ee43ea2a5c9bf0a9518ae57481171671189e313862a96f718648084b6b96de2e242348b8696c711a46014a5594aa2e225abc4a715ed2d4e16c95bc937f26fc7a9830b1f19242e5de890a96330c4c8194b1585f60c4481e415d8b5a0572583c30b22550e861d0902e95a71b6cade421b853a086a563c2790769236632a88d8863b1154229948f039a076418e4ac3921a0baa555d02915373e0c18a912a8fcf045c3f343a19f120c5489e4079874201e2535c03f14d52a3e1dc8a9a92732b2c530427d84fa24e24d8c03f13611bbe01c86ee94d700dc01d8ee894c30f8c16a8dda9217242c6044a5396de0b1c6054a0d858e31624f9c1cf035526f648882b6936300e477f498d8e2a36a24b2cb6f181a17cc6054953989613c46204951a04a3ffc64a8850927f408c18a9116927308ac2d1487f8dda26f2350c59910fd1416350850492631e141a1491598760c3c17b8f9891f73e2481782fd21c51ee641487b92a0d23a60e581aa8e67012c39943a386c20e8a00ec1e7003905561ad815490bf16cc651409d8072027241fd4db12a51fb62c4895084e70d8413944df88be137a397c389122905ce1c488fa8187030c0b943f98f4e0fe22f1c2110bc51c8618a87ec8ab7079464f45578066155a00ec55b0039058e10281628c6b07b473a459f841a24fa2a5cf7b203e0c5487c44d794a62d4a24ec30f06223eb2066c0cd03bd112e7bf902305fa437a212d11720460c547bf402388d6008a120d0df05fe408a109c6b1048105c65628b8b17061f8c58b405b80b605c4aeb846f0baa1e2ca69853d13a6151c2a592c903f6084c06f896505c7303459b8c03180e0d64191421380b605c4aeb864b13662ffc96481fb08de17549b6938b0ffa0da4a69854b26b203b40f987a924ea02f4992854709f2275cad6821282e3016ca69852303f61ea40b892130d2222643c5865f0cba196c324898b01d203b4a188bff27a229ac05680ab051602f442f81191d6a03f431a855312620b3449c836919ba1504212423b97161b145c6417180b6534c0fd87a902e203b49d989e701d250c45ff8cd919c605c402d80e90516)) (q (ReplayFast.packedGroup 6 0x25224eec00b092a1e9c32285bb0036277439f8e5914a32a3c1b449dd80160a3c137801b04c612542dd83450c0e39642c985d71a8226c63d383bb137a25c40e6857684e72a1c1398a7e892b002c24a88909273066c68b49378122085c67682ef16ae488247ac9dd1271229e12182391cb50c766ed831c91231c5c09346e18e6e1d0c5d14495892a183c00544958016098c24a86e1051a046495a85d90bae2ffc80d891d121d21de2dd870f8e6e1d0c4a446e181d2125600584950c1d178e2f190fe892b002c11b84950e2a0ebc1db85bb19fe25249f78a511395178e89583112051125600d8645001616ec67f836907721bb472c92b513ea2f142c984948b3b26541978cfd00f10f7e3fa82b085f705cc24d4205860245420c6cbf50552317200ad1251e8a0354766400b802a0bec697800a81f72944197807880170bec14680e91a5a0dbc1088049002a0bec144828d0b3a063411b954914a22ab42f183ad03f20be403c8c9b034e064c1e389b113021b8460c84a709e2048ca3084c315ee0f7c1fa80292022393480e902b204a216c036820501f6013400546e1924e40ca2f1c3b52476140658d848e831f063c54442fb8a020bec653450184d20bee17d801516a50bee43b8015031a140417d81fb16164db217dc50110ee00541a281b706ca0cbc17d828b11ea178a17dc1b7051e09bc17d8b5c8a0321dc00a818d046e1c3c0fd80e9051602ac0568b0b191603b437080c1046a32f4197828318fe4d6409492590a02129c448470f90ee08440248015031a1c3c0fc88a705162c2c52888f505f20cbc0b5893691eb324c4ab83d2914f21dc1a2828f04de3502387c23710ee00545288c8b204244245748315094e04a47be45e396163452255d10f222e12ac8884015802a0dba29cc69725350b6665782c5058e29da00ac345002a0e5c14682690422555c0748a6f1816229c5d24015831a1e9c322864d0232308c13482110092555c9d3870f05b21cdc93b836929a2178cae68337178a294400a8d1111ea1abc60184f90a7214645498cb59a863e02387d3a704d21e9c6a294d1196a1d6c67b82e1044e1c3c1414d45a74e09a49ac923b0505350e256900a9847555c08c818d0f4e1914326834504d20a3c108826f0092308c39b83690bc60cdc47a94251a8329bc60593091749308e3d380e9274e29441b48227065e32d49ac8078903f00cc01e8e28831b063414580e9031a09bc1a28d091a822d7440f899485f70f4c611901d05f640ca5aecb79148a4c245ae4d419a1209a440fc2110c6629bc6048c0b19fe2e943d1881e9a13555c1b74d059a7a09a2350c1231a09166e05380af005106362cd828d031a02b46968d4316a63424350938114a233fc5554d09851a08440248d4316a602b43b0819102060e346844caf948a0b245bc46a1a45215ca17cc32f195d08c617c8a99203906366968d410d422c2c2cd828d16a606341188283065e3bd476f8019021608d41c98781272506366458091022601049ac8c091c8a1e8c0f4949d0c6a303c59b81bb03190bb602095c11c8a04041c6423199162c2ca8a82ed0462294411b847915d1350e14681191a7b0dbc69e84fc9a8313f42cd828d1a5a0dbc08c8d3d8c8a19341b484fb24761bb411380151a22123469c42ed85364e049148cbd05da41748668eaf238646fc01885ad28f12ece5d982c118b1166e074859a956b115422980c91569128627184a0866b14dc8198927222d03364c08335019905ce9c093d902e6410c1584d39802a240c35e4d359dfe2bdc7914cd799ae31e24e5d029124e44322cdc633051e272c1cb93812aae166a4e5ca51068a272a698c54d12b534b64ca826916dd06ae0e981cd0355166e2cd92291a573b3c814912704ae3a02694d02d124e4442692d02d226a095c742438b86620ccc1c581d703bd348e76e823d2175347e12b823f1ce5343e75f842123d534263508cff0929258e06289629a07014422c45e7926a179a67fd00d245a302a671d20b23ba107c76849cb981648b44e544958ae6365c24a4cdf88b203143ec489195ee224463f4cd9874a2cda448caf71121179e1ff85e68d03178c00a44958d021252336c73d12e217743364cbb801e35321a6c5cd06990e6e59b839b17d932d608c864d12061d6a63fd057229a0bfc8da46dda8be1b7435c94928717077c1c58cc898f323cc1a14c2385ee0c4474c825722e12e3e00c8efc8a7f418457b91b083d307a429f4b599cca4244125900e871f0e3c17395e512ed0e3e1c9838f03a6579466c4b15a4ca15ba340cb150d0107a60f4908d05ee45ba59ec77f0f0a1e1c520496592ca0ba2514c5dd0b4526868308f5903063c122b9c9a10ae642141898f6087fb15441fe8c7e941728a48f08fef095e3f22503ca0714162e3c79f4aef99be308c62e4aa9a1d23a6c06a8f30848b244c6848244949b1354a7a4a4ba13215bc8854a4392061d6251ac05703be22cc062802893df085c6bc841d194127764ee80d901b6387a49ccf2121fe035c73d48178f4a0e8a044c8170c7502160428088848b244c67140f981f232ec72a40f9881e107472b402381f2008c13582450f521a5432f89ef1271281667f88b30812005c0bc49ef99de0d3a122c0f9147e091407cc26515aa008c07c86890f52016c9a28bc713de245c2378a051486461440d80f90046) (q (ReplayFast.packedGroup 6 0x2cee59d826c8fab440488190fb0faa43f21e5c3cb22e6424c17e8ffa945728ac8f64d45841201640144d43967a13ba4cbc9971d2e106c7474997884210748ad48a587ea01ec13446fb932e1bea2e5c05b2152242a2d4d4c31149169e2d685a90b4e424a12ccd4504b2350c2e588cd207e4064846850520f13516845921705fe45b26a1d15f20ea0bfc8fe4d419dba390c18a8e6085030a041484d3d83460b82698c01b11e603341a149db87aa276c5a38c5b0eea2be2642d49d15f123de64288f71caa08e4735443f887e408c2d6911285ef0bdc7bc4d2d843e51524d8ce2f13623a2a54ccf7d153240824cfd23b0d79237e46f899e887310e428d4a298c3e28a2568c4b5095244ca54ad383152a0aca206c40d0d291bc637881c28da71704369482390460b245684d17a31a0bfc8a142599cbe3b6417f8e94848f3c248144215848e096410a4d0f8c96343a68ac5331511343e3a880fa9a0b3b447a380d5225531fe81490ff061e3e0a5cbcafb16ab0b2450e461d8c3a2a0a102cfb9040a47223b0c1210ec1005600a8c7f16a904ae0958d51172d33f689684af2271338e71a8fbb04ae3d62653cca707b9095612a8cf4976f0b745db46818d9e1cdc3a1868090cf0c1c6cb892281f303e44334cdba9160c1a37cc2490df11a9e08086a694b31e9c52c49bd871226f23f6c3890fd9270610689c09237082c48d49e18036016c4f049eb8b2e27aa4edcae528b918be1db862e87f70f241fd4967841a276a3eec46d0fb9020e0418966889f0d642274c25984a1a4266bc3071c8a248a65ec4c3094132ce65d81692c5132be0918121005131fe06d80d91c492e5e07f84ee85732e5c15c49c985d20b9c085931c8a531e9c29e85289387087c5e7497d843e0ac237cc6f912f91d8610880490ec1127682a892723190c1e24e8c7f060e270c7ac4307860e0c147b4449d9392127482a83131ead2cf63bc8b3c994f00e471d4c1d994e3074183830b20b932ae2a09337004d329e60e8cdb2099324e91482ba98ff0c24181830b1f7d308e54382c918bd163652f835b142d1156229858d08a92fd65448a330a5a2a025dec5c307d234c255acfb920c20c548e4408f82d2023a53cc3b90666187a4d8c3151c9919b654482c918c1178622b849b156903ee07d860f001603ec53c801b0b86098c64b925d07ca1c5c3038e59001e049c2c985d90bae132c4d885e10cda1e9c67f85728bc31d2c2f049b19cb2170c5e989b1143103ee07d836e976f48e401440fb84d2555c5ab8a7906d20cbc5db80fb09e20fd4ad64bb786d20cdc10880490036002c2e18d3d176e193a5d1d12b16bb0c548144b5b8f4e240c52c4b57a752002a5aace8501ae3c9a599d26100152ac6110892a94f336bc005468d8d1a0da252dc59f07221dfc66b4a51898629e251bca6f0592302a29cd4550a710ade15982b7051606aa4f3c33307061e324f2c96308b127768898af7205d271e4b88f83224612c4886498da05a22248884971a21a222481448df876e0b921efc27b07bd14e629c845c912746bc444905c90ef322c574475baa2e0a3a336c98d0eb51786322864d0e7e2942275c4eb09f5159e88e91811d150ff69ec809d84d20dba005c09d01d2002c2dd84e1051a04644f38bff0e2e181c72c81270bb2175c4b8901b121e2474176c7a729a1002e005809d01d20a2c75a828d146e02b44f383450ace2c2c4f281fb09fa13ec27484e3177a0ff426d82ed1669159e005809d01d20a2c75a80c70c8a21dc4f38bff286207ec3d389e50ace53442f0866c90ef03a41b7828d0232341243ac14309f51ede01880668ae3031ca8c432da77a09e49f44173862a27fa04ec00b02e616ec04e87170c0e39642ec85d7065a27d409344e184c64cda0b9c00b013a0a2475a80c714da06dc005809d05123ad40638a6d068a09a406f82112a32546c19b89f502e613843d5887b0fd110462088e9089c31edc52f409d89c2224404e44e1813a002c27093a70f4e183c13185bb0036181c72c85930bb2175c4e3898313620cb44a487150ae22cca196c217065a103c20e8caa89c30274005900d0b76181c2ec89c710ce0cb443b831117350cb610b832d196502760058345013a342453684e102e73ad41f78a5f10ea13c455786e502e521d652f86d714ae1b243f4cce31a1e106c20e8edc89c3342404e800b14da06dc06f87a70c8a193475a801b06d22a3c7ed826882e7297c50b8aaf02721384449888d0fd2237c90888752a422ac2063d38102e502ee8a780c70196101a04ecd09001628dc75a8a6d0176006c0db809d014e02bc4e68269201a0c3c27e951b1272125204ec01b017605ec684800b14da06dc04e828e8f6f1b140c7409d801629b406f8a371d6a0a2c4e6826906220bdc91d8d3d2a361eac5878b551e5e45c404e915c892b3f0c7f3841f1c7902ee00580bb0f6e29b424a8a36926f3e5489a47b7a7023ad40b9c17327b2161caa040bb801629b451b80bb092b006c5ad8d05036d02ee0058a3704f2002c00d80bb1a7a2cd205dca6d04d2054a005c00b112212549d3800b0c1e02ec24a87a7001639642dd86070bae53444f38970817702ec67b800b046e12543d385bb0bd20d143038e590bb224dc4a487132a2e114c5378c010f6e302a05dc00b092a1e9c2dd89dd03f62b7407580e50176296c2dd8da90e2a) (ReplayFast.packedGroup 6 0x8ba3a2c911271d0c861d9829907663cd49ef40838766070c0418f35274e13f2041c08314120c843a28a4d12b50c8604183210e8b15345e04321a74e020c05380af0b7a181c50483b306422934636895d035d0c860e689ea853f49147509183053e463a0e1c083076604649d3864d0c8a1d143a787430e6e27cc67f845b0e824ad472c89490bae070c5e281d7039e0edc0248dab035e36946bc8d990642293a4f9c0ad247a4c5a3a2c7450fc302b4074474581060ecc9d38cff08b61d0460e445b88b64ea2388d10d22523e0c88f803d27c11abe0ea89f28d4b1d1439c86ab19e5116e64b8bbc845f02bc92f41a1877253cc11780228107192c3d2805b076604649d38b99010603740d082370746251c302847f08de153499983e50d5e2a944e341a1834215345af41a1910a53d432583b301973b1462b40838c960ecc14c8b99010615349bc865f0f4a0ecc0488ced01961f8499940cb9732020c2a69379012233b40d08199014e197c32583b302321c543888a250196077c22d88971581032e06586a4920729f42358c3e877b012c11e88748107197c32587a5077a0ecc08c875f0eba256c2de8903010617644e7845a97332d7c0d2864b0b012d7e1d987a50c960e8c3af85bd267e2d7c5c7c36f00452d7e1f494d512b525760e9816712b92cce1d9846f0f1619841f8865d16660a640d0819919aa008a599c3b30eb2196c1f8854d0cc20a445508285179a1ac4a7a826c961301845234b058b6633ea576c3e507ce161c5af4aeb84d217d256bc5bf266d24ee1b4893b06dd2b462a0826d16dd1bbe37783e0895712ac5688cfc95672b740124965806e543498a48f7806e00c470d438b87162592437c58b0b0e2e3c77a46d38e9e1b4a320c7a50b7a1cdc320868910de33ca07cc8f7114e107420780f9195a260a453c8a7259d2a8e164846d14d129ae0f686e506c22e723eec0b50caa0b0c3ee4a6983d601843ce83612546038a52dc3ad275d289e261812893bf211c96046ef94d61bba32ccc99254907d60fa8658932f16dc2dc918c84ff0a4c13f8aa0930b085c44482ee92ef43ac444901e92c343ac80f90f321f212d444448c5a22e222481943f18ef60fc2452c4a91309224e3c6833312ed21d60188a268fd3546468182348f8f302c537846718011d06325800a86e70dcca348e208c63298c2e3ca1d0a0e2a1a2d4d0e31cee095c80e45a7956644522b9d1171d16107c89e4551a16a2314868447d8f4204521c0c77916090cde6349114804b0094074410183f628f2040c5a113b500960a18081004a016c5994025828602b4ae080250102010472282630522191c3b9812917fe0da41a1877912c231c43c840819ac6050c0128041015a39141348291020209a4a1883692b560204530870727b2169a080c12900823914a18805b03f64ed46388a3d27b21ddc1c88b3515ae277c60540258286068c14695c101fe04043b981c506d200941318a6906863acc564402586d209a411381a32b82041404881c5004a0404146828706d20cdc0948113068a4d6426985a90b8e1c741da8f51120626643c78381166e585c0dd81612b6e2baa1c0c7e9139a0bfc16ac9971d2645a420f915884b3176450c414381d215cc1c0825900b61c5c9b9814304c602b4055800b05220da4a18847d28aa0b5c16a88750b3d11f602d8573028611f216ad32905aa15422b9c25926e607ec12c805b0e2e050c08c82630156002c1488369286203b496880bd14b60b5a23ec90b0ae50e0612c814300b64dcc0058291015602b438b826317fe0e041b4847d09fa13ec26d8a7509c6406c2cf447d8ebe08dc02d8b3505ae11e4696890b11250e06a1880ab023207ec97694d101da0b5c3bb80bd07222edc1b4414381d2096402d87c71732098c14388a9015a02940558091068a0da4479838109fa13ec3798a7502860ebc93984db0a461d3406f8dfb0c61050e02d8a0906d229d4a9580ad076a1eac5348aa313ce050c6a4438180b61f1c1b48263050e22a405681fb276a0e041da87a705da28f43a084f912921bcc576874c87034ed40fd80a5015623cc1438263154611f4487891f16120e0453a88a497334dcc12c4a69850e02b41b483b515460e5423e820d121d290e62082c1175913165a48469168d096607480ad14d20964134820917fe50c49ed83692476089410f82272652243c09e89fb00b60bb43d384c50016290a534c269247609a41048bff286209641b48225066e243c4fd8269043e0bb43a680df00f109667fb8258898b13146ac94350b12542212ccd630506033c1b483b528620a1c1b88a6904d22c6c1ca92c7041208941138777121e1c7409e85c708a212fc2a994d10b4209623ebc7d71731358e02d898b0015357e2e1800a84bf357c210825e9abf47fc20b8edc9abb3b44905841923e93566262925e9aaf0b045dc4a31865e259237bc7a10c6915b62b684f10ded286e2788a3082e705cc82945a784120da41128a1a84b3404c2d38258935f19e416544e780b6507a084c4e702111ca639489af227d354e89b872722711d663bd87810eb1229e4538e6e9a9f16cc9d08c2695af2b5c76b4d4d8e2a1e9c3ac4d4b8bba102a521c1190b8e290a5e0ca0929e926b656a89ac96532f0459489ac89bf2dbc5c58b891706137c5bf4d4995da252258fcb4905822c7a410c821251d)))) (q (q (ReplayFast.packedGroup 6 0x233427d408183a607340d64053840a180c2dd86890d16016c00d864308fe02041228c150876014c2c7800d24ba1ae426184fb0e524f6401183690772248453a458f881232bc35c8c97097e434c6a184fa80a71a24345805b003631ac31c881100a6138c20086ab03a60734657858e8103081427e8643040a180c04041d7967a13ea040c68908de016c00d85bb0b461a2c27d847303ae02023adccaf09f91ae64b58a10848b13f4102d4370d1615dc0e481cb039a073c10284f911d6180c2dd86890d16016c00d864308fe0914520895904e214fc408932526ca005ca8a8da88a7f0f8c3ad42058c961a243458577039e50dc0e4820511aa103e345805b003611fa102c68b00b6006c23f86b9118213c43458577039e0724a1b86030b761a2402d801b0d5624844898b5b166a103c9308204881f129c3018237142246c429f8773081e102c8dc46b98d1615dc0e7868900b6006c35c877f11d6259c5c9805b00361a2c2bb81cf0d7223ac2dd86890c8611fc376892106d2248a4b3c5c114b1251e48b8a1291d71a2c2bb81cf039250dc344805b003611bc23f88d58512248458e83b48d731a2c2bb81cf286e180c2dd868900b6006c30f89010f1a168c4a388d5076a1a2c2bb81cf0d121aac35c828291ab16ec02d801b0c061a2c2bb81cf0d121e341388947120250dc1da8b3500b60b8447a8bf483af09c40eb92c4919b4a3c4b38bce918337d4344868b00b6006c46685c1118123366fa86890d162e4c460d2091eea23046fa907f05fe0c2c1889167233647040818d9713ce0ba2460cdf50d562484904916705fe41fa395c4d509fa06e4094472991d6350a177c72b0e52354a0f4c1a50ebd039e0d284cf19ee53c2069cc910122498c06980e705de07a46c482ff1acd07a60f481a301ce1e0c3c5877d0f0e0a344cc41e981ce2304931809101a607a2460d263042e218404882ef01ce0124438880710b201044c288a5094e12d46a88e00840f37dc25a8df48343012410883b924c20db401140e78e1e0ee41a7870f040e06846d68d27009232946b480e71181068638787830efa0eec93081a10c1d1c3ea7992af00911906a79959d009102ae63c8343015651aa2e0c5c10c821c3a43ec7a926dd173e2e78b868dbb05ac36e838c817702eca47482795ee39448258c8720a91fa6012836e8f6f3aa417f8e8c8d6b0094136438b92420e2a2fcc48b0a76530a2e3d41b11a90d7e3ce835f058a2aea2b8c3a507322cba25dc3f5291e1fa224fccdf0c210ade14482b6891315042ed802688ef12ec4bd423984c62b5a0aec24f2565025e307933f004500268228009214e45ac04b9171047e173474c80310842439c0ae8dd8829b035c63b40978012429c74c804b208a08f48b5809722ba16e420e814d2845025e9308096829b036c87340979d320024853804b208a08f40a68f9d22d608e48ae841d0b72047404b4239aa6e05368738009214e411411c814d111245720a6c14d1f3a11dc8b285bf0012429c822823922d64dd492e8f2f001a15ec21e932488ef00248538e99009645ac06d85bf208a08e46d093751e5e03a400d862322e616cc33e8c2725661dc43ff92890afe202c0c0821d0b8e17e20a6d0451f3a00ec8b58009214e458c2e8804f21ce08e40a685b322e63a6406d841700d20a0c3df880b0d6a0a24864414da08a45ac8b190e70012429c11c804f1d32036c4f940e78b9a21c440087b30ffe202c2dc8239083e38c49e388f880130024873916b01b63a62004ce99001245c45128da1029a00241368025208a45c48738e2d10021ecc40188c7104a09441d4917301ce15fca7f43a984da0ea414d89e887530b2c33780fa829b4114004917121ce23348b180590bca102c7168803104a094424d92490bbe0a6c06386f3059626bc33791730c4a0ea40a68a448753179400491710412107c8ae85c31ce2114469c414da08a439c004917104a24eb49de828917424552004ce99093e3cbc8739045049e0024413857122ba16fc06a84d907d200347ce83092296098c27093ab0cde0a6c16540098ae245742df90e7093e3cbc74c80d5208a093c3e2800922c601343db92611f3a05344eb400990fa1f442b8915d21ce127c7978e9901aa411412782091b424f6421e916b0af6459431191731cfe17ac33e8009100611dc30a88c70c760ea42444571a1ce127c7978e99208a093c2dc8865100e21648b583dd883a0f7224fce9921ce127c822824f26e6249c8ae449f949e29348b1857104c6126c24f85df050e0ad22b8ca4d22c601642ed840b149e4a3c1438570949f293c1414a4d88262932527ce9924c245748b590451326439a526d37322b92896210916a93e7105c95949eb8fa24a724ebd31b229517e620b85f922c5266e6138771100215fc699495da4e636744eb495b98a2266c52e471b8b7a1334352871a9293036c5424471922225240568ae505b208bc9d38c0914de11c45998c0a92932b941178083147d244616c858091d301cc987941127f921fe08c889711d1116e2a08b27196d0c86485946519fd0b66325822f0106002c322864d076604649d387e119fe0c8405780a7051609b422d887f069e43c451f82d888b70bec75a872d05b243c2190d3a70c961f84117800b07660c844ad8cff09fa135460e4321a74e153427e422f88b60c842c085c509a2) (ReplayFast.packedGroup 6 0x8bc59b81e7068a18cc12582430776070c02f82390dc2182c54880fa838718cc325800b045e2cdc0f383450496090c326925d0022070c1f483e51372191413387510e6e1d0c688892d122a1bc446f42678016325c60580fb15660e841638b6e8497192c005864d07d2325c4dc85e9049603ec5598b6f0b3a0d92125c5e90c9a0f94325868115d505763258c0b02ba0b1c5b7805f283e4104133821117f905762388b3703ce192c60587a10c660f0c42488bb049609dc341865302ba300213bc64b1816193413b8751215e30342a585f307d232da13bd0af21d105763258c0b0caa19cc5d2815d27024ad414491048497079c590932b0ed619443298ba5112a30045f6938104de21aa122c64b0386002c2388cd8838708bc66c405f8386092c02f41c38c96302c326941f059229bc05f8a090e5d017e0e18b3703ce17a43258c0b0c66091402f8ba48497070c66c424583862cdc0f385e90c96302c3198cd90f7a194c95a8c010bb65152121cc0b174a507c46c422d981e1494603421d8dfa27020a7c1ed074a2eec0a74207992e002a102ce43083638da0d6cfaf08363eea0cac7a10f2e31820bfc66708a60ffc20181950bb205fa0cac6671022073422983ff0e0e115c0d683ef0b1a06520d6c66708a60ffc27d4195955e297c3728a1709f2531451e888d17a2063a0bfc40d0f5213ea0aed4550bca523a0a1c0e914ed03be33e894880d301a40ca409b883e16ac04d406f8062083c47c87ff08ce3082034c17f00d203bc9b9806f1fd603a4806406981de391c7b481430b7e01bc034804d21363f620a1c0ef1c8e16fc0378237047a4cdc7b8406981de391c9b98ef9035a3da490f80690f7e1f0c3e0880b0f9e20046138ffb02ba15e40a1822d1eed050e07785bf24ba00440378d1905120c1c14184e11ee2087418f82e90c12050c07d415d9c8e05747c641ad81ae3faa0bfc0ef0b7e4974007800d1ed24dcc77c83e51c8e01bc0d682051ff626ac1038237184e1ffc3d784cb09e23fd4a7486070e2e05fc7ec85c91fc20134168420781de01bc307420581de16fc92e800f26e63be41f2806f1a322c4425f8ff51fe2181cadc85d71616020c4fa8fbf0a52061c3ec95291fc106b607785bf24ba00341f281ad1fb217649bf41ad9c8e105c7f540ef81de391a0bfc073184e10b430b89650a5a353a0bec421022103be7c680ef01b63faa077cff901de3be464b8ffb0cf209740378d1902fa08145bc802516cd05f6037820514ed03be7fc80d5012201bc7f580e9084219fc53b406f835a1a447238f8d00de3f2c1038f688137508c002855680df391c7c682431df2035401681ad1ff619bc68d8f69049e26ac73f87ff100e200c07787c50fa2209446382cb0536274c7fa873128de4a24001809b0c76160c3098f7702fa05fc002806d00de0a140338371121a002416d8a8b2931090e7b482431f964dcc0d686908487391c7c6820793263faa0d6cf8d035a08dc723824304ba3dc46708ff8835b06b477c8c97032b06547e541ad835a391c7c680d50e6506b67238f8d00b6014c7fc8f691c5a200c41281ad040b10847f541ad81aa0ea20ccc205151106567f58e471ed2264c7c6414d81ae29ba088c5ad0cee499c3b840e78496173402580311c2e1ffc405821d10021ecc40387c50b5a107c2ff80690bfa0ef43cc8276818b0bc4004408d80a62a7c44c84cb1d6a12f4266826900b6006c2f2899f128502165438a1d0bf629fa029c08d010a014c02d868b003611fc02d84cd01ce0a343448091162233b434581ac811b180c042809100a62c4402d80e719da006c34484f90aca13f42ba808d051a16ec345864308fe11cc49084b9033221fc0578111146a2562046c0850122014c588805b01ce33b4344868b0036250423f40858e1e1a24345805b00360214490847e810b1a2c02d801b08fe014c04684cf09f21a243458053011a133c36986030b76016c00d8565018a154c02d801b0c06014c04686890d161bac26786d30b764aec1038575120205342cc8195051e02144ac824517a6248a122c28f0b3232cc1424085aa5a22cc04284570509081e02d801b0d161a243018053011a05344a08755034e133c2a983630769081615f8bb8829b166426786d30b763d7c0a681a705121d5438e83b4829b16ec147853f029a03163758a0e811b0314046805316221a24345840f0d5624843da40c5818a02340298b110d121a2c11b840f12821aac4908a071112238a062c08d00a61a24345805b00360314102828f0eaa255423f8921202d08162dd808d0c061a24345891b05121aac0d6c921050505363238a610d2e087c25d40c5811a1a24345805b081e1aac49080c514de1074a9940c581b201e2046c05316221a246448ced042e0eec11b805b011a34dc6908c9d083a27a2046c2170092016c4448927094e27bc237808d029a036440d8cc0811b342c18a8df680a7014c00f8017001e081430185bb0d121a2c02d801b24ba11bc23f892b035a081c06e850d018a2794408840b29d60234375828f120209141dc81cf0f060ed4172896926c21af2122c01708162484122420780a61a24007846f0b76497411b858f042e34dc44484a70dae081a2c7c05b00361a2c3448603040a014c00b801f001e24ac0d6847f0b762484007925d09f6091653a8369004506b62dd931b046a)) (q (ReplayFast.packedGroup 6 0xb045d8435b83322c3215ac2cb03320af415a82c1159e58042818918856b2becb00850312a50a060f585948333016c51d828103da016c2a286910c66192c26381988503016c51d85450cde27840d680df0bd20ad428481990f4a0a0215ac05b147615142f482b50a12066215ac1ad0bd2016c33789e101be09cc04186df0ae20ad2178c64b298e09ca15ac79f0a8909ce024864b0f4a2ed4347425382721e8cadb424d80220b740a841ad8ba61f320a1d197049a41ea033c2c514dd00de32f948f04a5000e0d68fbb02863ebc9b98ee71c6a3d640398fbd000639fc7be4003900e1f440398fbd1f6a4bc47b98f59253a00142d980371bd23ecc06b80030bd6200c4638805116e1f143ff888102863ebc0d68fbb0b7e09cc9598067082e078c7d885d915c21a6415a800d24be0fb46e384a7097e3ee40348fb71c9623442428799061657da15ac1ad1f76050c7d794e929d613747db9537090909ce7ac824f1ef906b67da8f591c6a38b42f48ce300e63ef471a8f590cee20043d98d470afe1e520bec17d27fe309a0bfc5b1102a20a20a1ce351eb23df44c98fb481b3104cb1840739f6a01cc06c805b00163e7c15a90ae81b301cc7d782b505e101ce5888fb500923df40d68c971dce050c7dd8e3501b2170c08c80e901ba10f41ad8fb302fe01cc25c87cb10ba10ac2148613188e168c35986b712124c0c11b827286b7012464b80e91efa3b9c71a80d50232188c53784171f6109ce2bd8f58828706b471a814308423ed20a1cf7d192e3b9c71a80d50f363ed433f814281b306b464b8ee71efa3ed406c85c307ca262c71a8a6f143a1084278827285e33df453782c5124e3d620d6c2f1035a1ea402d8f7d1f6a4f9415a81cd14de0b2c06c943b1dcd0bc60d6805b1efa3ed415a80dd14de036416594711dcd0ad615a8fae835b3ebc7be8fb5035a33fc48581c327020ad416541ad9f6a3df417881c305da5344585877b27264ad40d682ca85e33ebc7be8a37056b107471a41a1822e0682135c0bf04f225f212cc279056a0ac4110878103aa2c941c942498bee0d7a10bc35b2a5d07960f591f1242107761d78d4c83b709e41c681d30b8d075613c828e839f2d4c07d41a186ae3e7a073c7791239034e52a8b6e813f1fac7ef404981ce012404f877d039e547a024c0d300920844134878b01a61df415f809f03b61e1c2df82590c0d034e1dd80d3034206dc0ee80e7013e0edc0e781d503ca192c9c3800f1b52132c9f983b483cb068406983bb0b1a06da0eec09f192e0ef20d0c3bb01a6016c3e640e781a6027c1dd81a101ce06dc9ef8adc81cf039c32041a181ce027c3c5877d07b1039e9bc809e81a70bc4931809f8aca085c01c809f0092034ca798d690492348470b88010f66034ca798d69042e027c2f4804918ca328437c830901cd034e06994f3013e17a40248211077609ac0118add036d027e0d08495013e07746b080d319ce0eec1db8ddb1bda36e44308d3f1ab625940bd857083bb034c56e83bb03ba0a62069c0910a69027e24a81a11aaa0eec1db8ddb1aea085c2a780d319a200e403984bb02f6027c3e88807042e21840f2454f9ad60edc2b88b610d5d125624a826f034233b4048828e892b09bc0d080d3051d06862bc81a10a9e0eec676809115ba163c0eec823009208440ee80530929163e676809115ba0eec411858d8f161df4349454f83420bc667c82f125fa362418a8d2085e3359c17e8d2083cb219469041a18af2163c0f28d85051235540698cd1042e34842dc88610072083c40387d10a9e05ec0d08e131ace0edc1da858d05e2002c3a8896083cb085c2c78d210b7221840698cd10072083c08983b7077607946aa8ddb1aea37a46bc41e58b7200e4107880710b24a844938803118e1f443ff888728de07942a7458f81a62b74024821103ba1c3c24a41a180a606822c6c3b7113515e62c6872b1a7e085c707858d0af236040248871100e21643fc8eb31c09163669f8d130b1a383c97e82fd1b3d163669f83151a2515e629a8ce68acb1f4c29ac0d319d907960f2929524363c442a78ca30a6a1e4c66287f1299501ee271807a8aaf176c467453f89c63732294c7a1197d149635d8b9480c708dc0314515899a51fa038c04b00e1018e998806300ca2872286d3b50161139e68280d701b63caa26bc2c514cd12ee1db85711ad5125626b927102a5081624a8a39092a108410244b9805a331a252c3c90ff50fb626583ec892f242c9d38a1e88c7118ca6642a78caa0a9a239c6b1041a16f446b86d488cf02443d84331954202c20e8c1d1039607640838331263a0b9222bc71317de0d8a229d2d126d9082e1058744885b0824340441b80a6205a1b1c7a706c510563d49274881f19246af43b98b2628121d5c3ab0fcd03361dc80cc881b066c3164403846e32aa1f7c04112710f0e28a8b00814707dc05143bd81a6278a1d4c2bf178d08c61cb823084fb082c13e43a3962a332a1b1c713292d0b6e05683b305a30a640e1828e8597139c4f442678c96099a140c6050c960edc1d781f307460a0435242bf8d2a014c3494277892e13d2133c0830d2101fe02081a300fd097e02d80dc8497286c252424584be3572121c2432322105c7524243882a108474f4239a282168c11382e883870a2c074415d817e26f202fc05f048a057202fc64b0016) (q (ReplayFast.packedGroup 6 0x28408b8067011e0992050cb49059228ca047c0670332087c091807f032a2e5c0478a6313e228ca047ce33172e018451b407f80ce06649d68471014219b404780c7043e048c03f80e701f21b2c06d40e783324eb40508b97023a01fc07c40db9c6601a45698fab01de3e8a03fc0670332031c10f93ad0422039c1cb8a13075a0284091808f122e0a1c136807f270217a406d922909e2055a073c199275a028403380c7043e048c10884710cda0e9c74d917901b6284a063c26500cd023e033826500ce066405093ad011e031c10f821108e2049c1cb81a315ca284c36b80e6824f049c15586dd05222b4c66d4127a7761b5c66d412395be0d5c5aa40e78a6e0df2063c66b0c52199423893ad04da049c1568d3d0521023e02480670332087c1108389129e1a8465781230ec24c1c3c0866b0c5205a404788e50a8614748e794e5028e336a050c06703320e2433080a1018e253c350822124e1031e0cc847100ce08dc136826500a64de410f92450dae14dc24e918526ca105427e40a1833211c403380a104da09949bc821f248a06640338265044209b411b86d70a6e12748c69055230a2224a75883c814331d40cc866100ce059405780a1027e4e0c06381d901ce0afa09fc0490332019c5b380230cc202bc05081670442029c1c482ab050e09b430284fb0e5e21fc482813f042610320b2c19908e24eb4033816504da099402984d90422087c149801104f22d4464f82e5142631f44b7878882cb06649d680670046084410f924502ca4e0c0d58917072e284a0b2c19904f2008c033821f248a084423893ad193e251a0abc157186e31345f28c0d08c2108a0abc1f129660d64b258bdc82a7007c1ef40f981f231020a1c3b5024e0a62086c3a507322d243f78bf681f30b2453e40e588da117c53d40a1956220fa03fc2bb29fa1bea033c0a106de019c0cc815315aa02fc98b80e5021a45e403f81c322fa339433e8b8880ff2b5403380a100fe0dbc0cc938119ca03e2086c0e500ce054c0748199017e4c5c56a807f06b602841b78287051a4e049c980f904b6100ca2e85bd0a463d4415e40f995aa2ca2072c06702a650c40cc80bf262e2b5403f835b014209e4a5e82bd28b902860338199072e054c0509431065902860cc80bf262e15c203fc36f00ce06640a980bf03f62b5407293170bea183c529807f22f615c413c80c7142a325c148407f80ce0dbc0a9819903f6294c160860f0bea4ed405f80e515aa0a1c146825b018e469c5c48ac516fe285433d86e9056a4f7a033c05b0142019c03f8c3103320b04a0e805b186617dc22740a180b601fc5238b8716de11ac4d681990cc233ac44a82670ae101fe0cc807f24565154670841480ff06643d492ad014201fc32480f924ba0034086934306da009a086c36704b503e602d80f903310286050805b0332043407cc64900fe019c56a80f9132a4f641b78a1481f34d9499f80f8814301240cc83890cc2016c08686430f521924376864b00fe019c050837107d249740088b0f129a2f2c9ec933f29d904365df8198814301fc02d81990f5219841c484d704f24eec159816503a607340ec88e5014208ac125871912860a441b78a9681430664330805b09ae09e415982110f520b041a780a1152a0b344ec85c9021a4d7443d806706ce17dc8d4814320a2432c2db850481430664160834f00b6198413c82b30422019c3ce82c50bee0284531407f80b606643d486610582291c5b781f102ae2db444a8279171a0acc0b28b850e1201fc1a78b6513b24d74319823b03b60b341b98ac484772e341cb823a80ff01240cc866100b64eec0ec81cd03a609e406382b316de1ea41c4822b04961dfc38c890112861a3c2de85bf05260a4403f8383169d092e1158561067618ba0b2c2b30e3e2c6c95c833b14e5055e0cc86610712055c5c2816504964f541548b8d073a0a02154c0490f52115c38985bd151d0a0612585e900b6291c0f882c1171a2b54640884711c215645c084f12c962e0a125c05b148e06640f887a90cc20e249ae86330c9619243218b8d0dda2a3c385839d04e2144c11581d906820d1411dc23b1141059602d8a4703321ea41608b6502ca4d7432582a9171905961b881f10bd252cc1ce857101062e320abc05b148e2dfc05b855f16de0b040b2815716ca0a04562415780b6291c0cc81f10f520b040ab935d0c66192c2638b8c82af066427f8b7f26ca2dbc02d8a4708c202dc0f88ac515aa01840ab8b831b3a092c43c42bd86b60af429982c6857b0af458b435b941a2e1a163cc61058e2e32160cb8b05820b1454342c19716016c1638c5e857b0b1c5a442b589e22e0a0d6c17b025206c429b81ac836305ec08b8c1f15e506b636b80688333066415e879d06b607b40d682c1036257e452141b1833206b416082b506b6208c15e81b10fc62c7a0d6c2b503320af41ad83610f3a208c0d68a4303762c7c0d8c0ad03ee0ecc2a68099036106ee08b95b7037649bcb0b41ad86b607b40cc82bd0f3a06b41c686e7026e56c20d6c2b50332208c0d682db163d0e360cc87d6835b012415a8199035a037c37983b70a6214ac5d987a70f1a1c4c1c642b5856a06646ab8c60876f066415e877506b50ad60cc82b517660af41ad83612af22c7c1d3832128f90b0662582c1175d0ad60cc8823056a1f8458f438d98a6) (ReplayFast.packedGroup 6 0x22a410f8b2d17ca06b4b10844117c217e45ef40c38186019c0cc8b2f17f22f54aa1821f14ea211c166882d022e19a2068c0ef0166030c05080ab005e016c03f819500ce066406881ed07822cb4421821f14ea20e466788a881a303bc05980c3014202ac068802e81df01fc06340d182be019c0cc95431096210c45587f310721eec9f3826f1152087c5f28bdb06ea13c45f040c380ce06641a289c3132102ce050802f00b601fc0ca806703322ae457d8adb15fe34b410f8af111522bf42af865304de09e4571870b27ce20e441d8843116a550c372834513862bd2050c07f01422ae457f81e702362bf2050c137015600bc02d807f032a066403381ed06a20f044238833016656dc05040b3871209e49de88a90f0208441108327059a0e540b7890f013102ae017806703320e5c059857080ff01fc0cc8067005e034439180c3014315c402d819915722d2459781ed06ae04dc96a82cf108e210c4198839064e0cac108876906f222a203fc19900ce00bc068857100b60284696821f11522a442598ae504de070c3c2807f15722d245a58b2f167e07b496a884b108622ac41c846327622d1c5a28e6706c614f455f957081430664033802f01a22f540558b2c805f036c050802f00ff1c8c061402f81b600bc077807f01420f540ca8b97022e04dc31a40ef81b62e5c06d80a1150a00bc53183d5022e04dc37b402f81b602840338199043e1fb45cb83d5022e56ac0178143076a33dcae0800281b7019c0cc8661057e1ea42378fcf01b61a4431989db18f6131c06340db80ce066433082bf0f5211bc2f489db18f6031c2848c84818f030c5a6402f8332030c39180c7005e019c06d836904f2087cae3937104d1036e06180e703321c8c13c9381005e073c06380ef024e0ac40e680db0e4606540cc829b02460eac5cb40db8186039c3bd8199270248a42bb935901b5049e0cc80672a9200ba091d0d50f724802077c66508ba4b3413f40e78d8a50041648a8681b701a408b8b96818f00bc0cc827900ce552415940c38332036c07380c7075e225406181d50cc202c40178043001617ba063c0e701b6031c0cc8a67059250745fb40e781b62b940638067033203445fc80e715c5036e063806703320f545fd8c6304f203bc33688a901b6087c5f340ef833209e403392930422087c5f382a315fd036e0cc8279068e079c02d93bd115231840ca8aff0f02084496a8117108e20cc19382cd072a056c04c80912c2d03461d780b2818f031c06880ab873e2b9405581e3022e036c5f28c81108e1f940738a63273e2f5a073c79d0375036e08b81e315ca0e7c0af8067046e0664696821f01b6039c53a82cd01de1e7464096171492211c42180d5105a20e418d831706ee1b1ca3740ef95ca317c16487a103762a1a073c117073e039c62f847d1899039e0f1839f03320e243f18c81189630bc42582c9115629fc23188a9152231240e1893309f102ae0f38ae5073e057c033819907122b6c57e821f1902210c41c80db172e22a4548826f04f61e141bb82cd0155036e10f87ed0712198417882730c0a1bb2068c1e7068e034406d82cf073e057c0cc829b01ce03bc54386e723a63204a6c81b50382212c42182110ed61c34439883928aa2a041bb8a7b04de1ee42239293056648a429c83da81b7016c06d40ef82be0e7c07382cf03320a6c06780ef1096210c1d88873107207041bb92bf06f609bc3dc87690ed64e04194821125260acc158853903a60b246298c351cce48a422340ef873e03446408afc81cf0b3c418882f1076210c1bd876307810346167839f02be019c11b81e3022e04dc1a583b101de20c4073883b01a21db41bd40ef86561d94ab940e7859e0e7c0af883510621fcc415883b03123ea418b8a2d06ed036e167839f02be066457d81e7068e4b544238843106620e41bb837b04de1da445482110651031e63181e706e20ed41cf806703321e741ac83c1108e20cc0638be71a5a087c57f81ad022e1f8c0018c4f0ee629d43828d96818f0dc418f82cf1c421e22059c0bf07120962047c02f275a066203fc2c917c500be03f80c7005e0ebc0ca83ad01422e5c16480db2b6d01fe0478a84805f00bc03f80e6805f01240cc802f0f0a019c10f9441115a0cf413c82af20822824664402f80ce066401780c7072e2e5c0cc8123016603bc238866d027e2a145318a6703da049c96a413f81de11c433680b30246031c1cb8b9703d60b240cc8be317ee538c093c2cf108e210c4198839064e5114acd40ef8166039e09180c7072e2e5c050811701ce0b245f18bf7026e057c16780d107621d9cab940e781423f3c09180c7072e2e5c54280db14c6299c47792d48167048c0638397172e066413c83ad27764e041598fcf014202cc108808f150a036c5318a7b25aa157c423884b038e20cc0b0832715020b3458d40c7811e031a06dc067033204dc09c8a63138629fa063cb9706ae2a143d0807f01420e94ab981a110860b8441c828f00ce0664137827914ce057c1bb82cf005e298a047c07f01422e5c1ab83a5011e06841708aa8811f01fc05083a5172e0d5c16481171f9e019c0cc808f04f22fdc132815f043e2f8c09b82cf01a20ec43b383c0811f01fc05083a5172e0d5c164811700ce06649c09441186a2f8c2af813701a22fdc1d7808f05c2245a047cb9700fe))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0e581890d621b6426081e309f617644d44189a4760272085c15b017e14543ae40bf8092072c0e4815b0d6208343a18737038627241c9833314f249cc0d08d4303f613ea024c15b00b61ac410680bf035a1d3c3a1873703860a140c48049066629e40d0810b072649cc6a18bea82170cbc106810b173e02620d6c15b035a14541f841ad85622df43588a3100b606b43d3836f0db209a411d953e85631ac405f815b00b6083405e82b1121e0a441b4923b06de082c38b82688563056c16840bf82ba02fc51842aba522217a142c20d126a03040d6420b803e0b7414241ef86660cec13241bba58e1c1a0adc7470ea60af40ad94d105561d1c3a9815b29a2016c15e86b1041a30a40dd893509f613f47eb83fd19dd06ee36884fc82b70af43a987470ea21cec358813d05620acc1d78da524e60bac55f801f056a0ccc0dd815b005e07bc368820b052507be13381ee856b1d441d78753157e369415982b1027a1c8c14983e3005e0ad45728f7b21d63c7c87b90ef022e23a215ec3af29f90ad65728ab90c023dea159c6b10b8a134436c42b1875e1ac409e9636855f249c81842ada1ca40c417e8f8a855713ec379827e8003000421742a980021f220e3c001038d0a0e00088b084ff1d1c39d80d084d709ac609902284d700fc01d8f7e845f2a6411882f71ea504f6017808307660b64238813d05221a5c1b783691a5a3fdc530413d827a11c41b7808304d104f6238826b027a0da41b782d90766347414c821f179a1d84148942705ad04f6238822f05b20ecc1488911014e02bc041826b05b6006c1b78369247655a41128bcd129600a416b813d0982509a117c2d901061a4439193a704d608bc04182d9132a0c8438889c7115e1cd4124426b88e20ecc13f826b01063fdc14142a381ba2aaa140c9a3205109fe13f81e90b0109fe6d7874084f33e1c8168315227109ce939807884d70dbc2384267996a2e447c041e9834607a212fd1a5209e0bfc8a4425b9206300a12ccc09049733a459b4249898214fa121c4e309f108ee2de909a839f073c4484229806208f41074001805e0002110cf332555086675a88c3174d03860f880e0837315240dc4217954a0afa109c1f1049107fe0148499136907be0f78a9283eb009413241ef83622d020e7c7510232073a0f5ca8d03d601a4004c2fd001107ae17f81fe83cf39e487a841921d90746a7682ca809301240e841e3809211ca0efc0492af5076e02486b483ab01243f441cf809217020dec0490e35009602480248377012444941b58092352a0d6c0490715042602481088357012459d41a1809228a20ccc0491a61063602483ee831301241c7416f80920f0a0b4c049077105960248b0082bf0124560415b80922ce2083c049020d028e02480a282af012458c4155809210d20a9c04913e9051e024874c82870124500413f8092260209bc0491165015e0248056826701242ee4127809225d2091c0490c3d046e0248972821b01244b640f980922492077c0491241039e02488fe81a301243c640c78092077a061c24313f902ce02487a50e262492055c30b00d1023e0f687de80ff097c485406783de078c5a3402f805e019c0cc838900fe1984047808305e1023e0cc8067011e56ac024819900fe019c047821f106e07643f68661045234b41c486030c0a2f0c2d189210f522512047c07f01561ea40fa8199005e1ddc37180670f1e491402d8c9f011e0f0442588ab16a252dc31840ab833201fc33082bf00cd023e62d818d17c101fe055819900ce00bc04793ad18462e5c0f683691a5a087c03f80c31596046c423884b0fca238445580d10cda039c2638509018e19e407c86d70166055467890b881a34e9c1d992292161031e3ce81ed098e142410b8679150a30d462595e909e23162055c0ab033200bc04793ad18462e5c0f6834500fe046c42388e10e02142435f86c90cda03ec07c83b31e6902ae0cc802f011e4eb46118b9703da0d1406380ab007600c403f955b0235031e0cc8067005e023c9d68211016603e42e680c318462e5c0f68345046e0e2414d8369063e01fc10c811b101e211c4228859105a238445c80ef01a20ecc33680e706320b34063810d0dbe34ea086c34318f202bc86940ef868a0e240898caf062e4d5c0a082cd126103460cc802f275a515400186ff01a219b49d3822f245246ba068c199005e023c9d6834501ce0c6416680c718da273ca318342818f148c61540c3801e054a059c199005e4eb46118b9703da01fc3429421023502ae2e6819900ce00bc04782370536385c3ff880b02660862050c5ad069901fe0cc802f275a0e641d3866d0fde04341648a66805f02cc05080ab005e016c03f81950332030c06880ef03c6057c0638be717ca526c5ee870b199a1574372884b1086071ca7088390379031e059802f00b601fc05580a10186034407781e3032a019c0cc821f018e20e442183c1068a22b4968411b86c23202063c02f0332019c10f88a904de034402d807f0156028405980c301de4f9c06340ef832a019c0cc8b49169a2cb45a58b4303da34b41b08c810aba1b9459f94a510850346050802f00ce06640688b2f04d62cb2068c0c3016600bc033819901a2087c454827917f21f8c5f940d1818602cc0508be50fc62f72061c0b3014201fc0178067033203bc06880c304f2) (ReplayFast.packedGroup 6 0x9445b842c391864de41f3800d07ca161c20584e3058600442c58f3b27be1ab417982f7805e44ba179c4211c461c8471f42c39cba108484442a78d5a483415384d3062a3fa2153c3e507ce230c2c3800d2a1e4812027c2c30fba1e6497c82a70c36013c2e883a307f617b4aaf40c586160312178c60d05c7005430342dd808602c464b8aa085b7523c18e42d987ea0992169c5bd07d6025a167c5d9037f06fc00a938a859300bc7bd42c78aae00641754039807200cc01f8e18858b0b140558b02858b39448de8e28823f047408f8ab682ab08dc30740a982aa107405442c181ae16cc98a92b3100e00144f542bfa1a6286215ec01515a9083600a820c85470054348420d8c9608820d0cab9169606845a1802f0bf62cda0d0cb4b06b22d2c59b81a1168e00bc765893d098a016c51941a196961e740d08b2d0de6051459b802f157207b41b083c5108e204c151805b1466018415e8b170bee083413042bd85461ea402d8a33166e2d2c55c802f14d2118459f865f057d0a8e0178b4b15720d843ce81ed078a2cdc5a485f115461a1c51993b5143d083610887fc80cb183c0328e8683432ae459b8b4b06aa06845a4802f0dce17c438188e7109a33720d0cb4b0f3a016c519802f251504de08188c88237005413440f3805e327c3ea405384da005608d81a1046e005402986d7094e2222029c7230342005415e82370cde4a9c4324015823618141518015005e407c7a982f3060a40741609020802b0a8c0d08137002a00bc8168f53096e014c0858c0280a700bc72682631ffe012c10181a10546207c7a9811b041a407407983c7057a16c409b902d096e0f8442887ad00da220402984c1205634043548325090e409c26e84ff086e105427d42c182b63bda15ec2a30236014c106802f05590a8e395811a83fb042c607411b8cde014c0d0811b03fa00bc121ce4d206240cc01988d1252202fa0fec11b026e00bc816411b823608dc0d088651006231c4038859002a19bc0fe888911a2249c452802f094e159c121913283fb04dc0fe802f227107f633782370342219440188c70236553c444411b80a604dc08d802f226d046e11b81a110ca201c42c803f017e07f402981a1026e1814301823700b6006c89f8069154a222425384a909fa48543d4811a83fb08dc0d08137002a014c4fc8888834304dc00a8237034207f4151802f2222408c73e8f230b66060c94480d722190a8e00a8053057907f601781fc841b04dc14b815b083507f60d08015127e07f400a81a1022609ac0299115204604dc11b866f0e46106c58282870c3243020fec113052e112a0d0c1a1002a00bc81141a1826e005402982a3082a07f40d0872b041a0af601791148237041408d420d945608dc33782bd1b1a083c3ff8803110e231c10686971179083633782c1005e0832160d1110aa23cf215ec05b1a7a00bc88b831121f507f600a81fc85470a8c017801500a608dc7bf91151cfa16cc01884fb09fa083c39584dd094e130c3ff9117221e2204a73831121be071487d42a3826e005402982370cde00bc8888f7f222a3c8c61388030e56231c106c8d1222d07f60178f7e82cb00c45174155a3ba475420b8ebe826f00bc0298015136604dc26684bd099e05940fe81550cbe105402e84fa82ab26cc02d82a30f5214ec0aa41fd93061334267805b18d62aac06e81fd18ea14ec24741fd98d61334267807f155503762a380dc82cb180c0298015026e059426684cf094e08dc2918425137e22240858c3a808f02bc02341698a86109c24081fd0a22031a0b2c41529bd04de27e80150f52059436b8053042e15d420a8603046e016c1068169264a10142718137001a1a9c4658a7d02df30b42308c0282d3260c19a416580a6005427e87a9042e105402d813d0a7a0594a8a932513060b8a0b2c01509fa1ea410b8053082a26cc29e8155027a181402d801b057e241c2ba860302ca101409b838502d1059602d898314de300c6008c0d0d924484ad38cd911e9046e0b78165023626742728516856b3e2c142d13f062a40c200ad26126e60b4c4e986ad09b2003c00a80531d8a26cc02d801b0c0a0a143d485610d26196c16f892e850b016c06e820c802b014c762805b003627b42f48415002a096414291cd056a2be462d850918b90ad610682b188d608b2142cc7b0b42530c14294c31662195c47a4285a93a15c4a588361005e11ac0ae42598c3a473411dca331a2a2a0a00ac41500b60054541802f22723e1c1898b6881570c24055420d841a00bc029912920521814301823700b6006c337937307d24de47928f83094e1dc461385830c26185c30c87ff0b46447c861888107c613fc248895f224508360178e8100a644a48148605046e19bc4e589710f2a260c25386170c32447c8618697082a13cc27189c7005e08dc1f489cb12e208344c184a70486448a106d10d12e212bc0f1c72b2255070e6ce8368824f087c05780a700360894479894b024d06869308605263608dc57281c309fa129c0d041c395ca070c93086052636014c20a93d9005e28820e1d0af24c2181498d8237005e32da09fc193033a04fc3ad41ad86d213f40c68a50834300bc4bb415d84b230ea085cbd9205102fe2da8b22809301242de81888093056c05f80490d621c5476f815d05d6007c9fd82908093042c3bc80bf0092)) (q (ReplayFast.packedGroup 6 0x28fa088c7550e9e13f42678306820f40c417f90e481b31524a3040b5816a4ad206ad18d062a412202ac0d5067201542ed81cb03b2041c174858b05c503562ed81bf00aa044411b863f0bb6008406a80d920aa07ac07f8923103254b47598d0d27e2097c25a882681b318fc02a8111004203540a181eb01fe08dc2ed8153103254b4686899701b2464a0a9c63f00aa050c088802101aa08dc2ed85b705fe054ca96914482a707ac06c92611a2d03560a1837d01aa3cb417f8f0282871edc72841118c7e048c0f580ff0221048e2ed81be822307ac241892280ab176c02a8233067218fc8f981eb0222176c02a8233067218fc01784d5004104462ed805504660ce431f8129027a00bc36b80208207064c0ce80c6807b00fc40f403b807a00eca5a40f9a15e2b9c6058c0d180a14a409c86e514d6211c35f888f08f6136a078d33100c62c2456240d78b22162417840a981522e6a05dc0f905e102d65d4860e816300541b7408582062062027c01d26f2001c35683e704320f949d482450022162c2518691201a0d8c02780850d86206c050c46d18bd021653e846d1881013e40d846d18c1007602184d1097e134c265802f009e016c043807f09e250dc9f287a9039202c400e820d016a02142308c37185e02845bf40b580b601fca1b8ae7266206846068c052672148200ec0b518022b9c0d08c0714de301460780b7003902d60428461192902c621c851d001e1e0426c84ec810f013c26584bf000e197c9128459010e074c28e877f03b2001c50c40a18dca084a043c007009e197c22c8c6b010e16442c482f1009e001c635865f093e1a42027c0a1009e33fa050c04f000e01fc05084748133026428e40a18f0a010c003946b1431013e02180e9000e0284a47843d01623f3c278802f01ae02ec53790af181a26dc5738c05174a4c643cc86e518e618dc05a8655108e210c44788e125ae0a0ca62869d009d02ee2368084814300bc05040b189a6132c02180070892198c22a802f013202863e380e5058101f6017854a8087498c05d937300fa09b4050813d0a8204440218c6f27be13c45ba8ac5148e018416240a181764dcc03e854104da4f7c278817080fb544c08880bb008631bc9b99263192e4f7c25f807d01423ccc67f82ba814314648e680f080fb001c9b9804318de02ec0889263192e2d9c2a0807d0b9e1a4467f80a080fb010c09e8f5101622c4c03e8c928223001c9b980bb02222d9c2a0812300b62dac01781e716ed048e08880bb16ce016c9b9854116d6010c637802f160e40a2088c0bb26e615040218c6f03b64ed402d93df09e200bc26f40ef83f628f49ef40bb808631bc0ea80ef017613ea077c00727be12fc0e140bb808640ec0218c6f26e6001c05d8d3d1a1206240e8807881770b740fc801b0086001c93189cf035e24ec4a540a19fca466c186920880e700649934071980e2cdc2968c0e800f01c40038c97022202ec356807301423b6c1288b2a81431ab405d8111000e325c03880730d220a9c67f81db16d501ce348908f1cc62754841903119fe41cc12e81db16f101c62b6800726ea161c9ef84f10816032400b952d0b12544c02192630a1a055c0fc84650aee4b1c1614007817606dc00384cb11864ea40179130800f498c3568007005e09e2003c2b50b86497400680732752498c35680070e961cfc0da814309d213c40a9865f01d233fc68782ba800f0ad42e1925d001a001c03880130222498c35680a10b2603f2050c4091286197c077802f00f101c6585864f081613a40914007856a170c92e800d000e4ea408881b70d5a01c4585840b09e21eaa038c7770b86497402d87a904b2091c017902f1dfe05345b840078d5a498c0c0806900e60bcc15a85c324ba487c08881830512261c07a83cd0142001c0c28e170ffe00bc86280712145061685d913d21ae012c10d40a1930e389c7a78f2b1e363c5c025829d0141060e9ec818304da0a249c089c50011060618a818083070a2417d4181a4c606040178ee283030ad417981810d5a170c92e800724c600bc074814d1f0506060889263005e3e22039d2630d5a06040c282f70d5a498c15a8181030a06cc039831503063ce20c2c1b3030a26840d04185830a3b840c381a0830306cc1828f0d20c23d8c0c081a0860b2ad417bc30f062201a20c2c18503410bce01781b70d5a44cc179802f24c606dc18a8f8485e700bc0db902a856b498c05d86ad005e0ad20c1c183034106de27184bf15d902ee35680bb05e6230c1f2858707ce003420584e31e7606da179c4d301761ab40178aaa836f3f8c83e8315240d05f653f8c0508d631220a6c4210299035e1608c0a8177035c08884cb09a618cc356817d0d220bcc278856d07ea02ec13493b5036e09e2179c0d7022218cc348817d09961ab467f81db16d600bc69242c38ef62042160c4f118962bec2fd8c5e82fb035c08884d30d5a00bc1d0802f01ae044426584d30c661ab433b82c102fa302c21089b0858319dc01781110c661ab439286910443302c2108e8a82fb016c1108a89181e11842358c39113a3172088c5bf0bb20bc206bc6ad27be0f941f388c31e764de42c3800d0816138c16180d705e6044206bcf0b1cba422406b86770f36302a088c2c102fa388c61393ff022105f60be8f4b062a3bc2160cf4905823b52179c2f704ae) (q (ReplayFast.packedGroup 6 0x2cc0b68781239a09dc0fb807f018204240ef40b380ba016c0d0898f0a622d8a02ec10d0ad201fc2918cff00ba02cc12d853102ad02ce389865f289e050c218801b0d9e34440598c2482871e94325875680bb15a40868523028611ac60785330a5e0684601807f003633fc27d816d0cbe214c24591cf0a361dfc3bb843300ba32bc1ff82710402001c28741438ad201fc67f823b021a2a242978a7d028605f434d8a868287197c24591cf0efe1ddc1d4805c821b15a40a1810d0562016c30e41438302016c0ae84690286314a0c0c15d08d6050c540415d980e050e2938156821b15a41168469261503362368061196207040f240b78ee6003410e409b813600bc07080b715f102be05787610336043204dc0e115f2026c0668afa81c32b9c04d80e1005e2bec50e846d006103869da809b15f600bc578845f006101ae0d0812900d503362348ae68137016c50e809b15f22b9c235802f016f2bf45728eca8137033402d8a1d03e200bc57e809b158a2b5431b884b0fb62b9c43480b68137033404d80b7a4562bc204dcafd0f3a1ea402d8a1d03e200bc21e80b70286004402283450c6e210c96b8ae708c2038404880cd00b64d74149826f0135050e573843d019a00bc45780d1a7b2046a066c05b15ce287401780cd15f20af449e40cd802a2b54068805b143a07c40178afd0c6e212c3ed884710262b142f48ae701e203341308acf0422213c02d8015009e2e3a068c05b143a07c40178afd0c6e212c3ed884711c2204c00a8ac50bd21ea457380f110d2098457882110cbe47440d0835f05421b7c3728adb01a24ae457a8a750e262b8c166865915fd033642587db108e204c562805b143a00bc57380f110d2098457882110571026e50e8acf054a2bc2043caef0b4901ae0d882c880c74de44e9801d00d5014e043807e808b1ab4931807c805701fc23a8cfe80271d446974011805e00c42e1801d07c9003e1d48982801b00bc02280410056003c029872b00260a64759800d00c63bcc5138883118a00440c48240802304fc4c688c5155a0f84444885710aa3bfc818902f030a090c81588b7113e231c33b8725079e026c33886750d3e1b3493686130c2a1bd4813828311464fd440e84ff08750036022802f0082004c029872b155a00ac008800d019a08dc131801514122b0c1b4868d063e29d425394e9118a09041f0888912a104fe73e88891c9903361b78052811740cc88b8979124d018e02980131a12050a009c053008a01040098011001e0034005840f00b6018c1b783690162046cab482270116064c0ce80cd245604fa031c04500a6002c3218741081e1cac094802f008a003c00684c3099e057427880b124560fcc20388af091e0f5403194c3076a0f4a0aec4c3068a00bc022801309f6075c0c0865f02ba04442ec805c82bb29b40ae4181805e05ae03f80308287014c0208299068a00bc0228013001e00346578193034e050a029c1b302d6099402080530022003c48682e51586087c0c041b382d609b413285db005e06fc010416b836605ac2a041b382d600bc0228a6d008a00bc3968cb682d70104029802f00220b4c4428ac30041014e02281af02d606bc2dd8053216d06be5688045030f00bc5364185a046393420f902e82870a4c13783ad027a0e5c52d83871bb6166436d851f02862fc45798c3d03da2fa41df4183808200440078ac3121a0b7c3048d2d28bd008601080c505ea40ca0c0c59905bd05ae2dd809681170a3c6d4862502d6188411c83908073098c01281bf06d22b1c02494ba805b00e46c68e55005a3c1a014c9630052022c4084171805e39e2045c08b018d03963e380e5186a11845424157827a06820a9c2fd1c5d048e0179104821f16cc4cd4095805e00c2031c493191900c604a806300d600c4264810e80c7018c04acf8300d62d740ab912a80d700c404a912b098240a40358f8318fe0bf436b815b21c10256140806b80d6018e031803104da09a43958525012901ae0f1902924c2443401884c3224a018c11b8e81096a048c13184f9213a1374271911913060c4460b806b0a0e218a031c15300c640a463f8a9b1f06129c0b892ff2179054e031872b2256054c022910d096a4494087ceb30bc5018e0318f83021e06040228153a81600c2091d0f120521cac583410f80c63e0c930803109861324895810f130604a409e8c18821f221496c406382a6044c0318e81224e446420c8d2b205200c454d84c116e5018e089806321c20bf481440638062043c1248aaa806300c4031912b09a2129c09181819a5625c2091c03100c644ac26a81531f05018e018902900c6134c4d14063a0521afc0188a9b1d0240a488686bf094e02542f181c501d2018c4444031824640a454d8e81205200c40c091271a56385c0c09127024644ac8918e81100e216493188dd2219060609180952246048c8959261221a12bc0c08971046e18f410a4181a256498488684af114e49844b841238246448c3958f83096212b488691250b8a4bfc28a823121fd048e0c088a7024634aa0c0c1810e563e0a0c0c97102e3171481482fd28fe43820abd2ff18fd054e5d19029022631fc17e90e102b60a5a0a1c4a717564cbc255411f90421a8c5e7405f95ca017a05dc11f0c55017e05d805e822316ec17840bb8e921cf408885bb0175044608885472752) (ReplayFast.packedGroup 6 0x164131858905320a4416b821f046e16fc041801307360d4c67a405986de248c023858b2772219a023c5bb0bde0ebc023875903ba07cc30782cb00b20172023c5bb0027176c00985bf05e1004e009806d04c6011c10f909f0b1617bc03dc2e7005e0082023c04727b20fd403682630026546402c83af251e49cc37980131412035ca958d970a96037c0a38175025e136c0958a5680b3098c1fa9519251e01649ec82990522035c16b859f03060c1a036c0130c1d011e01789828027004c2ed8111008d019635680228027004c00580478f4a1a4c32e82f10b7e00bc0df80cb1ea23acc3d2869300b619740df8f5124ea00c44c180dd00f6232c03040138c96004a014c02f1985004e3d286930cba06fc7a889d30045002e005840f010e0dbc00a8a9f0052004c64b93a907d22c440038c75057d00a6005808706de005443e866109fa0da49ab821f0d420adc949401386de002c00980d10016004c0438369027a016c00d836f002a3ad4165816b017211fc0fc91d1286e31d430881b909f230646f991211d16049c2738a708027002c1b780152456021c0098c97051a0a2c05380a900524e0416588991d6a524c275811b008e0be40b389fa80530a2c043800b051a325c014836f002a48ac09e82371132524c27e84a712ae2ba2014c36f001600540098c9714d9004e005865f019a021c02d801b06de005434a83690026003403281a7033a046cae68189044e00a44a19461020a023c1c04065819a002c02d836f0026103c1f480150cbe1a549158087027a006c27e8caf247200bc536895711ea29ba009c36f06d2002c00a922b002601949d4401386d2036c005805b0036004c4a1836f1a5a103c00a922b010e04f40bd823709fa129c60a848d011a020426d812d1dee1f6403680e30596273410282fd05a9038e536843f1a6a329c225408d80160dbc1a28523011a0b2c61d40db80160dbc00a922b09f5004e1b7836900160054915801309f503361b4800b06de089408d4087810e0034005805b0c86103c00d836f002a391437e812506d204143768c79044e250c44c872b0d7902e603f82170061021e00580db0016021c018801d06de005453684a700b608dc4ee80b91a6a053409f40b98016192c1b78237051a21da051c22328a9021e00580a3011e4ea41b78015010e1ea410b8a6d1805028e00593a90c96103c02d801b06de005404784790f5203f410b888311960a542a940878016192c043855500b6096c7ba408f82861b5a02ec02b0061004e2c9822700b9002e207801306de081c16880fb02d20dbc009820700160b449d4828f04d203ec21694c88027002c4c5801301f501ae7a982571f11019627d8007297d0186601800f801e31040518a7d08da1e84017809b00c201940d0806b068a038c0e0808e80d7026c032835700d5019603293a7188a028c53e800f188200bc1ab80cc8147003c620809508be30b49da806581360d5c032400f80b629f400780150146096c230922b1859028e02d8a7d013600bc5348c4280cb00bc61f80b9014637ea007c02f0062019402d8a7d02de05140328179005e197c20a8011001e300a0bcc05b04b505160a2806597922e04017809b00ca300a0a2cc43005e016c3d48a7d187e236c2b18c028187051434880c30e5a004475a40c382f205141b780c316dd05e61b78540828b001c34886490c96226402d8b8f0936492417d93d90bbe0fd402c86a310fa09ec13e8879028a288c1b78ef709ee06bc0a0416b8f5205aa023c11b008e35120b6c16d08223a5a0b6c413083e45820b4c015039d03ce01780f282cb33fc04a415d953a3a1a0abccd309f101ce271807329d5050627e845102d2136a081c1030ee503e607c81a0825706ec0744057803205e402b41199a462d62073c6c9181903260df8ac70bae175413f40b3965609741288e62815302a405984f8815313540568761015203ec08d836e815313540f4819b03460694a098119015a029c0c6876109a602cc020836f01ce032408d87f5015203ce0728030815327a452f818f0d8a02a2059c0f3008213c4a15813d015a066c0c881a30232225c0638043014e069405992350aed03ce05381a3023206b2059c4fd0aee1ddc3bc84f928560da4a05836f02561a3410f80b30902113407940e78322066c07380c70b3605041b440c989f232bc0c680c91275054667f8030829f00cc01f8e4c8287192c5ab40db80b6036a01bc015006d04562d99294821b080c252405d8b2e017206cc1f901b1042601f81648183007c12640b383320542037c41700dd02661eb86ee811f0d5c0a7405d8b0e179a029c05315ce0d5c02e8523021a028c0a1805302122cdc57387130ad600bc02d8c0b0a52212c3f988470fca336408b8115292a3014048848b0131014e08481a1005e017402d846915f6050c051810d0a46014c5f1835113be017402d84690a4604340518143021206840298be315f615ac3f288e1011e016c57d84212abe317a029c4690e26016c059856900fe03040ab8c4b09161bcc36081450a3a2034277935300a60724218840103fe344426d80410b95055e02d846904a62bea0a1c10900ba016c0a184692c09050e125810980ba15a4a32807e816715a453240a380ba016c086856900fe02cc0b6810908ea29940fb805709ea030405183f6821315a4291810d00ba)))) (q (q (ReplayFast.packedGroup 6 0x462003c015012a001c02a805f0bc20072003c015010e008c008803700aa126c043800d2492001c226802b0cbe4e0c026803d00de0f8a01bc087006e0042011c0230093004c04a401d80ba026c0b8835d0e5a2dfc2308048802700749bc40118d2e0044009829280df523c115952d00e5004e04380b10025019681890210e4e40ca009c02f0086008c04385db037e004a01cc1a1005e302c01c8cd90f42156a01ac0e70d92028401a405f808a008a02dc04f14d9015e005805e801b0044006405381520192026c011082900f60088ec4807715cc045402d80162b0a00ac0b1010d003e04a801100e10036058801524c200ac337800d094e133c007805d15aa00b47538ea91d3a0224751400f801a035c00a92610046176c02087612b8239143b980ff00b608ca006c01524c2008c2ed80d709f213f43d48cbb0252341c95482330876047a002c03d021200ea000c02f000a021c002804314da003400080a9008606a45d58c0309b60eb4139400d800200340028043027a1b5c2788a6d180a303c01c95911819001600080b1001a02a402181a900562eac0cb819f00c217a41cb84f102be0d144c180e1181a269c01c400180860004002800f050e02d428083b4800b0dbc007800104d200bc032805300ae02e400280bc801f00bc536800180ca00bc1b78057005600044c18015001a53a4a7584f11196003a000c02f06de0054006800b005628ac131806504d608dc143805300ae024404b8001206240447a990331ffe186404694e909e202ea000c02b0016083c3ff8881124e3dfc88b800129d253ac26e80a28003083c40387c50ffe202c3d7911521823dfc88590991cfa292c30c83c9009a32e495b80f711f201bc09d816302960002002c29b050e4e041b78269018200bc032826b046e0244005800500ea40440bf902711ca2c6c44580b280eb0244143806506de08dc0178927000b10fc1359023218239f47bf9113041e18643ff888704ea001403b80750ede21d40a58149011e0aa2060c065005e09ac1b78237050e014c05c8ef512fe3c3c2cc88cb259a109457b901102fe409a05ec34905f102e611b8053001644548188af70b4e3c3c13440b586de0a1c01780650e4608dc0058189016709ac056844b124e2dec47e40ad855e4452053c36b1df5028e88788cb2a4d0236811800b206216bc8128ad908ee0c04428901d101604342b7869913a102263928088801b00340a8407f801a0cc2039c00d0281013e006804e80e300340724067801a34f200bc01712c5019600682e080bb0034078405b802e304202cc00d0889015e006951480a7003467b4051802e23ca024c00d148d00e60068a6e806b00345434027801a29fa012c00d1501006e4ff82fd0145005e00d800d81d202b401a805b002e3164017809b00ce003402880250d7e0d1462d89890be2009a01ac00d068a025401780531bf5005e074803507f20bb43d381fb001a03bc028802500721ce402e813300924ed4204801700ad012601a82ed001a0144012873925fe012402c405d9d6a009a028c36f0019009e02d8026806b01740fd93b501da02f403884f100a2101c01780e9006a016c021806501f101c600686d703a9009e0138c0a80bb03a4038802700a200bc02e407180a200bc02d8c0b01d20176a898a6c80b350c41c8405180a2003201ac00d025213540ea4027804e01646074027804e00d43f081a11372026c0fd8c0d2c024f6c03080ed0a7623b201ac059181e016402e802f001a0d1404d8c0119ba212c42192d70fc221043f98c070e12026c0f689bb005e00341a28095019e01c40d08c8b117e21b40b081770316110c048803501ea071c03f8135134901769da802680b3009c9da802702020fe4017800d068a025402d849700c20c8c6034047897a01ca009c04719850036009809500ba016c017808d01360d8427e801d094e320c006860f046e0162046c09500b6520a02ec013004f025401790af1812014c61d401383f6023402e802727b603b4104891f2862004c3bc81ef0de6055ca68401383f6023402e80e901da009c10493db123e09b401580ad0182004c1da8cd681030204030408d804e07ec22984890119009e0138265011b4ed402d80d3012900fe01f8725096a0232052c02f1cf5028e0b6915b22ae1064747409780aa302a006c18700b6183c01780e91306029401581f505b20894947800d0a95023e40188c7100e216433b93ed022a4302046c2ab11a5021e008869080ab0a8c008c00b0c92004402a8015012d015602a80c28107002c05a407f887a1fdc03f80eb1749020608e809a80f7082c561406d81663b6a032c043115d003600689c080bb50c496881aa80b349144bb4055801609b2023c54b038a008201dc03b1eb500ae023802b00a3016c307803997fe00e2015c04700b606fc2ea859701ae164c0de82cf17822b1c02d86ad05da00ac27d8fd7053d011e06481bf0baa165c06b8593037a0b3c0288055008e1ea4005869280ab183c0e7829101e6165c2c985bd014632a416d8a61281e0a5a028c1650162011e0df85db00c9004e2ed82f10026098c1b74013808e162c02e8013043e01ea009c07d0026015402c80470b76162c2ed8d9700da2b2419f823500a2040a036ceb300b1017630780470b76162ca0e89b3058e4eaa009c5bb002642ba02cc0470b76) (ReplayFast.packedGroup 5 0x15dc0e6800f00b616ec02c406780560072019c67f006501962a3808080c700dc02d405d80f60a4a008c06300b60044018805d0cee40bc493911280c70074136405b801600fe1368541007300bc0098b6e8047004c02f401d801600440098031003a008c817401d801600440098031003a008e33b805e803b0074011801322263e24187812311f60e84358815b0daa1b5c253814f111200fc11b886e803b002c00880130062017c021867702ba119c79440138062016c0158031002e004c00e4007800e00e201ac0070069017e0038c0a80bb001c5c44059800e142a02ac0071411014e00385f480a3001c62f404d800e312a020c00718a500fe0058abd132a083c3ff880b15ee09a44ee8e7d014e426201ec315004100ce33b8010803b109400e89b0804300840199117206600ec745801d191d00ee003860e8067018c010c031000e152c0058011227a19dc11040178056498401b802f007a005c085802f24c200dc015803d0066005c819801100761c94648902c802f010400b8021099e50aa01dc0111c9a408c1e89010806700f4017803724c200cc00b8037005600bc01e828700660bbc3af926103f900ce01e8287006e00bc00892610056016401d8e4d2046019481380330c2e042c47e403d806e00bc0189261002a3bfc726810b08cd008601180208077008c6614037800e020a00bc02300ce0104550807f027a00dc018803b002e041409080610dae12aa01dc00700e100de0038041027a06540c8819b0136044c06380af02620144132834f013d008e0058053002b004400a86bf06160c440118e1b01263c7c79080851d663c8c79384b5007e222478c823d026e3c52011d2630046005417f830b08b600dc11b89950c7a16a201bc0150616008c22d88f70022309c40188c7100a22dc403885906221afc2d98037115e319c75989370e4a234405f88f12226326c2c185f1197a12ac3664037984e200c46383110d7e249c64d90fb1d6634a494690c1026e0272011d261002a0c4435f80110b6600c40118c27100e1f4442c80370bd60f740bd80b7193500de613880710b239f405287f91d663a12011c00702a90056003872b1d16498c88b803b006210740aa892680233a2400a801100da008c93180ac802300dc87b90310616004201bc007004600dc88a90311d92216c404802b145644fc4328229046e041c850886f09c100de93080148047007488a9263002b3e2c00a913b00560a1200ac015055a48ec7c58e890046306c19b9115159a214440585e9002a428413480a6804740c47c58315055a0acc89f401d883a00c200acf8b21ee0c248184011805644fa006cb591a3e)) (q (ReplayFast.packedGroup 4 0xc02480079fee09b2001c0030022003c003801c8007001c0078003005600a2001c00302e20b2418791750246107c12a4007801e001a006c32f002d001e003800d002300ac0c4400d800e00ac01f4007800e000403e4007801a004402a80d706de002c149837f05ce0bac02e8d2d00324c944ae879109f2001c06c8626801b0094006802f007a26c40358926801b0094008923b02e6009c20f80351112005418a800c806b129c2508a0a804f35040138889001a08fc18a8e2a804f129c2508aa6804b00bc2124011858a02ac2a582c9049e0c5406a89271112004420f8a03107a46a435d8046804700bc117401d805e256a004c3150011000e1818002802f265401c40159eca3db411e8e428027003c1644011a30a1272007c02f0022004c00b801d00c6150400740118062018c0198022801f40bc00a80430021000e1848002800f4e9c0d0800703c2026c00784f115ca00d44238025189a01346028aa3004d00d6017863712520142012c1390fca045c7ef400fa74e04a40d081b100c200bc0078ae5059200d4012806706c5009604d8025008231545518c06806b00bc1914007947a4e9c09487a70aee0194003802b00d2018401a8094800f28f49d381290f4e15dc032853d0a46001c102804f0129001e0d08c0702c2001a007c7a700ae) (q (ReplayFast.packedGroup 3 0xe001902e801b000c811400b80063d4a004c0031c9900167ff8003800a003c0014005800a00e2001c0090056000c12782510021000e004802b0006002c2d4825702a500260018079049e15f2002c00504da00ac00180c50012004a002c00f000a00bc005c00300f200ac47d4005800a003c0018022800b08dc2f48269001600bc2f4800f001a4bfc0028e17100e21642d680010006003c2258099124e099c22880148017003c005823700861ab490f8e171006231c0018009079601e4034867905fe3b9408786c50c750056001801a8023000c0ac400d80061ed44fb89268007000c02280110006012400683648023) (ReplayFast.packedGroup 2 0x1007600bc02980028003003c003802b000e08dc03e8263005e256c000803701ae0154024800b001a0014010807900124a1c025802d121a214400f82e7101600442c24007805e000c00980070d5a29b2009c06300be00cc0184007800e01e2008c29b05bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33801 : (runProg 6 (evenMask 217) (s33801,get4 s33801 0) p33801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7176 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4704 u124 124),(R Z7802 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1809,Z1809⟩,⟨Z2673,Z6670,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R (R Z7275 u82 82) u104 104),(R u65 Z226 65)⟩,⟨(R u86 Z1058 86),(R (R Z4871 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,Z5870,Z2104,Z2104⟩,⟨Z2880,(R (R (R Z6799 u68 68) u88 88) u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),(R Z7516 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1298 26),(R Z5037 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2300,Z6126,Z2300,Z2300⟩,⟨(R Z3095 u44 44),(R Z6904 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z688,Z4242,Z7643,Z688⟩,⟨Z1479,(R (R Z5278 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6390 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z7087 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R (R Z7204 u82 82) u88 88),(R u65 Z29 65)⟩,⟨Z949,(R Z4744 u76 76),Z949,Z949⟩,⟨Z1837,(R Z5780 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2731 113),(R Z6721 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3756,(R Z7318 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1141,(R Z4892 u124 124),Z1141,Z1141⟩,⟨Z2133,(R (R Z5974 u68 68) u88 88),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R (R Z6822 u68 68) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,Z4038,(R Z7545 u88 88),Z492⟩,⟨Z1343,Z5094,Z1343,Z1343⟩,⟨Z2347,(R (R Z6178 u82 82) u88 88),Z2347,Z2347⟩,⟨Z3175,(R Z6948 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z712,Z4456,(R Z7672 u104 104),Z712⟩,⟨(R u26 Z1507 26),(R Z5452 u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),Z6446,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7108,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7224 u82 82),(R u65 Z66 65)⟩,⟨Z975,Z4769,Z975,Z975⟩,⟨Z1980,(R (R Z5799 u38 38) u102 102),Z1980,Z1980⟩,⟨Z2781,(R Z6744 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R Z7401 u88 88),(R u79 Z335 79)⟩,⟨(R u32 Z1191 32),(R Z4924 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2165 108),(R Z6026 u68 68),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u26 Z2972 26),(R (R Z6849 u68 68) u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),Z7567,(R u79 Z555 79)⟩,⟨Z1392,(R (R Z5158 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2380,(R Z6223 u82 82),Z2380,Z2380⟩,⟨Z3213,Z7008,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),(R Z4566 u100 100),(R Z7714 u104 104),(R u15 Z735 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5491,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2572 113),Z6538,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3645,(R Z7244 u82 82),Z159⟩,⟨Z995,Z4812,Z995,Z995⟩,⟨Z2037,(R (R Z5815 u38 38) u102 102),Z2037,Z2037⟩,⟨(R u127 Z2841 127),(R (R Z6761 u68 68) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,Z3860,(R (R Z7494 u88 88) u104 104),Z377⟩,⟨Z1277,(R (R Z4989 u76 76) u124 124),Z1277,Z1277⟩,⟨(R Z2214 u44 44),Z6071,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3019 63),(R Z6884 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4154 u38 38) u102 102),Z7602,(R u15 Z622 15)⟩,⟨(R u32 Z1413 32),Z5219,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3229,(R (R Z7046 u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z758,(R (R Z4610 u38 38) u102 102),Z7756,Z758⟩,⟨(R Z1737 u38 38),(R (R Z5621 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7151,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R (R Z7181 u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4718,(R Z7829 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2695 u124 124),Z6695,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,(R Z7280 u82 82),(R u65 Z237 65)⟩,⟨(R u86 Z1111 86),(R (R Z4875 u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2109,(R Z5887 u82 82),Z2109,Z2109⟩,⟨Z2886,(R (R Z6804 u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3982,(R Z7521 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1302 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2319,Z6138,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R Z4332 u100 100),Z7649,Z692⟩,⟨Z1490,(R (R Z5282 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6398 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z7092 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z960,(R (R Z4749 u76 76) u124 124),Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z5787 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3761,Z7333,Z284⟩,⟨(R Z1155 u31 31),Z4898,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2141,(R Z5991 u68 68),Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R Z6828 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4046,(R (R Z7550 u88 88) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1363 u31 31),(R Z5100 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2354,(R Z6190 u82 82),Z2354,Z2354⟩,⟨Z3196,(R Z6956 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z717,(R (R Z4478 u38 38) u102 102),Z7686,Z717⟩,⟨(R u32 Z1516 32),(R Z5470 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2543 49),Z6458,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z7115,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7228 u82 82),Z88⟩,⟨Z979,Z4781,Z979,Z979⟩,⟨Z2002,(R (R Z5803 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u86 Z2792 86),(R (R Z6748 u68 68) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3816,Z7422,(R u79 Z344 79)⟩,⟨(R u32 Z1202 32),(R (R Z4935 u76 76) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2172,Z6031,Z2172,Z2172⟩,⟨(R u26 Z2981 26),(R Z6862 u68 68),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z567,(R Z4110 u76 76),Z7574,Z567⟩,⟨(R u26 Z1396 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2387,(R Z6231 u82 82),Z2387,Z2387⟩,⟨Z3217,Z7024,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R Z4580 u100 100),Z7729,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5503,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3365,Z7134,Z3365,Z3365⟩⟩⟩,⟨⟨⟨Z164,Z3661,(R (R Z7250 u82 82) u104 104),Z164⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4843,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2047,Z5824,Z2047,Z2047⟩,⟨(R u127 Z2850 127),(R Z6767 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3866,(R Z7501 u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R (R Z5014 u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2223 108),Z6091,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),Z6891,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4168,(R Z7615 u104 104),(R u79 Z646 79)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R Z5245 u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2454,(R Z6354 u88 88),Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z7052 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4618 u38 38) u102 102),Z7766,(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5649,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2647,Z6598,Z2647,Z2647⟩,⟨Z3439,(R Z7156 u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7188 u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z917,Z4728,Z7839,Z917⟩,⟨Z1821,(R Z5761 u100 100),Z1821,Z1821⟩,⟨(R (R Z2699 u100 100) u124 124),Z6707,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z247,Z3722,(R Z7291 u82 82),Z247⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4884,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2115,Z5951,Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6809 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R Z4012 u100 100),(R Z7527 u88 88),Z455⟩,⟨(R u26 Z1306 26),(R Z5053 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2330,Z6155,Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z6915 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4348,Z7657,Z702⟩,⟨Z1496,(R Z5296 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6410,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7096,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R (R Z7213 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z966,(R Z4758 u100 100),Z966,Z966⟩,⟨Z1911,(R (R Z5791 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2750,(R Z6735 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u102 102),Z3765,(R Z7346 u104 104),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z4902,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R Z5999 u68 68),Z2145,Z2145⟩,⟨(R u113 Z2947 113),(R Z6836 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,(R Z4064 u76 76),(R Z7555 u88 88),Z512⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨Z2361,(R Z6199 u82 82),Z2361,Z2361⟩,⟨Z3200,Z6971,Z3200,Z3200⟩⟩,⟨⟨Z721,Z4502,Z7693,Z721⟩,⟨Z1536,(R (R Z5476 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6491,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7235 u82 82),(R u65 Z126 65)⟩,⟨Z983,(R Z4803 u100 100),Z983,Z983⟩,⟨Z2022,(R (R Z5807 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2806,(R (R Z6752 u68 68) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z356,Z3828,Z7449,Z356⟩,⟨(R u26 Z1239 26),(R Z4958 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2176 108),(R Z6046 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3008,(R (R Z6868 u68 68) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R Z587 u44 44),(R Z4120 u76 76),Z7584,(R Z587 u44 44)⟩,⟨(R u32 Z1400 32),Z5175,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2398 u102 102),Z6290,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3221,Z7036,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4593 u38 38) u102 102),(R Z7734 u104 104),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6562,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3680,(R Z7257 u82 82),(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),(R Z4860 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2051 u38 38),Z5844,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2860,(R Z6776 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z406,Z3875,(R (R Z7505 u88 88) u104 104),Z406⟩,⟨(R u26 Z1290 26),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2269 108),(R Z6102 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3062 127),Z6895,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4182 u124 124),Z7631,(R u79 Z657 79)⟩,⟨Z1447,(R Z5269 u100 100),Z1447,Z1447⟩,⟨(R Z2479 u44 44),(R Z6363 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3242 63),Z7067,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4640,(R Z7776 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,(R (R Z5673 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2664,Z6623,Z2664,Z2664⟩,⟨Z3455,Z7162,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7198 u82 82),(R u65 Z25 65)⟩,⟨Z939,(R Z4739 u76 76),Z7851,Z939⟩,⟨Z1828,(R Z5773 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3737,(R Z7310 u88 88),(R Z269 u38 38)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4888,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2122,(R Z5959 u68 68),Z2122,Z2122⟩,⟨Z2912,(R Z6817 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z472,Z4024,(R (R Z7532 u88 88) u104 104),Z472⟩,⟨(R u26 Z1310 26),Z5069,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z6932 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,Z4368,Z7666,Z706⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5434 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2534 113),(R Z6422 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7104,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7217 u82 82),(R u1 Z42 1)⟩,⟨Z971,Z4764,Z971,Z971⟩,⟨(R Z1920 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6739 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3787,Z7376,(R u15 Z320 15)⟩,⟨Z1181,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨Z2155,(R Z6018 u68 68),Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R Z6842 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4084 u76 76) u100 100),(R Z7563 u88 88),(R u15 Z519 15)⟩,⟨Z1381,(R Z5150 u100 100),Z1381,Z1381⟩,⟨(R Z2370 u38 38),(R Z6211 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3209,Z6991,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4554 u38 38) u100 100) u102 102),Z7701,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5480 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6522,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7239 u82 82),(R u65 Z130 65)⟩,⟨Z987,Z4807,Z987,Z987⟩,⟨(R Z2028 u104 104),(R (R Z5811 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z369,Z3832,Z7488,Z369⟩,⟨Z1254,(R (R Z4981 u76 76) u100 100),Z1254,Z1254⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6880 u68 68),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4132,(R Z7590 u104 104),(R Z591 u44 44)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5190 u124 124),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6298,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R Z7042 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4602 u38 38) u102 102),Z7747,(R u79 Z751 79)⟩,⟨(R Z1733 u38 38),(R (R Z5615 u100 100) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6574 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7144,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3691,(R Z7268 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1051 86),(R (R Z4866 u100 100) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2055,Z5856,Z2055,Z2055⟩,⟨Z2872,(R (R Z6794 u68 68) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R Z7511 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1294 26),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z6114 u88 88),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3086,Z6900,Z3086,Z3086⟩⟩,⟨⟨Z669,Z4196,(R Z7636 u104 104),Z669⟩,⟨(R Z1469 u31 31),(R Z5274 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2509 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z7082 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4688 u124 124),Z7784,(R u79 Z788 79)⟩,⟨Z1787,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1787,Z1787⟩,⟨Z2668,Z6659,Z2668,Z2668⟩,⟨Z3463,Z7171,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7177 u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4710,(R Z7820 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1810,Z1810⟩,⟨Z2680,Z6671,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R (R Z7276 u82 82) u104 104),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z4872 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2105,(R Z5875 u68 68),Z2105,Z2105⟩,⟨Z2881,(R (R Z6800 u68 68) u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),(R Z7518 u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1299 26),(R (R Z5040 u76 76) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2312,Z6130,Z2312,Z2312⟩,⟨(R Z3096 u44 44),(R Z6905 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z689,Z4244,(R Z7645 u104 104),Z689⟩,⟨Z1480,(R (R Z5279 u38 38) u102 102),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6391 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R (R Z7205 u82 82) u88 88),(R u65 Z30 65)⟩,⟨Z950,(R Z4745 u76 76),Z950,Z950⟩,⟨(R Z1843 u44 44),(R Z5783 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2732 113),(R Z6725 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z3758,(R Z7319 u88 88),Z275⟩,⟨Z1142,Z4893,Z1142,Z1142⟩,⟨Z2134,(R Z5978 u68 68),Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R Z6825 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z503,Z4040,(R (R Z7546 u88 88) u104 104),Z503⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨Z2348,(R (R Z6179 u82 82) u88 88),Z2348,Z2348⟩,⟨Z3177,(R Z6949 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z714,Z4458,Z7677,Z714⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6450,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7111 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7225 u82 82),(R u65 Z68 65)⟩,⟨Z976,Z4771,Z976,Z976⟩,⟨Z1981,(R (R (R Z5800 u38 38) u102 102) u124 124),Z1981,Z1981⟩,⟨(R u86 Z2783 86),(R Z6745 u68 68),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R (R Z7404 u88 88) u104 104),(R u79 Z340 79)⟩,⟨Z1192,(R (R Z4927 u76 76) u100 100),Z1192,Z1192⟩,⟨(R u108 Z2166 108),(R Z6027 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R Z6850 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),Z7568,(R u79 Z556 79)⟩,⟨Z1393,(R (R Z5159 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2381,(R Z6226 u82 82),Z2381,Z2381⟩,⟨Z3214,Z7015,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),(R Z4572 u100 100),(R Z7715 u104 104),(R u15 Z737 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5495,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2573 113),Z6539,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R Z7130 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R Z7245 u82 82),Z160⟩,⟨Z1005,(R (R Z4829 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2038,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2038,Z2038⟩,⟨(R u127 Z2846 127),(R (R Z6762 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z378,Z3861,(R Z7498 u88 88),Z378⟩,⟨Z1280,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1280,Z1280⟩,⟨(R u108 Z2217 108),Z6079,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3023 63),(R Z6887 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4156 u38 38) u102 102),Z7604,(R u15 Z630 15)⟩,⟨Z1414,(R Z5237 u100 100),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6339,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7049 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4612 u38 38) u102 102),Z7758,(R u15 Z759 15)⟩,⟨Z1758,(R (R Z5622 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2635 113),Z6590,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R Z7152 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7185 u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4720,(R Z7831 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2696 u100 100),Z6699,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,(R Z7287 u82 82),(R u65 Z238 65)⟩,⟨(R u86 Z1112 86),(R Z4881 u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2110,Z5915,Z2110,Z2110⟩,⟨Z2896,(R (R Z6805 u68 68) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R Z7522 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1303 26),(R Z5050 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2326,(R Z6142 u104 104),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z6911 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R Z4334 u38 38) u102 102),Z7650,Z694⟩,⟨Z1492,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6399 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z7093 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z7209 u82 82) u88 88),Z35⟩,⟨Z961,(R Z4750 u76 76),Z961,Z961⟩,⟨(R Z1894 u38 38),(R (R Z5788 u100 100) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6732 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3762,Z7334,(R u86 Z285 86)⟩,⟨Z1167,(R Z4899 u124 124),Z1167,Z1167⟩,⟨Z2142,(R Z5994 u68 68),Z2142,Z2142⟩,⟨(R u113 Z2940 113),(R Z6829 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4048,(R (R Z7551 u88 88) u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),Z5101,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2355,(R Z6194 u82 82),Z2355,Z2355⟩,⟨Z3197,(R Z6958 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z718,(R (R Z4480 u38 38) u102 102),Z7687,Z718⟩,⟨(R u26 Z1519 26),(R (R Z5473 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),(R Z6466 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7116,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7229 u82 82),(R u1 Z91 1)⟩,⟨Z980,(R Z4782 u124 124),Z980,Z980⟩,⟨Z2015,(R (R Z5804 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u86 Z2794 86),(R (R Z6749 u68 68) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,Z7431,(R u79 Z346 79)⟩,⟨(R Z1205 u22 22),(R Z4954 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2173 108),Z6032,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u26 Z2984 26),(R (R Z6863 u68 68) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z576,(R Z4112 u76 76),Z7577,Z576⟩,⟨(R u26 Z1397 26),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2390,Z6242,Z2390,Z2390⟩,⟨Z3218,Z7026,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4582 u100 100) u124 124),Z7730,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5504 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z7136,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z165,Z3663,(R Z7254 u82 82),Z165⟩,⟨(R (R Z1021 u68 68) u88 88),Z4845,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2048,Z5828,Z2048,Z2048⟩,⟨(R u127 Z2852 127),(R Z6769 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3868,(R Z7502 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R (R Z5016 u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2224 108),Z6095,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),Z6892,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R Z7617 u104 104),(R u79 Z647 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5248 u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2468,(R Z6358 u88 88),Z2468,Z2468⟩,⟨(R u63 Z3238 63),Z7057,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4620 u38 38) u102 102),Z7767,(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),(R Z5650 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2653,Z6599,Z2653,Z2653⟩,⟨Z3451,(R Z7157 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7190 u82 82),(R u65 Z22 65)⟩,⟨Z922,(R Z4732 u124 124),Z7841,Z922⟩,⟨Z1822,(R Z5769 u100 100),Z1822,Z1822⟩,⟨Z2700,Z6710,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3724,(R Z7292 u82 82),Z249⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4885,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2116,(R Z5954 u68 68),Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6811 u68 68) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R (R Z4014 u38 38) u102 102),(R Z7528 u88 88),Z459⟩,⟨(R u26 Z1307 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2331,Z6158,Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R Z6916 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z703,Z4356,Z7659,Z703⟩,⟨Z1497,Z5303,Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6411,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7097,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7214 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z967,(R (R Z4759 u38 38) u102 102),Z967,Z967⟩,⟨Z1912,(R (R Z5792 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2753,(R Z6736 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3769,Z7352,Z300⟩,⟨(R Z1177 u88 88),(R Z4903 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,(R (R Z6002 u68 68) u104 104),Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z6838 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4072 u76 76),(R Z7556 u88 88),(R u15 Z513 15)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨Z2364,(R Z6202 u82 82),Z2364,Z2364⟩,⟨Z3201,(R Z6975 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z722,(R Z4506 u124 124),Z7694,Z722⟩,⟨(R u86 Z1546 86),(R (R Z5477 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2548 49),Z6494,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7236 u82 82),(R u65 Z127 65)⟩,⟨Z984,(R (R Z4804 u38 38) u102 102),Z984,Z984⟩,⟨(R Z2024 u104 104),(R (R Z5808 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6753 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z359,Z3829,Z7460,Z359⟩,⟨(R u26 Z1241 26),(R Z4962 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2177 108),(R Z6047 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3012 u124 124),(R Z6870 u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4124,Z7585,(R Z588 u44 44)⟩,⟨(R u32 Z1401 32),Z5178,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2399 u102 102),Z6291,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3222,(R (R Z7039 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4594 u38 38) u102 102),Z7738,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2619,Z6563,Z2619,Z2619⟩,⟨Z3380,Z7141,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3686,(R (R Z7258 u82 82) u104 104),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z4861 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2052 u38 38),(R Z5845 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2865,(R Z6778 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z7508 u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1291 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z6103 u82 82),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u127 Z3063 127),Z6897,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4184 u124 124),Z7632,(R u79 Z658 79)⟩,⟨Z1464,(R Z5270 u100 100),Z1464,Z1464⟩,⟨(R u108 Z2492 108),(R Z6367 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3244 63),Z7071,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4648,(R Z7779 u104 104),(R u15 Z767 15)⟩,⟨Z1774,(R (R Z5674 u38 38) u102 102),Z1774,Z1774⟩,⟨Z2665,Z6626,Z2665,Z2665⟩,⟨Z3456,Z7167,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7199 u82 82),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4741 u76 76) u100 100),Z7852,Z940⟩,⟨Z1830,(R Z5774 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2718 49),(R (R Z6717 u68 68) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3739,(R Z7311 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨Z2125,(R Z5960 u68 68),Z2125,Z2125⟩,⟨(R u49 Z2914 49),(R Z6818 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u26 Z473 26),Z4026,(R Z7536 u88 88),(R u26 Z473 26)⟩,⟨(R u26 Z1311 26),Z5090,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2343,Z6167,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6945,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R Z4432 u100 100),(R Z7669 u104 104),Z708⟩,⟨(R u32 Z1503 32),Z5440,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2535 113),Z6426,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z7105,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7218 u82 82),(R u1 Z43 1)⟩,⟨Z972,Z4765,Z972,Z972⟩,⟨(R Z1922 u102 102),(R (R Z5796 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6740 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3791,Z7396,(R u79 Z328 79)⟩,⟨(R u32 Z1187 32),(R Z4916 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2156,(R Z6019 u68 68),Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R Z6844 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7564 u88 88),(R u15 Z531 15)⟩,⟨Z1382,(R Z5153 u100 100),Z1382,Z1382⟩,⟨Z2375,(R Z6218 u82 82),Z2375,Z2375⟩,⟨Z3210,Z6995,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4555 u38 38) u100 100) u102 102),Z7702,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5484,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6531,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3641,(R Z7240 u82 82),(R Z139 u68 68)⟩,⟨Z988,Z4809,Z988,Z988⟩,⟨Z2029,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z372,Z3847,(R Z7489 u88 88),Z372⟩,⟨Z1261,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1261,Z1261⟩,⟨Z2187,Z6063,Z2187,Z2187⟩,⟨(R Z3016 u90 90),(R Z6881 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z618,Z4142,Z7594,Z618⟩,⟨(R u26 Z1410 26),Z5191,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6302,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R Z7043 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4604 u38 38) u102 102),(R Z7751 u104 104),(R u79 Z752 79)⟩,⟨(R Z1734 u38 38),(R (R Z5618 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2624 113),Z6578,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z7145 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z218,Z3692,(R Z7269 u82 82),Z218⟩,⟨(R u86 Z1052 86),(R (R Z4868 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨Z2874,(R (R Z6795 u68 68) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R Z7512 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1295 26),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6115 u88 88),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3092 u44 44),(R Z6901 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z671,Z4208,Z7640,Z671⟩,⟨(R Z1470 u31 31),(R (R Z5275 u100 100) u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2510 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z7083 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4692,Z7786,(R u79 Z793 79)⟩,⟨Z1788,(R (R Z5679 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2669,Z6662,Z2669,Z2669⟩,⟨Z3464,Z7172,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7178 u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4712,(R Z7821 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2686,Z6690,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z232 65),Z3701,(R (R Z7277 u82 82) u104 104),(R u65 Z232 65)⟩,⟨Z1075,(R (R Z4873 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2107,Z5879,Z2107,Z2107⟩,⟨Z2883,(R (R Z6802 u68 68) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R Z7519 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1300 26),(R Z5042 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2315,Z6131,Z2315,Z2315⟩,⟨(R Z3097 u44 44),(R Z6906 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z690,Z4252,Z7646,Z690⟩,⟨Z1481,(R (R Z5280 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R Z6394 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z7089 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7206 u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z951,(R Z4747 u76 76),Z951,Z951⟩,⟨Z1871,(R Z5785 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6727 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3759,Z7321,(R u86 Z276 86)⟩,⟨(R Z1153 u31 31),Z4894,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2135,(R Z5982 u68 68),Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R Z6826 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4042 u124 124),(R (R Z7548 u88 88) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1356,Z5098,Z1356,Z1356⟩,⟨Z2351,(R Z6182 u82 82),Z2351,Z2351⟩,⟨Z3194,(R (R Z6952 u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z715,Z4468,Z7684,Z715⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2541,Z6454,Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z7112,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7226 u82 82),(R u65 Z70 65)⟩,⟨Z977,(R Z4774 u100 100),Z977,Z977⟩,⟨Z1989,(R (R Z5801 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u86 Z2788 86),(R Z6746 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R Z7410 u88 88),(R u79 Z341 79)⟩,⟨(R u32 Z1199 32),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2167,(R Z6028 u68 68),Z2167,Z2167⟩,⟨(R u26 Z2978 26),(R Z6853 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4104 u76 76),Z7569,(R u79 Z557 79)⟩,⟨Z1394,(R (R Z5160 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2384,(R Z6227 u82 82),Z2384,Z2384⟩,⟨Z3215,(R Z7018 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z739 15),(R Z4574 u100 100),(R Z7716 u104 104),(R u15 Z739 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5496,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2575 113),(R Z6542 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,Z3651,(R Z7247 u82 82),Z161⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4835,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2039,Z5818,Z2039,Z2039⟩,⟨(R u127 Z2847 127),(R (R Z6763 u68 68) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3863,(R Z7499 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1282 u90 90),(R Z4998 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2218 108),Z6087,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3024 63),Z6888,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4160,Z7611,(R u15 Z634 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5238 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7050 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4614 u38 38) u102 102) u124 124),Z7764,(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z7154 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7186 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4724 u124 124),(R Z7832 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z1817,Z1817⟩,⟨(R (R Z2697 u100 100) u124 124),Z6703,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R Z7289 u82 82),(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),Z4882,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2112,Z5931,Z2112,Z2112⟩,⟨(R Z2906 u104 104),(R Z6806 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R (R Z7524 u88 88) u104 104),(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),(R Z5051 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2327,Z6146,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6913 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R (R Z4336 u38 38) u102 102),Z7651,Z695⟩,⟨Z1494,(R (R Z5284 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6402,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R Z7094 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R (R Z7211 u82 82) u88 88),(R u1 Z36 1)⟩,⟨Z964,Z4753,Z964,Z964⟩,⟨(R Z1896 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6733 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3763,(R Z7336 u104 104),(R u86 Z287 86)⟩,⟨Z1168,Z4900,Z1168,Z1168⟩,⟨Z2143,(R Z5995 u68 68),Z2143,Z2143⟩,⟨(R u113 Z2943 113),(R Z6830 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4050 u76 76),(R Z7553 u88 88),(R Z510 u90 90)⟩,⟨(R Z1366 u31 31),(R (R Z5118 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2358,(R Z6195 u82 82),Z2358,Z2358⟩,⟨Z3198,Z6959,Z3198,Z3198⟩⟩,⟨⟨Z719,Z4498,Z7688,Z719⟩,⟨(R u86 Z1534 86),(R (R Z5474 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2545 49),Z6482,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z7117,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R Z7231 u82 82) u104 104),(R u1 Z92 1)⟩,⟨Z981,Z4783,Z981,Z981⟩,⟨Z2016,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2016,Z2016⟩,⟨(R u86 Z2797 86),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z349,Z3823,(R Z7437 u104 104),Z349⟩,⟨Z1235,(R (R Z4956 u76 76) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2174 108),(R Z6034 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2986,(R (R Z6865 u68 68) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z579,(R (R Z4114 u76 76) u124 124),Z7578,Z579⟩,⟨(R u26 Z1398 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2393,Z6246,Z2393,Z2393⟩,⟨Z3219,Z7033,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4590 u38 38) u102 102),Z7731,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,Z7137,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3665,(R Z7255 u82 82),Z194⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4848,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2049,(R Z5833 u124 124),Z2049,Z2049⟩,⟨Z2855,(R Z6770 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3873,(R Z7503 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1287,(R (R Z5018 u76 76) u100 100),Z1287,Z1287⟩,⟨Z2229,Z6098,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6893,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4178,Z7627,(R u79 Z648 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5249 u38 38) u102 102),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R Z2477 u44 44),(R Z6359 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z7065,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4636,Z7768,(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1763 u102 102),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2658,Z6618,Z2658,Z2658⟩,⟨Z3452,Z7159,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7191 u82 82),(R u65 Z23 65)⟩,⟨Z927,(R Z4733 u76 76),Z7842,Z927⟩,⟨Z1824,(R Z5771 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2705 49),Z6711,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z258,Z3733,(R Z7308 u88 88),Z258⟩,⟨(R (R u86 Z1126 86) u88 88),Z4886,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2119,(R Z5955 u68 68),Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6814 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4016 u38 38) u102 102),(R Z7529 u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z5063 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2338,Z6159,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6918 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,Z4360,(R Z7660 u104 104),Z704⟩,⟨Z1499,Z5307,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6414,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7098,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R Z7215 u82 82),(R u1 Z40 1)⟩,⟨Z969,Z4760,Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z5793 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2755,(R Z6737 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7358,(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z4906 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,(R Z6007 u68 68),Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R Z6839 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4076 u76 76),(R Z7561 u88 88),(R u15 Z517 15)⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2367,(R Z6203 u82 82),Z2367,Z2367⟩,⟨Z3203,Z6981,Z3203,Z3203⟩⟩,⟨⟨Z723,Z4512,Z7696,Z723⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5478 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6495,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z7121 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7237 u82 82),(R u65 Z128 65)⟩,⟨Z985,Z4805,Z985,Z985⟩,⟨(R Z2025 u104 104),(R (R (R Z5809 u38 38) u102 102) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6754 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z365,Z3830,(R Z7473 u104 104),Z365⟩,⟨(R u26 Z1242 26),(R Z4963 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2178 108),Z6050,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6871 u68 68),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z589 u44 44),Z4129,Z7587,(R Z589 u44 44)⟩,⟨Z1404,Z5187,Z1404,Z1404⟩,⟨(R Z2400 u102 102),(R Z6294 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3223,(R Z7040 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4596 u38 38) u102 102),Z7740,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5589 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z7142,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3689,(R Z7261 u82 82),(R u1 Z206 1)⟩,⟨(R Z1046 u22 22),(R Z4862 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2053 u38 38),Z5851,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2870,(R Z6792 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7509 u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1292 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6106,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3073,Z6898,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7633,(R u79 Z659 79)⟩,⟨Z1465,(R Z5271 u100 100),Z1465,Z1465⟩,⟨(R u108 Z2493 108),(R Z6370 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7079,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4668 u124 124),(R Z7781 u104 104),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1785,(R (R Z5676 u38 38) u102 102),Z1785,Z1785⟩,⟨Z2666,(R Z6638 u104 104),Z2666,Z2666⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7202 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z941,(R (R (R Z4742 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z1831,(R Z5776 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R Z6719 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3745,(R (R Z7313 u88 88) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1130,Z4890,Z1130,Z1130⟩,⟨Z2128,(R (R Z5962 u68 68) u82 82),Z2128,Z2128⟩,⟨(R u49 Z2917 49),(R Z6819 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4028,(R Z7538 u88 88),(R u26 Z475 26)⟩,⟨(R u26 Z1314 26),(R Z5092 u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2344,(R Z6170 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6946 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,(R (R Z4434 u38 38) u102 102),(R Z7670 u104 104),Z709⟩,⟨(R u32 Z1504 32),(R Z5441 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2536 113),Z6434,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7106,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R (R Z7220 u82 82) u104 104),(R u1 Z44 1)⟩,⟨Z973,(R Z4766 u124 124),Z973,Z973⟩,⟨Z1977,(R (R Z5797 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6741 u68 68) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7397,(R u79 Z331 79)⟩,⟨Z1189,(R Z4917 u76 76),Z1189,Z1189⟩,⟨(R u108 Z2163 108),(R Z6022 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,(R Z6845 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7565 u88 88),(R u79 Z550 79)⟩,⟨Z1389,(R Z5154 u100 100),Z1389,Z1389⟩,⟨Z2377,(R Z6219 u82 82),Z2377,Z2377⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4556 u38 38) u100 100) u102 102),Z7704,(R u15 Z732 15)⟩,⟨(R u32 Z1624 32),(R Z5486 u124 124),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2569 113),Z6534,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z147,Z3642,(R (R Z7241 u82 82) u104 104),Z147⟩,⟨Z989,Z4810,Z989,Z989⟩,⟨Z2035,(R (R Z5813 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u127 Z2837 127),(R (R Z6758 u68 68) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z374,Z3854,(R Z7490 u88 88),Z374⟩,⟨Z1273,(R Z4986 u76 76),Z1273,Z1273⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6882 u68 68),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4144,Z7596,(R u15 Z619 15)⟩,⟨(R u32 Z1411 32),(R Z5212 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6310,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R Z7044 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4606 u38 38) u102 102),(R Z7753 u104 104),(R u79 Z754 79)⟩,⟨(R Z1735 u38 38),(R (R Z5619 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z7146,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3694,(R (R Z7272 u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),(R (R Z4869 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2084,(R Z5864 u124 124),Z2084,Z2084⟩,⟨Z2875,(R (R Z6796 u68 68) u88 88),Z2875,Z2875⟩⟩,⟨⟨Z429,Z3886,(R Z7514 u88 88),Z429⟩,⟨(R u26 Z1296 26),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6118,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3093,(R Z6902 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z680,(R Z4214 u100 100),Z7641,Z680⟩,⟨(R Z1471 u31 31),(R Z5276 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2511 49),(R Z6379 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7084 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4696,Z7793,(R (R Z810 u76 76) u96 96)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2670,Z6663,Z2670,Z2670⟩,⟨Z3465,(R Z7173 u82 82),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7179 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u124 124),(R Z7822 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6691,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7279 u82 82),(R u65 Z233 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,Z5883,Z2108,Z2108⟩,⟨Z2884,(R (R Z6803 u68 68) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R Z7520 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1301 26),(R Z5047 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z691,Z4320,Z7648,Z691⟩,⟨Z1482,(R (R Z5281 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z6395 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7091 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R (R Z7207 u82 82) u88 88),(R u65 Z32 65)⟩,⟨Z952,(R Z4748 u76 76),Z952,Z952⟩,⟨(R Z1892 u38 38),(R (R Z5786 u100 100) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6730 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3760,Z7331,(R u86 Z281 86)⟩,⟨(R Z1154 u31 31),Z4897,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2136,(R Z5990 u68 68),Z2136,Z2136⟩,⟨(R u49 Z2930 49),(R Z6827 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4044 u124 124),(R (R Z7549 u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R Z1362 u31 31),Z5099,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2352,(R Z6186 u82 82),Z2352,Z2352⟩,⟨Z3195,(R Z6955 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z716,(R Z4476 u100 100),Z7685,Z716⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5469 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2542 49),Z6455,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z7114,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3616,(R Z7227 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z978,(R (R Z4775 u38 38) u102 102),Z978,Z978⟩,⟨Z2001,(R (R Z5802 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2790,(R Z6747 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7412,(R u79 Z343 79)⟩,⟨(R u32 Z1200 32),(R Z4930 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2169,Z6030,Z2169,Z2169⟩,⟨(R u26 Z2980 26),(R Z6855 u68 68),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4108 u76 76),(R Z7571 u104 104),(R Z562 u76 76)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5161 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2386,(R Z6230 u82 82),Z2386,Z2386⟩,⟨Z3216,(R Z7021 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4576 u100 100),(R Z7717 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5499,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z6546,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,Z7133,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3652,(R Z7248 u82 82),Z162⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4840 u38 38) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2040,Z5819,Z2040,Z2040⟩,⟨(R u127 Z2849 127),(R (R Z6765 u68 68) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3864,(R Z7500 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2219 108),Z6090,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4164,(R Z7614 u104 104),(R u79 Z645 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5243,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7051 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z4616 u38 38) u102 102) u124 124),Z7765,(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5624 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2645,Z6595,Z2645,Z2645⟩,⟨Z3437,(R Z7155 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7187 u82 82),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),Z4726,Z7837,(R Z887 u22 22)⟩,⟨Z1819,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1819,Z1819⟩,⟨(R (R Z2698 u100 100) u124 124),Z6706,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z244,Z3719,(R Z7290 u82 82),Z244⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4883,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2113,Z5943,Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R Z6808 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4004,(R Z7525 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),(R (R Z5052 u76 76) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2329,Z6147,Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z6914 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4340,(R Z7653 u104 104),Z697⟩,⟨Z1495,Z5289,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6406,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7095,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R Z7212 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z965,Z4756,Z965,Z965⟩,⟨Z1897,(R (R Z5790 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3764,Z7340,(R u86 Z290 86)⟩,⟨Z1171,(R Z4901 u124 124),Z1171,Z1171⟩,⟨Z2144,(R Z5998 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2946 113),(R (R Z6832 u68 68) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4052 u76 76),(R Z7554 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5129 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2360,(R Z6198 u82 82),Z2360,Z2360⟩,⟨Z3199,Z6970,Z3199,Z3199⟩⟩,⟨⟨Z720,Z4500,(R Z7690 u104 104),Z720⟩,⟨(R u86 Z1535 86),(R (R Z5475 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2546 49),Z6490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7118,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z7234 u82 82),(R u1 Z104 1)⟩,⟨Z982,Z4800,Z982,Z982⟩,⟨Z2019,(R (R Z5806 u38 38) u102 102),Z2019,Z2019⟩,⟨(R Z2800 u102 102),(R (R Z6751 u68 68) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z353,Z3826,Z7443,Z353⟩,⟨(R u26 Z1236 26),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2175 108),(R Z6035 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2997,(R (R Z6866 u68 68) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z586,(R (R Z4116 u76 76) u124 124),(R Z7581 u104 104),Z586⟩,⟨(R u32 Z1399 32),Z5171,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2396 u102 102),Z6255,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3220,Z7035,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4592 u38 38) u102 102),Z7732,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z6559,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R Z7138 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3668,(R Z7256 u82 82),(R u1 Z195 1)⟩,⟨Z1023,(R (R (R Z4859 u38 38) u100 100) u102 102),Z1023,Z1023⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨Z2859,(R (R Z6772 u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3874,(R Z7504 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u26 Z1289 26),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2241,Z6099,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6894 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4180,Z7629,(R u79 Z656 79)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2478,(R Z6362 u88 88),Z2478,Z2478⟩,⟨(R u63 Z3241 63),Z7066,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4638,Z7775,(R u15 Z765 15)⟩,⟨Z1765,(R Z5671 u100 100),Z1765,Z1765⟩,⟨Z2661,Z6619,Z2661,Z2661⟩,⟨Z3454,Z7160,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7193 u82 82),(R u65 Z24 65)⟩,⟨Z938,(R Z4736 u76 76),Z7850,Z938⟩,⟨Z1825,(R (R Z5772 u100 100) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2706 49),(R Z6713 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3735,(R Z7309 u88 88),(R Z268 u22 22)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4887 u124 124),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2121,(R Z5958 u68 68),Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6815 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z471 26),Z4020,(R Z7530 u88 88),(R u26 Z471 26)⟩,⟨(R u26 Z1309 26),(R (R Z5064 u38 38) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2340,Z6163,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6931,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,(R Z4364 u124 124),Z7664,Z705⟩,⟨Z1500,(R Z5308 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6418,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7100 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7216 u82 82),(R u1 Z41 1)⟩,⟨Z970,Z4761,Z970,Z970⟩,⟨(R Z1919 u102 102),(R (R (R Z5794 u38 38) u102 102) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u22 22),(R Z6738 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7369,(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z4911 u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,(R Z6015 u68 68),Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R (R Z6841 u68 68) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4082 u76 76) u100 100),(R Z7562 u88 88),(R u15 Z518 15)⟩,⟨Z1376,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1376,Z1376⟩,⟨(R Z2369 u38 38),(R (R Z6206 u82 82) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3208,(R Z6985 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z7698 u104 104),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6503,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7238 u82 82),(R u65 Z129 65)⟩,⟨Z986,Z4806,Z986,Z986⟩,⟨(R Z2027 u104 104),(R (R Z5810 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2821 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z366,Z3831,Z7487,Z366⟩,⟨Z1251,(R (R Z4964 u76 76) u124 124),Z1251,Z1251⟩,⟨Z2181,Z6054,Z2181,Z2181⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6873 u68 68),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4131,Z7588,(R Z590 u44 44)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5189,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2401,(R Z6295 u88 88),Z2401,Z2401⟩,⟨Z3224,(R Z7041 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4600 u38 38) u102 102),Z7744,(R u79 Z750 79)⟩,⟨Z1712,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,Z7143,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3690,(R Z7264 u82 82),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),(R Z4865 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2054 u38 38),(R Z5855 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2871,(R (R Z6793 u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R Z7510 u88 88),(R u1 Z421 1)⟩,⟨(R u26 Z1293 26),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6110,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3082,Z6899,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),Z4194,Z7634,(R u79 Z660 79)⟩,⟨(R Z1468 u31 31),(R Z5273 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2504 u104 104),(R Z6371 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4680,Z7783,(R u79 Z786 79)⟩,⟨Z1786,(R (R Z5677 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2667,(R Z6650 u104 104),Z2667,Z2667⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z7203 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z948,(R Z4743 u76 76),Z948,Z948⟩,⟨Z1834,(R Z5779 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z6720 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3746,(R Z7317 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1132,Z4891,Z1132,Z1132⟩,⟨Z2130,(R (R Z5963 u68 68) u82 82),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z6820 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z478 26),Z4036,(R (R Z7539 u88 88) u104 104),(R u26 Z478 26)⟩,⟨Z1341,(R (R Z5093 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2345,(R Z6174 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6947 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,(R (R Z4436 u38 38) u102 102),(R Z7671 u104 104),Z711⟩,⟨(R u26 Z1506 26),Z5451,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),Z6438,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z7107,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7223 u82 82),(R u1 Z45 1)⟩,⟨Z974,Z4767,Z974,Z974⟩,⟨Z1978,(R (R Z5798 u38 38) u102 102),Z1978,Z1978⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6742 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7400 u88 88),(R u79 Z334 79)⟩,⟨(R u32 Z1190 32),(R Z4920 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2164 108),(R Z6023 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2965,(R Z6847 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z4092 u76 76),(R Z7566 u88 88),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5157 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2378,(R Z6222 u82 82),Z2378,Z2378⟩,⟨Z3212,Z7000,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4560 u100 100),(R Z7705 u104 104),(R u15 Z734 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5490,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2570 113),Z6535,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z7127,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R Z7242 u82 82),Z158⟩,⟨Z990,(R Z4811 u124 124),Z990,Z990⟩,⟨Z2036,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2036,Z2036⟩,⟨(R u127 Z2840 127),(R (R Z6760 u68 68) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z3858,(R Z7491 u88 88),Z375⟩,⟨Z1274,(R Z4988 u76 76),Z1274,Z1274⟩,⟨(R Z2212 u44 44),Z6067,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R Z6883 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4152 u100 100),Z7601,(R u15 Z621 15)⟩,⟨(R u32 Z1412 32),(R (R Z5213 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6311,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R Z7045 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4608 u38 38) u102 102),Z7755,(R u79 Z757 79)⟩,⟨Z1736,(R (R Z5620 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2633 113),Z6586,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3408,Z7150,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3696,(R (R Z7274 u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1057 86),(R (R Z4870 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2090,(R Z5869 u124 124),Z2090,Z2090⟩,⟨Z2878,(R (R Z6797 u68 68) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z3963,(R (R Z7515 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u26 Z1297 26),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨(R Z3094 u44 44),(R (R Z6903 u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z686,(R (R Z4218 u38 38) u102 102),Z7642,Z686⟩,⟨Z1478,(R (R Z5277 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z6387 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z811,Z4698,Z7795,Z811⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨Z2671,Z6667,Z2671,Z2671⟩,⟨Z3488,(R (R Z7174 u82 82) u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33801 ok33801)
