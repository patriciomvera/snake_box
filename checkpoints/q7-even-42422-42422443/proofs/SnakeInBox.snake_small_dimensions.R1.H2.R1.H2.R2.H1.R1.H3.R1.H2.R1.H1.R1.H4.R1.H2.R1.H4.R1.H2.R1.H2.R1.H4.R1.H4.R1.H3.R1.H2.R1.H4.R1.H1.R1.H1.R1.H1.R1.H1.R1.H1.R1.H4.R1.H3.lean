import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 891820485607211076) (lf 57349)) (node (lf 10805813401) (lf 1135017067730141212) (lf 10805813401) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 107758515421204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 6789149493632830849036) (lf 7852679219) (lf 7852679219))) (node (node (lf 110511187435657) (lf 1135002774548742190) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 900818893197967406) (lf 16040452263) (lf 16040452263)) (node (lf 1720516) (lf 1004418177570586674) (lf 1720516) (lf 1720516)) (node (lf 1056891) (lf 846770192460890132) (lf 1056891) (lf 1056891))) (node (node (lf 720655664502898824) (lf 8264825971336519286800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 981894682412531770) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890863261) (lf 115455096930384) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408159) (lf 828753598149492774) (lf 3408159) (lf 3408159))) (node (node (lf 14698127515) (lf 900819991233216536) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 8265123247394833252438) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 7305676339897124077576) (lf 16040927463) (lf 16040927463)) (node (lf 3342673) (lf 828760193340211250) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 109962102702096) (lf 945866979670638666) (lf 1335435)) (node (lf 56628540153895) (lf 963869282075574312) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 12818743316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 6936777489418304241676) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 112162266153012) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553853078) (lf 105015977574460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023647) (lf 101162854842388) (lf 2023647) (lf 2023647))) (node (node (lf 83417800140907063963435012) (lf 900818891184701456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648939) (lf 117661435084864) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 122610311200856) (lf 1843297) (lf 1843297)) (node (lf 3440943) (lf 891803991053746214) (lf 3440943) (lf 3440943))) (node (node (lf 85837127663781805736230924) (lf 1080973871933161496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 74773166751752) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 8117396129536604045320) (lf 16175145189) (lf 16175145189)) (node (lf 3359067) (lf 7305757431078695960632) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 89620666974236) (lf 7785513048) (lf 13221601413)) (node (lf 7046766601) (lf 113254932676648) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929432590) (lf 122606687453222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181769912) (lf 8560136003903971360780) (lf 17181769912) (lf 17181769912))) (node (node (lf 918813498284261508) (lf 138549404860480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 981896881033134132) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 107758515585092) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105569) (lf 5906235412) (lf 2105569) (lf 2105569))) (node (node (lf 14429642887) (lf 963882480107700240) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 963883583377424462) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 14966227052) (lf 942187) (lf 942187)) (node (lf 3375425) (lf 801734197529428010) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 1008892084880736284) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1004403881369075724) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 882780299124572168) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539297) (lf 101160975990840) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 13423108136) (lf 13356032135) (lf 13356032135)) (node (lf 499755) (lf 123158993305640) (lf 499755) (lf 499755)) (node (lf 1728595) (lf 122606955724842) (lf 1728595) (lf 1728595)) (node (lf 68727329366109) (lf 76973599293452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222791) (lf 1008919579315667022) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 112162400370742) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567305453124927516) (lf 108858899685446) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3375377) (lf 7453250308979743342630) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462601) (lf 981868287690604568) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 981897982155374670) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 74774575480840) (lf 7315726437) (lf 7315726437)) (node (lf 3260743) (lf 882798990822244394) (lf 3260743) (lf 3260743))) (node (node (lf 1564823) (lf 7600896313666168111132) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 1044912086343999500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 8560280116893024223240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375473) (lf 8560199080687033729084) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 1044942872669454404) (lf 155659)) (node (lf 15100813465) (lf 1008918477186793500) (lf 15100813465) (lf 15100813465)) (node (lf 129206509478091) (lf 122609103093780) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315731) (lf 6789167508031340363788) (lf 16846315731) (lf 16846315731))) (node (node (lf 900803497552822404) (lf 109963243708468) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174669969) (lf 1080973873409556526) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 122607492759602) (lf 48934106587207) (lf 48934106587207)) (node (lf 974959) (lf 93466273333268) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 918820095554453520) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 1008918479200059450) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 12818677840) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 846767994779959334) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 918836588765986840) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 122608700391487) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 8560054936911655288840) (lf 16040911047) (lf 16040911047)) (node (lf 3277139) (lf 8117414167024857743410) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 89620398538776) (lf 990902976481296458) (lf 1089541)) (node (lf 100617059360903) (lf 1135006070465789992) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793800333) (lf 1004400584578973734) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 6936804511016068513804) (lf 2023607) (lf 2023607))) (node (node (lf 13624500363) (lf 927843788759089210) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 1008905279020466228) (lf 102816619585683) (lf 102816619585683)) (node (lf 189121973370904) (lf 1004423675799896124) (lf 189121973370904) (lf 189121973370904)) (node (lf 9445859000902036996286) (lf 103359462211604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182836931263069331460) (lf 9297969740255699828752) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393259) (lf 138552156323904) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280529) (lf 14966161496) (lf 70925010280529) (lf 70925010280529)) (node (lf 3309875) (lf 91265371340838) (lf 3309875) (lf 3309875))) (node (node (lf 103914654638221) (lf 981896879154085912) (lf 103914654638221) (lf 103914654638221)) (node (lf 178125514752004) (lf 105012488142856) (lf 178125514752004) (lf 178125514752004)) (node (lf 1925227) (lf 7231970428395444469768) (lf 1925227) (lf 1925227)) (node (lf 3195229) (lf 8117414170323392626744) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1543577607) (lf 837759151358033948) (lf 1543577607) (lf 1543577607)) (node (lf 3959808043) (lf 131948912050216) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 860290894329774122) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255135803) (lf 882782500026875916) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 119860190535770) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7896134304032744914996) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 107764958199876) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 115456506216468) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 702645107438092312) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124085) (lf 1135020369217814606) (lf 4094124085) (lf 4094124085)) (node (lf 1990885) (lf 6789032397843495747592) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 7231952432688632627242) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 6862999529118679597084) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 1004410478438940684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 891787498379329544) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 101162855039032) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79790579942186610048679940) (lf 119857706909736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315218445) (lf 981897974504865832) (lf 7315218445) (lf 7315218445)) (node (lf 12470512453668770955282) (lf 93465736896554) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 114852675792889672658419772) (lf 76973599457292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187857) (lf 1008926174237950042) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 963880283634581558) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 111057050402890) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178773) (lf 8560054953404329705510) (lf 3178773) (lf 3178773))) (node (node (lf 101165808427158) (lf 900815593186639896) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916399665309) (lf 981902380201885782) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852630117) (lf 7231871349203642138632) (lf 7852630117) (lf 7852630117)) (node (lf 3195211) (lf 891806192492920874) (lf 3195211) (lf 3195211))) (node (node (lf 8191210140627507527822) (lf 109961632284700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 105012756643852) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323242088) (lf 765688905285664780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506545) (lf 1044938474622943292) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 990899677409542212) (lf 1138821)) (node (lf 1466531) (lf 109962840096808) (lf 1466531) (lf 1466531)) (node (lf 129206375243915) (lf 122609640030228) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727329415221) (lf 7453250294686092181516) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 981883685752750132) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 819754092523339828) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215052822) (lf 1004411580903374904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105583) (lf 97862440861716) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 109960826781712) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 13691846720) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 14966227024) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 846767996659007526) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069845) (lf 1008889885857677336) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601568) (lf 860280996443275272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 7231925392399170682888) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 882803391284674610) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 837759151089598488) (lf 127550328864848) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1080963973643681832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 1004411579695415334) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577781943) (lf 828739304498331660) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 1135009371618508858) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 927851486481334324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 122608163913788) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 103361341259796) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 112163608985616) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1135030259721961536) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668572) (lf 120953527591004) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326265) (lf 990883183661350950) (lf 3326265) (lf 3326265))) (node (node (lf 846764701413228684) (lf 8265123213309972791320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13758963909) (lf 122604674252808) (lf 13758963909) (lf 13758963909)) (node (lf 16040943819) (lf 7748479262460251439112) (lf 16040943819) (lf 16040943819)) (node (lf 3342685) (lf 882806687403638840) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9597689991) (lf 981874339434151964) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 117661166649384) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 891817740988891178) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980598971) (lf 945832893065330700) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723143) (lf 113263389204558) (lf 5301723143) (lf 5301723143)) (node (lf 7852171285) (lf 8265105214304626065460) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029609626) (lf 122608700784708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 120954064437268) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 918820096091324440) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 1135024767264325718) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 8559919828922833928200) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 7231970447087142141994) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 7896017197248293535772) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 76972189941772) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 74772696924168) (lf 16175194343) (lf 16175194343)) (node (lf 3228009) (lf 101162855104568) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061028098951421958) (lf 138549404860456) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1351139265865924620) (lf 1080981565829988392) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16309248211) (lf 1004403883919212594) (lf 16309248211) (lf 16309248211)) (node (lf 139105067049149) (lf 846767993437601812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10035389081661512728584) (lf 1080987066810892384) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 109963645550650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 122609103208522) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 801731998506172454) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 900818891721572376) (lf 1269787) (lf 1269787)) (node (lf 103916332548252) (lf 1008926176989413466) (lf 103916332548252) (lf 103916332548252)) (node (lf 958565) (lf 747672310840082440) (lf 958565) (lf 958565)) (node (lf 3359055) (lf 1044928579018293290) (lf 3359055) (lf 3359055))) (node (node (lf 4362346525) (lf 1080949679992602652) (lf 4362346525) (lf 4362346525)) (node (lf 110514207752328) (lf 105014769303572) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132188991568) (lf 891789696731086860) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3228021) (lf 1044938474623008828) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 89619861667856) (lf 108858899562566) (lf 1138823)) (node (lf 1368103) (lf 98960341893160) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 127550328922132) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1675403390463279156) (lf 8117333081340843999244) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9597722763) (lf 100066497396790) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 900822192135553076) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 122607895248952) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056431) (lf 882806686598234132) (lf 2056431) (lf 2056431))) (node (node (lf 945853788618670227) (lf 981863889644093456) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717040857240) (lf 123158724870208) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843423) (lf 122609640243282) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 882796791798988838) (lf 3391789) (lf 3391789))) (node (node (lf 85837127537679366701088780) (lf 927851484602286104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 882780300131205128) (lf 614467) (lf 614467)) (node (lf 1621353597059760168) (lf 6936804508817045258248) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3227993) (lf 97864320155698) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 112160387129368) (lf 120954064437328) (lf 4630683653)) (node (lf 7046766631) (lf 1008908577555300392) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 1004423674323501094) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181884648) (lf 846753701128798220) (lf 17181884648) (lf 17181884648))) (node (node (lf 112709673787525) (lf 117658683621440) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825639475) (lf 1080973873812209716) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825607806998102042) (lf 107758515519556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105597) (lf 107759924707348) (lf 2105597) (lf 2105597))) (node (node (lf 14429659287) (lf 1008916277358231568) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 119860459274330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 127550597431391) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473723) (lf 8560280133385698639910) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651873420) (lf 109961632088092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13758931077) (lf 860280996711710732) (lf 13758931077) (lf 13758931077)) (node (lf 15772246187) (lf 846751503984590856) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 891813887195267128) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 95668450738216) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 138551887888424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271053890756686) (lf 105014769614890) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846250171) (lf 76973062357004) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 131955086876784) (lf 11745239183) (lf 11745239183)) (node (lf 12617973941) (lf 8855446060660679245876) (lf 12617973941) (lf 12617973941)) (node (lf 53332555816989) (lf 108858027212870) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227913) (lf 6789167522324991524902) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210772) (lf 83567179005976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311925) (lf 1080987069293920352) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 846751500763037704) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 846770194340085802) (lf 3342661) (lf 3342661))) (node (node (lf 1269903) (lf 918834390011133980) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 105012756414476) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 74774575972360) (lf 16040943791) (lf 16040943791)) (node (lf 3195245) (lf 8560172059089269456956) (lf 3195245) (lf 3195245)))) (node (node (node (lf 110511187370119) (lf 109962841055278) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452199) (lf 1135026961187029032) (lf 11745452199) (lf 11745452199)) (node (lf 14832787653) (lf 1004410480989077554) (lf 14832787653) (lf 14832787653)) (node (lf 1153060609606779068) (lf 91266713174036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88520417976457) (lf 684626310882066448) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 1080966172667019322) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 111057922941002) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 828753596270444582) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 8264952076524132401176) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429913244) (lf 1135030265090900064) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892455) (lf 6567806576947399835656) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 93465736839210) (lf 3211601) (lf 3211601))) (node (node (lf 6509830169) (lf 963880281889751068) (lf 6509830169) (lf 6509830169)) (node (lf 127556839309448) (lf 122607894986772) (lf 127556839309448) (lf 127556839309448)) (node (lf 1990771) (lf 1044912086343385100) (lf 1990771) (lf 1990771)) (node (lf 3252619) (lf 990895279363031100) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 909834884116725828) (lf 155653)) (node (lf 10805813393) (lf 927853683893977116) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 122608700391444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 747674509326467084) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 819754099167117364) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452239) (lf 112163609231406) (lf 16040452239) (lf 16040452239)) (node (lf 14765670596) (lf 122607492595762) (lf 14765670596) (lf 14765670596)) (node (lf 1056879) (lf 93463857414164) (lf 1056879) (lf 1056879))) (node (node (lf 1204243) (lf 702640709391581200) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1008916280176803898) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 122609640030288) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490079) (lf 828753598686363686) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 918834389742698520) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 9298239994716249522262) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 7453250292487068925960) (lf 16577798375) (lf 16577798375)) (node (lf 3162451) (lf 828760193877082162) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597579) (lf 112161125957648) (lf 990902974870650954) (lf 1597579)) (node (lf 10847144907794660253702) (lf 981883680853491752) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793849541) (lf 7785406484) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 801717704855011340) (lf 2023667) (lf 2023667))) (node (node (lf 13624270987) (lf 102265520652346) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 927840484519837748) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348761) (lf 103360469008444) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023615) (lf 882808885621522452) (lf 2023615) (lf 2023615))) (node (node (lf 10182836931263069331474) (lf 918833289694183440) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103916399648923) (lf 119860458373184) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 127550328922200) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457327) (lf 891803992932794406) (lf 3457327) (lf 3457327))) (node (node (lf 103914386186381) (lf 1135017067461705752) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 122604674023432) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 8560117987306438590472) (lf 15638241481) (lf 15638241481)) (node (lf 3391835) (lf 7453331383668640809016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 107761535877253) (lf 783715955829489692) (lf 120954064568412) (lf 107761535877253)) (node (lf 57728185999369) (lf 117653516058664) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 122606687518758) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 846753703007846412) (lf 2056315) (lf 2056315))) (node (node (lf 918820095555379338) (lf 13691846819) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094107701) (lf 1008918478797406260) (lf 4094107701) (lf 4094107701)) (node (lf 138003407855819) (lf 122608700555332) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 127550328799252) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 981896878617214992) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 981897981886939214) (lf 4362575931) (lf 4362575931)) (node (lf 13060808272824844976194) (lf 630578715964833800) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408193) (lf 8117369126630537445418) (lf 3408193) (lf 3408193))) (node (node (lf 221207) (lf 1080949679992406044) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 860290892316508172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 882780299661443080) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 990893079265935416) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 13691543592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 352269) (lf 131955086458920) (lf 352269) (lf 352269)) (node (lf 12470512453668972421186) (lf 1004423674591936554) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329366077) (lf 990868891083964428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706439) (lf 1135020366734786638) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1008906378532094006) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861148) (lf 122608834936902) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3457297) (lf 765703201487142950) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349897) (lf 1008889885857480728) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389107765) (lf 1008919579919646798) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 6272640657369000624136) (lf 7852597349) (lf 7852597349)) (node (lf 3293511) (lf 882798992701292586) (lf 3293511) (lf 3293511))) (node (node (lf 1826967) (lf 8264979100320919928860) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 105012756578316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 990866692060708872) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 909830486070214716) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 107759387934788) (lf 548883)) (node (lf 15100813457) (lf 1080976071224852508) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 6375997460) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315699) (lf 6936741460621285212172) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803498022609030) (lf 927840490224205876) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1425552) (lf 1135017068938100782) (lf 1425552) (lf 1425552)) (node (lf 65426915254343) (lf 105015306780722) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138689183988937637950) (lf 846774590507466772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570207763) (lf 8264843985735028801552) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 1080976073238118458) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053652125) (lf 7248535632) (lf 139103053652125) (lf 139103053652125)) (node (lf 3260709) (lf 846767995316830246) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 8264979098121896673304) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 107764958093380) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 765686710691774472) (lf 16040911015) (lf 16040911015)) (node (lf 3342675) (lf 846774593728774194) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 810737553325326360) (lf 111058459918410) (lf 872488965)) (node (lf 819750800901554310) (lf 100059853537320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 1004403883113906214) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880279) (lf 7231952416195958210572) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 981886984287633466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1080962874132135988) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549291054346977304) (lf 1044938474622804028) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105473) (lf 103359999082516) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 900822189719633936) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 1008919572671742016) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537184) (lf 7785406552) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326259) (lf 1044926379995037734) (lf 3326259) (lf 3326259))) (node (node (lf 121506840682637) (lf 1008918476918358040) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 74774039224328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 7305757404690416893960) (lf 7315742795) (lf 7315742795)) (node (lf 3244381) (lf 8560136028093227171896) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617319431) (lf 89620667170844) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 138546787123240) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998050958) (lf 882810541734133802) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 891789697402585100) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 123158725419104) (lf 3154255887) (lf 3154255887)) (node (lf 4094074901) (lf 8265069185507607035956) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956933029675210) (lf 107759388057668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 7248478228) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233365) (lf 6641530511643681980440) (lf 48930482233365) (lf 48930482233365)) (node (lf 33539064504349) (lf 981902379933450326) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 6936606350433440595976) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 828755795293700138) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 810733699129049116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 1004411577950584844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 891787500258377736) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 990893079266000952) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9739988966106397196292) (lf 123156241842216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 499725) (lf 1008919572671741992) (lf 499725) (lf 499725)) (node (lf 14698602707) (lf 122606955888682) (lf 14698602707) (lf 14698602707)) (node (lf 114852675792889672121417788) (lf 765703198936973332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361882121) (lf 1008926176385433690) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 1008916279908368438) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977949) (lf 122609103142986) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195157) (lf 765703203366191142) (lf 3195157) (lf 3195157))) (node (node (lf 101165338640520) (lf 918829991696121880) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100906021045) (lf 1008923977966157910) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693637) (lf 7305658325498614562824) (lf 7315693637) (lf 7315693637)) (node (lf 3244363) (lf 909820590465564714) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 112160655540252) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 76973599350796) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577312605488510992464) (lf 801717702841499660) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539313) (lf 103361341423676) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 100066497421366) (lf 107759925035076) (lf 1204357)) (node (lf 434217) (lf 112161863352360) (lf 434217) (lf 434217)) (node (lf 129207314800843) (lf 14965997588) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329300533) (lf 765688907835981836) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5033287691) (lf 1008905283517022260) (lf 5033287691) (lf 5033287691)) (node (lf 16107552912) (lf 7896026217641687826484) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038389123694614) (lf 122607895183416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105567) (lf 97863783038996) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 112159850037264) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 113263120072768) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 115455096979538) (lf 778331) (lf 778331)) (node (lf 3326247) (lf 846767997195878438) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521685) (lf 1080947480969347096) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705568800) (lf 1004400582565707784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 801715505831755784) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 891810590539431986) (lf 3539287) (lf 3539287)))) (node (node (node (lf 106501) (lf 89620398735384) (lf 7248478288) (lf 106501)) (node (lf 8486322024707295297670) (lf 1135007169977434152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 122606687223846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 828739305035202572) (lf 16577650871) (lf 16577650871))) (node (node (lf 112709673787531) (lf 13423108160) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 963880283500363828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398212635) (lf 1004411581708681284) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969249) (lf 103361878130708) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893331) (lf 927851484065415184) (lf 10268893331) (lf 10268893331)) (node (lf 138001260044443) (lf 1135039055815114816) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709958095008) (lf 122610311331932) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359035) (lf 1044926379995103270) (lf 3359035) (lf 3359035))) (node (node (lf 990879889489084556) (lf 8855446045267516456984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369576645) (lf 105012755857420) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 846751502642413576) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 882806687940509752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 1008895937198424092) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 119860189937704) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750412305) (lf 1004411579963850794) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315739) (lf 76971720179724) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 117661435715670) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 8855401024664405458996) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956382669815962) (lf 1004413780866187334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 127551134302228) (lf 3350935) (lf 3350935))) (node (node (lf 48932092911641) (lf 8264843990133075312664) (lf 48932092911641) (lf 48932092911641)) (node (lf 68723570860061) (lf 1008926176720978010) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 630578721870413832) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 7305757423382114566186) (lf 3227973) (lf 3227973))) (node (node (lf 1564833) (lf 8043591149838238384156) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 122604942393356) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 990866690986868744) (lf 16175194319) (lf 16175194319)) (node (lf 3260777) (lf 990893080339775544) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9740061028098951421956) (lf 810743601377476654) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1433647) (lf 1135024762163740712) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 860290894866645042) (lf 14698569875) (lf 14698569875)) (node (lf 141304224522429) (lf 882796790993436692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 79724190736521) (lf 1135030262339436640) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 112162668806202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 990902975072010314) (lf 139103053766861) (lf 139103053766861)) (node (lf 3375385) (lf 801732000922091558) (lf 3375385) (lf 3375385))) (node (node (lf 1946378251) (lf 918833290231054360) (lf 1946378251) (lf 1946378251)) (node (lf 138551150198964) (lf 1080983771027472474) (lf 138551150198964) (lf 138551150198964)) (node (lf 827461) (lf 8117315064743311228936) (lf 827461) (lf 827461)) (node (lf 3457359) (lf 93465736773674) (lf 3457359) (lf 3457359))) (node (node (lf 6509830173) (lf 1134992876326354972) (lf 6509830173) (lf 6509830173)) (node (lf 1044945627757707400) (lf 122606955347988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194345) (lf 76971182817292) (lf 16175194345) (lf 16175194345)) (node (lf 3277173) (lf 103361341489212) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 945864780647383110) (lf 1204359)) (node (lf 30239724216359) (lf 109963242799144) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 12818677780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936101522781798452) (lf 8560054939110678544396) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403029131) (lf 963870386754863158) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158069854226) (lf 918836590645035060) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1108007568553951430) (lf 101162855161912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056415) (lf 101160438923284) (lf 2056415) (lf 2056415))) (node (node (lf 15944596496403) (lf 1008885487810969616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 131954818023488) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 115456506323026) (lf 1827035) (lf 1827035)) (node (lf 3457325) (lf 882796792335859750) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736280084) (lf 963880281621315608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 1621357445551783976) (lf 7231952413996934955016) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3277145) (lf 97864320221234) (lf 3277145) (lf 3277145)))) (node (node (node (lf 565253) (lf 981874339165716504) (lf 127550597431376) (lf 565253)) (node (lf 57727112241161) (lf 1080966172666970152) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139599) (lf 1044926379995160614) (lf 44535523139599) (lf 44535523139599)) (node (lf 17181884600) (lf 7748479264659274694668) (lf 17181884600) (lf 17181884600))) (node (node (lf 112710479126669) (lf 119857706909760) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074931) (lf 1135017069340753972) (lf 4094074931) (lf 4094074931)) (node (lf 121510733439179) (lf 122608700489796) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 108859436351508) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159251) (lf 1080973871396290576) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 123158994157664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 127551134302303) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 1044926380263669798) (lf 3506491) (lf 3506491))) (node (node (lf 990895282853224588) (lf 112160655343644) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840311429) (lf 1004396184787566604) (lf 125907840311429) (lf 125907840311429)) (node (lf 1126030764498567338) (lf 846751504521461768) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473761) (lf 891813888537444408) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 100066497314856) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 113263388508200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513262256791076880) (lf 93464864358442) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846119099) (lf 76973599227916) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 963883580894396494) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 122608834773062) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 6936741474914936373286) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252196339615170568) (lf 109961363652632) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 1135030264822464608) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 882780298318872584) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 8117414162626811232298) (lf 3162439) (lf 3162439))) (node (node (lf 1564827) (lf 837755296893321244) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 76972190007308) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 945830695786921992) (lf 16040911055) (lf 16040911055)) (node (lf 3244397) (lf 882808888305942588) (lf 3244397) (lf 3244397)))) (node (node (node (lf 84122371432581) (lf 112161864310830) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452175) (lf 1080987063388209192) (lf 11745452175) (lf 11745452175)) (node (lf 14765670596) (lf 1004411580500721714) (lf 14765670596) (lf 14765670596)) (node (lf 1153060609606779068) (lf 91267250044948) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9731940489) (lf 684626312492679184) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 1135009369000771642) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 122609103372362) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 828753596807315494) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 8855247886883911794712) (lf 10537361555) (lf 10537361555)) (node (lf 138551150149788) (lf 1135039061183922288) (lf 138551150149788) (lf 138551150149788)) (node (lf 7047274567) (lf 6789167505832317108232) (lf 7047274567) (lf 7047274567)) (node (lf 3244369) (lf 990885384295252010) (lf 3244369) (lf 3244369))) (node (node (lf 4362346513) (lf 981894680399265820) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 105015977410580) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 76973061865484) (lf 7986913395) (lf 7986913395)) (node (lf 3449251) (lf 1044938474891575356) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 945863679390908484) (lf 90119)) (node (lf 15100813469) (lf 963882480913006620) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 122608834625556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 7379382255801213173892) (lf 837768497676632116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971407) (lf 963880283097710638) (lf 131403384971407) (lf 131403384971407)) (node (lf 1802436) (lf 1004423675128807474) (lf 1802436) (lf 1802436)) (node (lf 1056863) (lf 990885382684229652) (lf 1056863) (lf 1056863))) (node (node (lf 1543675923) (lf 702640711002193936) (lf 1543675923) (lf 1543675923)) (node (lf 31339772715033) (lf 1080973874214862906) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353229) (lf 14965997648) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 7231970444888118886438) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 8264961083723387158552) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 8855446081551400173658) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 765686708812726280) (lf 15638257863) (lf 15638257863)) (node (lf 3195219) (lf 828760195756130354) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335443) (lf 1134996725959720976) (lf 111057922883658) (lf 1335443)) (node (lf 10847144912192706764806) (lf 1008905279020367912) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 112713566560397) (lf 14966226964) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 8117369110137863028748) (lf 2023655) (lf 2023655))) (node (node (lf 11476885643) (lf 109963646361658) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 963869282075672628) (lf 133603213615283) (lf 133603213615283)) (node (lf 189122443157590) (lf 1004418178241675324) (lf 189122443157590) (lf 189122443157590)) (node (lf 1958111) (lf 891816085010481172) (lf 1958111) (lf 1958111))) (node (node (lf 10182836929063844724740) (lf 7600869285471334072336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393267) (lf 123158993305664) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010313297) (lf 12818677848) (lf 70925010313297) (lf 70925010313297)) (node (lf 3162419) (lf 891803993469665318) (lf 3162419) (lf 3162419))) (node (node (lf 121506572230797) (lf 927853683625541656) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1004423672310235144) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 828737105475076104) (lf 16175145161) (lf 16175145161)) (node (lf 3490139) (lf 846777890384609336) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 810737553593761820) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 119852807749672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813078204559) (lf 860285396771553322) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 846753703544717324) (lf 8389615707) (lf 8389615707))) (node (node (lf 918820095354028164) (lf 113263120769102) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825639445) (lf 1080976072835465268) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 990899676537126980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7248412692) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 1008918476381487120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 1008919579651211342) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 6124949611188743929864) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 801734199945347114) (lf 3440961) (lf 3440961))) (node (node (lf 221199) (lf 1134992876326158364) (lf 221199) (lf 221199)) (node (lf 12027736550504854511682) (lf 882810539720867852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211051) (lf 882780301003620360) (lf 7584211051) (lf 7584211051)) (node (lf 3195235) (lf 1044936275599687736) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 113260637044776) (lf 1122313) (lf 1122313)) (node (lf 892971) (lf 138552156323880) (lf 892971) (lf 892971)) (node (lf 12470404365078690807826) (lf 1044928579018416170) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329235005) (lf 990868891620835340) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892968591) (lf 1008923975214694486) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1135007169977516086) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 108859436556358) (lf 15101305051) (lf 15101305051)) (node (lf 3490065) (lf 765703202024013862) (lf 3490065) (lf 3490065))) (node (node (lf 828750302635278472) (lf 1080947480969150488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810909) (lf 1080977173957705806) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 882798993238163498) (lf 3342663) (lf 3342663))) (node (node (lf 1564815) (lf 8855274910680699322396) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 76973062479884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695761) (lf 1044909887589253128) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457393) (lf 103359999246396) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 9518817189505810874372) (lf 3383707) (lf 107759924805700) (lf 9518817189505810874372)) (node (lf 1368227) (lf 1135019266753396764) (lf 1368227) (lf 1368227)) (node (lf 129207314784459) (lf 14965932052) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 7231889365801174908940) (lf 16309182643) (lf 16309182643))) (node (node (lf 900803498022609028) (lf 963869287243235380) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1966254) (lf 981896880630480942) (lf 1966254) (lf 1966254)) (node (lf 103366625961301253300994070) (lf 122607492825138) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105595) (lf 882803388063301652) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 810727101253877776) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 1135019268766662714) (lf 35737953443865) (lf 35737953443865)) (node (lf 9298167940976811278492) (lf 14966161488) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3309861) (lf 8117414160427787976742) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 109961363849240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 122604673466376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 765686711228645384) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 846774594265645106) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 810731500307120152) (lf 115455969345616) (lf 1409359877)) (node (lf 1035927981531652258) (lf 109963377033256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990904631520952460) (lf 1004406082137194534) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880247) (lf 828739302619283468) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 1008908582051905594) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1135006070465888308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 189122443157528) (lf 1044938474623066172) (lf 189122443157528) (lf 189122443157528)) (node (lf 8658067569) (lf 990895278289027092) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 109960826978320) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 1008926169741606976) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 14966227032) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408183) (lf 91266713518118) (lf 3408183) (lf 3408183))) (node (node (lf 121508719763613) (lf 1080976070956417048) (lf 121508719763613) (lf 121508719763613)) (node (lf 1459221259480481796) (lf 122604674187272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 7453331357280361742344) (lf 7315742763) (lf 7315742763)) (node (lf 3277149) (lf 846777892263657528) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 112161126055964) (lf 4764803079) (lf 4764803079)) (node (lf 7181131819) (lf 13691846696) (lf 7181131819) (lf 7181131819)) (node (lf 1071978770998018190) (lf 882798991828877354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599019) (lf 891789699281633292) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 123158724870211) (lf 5301739535) (lf 5301739535)) (node (lf 7852236853) (lf 8855364995867386429492) (lf 7852236853) (lf 7852236853)) (node (lf 8191345281055680184474) (lf 122608700719172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 7785349140) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 702645109048705048) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 1008923977697722454) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 828755795830571050) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 900818891990007836) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 909832137485139980) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 909801896888844296) (lf 7449731119) (lf 7449731119)) (node (lf 3178857) (lf 1044936275599753272) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740061023700435124228) (lf 123151745310760) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 892989) (lf 1080977167783411752) (lf 892989) (lf 892989)) (node (lf 16309215443) (lf 105014769909802) (lf 16309215443) (lf 16309215443)) (node (lf 114852565098911132447113276) (lf 801731996492808212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035172900632860393480) (lf 1080983768276009050) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 1135017069474971702) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 1004418179181199434) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 6789203551122010554406) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635278472) (lf 6715425574329711493144) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021021) (lf 1080981572004216918) (lf 139100906021021) (lf 139100906021021)) (node (lf 893029) (lf 7453232278088559411208) (lf 893029) (lf 893029)) (node (lf 3260747) (lf 93464394596394) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 927827290380304412) (lf 2214830105) (lf 2214830105)) (node (lf 128106595131529) (lf 122604942688268) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132323242064) (lf 846753699786293260) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3178869) (lf 103361878294588) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 102265520676922) (lf 909835983628353606) (lf 1335429)) (node (lf 827433) (lf 1008901980485435432) (lf 827433) (lf 827433)) (node (lf 120410416439435) (lf 120952655151124) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407238955417700) (lf 7748398199865981878284) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5033385995) (lf 1008905279020490804) (lf 5033385995) (lf 5033385995)) (node (lf 1966224) (lf 8264961099116549947444) (lf 1966224) (lf 1966224)) (node (lf 135804116164807) (lf 1004418177973239864) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 97864319909908) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 927820693310341136) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 117661166649408) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 1004423677276291154) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 7305793449980110340134) (lf 3424553) (lf 3424553))) (node (node (lf 51129237020685) (lf 1134990677303099416) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 1004403881100640264) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 801715507710803976) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178841) (lf 909824989048946738) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 109962102767640) (lf 7785349200) (lf 4630618117)) (node (lf 3825541159) (lf 109963645501480) (lf 3825541159) (lf 3825541159)) (node (lf 120960037978252) (lf 1004418176765280294) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577798329) (lf 7305757406889440149516) (lf 16577798329) (lf 16577798329))) (node (node (lf 112710479093899) (lf 13691543616) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 981894682009878580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 909834883244310596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 107757508788244) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893319) (lf 963880281084444688) (lf 10268893319) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 113263389507662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 120954064461916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 91266713583654) (lf 3391803) (lf 3391803))) (node (node (lf 990895282853224602) (lf 9298167903037351002136) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13490495621) (lf 122604941901836) (lf 13490495621) (lf 13490495621)) (node (lf 16846250187) (lf 8117414143935113560072) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 882806689282687032) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 1080953531236483100) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 123158724870184) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 909832139498405930) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315707) (lf 990868890010124300) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 119860458971226) (lf 9731956875) (lf 9731956875)) (node (lf 12349513906) (lf 9298122882434240004148) (lf 12349513906) (lf 12349513906)) (node (lf 1810525) (lf 122608834707526) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7785512980) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 810731499300388888) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 1080983770759037018) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 765686706262409224) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 7453331375972059414570) (lf 3260741) (lf 3260741))) (node (node (lf 1826977) (lf 8264952078723155656732) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 945832893937762316) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 1044909887320621064) (lf 16175194287) (lf 16175194287)) (node (lf 3309929) (lf 101162855268408) (lf 3309929) (lf 3309929)))) (node (node (node (lf 84122371432583) (lf 837765199141748782) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 1008926169741606952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 1004406082942500914) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754468946140) (lf 909818389160312852) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731956877) (lf 1135030259721961539) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 927843783054721082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 1004423676739420234) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424537) (lf 6936804525309719674918) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 7600869289869380583448) (lf 3959660571) (lf 3959660571)) (node (lf 1135011022429913244) (lf 1135026966556016730) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (node (lf 3490127) (lf 93466273644586) (lf 3490127) (lf 3490127))) (node (node (lf 2214797329) (lf 112163609083932) (lf 2214797329) (lf 2214797329)) (node (lf 1044945627757707400) (lf 105015306240020) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248952553) (lf 945832893064839180) (lf 17248952553) (lf 17248952553)) (node (lf 3309941) (lf 103361878360124) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335431) (lf 837759150552727568) (lf 990900775847395398) (lf 1335431)) (node (lf 56628003282983) (lf 112162266054696) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 7248535572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675407238955302964) (lf 765688909715030028) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 11476770955) (lf 981884785264377910) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357093109778) (lf 9297996781644673400884) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 999917328870719638) (lf 122607895478328) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056383) (lf 101160975794196) (lf 2056383) (lf 2056383))) (node (node (lf 15944596496389) (lf 1080943082922639376) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550665754) (lf 138551887888448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 122609640308818) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 882796793678037030) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 981894680130830360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 828737103596027912) (lf 16175145191) (lf 16175145191)) (node (lf 3293529) (lf 1044932977870307378) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9463472261) (lf 1008895936929988632) (lf 7785513040) (lf 9463472261)) (node (lf 3825541129) (lf 13422297128) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806791) (lf 105014501408806) (lf 61028331806791) (lf 61028331806791)) (node (lf 16510681272) (lf 846753701665669132) (lf 16510681272) (lf 16510681272))) (node (node (lf 112710479093893) (lf 123156241842240) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187605) (lf 927853685504589876) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139091) (lf 945863680263340100) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 111057922768916) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642899) (lf 1135017066924834832) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 131955087179888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 12818743404) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 91267250618406) (lf 3522875) (lf 3522875))) (node (node (lf 270363) (lf 927827290380107804) (lf 270363) (lf 270363)) (node (lf 15369543813) (lf 860285394758287372) (lf 15369543813) (lf 15369543813)) (node (lf 7584194661) (lf 7305793433487435923464) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 909828285704781880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 102265520603176) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 117661435084840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 1004418177033715754) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9298289549712696230074) (lf 945832894810177548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 981897979403911246) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 837769590544482358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 1004423676470984774) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 7231889380094826070054) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210760) (lf 112160386908184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389140541) (lf 1135039060915486832) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 74772159561736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 8560136020396645777450) (lf 3211591) (lf 3211591))) (node (node (lf 1826971) (lf 900822190524940316) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 122604942458892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 1044909887320686600) (lf 16040911023) (lf 16040911023)) (node (lf 3260781) (lf 8560181066288524214332) (lf 3260781) (lf 3260781)))) (node (node (node (lf 110510650499205) (lf 981880387217866798) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452267) (lf 1135030259721961512) (lf 16040452267) (lf 16040452267)) (node (lf 14765670596) (lf 1004413779524010034) (lf 14765670596) (lf 14765670596)) (node (lf 139104999932092) (lf 801734195516096532) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10805715085) (lf 900803498021683216) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 112163609329722) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 111058459811914) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 8117396146029278461990) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 9297969744653746339864) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8265105228598277226574) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 6936741458422261956616) (lf 7047274535) (lf 7047274535)) (node (lf 3260753) (lf 1044928579286925354) (lf 3260753) (lf 3260753))) (node (node (lf 6509830161) (lf 1008916278163537948) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 103360468844564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 76973598736396) (lf 8255348851) (lf 8255348851)) (node (lf 3187075) (lf 1044938475428446268) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 107758045757508) (lf 155655)) (node (lf 10805780625) (lf 981896879422521372) (lf 10805780625) (lf 10805780625)) (node (lf 120410416455883) (lf 111057050353684) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880243) (lf 747674511205515276) (lf 16577880243) (lf 16577880243))) (node (node (lf 900799099506311300) (lf 98966985769012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 1008916279371497518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 105015306715186) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 93465736462356) (lf 1007727) (lf 1007727))) (node (node (lf 1812111379) (lf 900805697044971536) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542185) (lf 1135017069743407162) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 120952655151184) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 7453331373773036159014) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 900822190256504856) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 9298240000213807661152) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 8117333079141820743688) (lf 15638257831) (lf 15638257831)) (node (lf 3227987) (lf 846774591849726002) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7158066364012550996100) (lf 734172511369134104) (lf 111058459754570) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1080962874132037672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121509793849485) (lf 860280998456541222) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023639) (lf 801717707270930444) (lf 2023639) (lf 2023639))) (node (node (lf 13624369291) (lf 112162669617210) (lf 13624369291) (lf 13624369291)) (node (lf 133602810945683) (lf 981883680853590068) (lf 133602810945683) (lf 133602810945683)) (node (lf 1549291054346977304) (lf 990896933999181884) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1958079) (lf 909830483788398612) (lf 1958079) (lf 1958079))) (node (node (lf 10182836931262867980292) (lf 8855247882485865283600) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 131955086458944) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555735073) (lf 7248535640) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277107) (lf 909818391442309158) (lf 3277107) (lf 3277107))) (node (node (lf 121508719730843) (lf 963882480644571160) (lf 121508719730843) (lf 121508719730843)) (node (lf 178127595151426) (lf 1044909887320743944) (lf 178127595151426) (lf 178127595151426)) (node (lf 1080992019110461640) (lf 828737106011947016) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178845) (lf 846777890921480248) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1006706695) (lf 819744752848519196) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 123151745286184) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 1004400584847409194) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615675) (lf 882782498147827724) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095555379332) (lf 117661167280214) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852204085) (lf 1135019268364009524) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855771) (lf 1004423676336767044) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 7785283604) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1080976070419546128) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 1080977173689270350) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 6272523563778688778248) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 6936804527508742930474) (lf 3473729) (lf 3473729))) (node (node (lf 778267) (lf 918829991964557340) (lf 778267) (lf 778267)) (node (lf 12027664488512300269574) (lf 882782499154460684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 882780301540491272) (lf 7584211047) (lf 7584211047)) (node (lf 3260771) (lf 101162318168120) (lf 3260771) (lf 3260771)))) (node (node (node (lf 22541666230281) (lf 117658683621416) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315365931) (lf 963883575726948392) (lf 7315365931) (lf 7315365931)) (node (lf 12470512451469747699730) (lf 105014769844266) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68726792364093) (lf 1044912086612508684) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7600842263877932630150) (lf 1135024762163740739) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 112163609296950) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977997) (lf 122608835002438) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522833) (lf 8117333095634495160358) (lf 3522833) (lf 3522833))) (node (node (lf 87971199107208) (lf 1134990677302902808) (lf 87971199107208) (lf 87971199107208)) (node (lf 8389107741) (lf 1135020369486250062) (lf 8389107741) (lf 8389107741)) (node (lf 860261) (lf 6936723444023752441864) (lf 860261) (lf 860261)) (node (lf 3162443) (lf 891806191956049962) (lf 3162443) (lf 3162443))) (node (node (lf 1826959) (lf 9297996768450533867548) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 122604942622732) (lf 128106595147973) (lf 128106595147973)) (node (lf 111225898279995991999184976) (lf 74774576201736) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3482023) (lf 990895278289190972) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 107759388000324) (lf 1106053)) (node (lf 1400995) (lf 8855446047466539712540) (lf 1400995) (lf 1400995)) (node (lf 120410282221707) (lf 115455096930324) (lf 120410282221707) (lf 120410282221707)) (node (lf 1126035163082014898) (lf 7305676342096147333132) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1138699) (lf 963869282075697204) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 1008918478394753070) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151126) (lf 1004410481391730744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105591) (lf 97861903990804) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 79169132494864) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 8855419042361449857082) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826911) (lf 7785406544) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 8560136018197622521894) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 112160387104792) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1004393985495842824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 6789203534629336137736) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 882803388868755506) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73733) (lf 819744752580083736) (lf 120952453791824) (lf 73733)) (node (lf 1035923583015338118) (lf 112162400288808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 1004410480183771174) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781975) (lf 828739303156154380) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946296333) (lf 1080966176089964602) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273753084066) (lf 112163609280564) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 105015977803836) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 1044938474622779412) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 1008885487811166224) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 1080987063388209216) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471083827036192) (lf 1044956066809110620) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3424567) (lf 91267250389030) (lf 3424567) (lf 3424567))) (node (node (lf 121508719730829) (lf 1135019266484961304) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 74774576095240) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 846751502105542664) (lf 7181262891) (lf 7181262891)) (node (lf 3293533) (lf 846777892800528440) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4765048839) (lf 927831143905607708) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 113263120072744) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1004410480452206634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 909804095912099852) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723147) (lf 131954818441328) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 9298086853637220974644) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 107759924928580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 120953527566356) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 900805697581842456) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 1080981571735781462) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 630578719991365640) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 828755797172748330) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 918833290499489820) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 1004413776973873164) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 909801898767892488) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 101162318233656) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740061028098481635332) (lf 131952334995496) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 892941) (lf 1135020364117164072) (lf 892941) (lf 892941)) (node (lf 14430134419) (lf 122606955954218) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792886373586534460) (lf 828753594659684372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035389081661512728588) (lf 1135026963804553306) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 111057050468426) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 7231925408891845099558) (lf 3293461) (lf 3293461))) (node (node (lf 101165808427144) (lf 810731500105793560) (lf 101165808427144) (lf 101165808427144)) (node (lf 139100905971869) (lf 1135024767532761174) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564549) (lf 747672310303211528) (lf 7852564549) (lf 7852564549)) (node (lf 3342667) (lf 990885382684540970) (lf 3342667) (lf 3342667))) (node (node (lf 2214830097) (lf 1008892084880932892) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325892) (lf 122606686879764) (lf 127556839325892) (lf 127556839325892)) (node (lf 13577380161132323209296) (lf 882782497342128140) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3195253) (lf 945859283089244220) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597573) (lf 734172510832263184) (lf 909835984165224518) (lf 1597573)) (node (lf 1315106070263562244) (lf 819754091852234792) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129207314768011) (lf 122610311200788) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675407238955417652) (lf 765688908372852748) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 5033517067) (lf 837769597188259894) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 837768491032854580) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 105015709204536) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 846777889042399252) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 963849490866176016) (lf 14161436819) (lf 14161436819)) (node (lf 12416622745) (lf 119860189937728) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 3375405) (lf 7453367402570055188518) (lf 3375405) (lf 3375405))) (node (node (lf 85835946946058649289785356) (lf 112163609051160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 846751500964691976) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 801715508247674888) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211609) (lf 97863783284786) (lf 3211609) (lf 3211609)))) (node (node (node (lf 172037) (lf 112161126023192) (lf 120953527566416) (lf 172037)) (node (lf 2751782921) (lf 112162668757032) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 122606687289382) (lf 1695823) (lf 1695823)) (node (lf 17248886969) (lf 7453331359479384997900) (lf 17248886969) (lf 17248886969))) (node (node (lf 86321394720901) (lf 113260637044800) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 1008916279774150708) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 107758045659156) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282175639) (lf 981894679593959440) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 117661436018774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 122610311397468) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 91267250454566) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615939724) (lf 85766202261532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369609413) (lf 860278797688422412) (lf 15369609413) (lf 15369609413)) (node (lf 16846250155) (lf 8560136001704948105224) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 882806689819557944) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 1134996726765027356) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 131954818023464) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1004413778987139114) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250203) (lf 1044912086343876620) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 123158993854560) (lf 9731956871) (lf 9731956871)) (node (lf 12617949362) (lf 8265123228703135580212) (lf 12617949362) (lf 12617949362)) (node (lf 68725987057755) (lf 1004418178912763974) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 6567806593440074252326) (lf 3211529) (lf 3211529))) (node (node (lf 84626873552489231146975240) (lf 819738698689347608) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738221977629) (lf 1135026966287581274) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 828737101985120264) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 846770193803214890) (lf 3293509) (lf 3293509))) (node (node (lf 1269911) (lf 9297969746852769595420) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1004418175020449804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 74774039101448) (lf 16040943823) (lf 16040943823)) (node (lf 3342697) (lf 882808886426894396) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110510650499207) (lf 95668450885678) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 1080983764853276712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 882803389875388466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754468946108) (lf 91264834125844) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 9731956873) (lf 1135039058432458864) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 1008908577555349562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1044946171204460618) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490073) (lf 7231952430489609371686) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 7896017195049270280216) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 1080987069562355808) (lf 138551150198940) (lf 138551150198940)) (node (lf 15571132612) (lf 747672312182259720) (lf 15571132612) (lf 15571132612)) (node (lf 3178833) (lf 990885382684606506) (lf 3178833) (lf 3178833))) (node (node (lf 4362346521) (lf 927851484870721564) (lf 4362346521) (lf 4362346521)) (node (lf 127556839325832) (lf 122607492284436) (lf 127556839325832) (lf 127556839325832)) (node (lf 140753663541480) (lf 76971719688204) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342709) (lf 8560280145480326545468) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 89619861864464) (lf 108859436662854) (lf 1204363)) (node (lf 30239321546759) (lf 927840484519739432) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058123378647646346) (lf 14966161428) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 765688910251900940) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 1008906383028650038) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 109963242897460) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 882808887433527356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023663) (lf 101162317971476) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 1134986279256391696) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 113263388508224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 120952655151192) (lf 1827023) (lf 1827023)) (node (lf 3408175) (lf 882796794214907942) (lf 3408175) (lf 3408175))) (node (node (lf 85837127663780156267462668) (lf 1008916277895102488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1004418174752014344) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 828737104132898824) (lf 15638257865) (lf 15638257865)) (node (lf 3342681) (lf 97864320385074) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221568645) (lf 1134996726496591896) (lf 120954064437336) (lf 13221568645)) (node (lf 7046897705) (lf 13690732584) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 91266713640998) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753999036600) (lf 8117414146134136815628) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 702640716170477700) (lf 131952334995520) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852171315) (lf 963882482523619380) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439131) (lf 1004418178778546244) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 111058459639828) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 927853683088670736) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 138552156946556) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 7785513055) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 6936777505910978658346) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 981870486713860124) (lf 270359) (lf 270359)) (node (lf 8412634141899923931268) (lf 1004400582834143244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389533805) (lf 7453367386077380771848) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 909828287046959160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 10939269160) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 119860458373160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 105014769680426) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2072701) (lf 76973062422540) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 1008919577168183374) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 109963377115190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067610) (lf 1044943972181205062) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3326217) (lf 7305676356389798494246) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107194376) (lf 927825091356852248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 963883583645859918) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 74774038609928) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 846770195682263082) (lf 3227975) (lf 3227975))) (node (node (lf 1237135) (lf 918836589034422300) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1004423672578670604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 74774039166984) (lf 16040714415) (lf 16040714415)) (node (lf 3285391) (lf 891816087560699964) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 1008901984982138926) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 1135039055815114792) (lf 11745419407) (lf 11745419407)) (node (lf 1802450) (lf 122607492530226) (lf 1802450) (lf 1802450)) (node (lf 140754468700348) (lf 828755793682972692) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10805715081) (lf 918817896531165200) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 927851486883987514) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 122609103437898) (lf 139103322218701) (lf 139103322218701)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 819738699360550936) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 8265123242996786741326) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 7231889363602151653384) (lf 6912794663) (lf 6912794663)) (node (lf 3293521) (lf 6936804531906789441586) (lf 3293521) (lf 3293521))) (node (node (lf 6510092321) (lf 1080973872201596956) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 122608163454996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 6272640659568023879692) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 103361878523964) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p31291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c17b433d870a0cf219bc385066d0cd61c2833484630834118422d841a08b2119c20d04650976107825c855b084415642b184220ac223bc3a308ed08ae106822a87c70e7c1f144a18a3a128224fc51d093d0bbe1c382ee85e70e1c17942b584220ad2157c211055d0ace10882b284bf083c12f43e5873e0f921f0c39f07c10f761cf83dc87bf0e7c1ef441d8742107220fc3a1083d126e28e849a893b147424e513f8ba64152269c51b09a5133e28d84ce899b146c26644d18a361342826c3a1209914ce28c85328a63146429845378a3214da893c39f224d43de10790f6a103147484041bb842206ea845c387211541d61069074a27b1ee437ac7fb0de91c0638081caa277049c87583aea273042c1d647258e4a1ff489bc7ed0c311c563fd8714a22f04e488b81668f231efc3c8472f8ff61cba89ac05903d144ce30c9131875e1d5c3fa512f82120eb2896c27b0142096a895c6ef0fe944a602c80e1045d449e030859107c9192e10886510c960ad2070c0e101ba009a892c5110d6e14aa29ac4fb0a694416892910512b60c0c5165105861a4412892c98d15be0c1451e5123831203540f446fd8e9a1bf2889c1ff2225448632883368ba3094419b452f8a2214ba2e7c5d10b9e157288fc387026e0bba88ec29b21b21d3a88dc68f0d2e19d21d6c3950072049487583aca2330e8c1ce8480a22f147482b910b0c5e128288ac6bb215a44242ae51138a221adc29590b520a144461d085b90ab90ce61c28338a21f4424885510d8d2219ea885c055046144262c7858b0d51441e3288338a15b1aec856510593020c044c651038faa1b763d986dc82db081c0b6510185ea04dc09f8088a1ff08342c3822ca1fb032c13b50f984060db428590f886770e1419d50fb870a194419d50f982fe06da87bc5b90152097287ac5dd0bb21572254c489095114e63618538a1e71a5c346863e96f72dcc5bd84d716ed43c609c849ea1df07340eb81668eaf1ecc3ab46ef8f661bba876c5f50be61aa2875c7590de31cfc37850e98a9e154432e50578b22415a873c5cb0706032c13a47e3900620143f143918d5e0df40ff835d07214396358838ea1c7144435984570a590eae1ca856b0755438606386b90d513a660aa814f1d31437e31a86370d5143760a78124a1b70a1c05180e5083943663fe8724a1af16fc5bc50d5840e434e06d81009def08f411b8ef6a02715c42b6901282df05bc805856f207905be2b4856b201905ae0b581cf02dd434608b847685bb0e0416e50cf80620eac03590cd8dae1d42859c37d2165432e01883aaa1930b8482b50c7813e106a862c18102fa106a861c51d20ba009c0bd81e8a183115c228893ea17f1d0438ec80d0e3907960e981e502011f863db86f9900a1be23b8c6b30a22172422085ef0fc21dc2063c64d0c961572061c0c30022031a117c20d045d42f604f841ca0af083482b444b8a3e039422550bb813e107a85cc65308e2133a85bc51103fe42cc29690b58e921ef63df87bca16707fc1c950b18c9205e418e50af870a1964856c5cf0d5142ae28c84fd0a6942a628d83850cb61aa284bc59f0c7106ee3068117056106e60dc81cd037542561608109024d2b86186830515c142362b38216a11315fc02783ca8aa702942aa85530a9e097c0c18026a10f01b4833c7070daf1ffc36b46cf9f9e1b3c1368fa7211a09bc717854d0a96151c64b8c9904ca421c83390971e9a3bec12d8327046e09ec6cf803d01f2425407d81e920b2020a367d0a91f9a1c3436787570aea4222846d0a91f9a15d47d9803b1fa23f3c2af854d0a8e085c1329087211942a62c9863ca0cf15342a38265210e419c7a650a788c211ea320c6510d5118f6320868f0c7942960d780c4a1471aec33a478d81d20302379c78d101a1bca850c6c70e9d0e9e1ca83a6a13f198430d50978a9a151c1329096a13b00f407d80c0a137063c09343af872a0eba84cc20102d1425e12e8f4ca12b014c028800f01f2424e19381e8a1231d4c3edc7f90fb503e60d480f9017d3a761688e9ca11b09b415f908d1e99423e331861aa11b09747d383211f0542267d9803b072a4222365c6cb0fe6186a845c63302860bca844c55f075d1d9e3b387fd0e9d421e132826f1e9a027471750858ade00e41d750838216049a840c6330286127a83fc12720fb1c2c376c7df0dd941ee02083bea0f3193c267408d813a02fa045c08d001e022a83bc5190a7141ce1d09072a0eb161c173805d046141ce2dc80a9083941c6001906aa0df0274833c27904b51c462cc867fa0ce1c42225c5df089519f633e868d0cfd41b602f8026a0d7180414d47138a3e112a369c6d30e251d8e3d98762a0d309e414747e1901a1f823adc7fd0ecd1b1e363875aa0cf1ff43e650658eba1da23e7c13903d11cc636987308f131b2c3c446c98d921f3a393c6cb0e4d1d76364875ca0c71ff438850618f761b8e3f386e2a0bf080c05b81b2a0bb04f40a08026a0b704fc09d8026a0b304d40998026a0af018411850558a36101c22550538e662034400505186fa0e42827c0af01d941360be8181083d3dfe825904d1efd388671082bf1c89413616382b91f19412e161904a9eff3dfc825c2cd05763e127bfcf7f057e3eba824cb3b08ae24c2823c05900ba07a21d4c3950751350e01780370066350a822c1ff071d) (ReplayFast.packedGroup 6 0x1b243a84205840a478a917c0bb037147de1c291f6a45b448c041522b9b6a08dc786522984d23fe2913c35b241148962dc8712a44716341f15221841614e290fc461090148763618530a437101c2998531039a1a3426852199b7208dc78852178df2067290ad05707ed14d61058534a427082c2995211894604bc297848d0f1e1ee2907c2651ead48366ea82391add482e87b842aa157081436190aa8a03081428091e2a41341440ce92078df61d22902c0cd01dd480e2828434a3a347441d7520184520aa401351ff82fe06d28fec0b7218547960ba91e4a3f705ec0be8026a3cb0d4c8f250fb82fe43ea8fcc68f0d2e19ea8fbc6550672181e30386a8a3eb173413a51f38b321b2438351f18e921ef429745358d7a14d28f7c0cb0b961b9a8f6c175068a06728d1c35f234547ae34f8286a3d31374357852ca3970d7c8e551e782ea4796323831ea3c71b0c29b47cf8a3a1f3a8f0c6b123bf41448eec66b23b71f7c3a151d987620fe28ebd13f080e038c06f84cd08e6009a248c78f0921456e35e915aa3ab193c8c7c181231d45be0ff916ea27b14bc89e815ca3a702f40d944ff8d7a13fc8af51d18e1e1d62370c71d0dc1473e82d82f4a39b13748b851cb83e213748e251c98cb6134a8b8c1f308ae02bc87191710f76071437180eea38f18840988490a38b115c8b751c381964706828917701dd1bf637e88089c2709bc70951bf82f2192418f51bd9c2e09bc7bc51bb87620fc288bc203222d46e62839178a36f0ec421751b583a2077c0b351b3826e0bd28d8c587235546be1d891ad880e10aa8d5c055045d45268a4852ca2bb1b0c8ae51a98baa17da8d3c587045d4696097815ca3471ac482851a1830213428cfc3b1090946762c883e2a33714048ccc2050a65465e0ec8100896f05dc26d8645096d46561208dd6a32713542995191840a13f429948078e7e201a8c7c40709a145c60f99170a31b08040d9518b880e112a8c4c3c107e1461e105918589f214da8c1c4072303062c32d84d08d070f3422445f1879a113434f84a08bd717c434185eaa2ff07c48bec6b520a145ee1059076a2f30ec421a51778dca1d228adc50322b545d638d8746a2e71adc8285171a1c61f863f0819ca2df1adc828916da16a14b28b5c6e301e145a606d913ea2cf1f942f7516582ea06728b1c09f018945863a587eaa2bf082c29b515d841614d28adc2050a6d1bde37b8748a2b3448c04351578a5a45563de87e8a2a7173413b51518b0e442a8a7c7890ea9453632284b4a297178c14a51498cd6451e3ef87b6a0c3438c83080f0a28b082483b5129826e05a2891c05100a607a288bc181017606ca366c6cd0dfd1b9e07785ed0dce1faa88ac5d30899443e00c8082a20315bc89945438f96150a87ec20102cd439605a8026a1bb174c2fb50db879a1282867c1430c66420423682f7022e0aca865c6af09ba14aa39ec73d0f8142de399831ca15b045c30682b2a13f083488a5097841a445a84ac387220141be106910ea09f0e5486750458742436a408c20d2251203e01690dc901b15a484f480b86fa42da3b8c4510ee120160f7904e8a6b146429a48038a36448a2e8c3890ba11ffe32690ac8ffb0e0c87e47fb86fa43923fcc395219503e601e80f88fe700e484a47e78c4a425a3dfc6b90cf11ece107906e87270df41c94275870609d2202c399080914b6288852c878b0e5c1e243cb872e0f2a16fc38105bd09de1c1827688030e6420047a586fa41121c7c37d071d0e361be838c87170df41c5474d80720ea2233c39b08cd0f1e1cb83c687930e5c1e444638736118a232c39b08c912de28984b68e971d343a5473d8e9a1cf2373c74d0dcd072e3df81ca8df71efc37d47758f7e1dd239fc7bf0f491b963df86e48def1efc37b400d8e7e0032387c73f0e1d1b7e39f86de8e571cfc39546cd8f661b323d7c7b30f5d1e763d9879c8eff1ecc3bf47e58fce1f923b9c7e70ee51c8e3f387228e371f9c38d478f8ff61e3a3efc80510051e8e40287a28e6b201439a4719900a1c623e3c80d0f8d1b4640686d08f4320343d04733901a1cca3e5c7df0fe51eb63ef87ac8f371f7c3cd47ab8ff21eaa3bdc7f90ef51dae3fc876a8f2f1ffc3cb47798ffe1de23e1c7fd0f851b163fe86c48f071ff43c1468b901e1a2a3e4c8110d151f1e405868a8a871f1c2a147c58f8a150a3e1c7c30a851c0e3e585428dff1f242a141cb8e06072a368c6ff03950036368800c8d9b1b3400646c58d8a003218ec37f06390c7e1bf831e8973144c25c44b58a2612d2247c515091d124e28a8492891b145424644918a2a1242220c51708810ffe1cc83fe88070e6420143fd87320ff2234c39b08d114ae288852aa25b083c896512583fe4492890c385224141e628d90788a73146429c510d8d324432885c20d221543c628e90f0a223083c8885107870a441a87cc0bb21f143262c890c8a1c707f487151438d6e42ca862c3a12189431e1d090c6a1a3183486850bb874242ea842c3952109450610290aaa1630dfc85850bd874242f2844c397211141ee1ce907aa173146c85c428787120a1a227c51f089d095e107825684b7083c12d4259841e09621dfc39d077d132e28d84ca88430e84210441b8742106a20cc3a10831112628f8448888f147c223444d8a3e1132178c38705e10bd61c382f485ef)) (q (ReplayFast.packedGroup 6 0x4cc423d534780ae0fa41ef534581d20a2a9a1c55708ed2ee65dc8758a68300e41d787590de20af4092533f8a36147c99ec0a90b72108299dc42309014ce600c80bea66f11444d653358d261a8431c533386420dca998c51d0a364342997c69b0d2619d2996c4d913514a6611b9298a3eb034c8fa532b8a3a146c5b484d716dd45568aa852ca1671adc859925b81a6173492d49418a3a250428e851f2656114c5af532b8a3214745b5532988a22d7a993d1670725438e359845721c645568aa85eea64b1ad41c65167a2ce1d1a991c2e106314c8628e851b0206042c0848bd7177e183423b531f8de2049a98ecbd7177e43461d190d0a6370b4410b531980ae0f7a98bc08105294c5632d818b067541c62b787ed0fea43643ab9071075d477e358864523bd4676030919ca5034a044fb53138d7e18fa320c6bb0c81478e8f18596a32f07348cb53118ac61862987c20b25114c3618d825ca617013c11153078b4e174c86f52b98b0e2f32928c279045d47461318d8aa23b16141f04d4d8566155c12e4c738bc6169a625c6990995311635f8c3d8c721a7c2fb4c278c9e132a60dc54f045d2fee2dc841e97eb06042694bf184f2096a5f4c0910b5610025f1c04d07912f361708230978b15f49284bbd8af616625dcc6f102492ece019802f1a991b369698bc50d9a2ef45dc8bb305760af45fd4bb98ae600ec5fa8c7305962ee25ded30b17852ee68e88bb897672ecc5dcc57300764c1a5d9c57300764742366cbc525a62fc45de8bb317d20af4084857300760e545db8385071218045f191d1042e09945dc8bcd04ae16ac04783af0d9a44725f8d2d32592309c5f882651835309e62592c9188a309c084860107124ae461e4c45988a09946434c4ba61a2fd41688c8a978b2f149648c4b04ca332261ec0370ae230f410b46cd843e0884366520983e2482261ec3850e1a1c2c37787cb024e30f430d530d857e0af4610530b84da2f8a984c14f00dd4c1e1c4821725734ae414552d5884e4b52381c29d0e561c0a982c6192256049a981c013003e0302980c01901814bfe009801f01894b4e9698480a5ef012c97752b9a5922edc11b80fb25ed423e2ff92b89a7b1f2c30c4c6d8bfe423a613cc6d04ca34f25dbc6a70d2a2edc61352fd8af64bee2f28596a5f301b48818596a5ef2e441328ba8979b2ee49738bcca5eb15ec2cb5065a0ca1002979c10b02494bc62ff8618a5df00c41d790cd00d94ace1c4828a942f4acc50b52ed806e053411e929aa5d700ec8e88216a5d301340a6806ea5cf0e141c492db8b7202a412f47c58f8a16625dbd2db176d4b9600783bea5c716bc20052e188ce1e243b051f38ace47cc84652df8ae20afc10b52dd8a2e034c0e552bf82120af495f52db870e0e2487f52d98b4a18e296bc57b07894b5625d90baa597015c1f14c3d831e4b2a613c38925692ede5db8c2704ca30f25dbd2c9176d4b4e1c2838725a3045c30682b4a59f0fb4966c03f077d4b2e32f8376a5930e141c492c08e4b180408492c90e4a0a6a964c305258f04948958618953b0d1454e52c5870a0dc2961c9cb13920d1c4eb52c1813a095a95fc12520fa423295ec037024a41f410b52bb80760ea295cc6190f961c2a5dbcc3d04de2eda95bc6010c314ad62fb828ca5674acc180830512dd4ace4aa830314314ac634a86a30c71074e0f081d302cd4abe18b8168a55b0e1c1c4805504554aae35a91c183f64702954d2a925562d1422a8938a557115c2288932a55324ec5a3845316b14a9e4e68abb06a62a62303c60b0c0d4a96323866aa5473a6c1688fc8a5431b0c8af529f83ae134a94ec13902cd06de05d8203036d4a6e0379067a0ce085a94cc04b006201bc94bd0cd075141b60f4927b20d94a560c5865b099d4a4e35c863aa523035406b8026a51f05f40bd928d80f601d40135177a2ee0e4a18ec1750c8e0c72945c6af09ae14b2944c6c120ed48160fe845324094a1e310813105bd479e1b3824923cd4a1626e819c8e6f1cbc39b523782ea0d4c91b91e6a50736940a78e9ea50311444ff47e183e605dc26c87e10a55435e86b8b76a27b07e489e51498c8a452293fc1f902b949f62a7825ca4f7045408881e8a4f311ac24d5277935e13744a84b0f8c8e1914587527582fe0da40d85273870a05fc0f4527182fe0cea937c181081a1342936c507017a0ee421a50e5840243940b3526b8a0e474c9238026a4d31acc2df864509ae19aa248c1310c4212443a2522584b6175c91252678bbe0394226524182624902932c31f24be4142931c1ff22e709241a1864902f245cc930c31f24bf1cd43a15175a2ea09c292ec5cb0686092413887170e361c743a38275038245f292dd0bf04e943ee1b690faa4b307fc8b952578c9205e4399831ea3ab13cc8ea510782fe441a91bd2370339495601e80bea4a711ac24f5249a4920614156525180960892927c47308f949260dd9249055d49362db825ca497191433552498c16133a3b9c7730f75491e0bd81b2a1630a64858524582861282921c13909414526357914887430e8c1d084cca1cb141c0eb8135026646348e990e4a483188416e523f881e0624268523d880e48e2373c0af0dcd48ee0c281e8a4731a3434884d103b21c4a37ec6fd033948de37d873aa46b076426847c58d921f12919c46b210148c6343866aa3c7) (ReplayFast.packedGroup 6 0x13c4a4b54bb84220bdaa5cc6910d3e4b62a5bc5810b4d52d600e83e0a96707c41ab838ea9630dc433d509f8d4e1a64352869f0b9e427c1078211295152be17982f1027e08baa56c5050ce952a6a5482f6a95711b424f507983ae41e2a54c1d70679529e1e6849aa94b11c420384caa947141c0dc54a1841a0844178549f8b664e12a4ec6990d220dbc33b468b8f461a2aa4dc3cd2901486e2ed921aa9330a9419c4023a91e157200bc017004603129bac30926e9525e23893dea6eb07dc9ba54958d321a7c236860ea6eb047c1ab9374a92711b4a48c49f093605041f0548f87460e7c24d548d84220e8c306855ca917069406254898d221a7c189863aa90f18342405485a0ba1282a41c46d21e15206236849aa8ff082429c547d830206ca482c1f3120951ee050825aa8f3141c21a547786420962a3ac01f0036039aa39c29f211551c60a182f6a8df14849f6448f8262123aa36c6910d3e18e2a35c057089151a610193c6a83713741af941aa8cb11440fc9464a8cf13e4298541983ae0bda8b6c1f322cb0d3c8b250678d6e45b43d24069a0ce01a297ac04d28324bd2a32c6b30bce14ba301c3b30aed056e0fb811f06ae180c0ad5463822607a2a30c10b08cd517e0a182f4a8bb00ec10b545b813a3612a2cc02f007635fa985c57f2615515e0e784a09cdb39b415f8e7aa867044ca19545583e20d7c3fd54538f461d0a566c50723191bf60bb86fd24950de62288a40837f0de4268419f86420b520afc19f037a06820adc15f037e056a493cacd124e114c56c4915923a2454a28c4511235513e35987e0a89b0174118544b92ca29241818a30a89310a40625447813650aaa22d0ad05ed510e2df8b28a88316fc59f543f89e619d2a1ecb592877128c5a7543983160cf2a1bc061045d50a602e9428a86b16fc532467f8afa4dac33f8596a82f1a64348941686f3062c0c08378a8670c8c159543189da11ac23d542f80220064044542d80aa014c17b5339801e4ce2a15c1a3017d50a61738230a84f058425051f183fe47c2a12c09b03460312a06c0112819508e193825ca84305640e18196a83f06bc061541d8a0a1424061541ba24a42d43d251f18d6e47c43d25419a20601b2a0bc4fb0ce9505693d8476a8270fac02b911ca82305fc19c45e78f761f942f3540f813a0302a06c01901094e269c4806ca817080c0d854098072501e3009100a80b015c1f0540394fe0d7452454018c02042414e51e3a3c60eba9b9ca4b06ce26da97dc10920d51c9600c825a821b0e6c08642c985921c92900c211240148be285922ea5db15a49b94c6d8ac24bea167c2cf18d9452626b9148a57f00dc95f52ad858a4bb2942c1f32509470e0fd91c2a0df4ab48375045871241129e1c1f327854ed626c93b4a723159c9c853ff81f649529d0c037274119061c28640806b00d41d752fd8ac24bf296ec38325b9474e28391d2a39b0d9c8e651c583fa47125e2c23b17892ece01d8bb2863b0d4c18e53fd89f214ca937c4f524dd468e0f891a2a3d307cc8f4518f89ea463a2e8c6590ba11e9635b87a4a7f7036c88a53f98422083c9fbc37327eb0dec9f9c17f06794fc62b287f8a7df01042129162a7db296c2298a60a7d715bc1d753e98976107a922c63324894f9e2c085830d5149462c39250a59f15d496753e58aea41ea9f0c4f127c14f8e27582048ee714b43b98440a7c311ac9ef493796a624dc2298b42a7bf060426753dd83ae073c0d953db8b6210829ecc58907c14f5e02d81e8a7ab115c59e53d38406035c0f453d1862608b29e7cd4f279b09bc6eb53cba7960af41688f98a7973b1c15f8e8ea26b4424118813522694f2630382b2a78f147c06d81e8a78b07dc0ac53c389b214aa90dc5d70ab9139e273921aa44f07cc35b922690171adc40553c1813a09729dfc6910d3219d29dec6b90c7148ee1038803251a146c91d53bb840602ec86950e38b92438a9dac17727694ee60f9819aa76f07f4229928aa76b07cc0ce51ed83e247b29d9c7c10e96450a9d8c43916c94ebe67f933f18dd4eb628c851b16a627ec26e8b5697bf2f7c1378d32a757147428d84d916d14ea628e8a0497af2f5c1378d18a74f135c4d753a587622d2a9a0c109268141fe01b907f042d2eee1328bbaa74726f422889c0a7430b1410b539f807a01549c1539d84f2095a9cdca03076227da9ccc01f002602fa974c02d25d14d7e28e851f26bd4e5e28381b2a61b43643e1829d0b524c329cac03d01f6021a9c9c47709014e461208216a71f006c11846eb8dae1baa9c6c03702494e2e3ed85c0a26700ec8994c91807a0222615c51d0a3e32448938c2aa713418c36a53878c3600ec8985385813a096a9c1c0fb01054a6e025929aa70309e4145537f8a36147c21290c6a6fb30448688bf6a6f71f342ca537988722d1a9bbc30926eb0564301c6f7071d043608686030e054dce3308614a6e30ec4954536f84de098c635536d88724d429b5c57d009608ec11153698a7e18629b3c1ff0d6e0e4c85a9124a6cb11e4608536388a230329b0c4391a214d7e617912719654d7628e851f186e449c66d535b80aa02229acd12719c54d5e1378c1ea6ab146428e8b4d08a22d3a9a9c427218d4d46027857f07914d3e5bc850914114d360d78676a68f147428f93468d971b2c3aa534b9586273c26c8ac0a693))) (q (q (ReplayFast.packedGroup 6 0x25341b5833f09aa197c15b85c32a5e13bc24094d908c22c2e1c587490e7e2c2c70f8e0c961754445858b73141605d4a414e1f84ca09bc6f491311c3d383613782651c195636122958b8e2a1d12705c26d1c1556262d884189efb3df47335587a07a402c8988ec49c1709bc1328e0aab0b1794a9355839e2208e47fd54c5a98a4202ac0c015003a0222abfc451119d4f6602b93d88bc316042f0557d879a4912abdc15d0dee0e2aabcc1d7099d55de05384c503194bae2b992eaaa273c6411c9008a26315bc01c91310c3946f68de9512aaeb1a7c00b85f3277955ce5889367167555c6ab58de4aadf384c7b94f398416434a6f0cde1048208dc79c458b8b1608b2a88d5112a29455e4c784a316413c2e78582371b6517b635991570bd9179e35985e70a59384e1328e12aadb09ac70e554b92ba28fc1818a2eaa8f09f41464f019e0208f411a8d769e03369411b8f00802f005ca9f4ddd9c62098c7a743799bba08e46b84017802e03a4348869f2a9645ec18b93bd051a09f41bc95472ad755146a3c26f1a8d551613782372a89559e79682371bad551e8e89547046e381aaa3c23704c63baa1bcc5df0d321a4433b833f0b2652744a682b706f2559c9e7826f2a8d55a651f880b14c1559e2ef952f2acb298cab1ca6108a2296a1bcd3bf09aa0be42e183792a5e298a1bcd50706f2291aa89cf7904c6397a79dc12f09193796a898f3b046e3792a89c241047235da57bca4f14aa114452b49e393c62bdaa88d1612a1952f651e835b137145568aa917ca92b52f44d052e3aa262cf28aad1612a211fa604b92e286f31acc2f487e90fd61ef43a5852d2a2a0de2781ce3d04c63d626f0cd7304723782702c2371c093bfe11e82371e0535466a282391aa10eb62b783ac9b472974251895c9aeb20a443384a310d5005e35380168c1f1a7c9de45778062501a00bc6990d2219dc00b836f073a15dc34c86910d3e19d4214951f08f218ec169860f2ac5005e34886990cee0dbc2bb91550d221a7c31d82d32a5e547ca63801707e20a342ef90f5292a53aa6b2ceff1aca08fc11a8d749acb35946d14eff847a090411b8efeaac743d414655618b1608baaafc5df051955762c58281045d359611c8d64aab715f4aacc23923e5555e01891008aef45541d991550b4615daaaacf0104ca3b62aa1c2372a85554e300861a9b13362411c8d62aa8355046db82391acd550611b82411e1d54ae3b38400a2e708dcaa04987933e26344c3896922e62672a94c80b13194556a979154a82f367c11b8efaa2ab4554353c6990d3e1a9c35290ed277945b61a2952a9ba309046e85155a82e02b434c86910b861a7c14685df0c760c5ca4e86770cea4ef417c894d2a520cfc26a859309de4554588838b0e921beca8d9281276a45b45805155aaa62cec3599154aaa72c6c4058b589e53374411b8f28aa9f5534aa7555196220c344cb554d847a5532aa7cef9046e3672aa4c5d72176539a906d5492419553611a8d6eaa970a041464ee9848208dc7745549848208dc7954d4784ca351aaa3d5412a8b09946ff4f7d84c63df28e8d1d11aa5550e0259086a37b09948de5541809654f2a9fc6910d3e18eaa9ec56d210f00bc8438216aa773d8c1308fdaaa7309847f95537809a012c791553580724402a99c56d042d2bde57b89eeaa6309946bd4f4984ca3d22790c04d00963c82a97c6990d2252b24eec9dd13d20d3c57849538b6617824a6c9531299459e35a916722fd54b638e91f495ef0d3c57b49dd86b60d0c4ee552b82ea4822a94c6990d220dac33b54b384de38f24a6c94d2965549e1378e409c87390c1318f5eaa4b09bc71c55238d2245eaa90c34f15e527961ad834313c9547e00a8021018954760ff81f7133d546e4fe91ed160554660ff81f710794ee60bb84d927712c4e58c8b131635545e42a84d911d9183e34c869f0c1d545635a8392aa27114459a55118d6a17b2589c4511625543e0ff86b70a5e42d492c49e386b60d0c4f1550d8d6a17a2a85c14f1d2d54262038448aa0f1ad42f4916122f954160e781df0201254e4a681f703e2254a08bc1170901540e322817709b612d239ed1e90e7a4792a80d2530a1953a60c294e8a907192425a4023a906008aa7fc1d703be02ac82c54fd89de19d2a7dc45316250896027822486970d2c1a689f28343047c0d054f985963b1aa7bc1ff0a5d53d62748674a8af515c83b4085807a02123b9c6af0ee550860f6811f284153ce37d815ea72713b49c9549b8d3e526c90d54f187a2018a6fbc0331bed52f6a5e899ea9df136459154ed868e2772a75c58907c953a623984d2a9cf036c22440d781ae018aa72c46f093d25360ff81f303f22532a71cabb156e135c55a54e18a1a11e426954dfa1a211faa6ec58907b9536e06b813f00c5523e097812d15d15216a47948486830d041ab835913cd52ce4c881ed13dd06861ab94b3240e0682a6ccb27164a114458f54d78ad64bbaa6ac5b10839534e04d809903d151bea378912a983010405f50938d4e1a94a60947b2125534602d83e0a99f16cc12d5427a80a509aa66c0a503d1059682c8164a9970b1c82050bd8b6242f2a64c3a3073a11eaa63c00f00320312a62c143291a0bda281c5032541530e00c83e09583135c56054c18b660962a5fc053028952f62288998a8230da41529410a92f) (ReplayFast.packedGroup 6 0x11968a7846287ff1454288814f094e11943c18794848712ac64d82431a7608fc1ff4243abf6333c1218baf0956326c61185170a2a14442ba83ed1a56054425387950f321b1c3bd84590bc657c469a8ce487ff145c2888d3f0bca158422c877f0faa166a121c4ab193657ec6678c230a2e144401682431a760ffc22c85e3058a08f4aca87650f021b5c38387888f0315d49748ce507ce57a21ffc4ab193608f43c086df0eee1d6c1218d3b0956326c611814d005a57ec66785170a264ba4038806f19ca03ac00283e717d60ffc9f2842519f95656387802d058a08f43c4d5331a7d026604c809f0e25090e28b85112bce12ac64d824318460534afd8ccf0eee1e04363875b0dbe01c4af995f4895757ec6678c232b2a2ebc2558d3b2bda1ddc3be86c70eb657cc3c48beaabe74b5c6728d3f07fa33f421282410a2e14545268a5b079a29721fec5170a2616ac1fe55ed895657cc69d55eb80da1b7c3c044ab984656545d795eb09561d82af5d595175e57ec66785170a2a57b4afd8ccf0aea56545d78c230a2e1444af485e308b21df4255c79b0a2a1444695814f095557a669a85a70b0a3392acad5fb199e1454288803f2b2a1ddc3be86c70f3657a4afe8d3b07da57aaafed5950eee1b1caf4877d0f3657ec667803f0a2a144496b8ce507d257aeaf58088a5af145c28a92d6ab2b57ec667803f0a2e1454288845908b6178c07495f31a7615d41f6808b0b4e5274aca81612b2e5754ad08b7cabf7308c28a85111a561d34afcc7550f361292afbc23f274134d628b8515078a15e42d34d1b81220ffa3c4c5130a221e243d684651a3611e469a819509c11196289851502161192afac0eb17d557b61f395ecabe7145c28895e6a1e3189c87855f18bc65652af7cb3d166a2cec36190dcabdb339402683c6abd7051c2538d2aabd3145c28a804500ae0f1c67255cf8a2e1444ae755e788b2179469f55e5846e4bdaaf1c07502d9100e2d58402805700ac03655e188ae1154565506783fe419aaefc9311676114c59a55dd870e18a43544bfb81522feaaebc0612bad08261048532abb70dbc33e55d98b4216742ae5047802a00840604233a08e08ca746c2d1057e3a32712c2bf1c49575e2c883e0abab18bc25055d3874611bc070524d86524932ae8c607055d181630486050d51573e95d875308b157362c38230a0a7414c18f55cb932e24c40338a4c8ea71dec3a955c983de0d9c057819ca94b194ca5255c78ca20cf2ae2c1fb22a70d7482846e783de1b9a64cc0d322a5325e64c8c9703d1570e31286230ab91bde18686f6a4ff07ec93f51b3862a46caae0c4fb0a6156fe3138638ab7b1ae4adac5a5297217daad5c627269b0f3486d931383be113296dc5a5262549fe8bb80f08def019c93f86f7228548be2ef95ab089545f62cf917c8a5f1acc297517d8b46031a87cc6b90ce939f61e692668a5f07f422b852e9bd71aec28182030ba64fec06d87132b7a4d3402b95b5051256fc87c913f0a16102491792db0bee10d41b78585007e15d49658089248e189c011917d055a37ac4498873110e221493188909bd737ac73e82bd1bfa3b54749c2691d1139f67138f4504d23e7a6f5c2bf05a23a4c6f582691cf956fe2e986bb0bee036cada93fb269a56f42e987130a3e1aec2c292cb2b7e080cae295c10366570c33a55c5a81619dcae1c64d2099570633881a70d5212640f455bfa59e4b9cadbc6cd2b6e09bc63355b784c61b32adac0fb269b56f406d85d30e26080c08093bb269a147c2e995b70d7617dc9f295b4a69b1a5c35d934d0ce956f62e995bb8d7656e62d285f6ab6f1aec3ff86a90c9e42eaadac0ad0d993e0e7c182bf1fa156ce24b805f07c511d631384a080e711d4269407180e60004038527186d249c20adc30902b556c63608530ab5f163435455ad841a0a1aad5d0f7050d56a60fd9154a3d747ac17b43df80b60f7a83ec1fb20a1048601b821720fa0482ad3d59f088d52d62aa94b4ab4b0a1c14855a3ab462a7c1ae8abaab470d541b18b1cab43021c02880570899567e1f1805b0e25567602b8086ab3707bc1b380af0df956662da8418a88b142433e52658d321a342fb517d82864914840930728891cd62d0859d018d09d61a182490d6a172c39a82750382071493247358e3e1c7439a8741063e06f48be525ba4b64962acbc209251104a61038168824704a40018122ab2b16141f585a6ab270c34180898496671acc3578b32ab2329f426d89c0a95704e40b442cf8ad20b3aa4bc62b295552063159480a7d700c49f55391805e4e42a2fc653292d504632a9410a86f18cca2f53078b2250da937c65724dd441e1b69106a0db0e7c83651d78a3e4c1a1d0c3a123ad563e2ef85d30519561e5ac8b5509b227fa353c6a72a7d55d67e282391df142462e09091074d55be2e087790fb1551e0c081b69617106405546a78d4e2c2aa97c0130036022270fce0b1c852c2e5858e1f0c1e52762c085750b4d2c2e18b86990d2219dcaba8e1f2a8e03ec1b5833f293a4efc26a82f90cbe0adc2e1869f22f625349de85932a5e13bc24084611615557e709956f04c63962585cb0b1621520e25f818c9c3f557c70f5163884e458a70fc69f2aea387c1f693bc9c3f1a448bd957501024efc17c865f056e183c2c980fb2a8e387c70995869c3f1a643488677293a)) (q (ReplayFast.packedGroup 6 0x90c1e283ff07ce138c1d88b6a878b145c28a83e907da499c66f8d1708c61e143ae83c5211215e48d58c3a8a971ea43ca85170a22238446f851516fa0e7c236819508be11ac1da854b07ce0ffe6918ba71a2e0ffc60c47d3830a009a3d4c7a908d91eae18b863a8f53144428b85150f522df23cac5170a2214545be839f08da117c3ca87a988d612023cac5170a22238446f851516fa0fa401f854b88d6520493c849d0d2e18bc0eb905d0aba105c269439f8a2e14445a2846d073e11ac2a544458ba652da1cfc5150a222d3423684e3073e1a7c34c8443253e127a1cfc39f08da077c38984070a222cea1cfc4e307ae0e7c236845f0a22127c34b862b088a1c4c20988cb0ab911160ec844509a5138e24e849b03be1a7c226446d8a22144c3ca88e90a2e2dfc28a8b8111d611b422f87a909c6526c989849c8f531e54289851116a51e6610190d28f2b1454289879508da1e6427c93a508f51e6628a851316d11e5628b85130f2a1ea43cc8b60871f47741c747998f2a1ea4236849b0a261e623d4c46d093e073c9fe479588da1a3c83b81cf093a14c428984f90f2a1e661e68b388f2b145c2898b6088db11b43ca86c10a261454a338b688f1b1af4ae0446d8a2e11b43ca8799079a144c3c68b608f334a2428b8513039e0744250868f0d3e519c2268b608f1b13e48cf446d8f2a117c3d4879909f214c4299868f0d22073c1d185170a2614545a58b43119211b4250871307ae1e323d4c1d10a6613e43ccc51316711e56289851116a6144428988e90a2e2dfc28a8b810746117c271949b089a077c5b895d521b61a7c31584470f1b10242ae4781888e112434c92348eff062c8e447778ca6195c2ae476f8ba61c4a383c0db0899152e28a8511169913862c1862b0ab9116613c9306832b13840ca85e50486145c288854b1a26118c3c2877908b1152e12181950bca158c5cc87950f361e5c3c187d30fde118c2ca853f0c320b4460744e1832a179428b8511175e090c0ca84e11982152c1218ce50329152e23c8d1e89c3158c3c04195848606542b1854b1995065669387070a2e144c2888b990f2a1e643ad877b0f56116c074819517ca0104212842919f234c420284e118d2063c04641958a2614445f58cf9084634c4270819518391d7e07180268e571dec3af47079a4e1c1c22f85150a2212943ca86c725ae33843958bab07d24b32395c2430a2a1444252879f0e1e326c60e47079996090c2b1854b983a00e46678d26880b145c28980970b5e1012271c5170a2614542888b81079a2dfa22fc54b0486138c22f87a88b3706bc9f7445f8abe1cac3b7845f0bca2f1c120859b272209b41688c0727de06bc5fe459b8ede17942af87070d92166a22fc5e5178e1f543bb80410a2e1444679809f17aa1c343bf878d08bd2f569c882d118292f1e28b851107fa11643b4c7790ed11f562f285170a22198422c87790efe1f643ea85c10a7a090463647778bca145c2888429084a11643bb877d0eb61eb41fe84ab19e51ea627182430a961dbc2f285170a221ea45d7c4590efa1e6c5cc4ba18d7e17da5c5c6bf2b7d1ea62ba872b0ede17945d08b8b0a2e144422c87a90eee0fa436392d719b12e2e28b8511084a116467787770eb60ff23d8c05707d202223b7c72b1a4e2e643ca879f0d8e1c3c96b8ce1183a01041689391175603ec3b747a98a2e1444af7472b8e56144c28a83b3076e1ea43c1846317aa2cdc2358b388f5314542888795094a2f6a3d3c6c726f51cae13785170a221cac382870d0d8e1dfc96b845b19c203a40758bab0f1300fc3b7c3e92b391cae13785170a221cac3bb8baf08b51cae2a3875b17d633e439582d118391db622294d08e5700cc8468263047231a461f80a917e1138e2a5857509c62f841378d3889c7152c2ba8d390486145c289851100821cac21484251a5e33dc33083fd0eda1da43d6877909c6116c0c780e904ca0234632472b8a9601042ba8d390486144c288872b031e1e2469786610ede138c047809f0f4e33dc3ad84028f13144c28881af184632b43318b7509d62de23b7c5170a26144433084e30f521de43c6845a8e57152c02085751a72145c2898511018a023c04f8cf70b5610143b487790f62116a2a5c54b0f12090c2a385170a22332c5c58bc70eee116c65e8427196a0ff43b7872b04da327c1328c4d27820c6c1908c0118ee3a34a004cbd81d2507c6954bc78a8e1d6c3c183fd196a4b5465e4b8b8f122e2c5e34cbd88c632f25ccc5150a2212925c5c7891715152e3c4854b178e2e2e1378cca8a971e241218ccb198a198428b85130a22152c65a842b07fa1db43b487ad0ef2138c22d818f0f6303a4061454b813e1e241218d1b173203ec01e8cc5199619845c5854d0a96144c28785111a6a4954a1580f9031e448c2718c01004e1ec401b82d102064c7a69acccb1a5709b464f4d1b84861e246628ccb0a2a144466084ab0f521e5c253814f180133f604f80c099cb145c28885e508b21df43d684aa8f031e0428b85110bca1162667c5150a2257e41d74c9b85a24e42611c5130a2213dc8ad8b7097d7145c2898d1a975f1164074914a8f131e248a595ce8f1303a42af85170a22116c3c0c753074d118e2ff85130a2a118a36bc05524a112ae28985110955158604f802688cb144c28a85ff08ca0eaa255c66109bd) (ReplayFast.packedGroup 6 0x452c43951b3815a45b28c9c5a521b945fe35685bf0cd133863568ce0a29f084416a4f139e2608dc6dd4f4383163d0a8a5c211041e0dac890468183e20d1482887410e6605d427f88810c8e4794340920904d24782340c20b232519be2ec82868cdb19bc340866ca28f446439a90eca27b1424aed42a985520cf289dc5df29a91c6e0bc8649063e09c438d8738a24b15ccaa150718c0241c430c5103a2321a5c8be93bca1d707fc22885c91d1934de2518d36a1b709e414650b592f616fc4be50b196b627f426d8b528b3315f42b382390b31426e55b880b153d420e01f8086a0a70d645064f7b8a1a1212448d1190caa1964aec4845908a224c26c889083df07cc0f881ef125d3d0e108820f0cb60cf2799c4dd0cd53a4607280db05153a3635a93269ccb3f3c1328f4c9c9307f422b91ee9c3b1b8c70e4e258d7e4b6270ec747071534f635b8d3c9c1b169431e4e058d7e0a4217ac62905e906f60de90529a8f07dca8a4d3f8d5e0d748929147249534f69d994f69a77351c8e84d399e860afc7bd4d37825e4f1269ac0bf1c3d34ce26e91129a630da48ff4d2f86be2e92695c2010362349e0eb81689a4b11442e485e681e3019c0784d238d620e320cdc1f102ee066a690c26f1f3d0c7692f831c9a3f02bc9044d1ba1d60ea268bc289010d34560ee86a89a2709bc7174be98ae651723b3c62905e100d621c80350ece2fa267cc17f06692a7616682cb1d990d0654e834099ef08dc7994cf5858e4baa679c6970d1a18ea112c57f0449301e22885ec8577301c15d4cef894644f2672c2411c0933862df92a499bf38947324cdd8ba6111a66cc20103690bce14f82f2999f128c37b4b8b8b4a2e2a665c315225133066608a60833f067c16c4cc9840249ca54ec35f06950d061a5834115391cf64f48b1d0e7a2bc2663d25f28a9331618994728ea71d4c22e458d8b1a0bd2660c9bb283629922c6c58d0c664b2a65ec451149d32d61a392a4995b163431392ca9457130c24142ff86120bfc5154ca98c66531264fcecd057e3a4264dc2c705863fd2642c629252518fe35c863e98ef29b42298a7a98db0b149754c698c4e53923d1c69f0d2218fa379c38901ba029c0f4415d825e128c0ae86f309191cb63d1872c98cb143425d848098c753a42864c5f81b6035420e4c4d8aca15f48f14105829204149c64c3f807244ea61dc0db0edd30e6313849e9847161c60d4c1d8f42071425a47e38fc617a260dc1372899306631994708e6f0f34383434d869a0a6485887372481305e8818598982b16d4260841e981f1684ae1478b815216e412d400d801a1e2c2334c07857e0b341688e8a85770aec15e82cb1f190aee75982bb1d29300631491b297fb05d41a9819c8dfb136c37e434ba5860d041a589da97b334945ec92c918be09946924bd984de2f625f8cd3d0ea92fae30382b497cb12149f4848097c317fc08592c697bf061423984cc845f09fc1174bdb86460ad25eac20303692f1e06d85f1079a54141f8842529cd2ebe13c8c1b0f652eae4d58ba7a66e26925d2c6b102ee136c9044b99868a45fc0ba926097031954a4c422b845a08ac2a787248ffb095c05094cc81e3086c06585cb0ffa1b840784b7f84c23872586c35d06862c325bec28705191f4e21c87d296d7083cad64b69870e04eca3182f38c520bca5afd1fb036124067068f6304c63922475c6cd04de3322472c57d0b2d23860fb81fb1201234e28e851f07ce1582464c45714d51f5621c848916811ba637487d518c51f4ea9592ba8f5303ec14a46e997be34dc60b82d10f52232499f8cf507321f4c2b8809d11c2234c64286e921b24c3414e857911ca0c6c9ce8c388dd3027416880370ae21ba4382821716be23ac3d98c3896bf15c416880370e0a085c374809d0f52153c4758c3904f246ac5d2880f1a4123ae01b87a9046e2e9484d93fe91a702741688037267e33d41cc87d30ae24cc41908d1504ba095c2d4854f04f230e447287c30dd21c148418217031e08dc46948e58a3a147c2bf933519ba0f9c1ee48e1998e23849a48c8491c3305c69b82d1006e1ea446487d30d361a4c699867507561d3c3ac90d90de20a743f9831b031e0dda469d3ff17492326654826d1a651f561328d328f53042c08487a88fa718042ff87a9990a4cc468a479592ca270c08f8a268f0b14bc85a95148ebf189c24d475d894a12b409784928ac316141ee44eb89d646620c4c1890fa5152e01e85608a6704e487e44e388d61332236c4ed2479117e27c921287ff27f44cf811f156d0f160c5865b0671068618481a0873f161496542438bb60f5c226419588da0654121839f032a11b434784e524a6073c29943a38d221a3c9a6439f832a11b428b8515073e13945a0919f16bd0e7e1cf819508da117c28a84e709ca53242988533247207340e8841321721134469855d079e2cda1cfc19508da1a44121c4e50a61065612181950901090e0ca854b08da117c28a85110746090c23588e508e2486c223839d89761212121c3a30a960e7c236845f0a2a14441e683cf11ca1ddc238921b0aba104c38981d909a213b45b541958a960e7c236845f0a2a14441ce819504860f341e888e508e611c41da80272436105406f871284870e7428a851108d623942398471076a11e490d8781089a10543af41958a2a14442a5839f032a)))) (q (q (q (ReplayFast.packedGroup 6 0x217a42bc8250422083c1ae8367110233e442548258422083c460882506860d6c4588cf910ad209683e8825002e083c438916b0436228440c88b10492461e3dd8d7d01f6387a8b5c20d041e201283ec01704e64d1240bc6b120fa468c40b516784220b5a651c19519454586a8c88bd03f220ca455c01704e60a2a41ec8b109ae22aa29cc211041a41441c6925903ee0be443585391079445e00b8f6f84e60a323f1c6ad0fc5301e3619466916707c48f0487d84ca3b6a410c017041a083c70f8f111ebe03ec1248db9046e217240cc211041a083c19b83350d2e5062402cedb04ca3c423f1c7e324951eee106820f046e3b6a3b3c849015e2072371c017041e0d441248d7c8d03083c70f45398602447c44f44f386260bbe108820d0ecd033609c8474802f1a0417784f3002e033429c84531031033643a828910ca1144437401789e60bbc340820f019a206414480d916d6217c43785c30d221a640ff86e310ba0d0c8b7915509aa384c2df886301f602ec438801729611b8e7a1887d10f221a419f884109b245ba066c0cd05de217a066c6e30d020bbc06684f28dcf03a414a40cd8a72033435b820f068622cc8e046e385de1a04371833f10fa2172371c68105de13cc29c80cd0d6e470405686e68a7321d443244f385de14e443542ef8a721a04108820d041e13cc2ea8287019207640ef880510421eec45e81fb1ede1b8c3a38c0711e6571c456834307160be418082ef113d3dbe10780ef116702b4aaf47bb90422014106820f0d0213cc2ea8287019207f445986b71ede202c296954d0f7601948b54f6f8512083c01080151ede02fcaaf4f6f89aa083410785d5050e1adc06481d103b2083caaf80ad23820cfc0da48b38d0213cc45988f69c8740dc1328f6e9167169445948f78baa2e82410c68109e60a2441088e38baa238a402c68109e61754144880511c62082402c68109e6175429c887511ee22f44658805180e56ec47948058d0221d4279820d0baa083c14380c911ee14e446b88cb100a22f40fd87490dca390c41e806701da02b46a84e438d0221d4279820d0baa083c14381d103be23dc29c88d7119620140b34e1dab8e0dc2402c4f30d0208341078539117a07ec2ea828703be07440ec80c90512007400a8065010620142838acd036a05a4056833f05f2387407648058d0208341078539117a07ec2ea82870192477442988050dc61d1c82886ab2b71301e35895c491ef114c46288e38d7e56e2279c4f311ee14e434088d711c6411c37348e391b221d446885c9041a22d447186e703fe0be407d8e8d0b26483247bc5390d0221d446b88d108a22362471c20d2a9e03ec37348b9917a20cc25188b891bb033493f45ed8b260ec41f744f3852a14e434085ed1e8613cc60388dd11e223b442ac8bf0d6e23dc457820f06ee215470f84dd236523763408c071e86237447683770d0203645b585c30a7221d4106820f1c1616fc07d88c111c623cc42b954108a2164c8b34c07867e390a46ecc0711ba390e8ee84f52a8d301e7a1837711db02ec10184f528f92376106820f1e2208dc6dc80fb1c8519eea869161264913ce2f684f30d0203645b586a71e861a64348867b222e0dc245dc55b004a128423b847e90f3084410793f28bdb1a0443c85ed017600842ac88750842210a422c1ff180d17b634080d916d6170c8ee85ed108a22ec0f888dd11da477c467885911ed23be282848491bb1a0406c8b6b0b8607c4a83859328d922ee29c868110ea213c429885508a245ba422c845015a00842ac868110ea108426a8430908b1a0406c8b6b0b8614e443a88ef23de22ec4748853174a23cc3538213108922ee35a81ff22aa1144291884f0fc223722f6c5390d0221d445b88bf109622ec45e845109b207cc2f648798d0221e48c351efaa2e23c2477c53911de23c442a88ed02ee489a477c5390d0221d435a88ef24b245bc3a484510df6213c9da88dc91df23a48f7885290f302ec8ee80ad0042156443a842110f210ac26a850511dd21e606c8b6b0a9a155443c51878d0200842ac8875084203645b5854d0aaa10bc43cc3b10b4e51b229cc6810a7221e406c8b6b0d22461a477c8ef117e16fc46048ef91de215447b8ba511d923be35a85bf10ae23bc8f7c1772411477619f887d230a212c1a788a2a30b0d0c1ad88489aa3083c69d4ce58422083410781d703b247aa43dc211041e07340e8887b067922064608351114521e6340853910f20a5243ec211041e0cd419b81d910f71a645b54879841a083c2ea86c3050e07448c2487799ca3542411c2351bb914e6340853901b2548c5b546e7841e557a29cc8230d02083410791910dce23642ea828703a214e2373c6e70d6a22d2373c84d0d0221d446884550b92033405786e704da4aac45a487581ca177c5b5468190f61a0443c487389aa45e2340c68110b314148cf48438a0e10c2340c68110f2206e283919e8d03210c440885906ee3d0c43e887710e61ac40bb84db1a3e206c43a868123a309bc8ef51c99e860dda8a5c64f09e643e243fc0bb051521d643b81ff03e221fc8cd88428d0321cc43b86b1174a21f47a1887522da1a0426e887e90b30a2c106887322960994788820f1c3e03ec42c8db8a297083c4398e1f051621cc107820d1db603ec6be8859846e2162439c87706860d741aa88751102) (ReplayFast.packedGroup 6 0x20c600b82731062117c146483b9dd23622419c01704e64ad2418d119002e09cc0de828d0ab608442a6820d06320dc41bd8629213e0bdc0f18640904f06f419f8831104e20cc1b58f4303e220fc41d84db23bd22960fb957a9147005c106820f04360c04aaa488981024b3243cc77908b91b8e07d84348a171b8c217445f8a16117c00e801501121d9e2d28c4488bf142c109845f01020c5c444445f88be06f4108876705aa0dca3b3ccf310f114e60ed8d148a17142c22f820d0d7e14e42fb8d650d320c5c43f473baa0a43f229cc50b0b4a1cea285c20d041e14e42d2850b017655c2285c5390b4a1afc86e81bd002e08440108559041a083c20e8de50bee55ac34c81a3035e142c19e91a1116a229c93188d48a73083410785392ae202ec46145398ece14e2445c35119c122161ae8d22806b15ac01a48818c9e53f23c2c1ff0f09205e13e88169013188c404487fa7f206f243ec6c128cd0aa60c182a885e70c4c179486782262f6a42ec5672bed216e09a95e2830b07fc4704073830a01ca42bc6b71665215627694a490a702749264195832a302a428c1951971213e0ca8d069097065462d4849832a2f4241ec1951a1520960ca8ce890430654680481f832a343a070d11904e6005c070481da72612121d0c4ed07412066aa48706834307dc0d048178b66424a404c551292520062e494648f77038ca7847678aaa007410788c301764eeca8283e108ea46f441a84a3118d1cee46180bb232e2b3239cd50502cd1b8e21a84f5084114e6855850b0406117c0de801711e622f429c87450e821c5438e86e311be47d412488ad06d2084c44946e38b26005c00e820d002a4fec86983eb00ca0224600889f04360c04122450b8a1606f229cc1bd067e1ac429c450b835e02ec95088d68a073b8c11b8d8488bf005c22f82491156084488388a70a1602ec8bc88a488bf005c139828b037a140c6f5836f042606f419f80171126221c92d888a837b005c139873b0e7209240de86e3051506f622f81bd22b621ac43180170e720924107873b1eae06f422f850b1eb6148c7ac47399156117c3b380bb0e711d9e108820f037a4484453473b88be06f44558739017608441079121114e0d0c45a473988be06e40de850908bd1c8e46b845111a11a0606d87128cd70844106812d025e216c60c88668a6f1acc724445f8a6e212c33581bd08be1cec27f86808cd7084410781bd2242461229bc45f037a14dc8ae91168a6f19ac108820f037a448401080150a6e2072335c66b01d21a061078021002a34d229bc0bf0a6d19ae1a78211041e06f4890866a84ef496485f827688bf117c1078021002a1a041328d350422083c0de912110411a06108820f037a448400b82490cd721241ad88a288bf084410781bd224219ac451918508be083c10881bd22421b8c42e466b8d020d3c335801704e60a34371885f10d64964931874110d21c748fa886522d2218a371c20f230d1a063358853002e3dbc108820f037a448400b854d041a1554425918524b2498c6248edb0e82214438e864f108247d411a82390f76213c7a38f5d1afa4fec1f591d68cd7083c0108015017e382c340820f2ad914de107834f1c3d117e00a8021017e084410781bd2242461470f41bd802e09cc145876708be1b8c0de8537104a005c3918801049219ac39c48019092137445647239096137445e466b904a1b8c0de866b0ece14dc42b87228ecf1b8c42b873b841e547c70f47398dc614dc42b8825041e3d7c2df885511e11c8e00b86b10a721d0438e873323ea45a445491e7109d1b8e00b820f10ae1b8c139887f1c3d1b8e00b87230492215c1078e1f1ebe1b8c82347238a6e229c00b85371146209435881bd09aa215c139820f1c3e02b405d881d0522470c28088ad107a114c45491af114906f629b801704e6083c0de87230e72382c43f88a68e7314dc391885704223e2c75882bd05ae2212391c1bd10ae005c10782491ebe005c139828b0dc7083c42b80170492209470580fb01761b8c3dd8862837b14dc42b8825002e008410780150e46212c4248249037a382c05f80fb0dc61eec42041bd8c8e1ac465a81bd23c11c8e29b8857104a005c1078767114609240ba91e71eb61cec39c87330df61c8c40095c919c2207c45f881910111d9e412801723461d0438e873323ce205c1328017104a468c3a0873323ce14dc42b82110042005443e80bf0ece459c710888490fb14dc42b88209033215c10780151876458c70f48178a6e215c00b820f1eb647d44548f5f0a6e2094010820f002a16fc70588af017e458c61d4809a3ea22da29bc857104a08441078f43066a20640bf88810a6e227442381f109b647445d24537902e084410783370d1a0cd40bf8f43104a14dc26a915f0cd723a426e88b08a6f0844107833502fe14dc0568017110220943588171066e190c42b820d241219ac420821b10f919ae8f081ff03ee214cacb88268a6f220441286b10422083c19a81cd066e1a34321817f1e86215c705853723c219ac0f8880910821d2c1808d228a6f1ac426a85370a721d0c3ef88c0902f220441286b10422083c19a81cd066e1a34321817f1e86215c0108015017e205c70587430fbe19ac26a853711832304474c85109ae214a460c66b1e6622c626d88e89103083c40c889910ae083440280170436)) (q (ReplayFast.packedGroup 6 0x2c8c34984d50cf20cfc28d8d951a6a2de469884a30e3634348f8845306d613644ef890924c60a244e34d95a9de27aa698d32d12a1343628d830d14be13644dd4cfb8e3613540ea81dd03661a4c35084851c4a4f9431c4ceb807a4c040434b798e36135435281e30d2607540b38485259e17da5baca6509ae297a5b9c019010d2d869d389a88e37135434d869303aa077438d81b30cea2c8e28c851b151f2a3c5bc8b7109b62822547cb75141a135c503471b8d361a4c26a86750e36307c28c851b0a3e2dec86b85bf26c62d9a38dc51b0a3e431c05684d50d4a079c28c851d03aa07745b99331265e2dec59190d716f22d8c5b88cfb09b6191450481b5067e2d845618d31164a2c2413a871b151e091c686828708724d625b0c2bd19112c8e28c851b09aa2dcc9978b7b26622c8c675851b09aa4cbc5ba932b0a322dec29184a31bfe078c5068b3f135e4c5c87e4b23a6561a4c3508d951646128c5b084d70f5626ba5b0c6930d42146c3d589a89647146c5ba84d50a3e381c26b85bf16c2350422886652a1e2c8a703c1d503ba147c5b38a0d08a206d419f950f16512dd626c84dd16e9365628c851b15832b045634ceb857a320a5b9c51b0a3e431c26a869b0d262dcc67d86750a36147c863851921ae2dec2df8b6708a233aa5b9cd950a32146c28f84b116e62dc45b084511bd62dd46ffc5bf1a1937ae26a932e9b2b135434d86931a3219d46ca4ddb8a32146c9a54d958a32146c28f90d716f616fc5b384511a0536261688d1c97ef362461282bf17ed362616882bd191935ee28c851b0a3e2d845b184d9140535e636e88b89aab078c28c81d50a3e053c0b38baa9aa317fc3008c79997e4cc463c4d35a7564ea2691c505223528ae2608a2a89d313a48af48b7a9da27a2247c621091d0e860c083a1077222da68ac03d2459343e68785a516832d0425189989a1f16945a24d0b83520232683c3b116b534062b993868d9715bc33086cb075518ae315813d09392b5e213941e95832b0456149d593aa136c56b4cf988d60f8a677c6b122d933a6327943e99c3189c31d4cb9825e4dda65ac2011a4e463246ac4db11a932660e8907698b700544314c4998320f92607c82302cd302e02f93d697b7168c2cf855c97a3136cacd4ba58d7222025c5c64f08e648fc0134b5f840602ec2838b33915a06ca566c68d0d3222442fb48f39e7e09947c548f181c6009a474c35b22dd2386282867c91bf02dca0548db8402075c0d880b1016e208a46bc46b24a613bc83c48d582ee4534a29945491a34c1c22595d69197115c0fe9060918f1154a2848c58aea010421283e7077d18ae24d92450c560ac2460c425218e027c02093ef018243142788bd4917f0004003812488d3042c23448bd8b4222443bb818c917300b498445898b1256ba45bc50703020e8420380bd085922d688c8c0e8a9744642a54777a2321dda270d11909c1062688c8188916344645af48afa23247f2456d11923f522a688c917c8e6b446439a48a7a232570a451d119239d228688c95d8913f4464a7f489da232526a0b2d11902c9226e88c921a9133446491d4897a2324a32443d119251d220e88c9290908f4464872483fa23249aa41ad11921e920ce88c92009023446440845cfa232173a418d11921c120be88c90c2818f44640634827a232416a411d11920b1205688c905c804f4464013455da2321572336d1db0cd9204e09786b719dd12f630484bd08ed1c0e108820d05a20af4779455b84220834736445f880e1a0210ec6bf23250436462957f1195005600a845f062e22ac08680fb107d043600b810d0436156a086c0150422083488f845f037a005c381824904c6225c10e83691e860432381c8ab041a083c3818ed9047a20cc07d855a8e0722ac1078237046a35ec07d882304de38222adc20d041e208c132826f1bfd117e10980150422083422f911f1106228c443445f841e08440de801704e60a2c146845f06e20decae381dd0ca20e142ad85f321bd183e2b5904e8ab706f400b827305160a3422f837b0d76183c2fb42efa59a121200ac01510620bbc00b820d041e20bc10995550436220a279c4d9244d08760de889706d62282086c899108e34bc44e4015802e09cc1458215056e005c139821100420834107801509e603ec146845f018a209c2ad8d951bce35dc6c58d5f021a180410e821b049609240848c1910261c0a2adc0170422083410782651ac635e46aa8d8d04360424300906b0e5243643ab87ed210a20346bf84291b0d043600b855b04220094106820f1b2a379c6bb8d8b1abe180410e824b04920424381810d102a376c7a18476904f085415b8017041a08dc41a824904ca209c73c814f1e6920d6106820f1cd63b94106820f04223b5c0a7912f106a0ec476e483f841a083c7808265106608dc11e9554906708341078d7b046a358a279c01704e620cc2799221051920ce00e8015107e354444d80889047083c41188329137005c1398b8b051920ce106820f106520fe106820f046e5514419ceeb04c6381a279c01704e60a3441981bd067e005c00e8555041e45848de84f3117220fc10d830107161d143a085a50e5e1c741f1928719324fec46d4833802e09cc146946d0d7e20ca418c01704e620c4145482f913620bc185888291370c1417e882a907f20bc44d84a3113d) (ReplayFast.packedGroup 6 0xea43ac86df0db61bb402681e303aa2e4c0b385190a3a147c5c78d0e972700c41d4874f0d8e092c9758237009a14640a780671726128c55b893906260a2487f8bee9727092c28e8ab3126a0f2c18982890a7e43fc8808c42971f002c28c899f00d6114ca9446ed98d61bb4659857304964bac6718237186209946738c5304f243fc16d82e120e231ea376cc6b00161ba42ba86ed128310a483d46ed99aa079c0f185190a3a07545e5810101d624e449a84a302ce23f236dc1d503c62fe45ca81e703ba1b6c65c8c968db700bc1258b8f191e250436d86ed17264bcc64a4b93801611e43744941805e002c37481e703c607540ee8d0d1856013403580e9192e324c0758bc10852250423c848919292e3e1258573227232549988c9d11ea31c24e9c02f046e4a6a47ac56f13a51d962b48ccc8ec7092c5cd910117611b4e9988c468953147428d8b9321a22e7a125c24b19da4cd425488d3090112a660282d119cd092e47a93350496304c6168ced19621d8c2448bad17ee2e3c3b284a908720f1c022804d0da512a65d6800b0dd2146c28f84a905a22fbc6048bff257112a600586e90a36147c2548cff17ff0064211841a971f33441688c028ecb34646064763874a1202369d2b9171d12a65d68c1f191a310c95c933484971d843cd8c1318e632c45fb824b184a2ec40a784a884972ffc5d682b705a215c42ff8b8d04964c8c5f7424b809a1d943698763072e15fc11b86ff044616a4139824b28ee2fca639ccb118e5304e68d8c12996333b499a848117fe0adc00586e9259e14146584d1b85a234b268cc2d11a2132c6283837a97ff2ffc65882cb18492ffe1668bfe9a1b00bc025823700dd2ffe1688bfe99db118447a4c7da66232325d6cbad18fa3272669c01f04b931f61688bf8983f0a5c5fb4bb984a20cea5d6c2c5058e3092553c2651a8127565538aa909ae2ab24e9c2c1225d1fc64ea84dd09ae274a126c51d0a3e093238dc03917721d32126c58507c9087e10f830b060e263210fc95b061228f2005c6a10016064e349863a8017064c28e851f0016449c67385710a36338c330824d0fba1f2c30a821f0bfe31ec33cd0d119ad093612681930a3a147c00591270cf2339c6718661266a161c38d85a70bc615c42e087f10b56334a33cc67909aa467a0c9c4d50cf2467c0c947a5817646e238dc4d50aea12120c9c19309aa146428d847f08c223d46f594e2832719e426a919f09aa12140c9865f19da1e9438d8c128f4b064c00586930d4218e41899151175a161c118801b0a36147426a847f08ee17e463e8ced05a619e41db85a703c6075495782b70a3e449c28c8d0f16f21e949b08cfe8f4b198460f81090f4a203a5d6cbb10cc22eb20c9c4d50d361a4c33a819299f7161c2d3419399da135424281930cf2467c0f185190a3a0754957871b177f2d6c67d89a28e3719e426a919f05a60adc38d818f177d33b626a851d0a36537c16b4c7d8a3a146c28f801900364d0c2104c7383c607540b34c6b8a3a147c2b04c5789ae26fa620c0391a36049a5c7cba3171e2e7c616c48921112efe28c851b21624eb426c84d71401249e28c851f124d23d628d851d17ee43446c48c10901b148c5a247f1a67e4dfc62982691795087e2b882bf2aa5002e005821f049b1354242421f983e1a4c34d84d50cea30943308193982619e428c8d070a463032005c00b0ada15c46a0400b806e135499a86790a3a146c28f800b18863504686933117ee09bc1328bed275e31bc1cc85ab013a064c3869533046e2ec4a09803d01f6339c14a828b0afe467c68b86ff003617e423b4193a662323408486ef024a049c0c793ff1762053c696400b89aa002c047c46108fd002e16880370d261a6c26a8675001630d4620933118520424300880d0fda1fd486c86ef053a049c136831b031e0ddc616400b8cf213548cf84d5090a0b44349869b09aa19d499a8d19049a198430e8661046e0b4417c84d50fda1fd43f886ef0fb609bc10f800b0a8217042f1847f26622efc3d48b928017234c33c83b7011e002c990842502ba16ac3e185c10af231ca0aec51d0a3623d2047c0370a3a146c28f8127271a063c0c9814702ba023c473857f0f8616a42d5842111eb31f48688cec91cf2f2c9ff8b9c811f023ca1786c5009e2e7210fc2d1006e09943fa86ef0fda436433082370212180497d8127271a088410f819302ba1b140478c5682bb146428e839711ce057447a4c578a36147c3e1930d0b5216ac2108c56849b234c16880371912338c0848601072e013c2bf86190fda43643e186c5053a0934047930d18d534661688037042e1c2c3e5861d0cc24adc644c51d0a3632248688d189a1b135423f48b7916e280267dc4a316a132e60a781511729320e21c8cf096f331f463f843918f52c8e99f8bf304ca307a546c0372ab1250e2b791328f4b1bbc3fa85710c311c6e6968c830ae200dc084860126091a2e0fb8cb8887b122421c848b087a1a2c25c46798cf21e9438d436d82ee05e4504836d16111e9628c86a11c4a2cea33cc51b19f61c6c5918d3516f234c433c8ddb1b2a04bc25186b726ea56f44fa467999f634d428d8b791a6204bc2518b231af61c6c26a869b0d2614644a68679067e365468687a523e21d143a484530dea05646ff8a071286064496e8289151937fe67d8d7b0d36))) (q (q (ReplayFast.packedGroup 6 0x186c0f6923683cf1a4c0ea856f00720ebc3aa87cb0e9e1d6c363851f03264cd4a0981dd049616b499f815d0b56079c30d853f078610e4002c401000a0f220f3c69304de07542b78039075e092c00586e90cc62eb40f3818f035e4c8462041e78cbe16b43a8877900161ba428c851b0a1a16fc28f8193266a504c0ee81d5074a019499f842f02ba00f404e808d11ce03a40f3469383aa092c2ff95348b5b1b4c62e450f97da09a49d743c383aa092c1268cd72662502463d424d83aa0e9490f41dd9a0a09340ee84891a06075412593311a2231fca048c0c849b4cd40c9851f282633520eec24b00161ba434985190a3a1a840ee8abf15a2141c28289d115aa47a43e0874b0c76092c28e82f928aa2a920eec1930d261a8431d8639062645440ea8d11186615bc84490a1074d07560ea800b0dd2077421486ed03264cd40ea81dd00161ba4282850707da0934214851d0a360f0c4fc8b5116962c541ad86451a5e09bc45943c383264d1c2448ce304de2f2a126c1d500161ba423c81d500161ba40ee842917ad07760ea81930d261a84967863883ab330c0c986930a3a1a8428d851f03ba4c6465981d50c7618e4045952f049a0c4c8a88c2f0b5a0f0c4cd898112b6122410d8cbf0a1e25a22d6c6930d42147428c81dd03aa18e40c9863b049a0c4c8a88c2f2a5e022c28f93191966146c5a68aeb14aa122410d8cbf150e143e23b8289087b15442a485a687870c4c17c8b95001614745c784a314a22ba410d8a8505124d54405424d849623f20f1caeb04362a1a0eac1e303aa05a40ee824d028e147c28e8193263232cc6688d511712092c28d82f90902300c2308c79087a2ad45598ab107862a7a21ec1e303aa4aba1e1c7630d6e0424125800b0a1e1fb43fa90d90dde0a740918179068a192421e9066849b092c34985190d421eac55b41dd83ba33446a8819304961a4c28c86a10a3e0934565863b0c720c4ca0991510ec232ca126ccbb03260f0c6598057049a4cd21e1c1dd087232dc99f8c4f199a092c6688d510ad216b41cb86190fda1fd43e1879d078612920eec1930d261a8428f863b0c723894a098cb319761a940ee851f03261a4c3508639282632cc31d8cd11aa2092c36d831322a21d8661793510ec21f2c3b1c7650c311b6e125851d0a3e25d42518ac88d4b064c12585190a3e0c5c04081dd124e578449241dd887232dc99f8467189e33341348bc883271a840ee82f903251a6e2ff8d0088cf002c374851b0a3e4d4a0f3c43908b90776125800b0dd2079c0ea81dd1746119c682869b19861a94074810108524dfc6788d2d0ae2550c9ae84390016146428f8b6326ce2c7a352c6ed08ce1a6c66186db0d4a336a36dc1e303aa119c34d8cc300161ba40b3937f19e210a45d18d050a32147c21c89a5127e019c9f6469b9746092c1d283f107824d74254c23725d5119e5d1933500161ba4254870d0d361b6c23346ed97ba09bc69446db84962fa411b8c371a5209949c08c608d3734145d1933518d6336c017800b0dd2079c28c81d50a36147c0748101015a2e4c6618573075e1d443bc869b0176109c6948cf104da10e45a18b4513ee513c22e469b8a36147c8638c83166912a65d19335005e1d5c696857100161ba41d784679a52330c5c9826f17b907760ee8bb108ce2e6c01d848108c212a4300876288cf15c400586e908f22e345cf85ff02161a6c2338489173a1a9646993348d3717fc1258783226d077636d86ed04961a6c34981dd0d421a941898939117e18e429d85f90c0217fc2cf8aa7029e274c5918c81186a08441698bcd27a22f6c00d8bb905692c8e28e851b266211dc9c78c28954f147428d937c9273309499a85a5154e24e468848bf8d261a8431c8e25117e234c12585710c321fb43fa86c70dba0a5400586e903ce07540748101085211e45918c051aaa3352591c02f009a01ac0a78b23182212241e348bf8496555c017857117811a9612593350b4a00bc45f8aa70ae21a946a88bc18c321fdc3878217046e46249af46a58b4a2a9c2b8802f04960ea497591010eaa17e430085ff0f96187400a8bdb0cbe0a343528bad04da32225d6cca5266231d2352c6a50d36079c0f181d503ba0dcc1288287067a059c9914aa784963344975823718862a9c86d8c6e917f164c46988bf1a22309449cc3b11aa922fe00586e9117e17fc23c83b11a06355460848bf8ae200bc125800b0dd2078c0ea86190fda1fd436386ef0dba1e740b3893926ca092c00585190a3e053c45f897512f225ec871806a9273092c49c814f17c124e6125851d180a30340268489078e12942288ad28ddb1a4c35086ed0c7123f65d689708ddb1b6c0f381d50dda02b447e8101049614645e08ab712720c5c4cf806714a92f06125800b0a3a202c54f8b8f862e24d658a84a3131923f6056824b03ce146428e81d501d6040449c89351242128c18b88fc8ddb1b6c5ca86ed00161ba40f3851903aa147c5c78bd308722f045e48bcf0202108caef4bd380161ba45e98b9319752f0600586e90a36147c5c99353196d2e5612585190a3a147c5588b45062e2d025c9c42927c92e3e01883a90eb21b7c36d86ed009a146428e851f17262e545c7814f16462d045a24b239646303421c8c08975b092c28c851d1566128c55b4b8f8a3e2e3c4cc4b95828e1b9c0354b938062) (ReplayFast.packedGroup 6 0x2d7c19285510a9e081c088929302c211fc5c58477003e0454210825f258a07a4079843084bf00fc1f6808904aa160c949847f0aa2504c0668555259e2e2c23b811502c2420c3df869d16d20a32088c0890b06161c6009413019a16042aa8551040e11c4088816108fe1eac12f838901b2186c542425f953e484c55b80890aaa2d7c0b09413019a15442a782070682154c12f8883004e11dc0f4869d247d097e00f8bc304bd0d062c085550aa2103c08a8473066a43a41a0851917b2329c2918ca0881f220c01384770166062420780aa82230224103811088e302245af8375070a504c066820708fe044431b8470973b00fc1f6808904aa161c6008bb9259e420c2aa8b5f064a16042a88207172a10a427c84ed178205845ce8375070a2f2428c4b9d811205841038b9c97870e145e74b9d8aaa03dc5ce8385173e07a25cec58121d214649538b9c9783081c0b48cf303ae04cc158837b0672105c9538f871f4a3fb41648ea8977300fc96783ed2106022412a855516be0c942c185870b02154410380e928262f0c5ca84f909da2f2c84a81690266208c1588bb917824f2a5e5c08902c2160c2c385810aa2300431b8bcb07c20e14157837505752f2e2a882070d3a43a45e582b102262f3e07b81e897971a7415d8bc981ee0cac0f44bc3807e0fb40448209064a09542c3803f07da02245e1847f279630040dd4bc384aa16041f6908301d2504c2ce8bc184262baa238d0a908e12eee64f82d1057a3e6a5dcc01f05623dfc1b8864106f50446679847f02d2044423b81d71046103c2684bb597620b1415c8e8e97633a6c15e8f809747380c11a8e2c9177148c858441795722ac42288ab6864b0fb4841803f259e09542aa808916be160c2c38551040e15d41928317255e4a4c09982d905aa0ddc190897505190c961f69083007e022419282550b06504c9218161259e15545af8581040e105c45d8ba2975b198c1378e6093f7137426b89fa9747160c2aa820701ee1a840f4889921d22e7e0c38a818306009a45dd2cf0d762e54674847f08e303dc1e1441787da1a5434e80fb082e2e5433a4417870a0ddc5cf432587da420c01f82550112160c2c38551040e42540b481e102661a8416a82d9064a0ad212ac3ed0aea169c2f9803f07da022484185750b4e4b3ca0980f701f60a2412a878b0846081c06686bf082e2a0431a816108fe22ec2388ce9081a130c43f88a0917711fc1e188bb070a2d7c54cc37113b92a06679863b0cea21fc35188a7081a0f0c23f47ab837611fa20bc317255e0b548a7847f0c76434445384171045095601f83ed011215d42d39083040e1afc96782892362300407d887d08622e5427685070f5607840b0813319e618ec3118a8105aa453c3b288a71046095444f4a818266075c1bd82b106723dfc54f8ab515022a649318ab68f574abc0b4837b0c6a06f45d186a1159a1eac4eec9dd1c3d2e8e1c2837b173f27745cecbc304de32ba5cdc57507da111401f8b22972b141496744998932488a5c7c13b02312e361c3813703d12e269fa833696f3080c33c4b69840e03640f44b51848a562c8a14b238e0e5682575ca57122229543838cbc95d316e410788a695931384a424aa7a22210ba403c1770d5a0d9c26d924b100e4532542c47701c206240f449d1864242b24bac83512d30384143493f84f21e2a49cc05d00b207a2493c1d9218a41342eb844c924b0cb40f448fd8ae64d02473c2c125f5078e1c4838703c62eda469c0a503d11fdea208b3c859315c415e8037256e0b243fb870f274122fe53484d714dd002e0058c0a9167002c9164831801634522c4c00b0b111ffe00591468ffb002cae846f380161bca3e0c00b19911eae00587fc8ecb002c5f5476380162da23b0c00b27911bb600594d28c0b002c3024233801608ca374c00b22b11b6e00595dc8da7002c89a46a980164f4a352c00b27cd1a8600590ec8c83002c32046078016181a349c00b20d919e600592728c37002c93d45ad801647da29ec00b2245147e00587fe8a3b002c884451b801641ba28cc00b21bd143e005883088cf002c85743e180161aa20f4c00b03d10f0e005860528290ea6453863a853700f49c1424d88964892125c439009a079eaf5845c83bb002c60583e083ab002c3c580d921ee4b9c2dc80a9041e04040f4827d007e448c4118027011204441f492950e0e10820c9c00b21ee1e2c2dc80a9041e010421290bb27de503c8398c5f252a062c101906d24cd057629e84008017002c9ab815d08ce07542b9800b03ba064c28f93351812504c60283a708721d3c363875b26da1fa45f786d717e505765da800b80164cfc233936f17762f9a005c00b0a3e064c99a941319fe339c69681d502ba00e41d4874f0f061d6c36381dd091210e4002946082bb092c0ea803903ce0eac3a7800b19fe34740ae8c7c8497079c00583fb08ce143a0f3c00b1a81057608481dd0016147c0c993352826339c21c824b0d8e43643ad936d000a310c0ae829a800b150429f800482bb0b6c8a8400b849a002c0f38c88801707542b78039075e1d3c3ad851f03264cd4a09851d0a3609bc349800b03ce0574233931c82bb077428e851b02ba1fa45bc84390cf1079e0ea824b2811002e13781d50ade00e41d787550f961d64378874f21b2092c00581e70c0223d408487f3053a)) (q (ReplayFast.packedGroup 6 0x2bce5868af306a22ca257dc35b06ce0d3c57d4ced84b2095c2a794c299cf181c16b4ce386aa0d841b189f28fa7025c2d787d299b70b141638ec699af077c0e8816899ab168435f859d0c6a0c5c287834106e53346052942293630c8415785572781262e4d891bf131532961bd8ca506ed333635285a6999311bc24e4a4392b2128c5214cc38406068c05b86a9183d32fe32c865517b532f61d894309977161c49c8c1e997316741a0850f06ed31be19e865518dd32de3028480853f0a7c1bb40d581aa20fa403c5bf100d32ce21c8fbe99631614aea4c75870a0f84233c46718e932be32a833c993f1a5c64f4c2590463092653c8a70c713296169833c9943186c23b48af816222ba649c5b71925327e2dd862c993b043c5e54c978cb650e2418c03d288e20c264ac6ed0189311e00c8c4699270ca412c4c8f88161c4a646c00b07c5322610181b298c319c46304c8386ee1a9c1b84433864e43dc1bb81a7086531061398017034602dc6204c8198c6009a63fc6b90db531f62ea8273002e0e2435f88a707c128ce1818a3298f714741184c7985d20f82315c1bb0c5531d632a855c98e7135c69f4c71892e07a247dc1f911f531be32c855c986330c46af81511bbd31ae25d933c98c319cc1f04c5f835e023262ed267267918c619381a306ed18b6318862d0ab9314e13980170712093c193882303d1313e2da83e0988f007c0a24935926a2c62621c60b0cb931061c4882316d130de0de80c718512be62ec88352822097224cc05f093127c64f8834f15f130d610081b08acb00c42b292f498673e947d1936d1f4130c60aa814d1d9530be6cc950b1f4d30ae04d948a846708645db81e9104e08ca614c6b90ced30960c181e8983f08c4456882703d1304e50d836314b130464568bd4981b1adc0d04c0b8ad61fe63a987f8981307640e881b4980b0d741ad8a00980706ac0d281e897ff14fc2cb474d829e1d348668070800b1b1c3ad80050f852fe64ff835b16352fde9b9835b06ba2712395c72b08b92fce3a993f097df05140f44bed85a24baa3e7c2010f9d2fae7d782d11d2d21e63a8843910f102460488fec97d3229c2874be790461f025f0c56523c52f760b181610dd92f0e0b1816103d12f06025857d25f12eb637680c0972b22b40f447d581fa03d40f4405180a251aa12ac3b104a91a8e2b3856d1ccd1a563bb8b9c8ccf208c84c46658d4e143a2e8c10f0289131e333866520790e6e2b880372635095643e92a8836f02cc013410b8d461a5431d40cd8c4e5242048c2d11d5100361f69413019a011402a81b7172a11e4967842909f2108c0298475098e13b400d80190a0e06345d685d1178602440068e4d0faa3962048cebd1e4e40ac12a9014801b003480c826b17820c9c5dc400d81220e6c3ea84891d8a40f4019810b0bfe00325e1d41307da4084816901b1cba10e49cd8b45015e2d0403a89328ba32f0c5ee826504da09bc2e88e1497bb09bc7284bc397862f741378e4e97bb0994136826f0ba238425e1cbc304de1f545dc826d0ba30c9c2e84bc3aabe09b413783271c712eb65e18bad153a2eec1918bd79d560b447fa4bad975a46f25e9c51905a92eb6196832705ae2eb455d4bc39cbe09ac8de83271fe5131e0ea80cd036e4b3c28384f908522e542ba83ed150a0154028801b0a7a03fc04581631802131c14a828b0bea0a1c5e1837b17963dfc50d8bcf08e22eb47e782351e692eb65d694b2979f394c5e4c26f2065131e2ba83ed019a01540ea853d01fe022c0b181b7259e108c2838b9500a2006c263808b18022a1414a828b0bea0a1c5e1837b17963dfc50d8cf306724a9c7d182351e0d131e2ba83ed019a01540ea853d01fe022c0b18c012826014c0db8475259e108c283842908f22e5454280510036007414a828b0bea0a1c5e184c717922f2e30382b097930dec7bf8cf306724a9c2e8826f17833fbc3ea8fde8ba32f0471a44c786f6076c263863b0c46229c15885d1254e54947f54bc385aa0b6430389dd86420ad2263c2c72545076e72d826f2079075606681b7259e141c2148b9507da00641c2838904ae0ddc4ee41b7898e03fc06681db0a7a1a5434e838501f60fb496784310cea07545e181b713b92f0e0d98376917b006c00e80190b3a22f25e0ce371c7a1f5471d4bb9977239341318f66977309941378e0e83b7131c07d857507da2a14066805300360074a0992cf03b611d431188a7086211fc2068476950b17cca5b41db898e03ec06680530036504c1f692cf0aea076c2fa85a708ea154423f8477098a10c20edc1db098e03ec0668019259e0f845428431173b16d42104a8583b60f842648430898f0334029805128260fb404582950bea17cc542816308ea11fc31a8b9d03b6131c1e14b9d87da022c5428163007e2e2a263c4c70a712bfe4958aff08a62c0a199c33304b92e2e95986e896a33f0c7d286671f8d2a1614a83ed0116033402a805300a20064967857502d20804542828a95d3348c2874a858be617d4143925508622ba431d492dab1a0e4a3d5c30104362d422c1d4fb125911c649e8b4908a6341a207c77709a10c96300832486830e1444883e0864b15a43e187ed25d90956244810b0bfe4b8461640cd84aa1674066425f84da04461358e5e819b2ee45ce803f07da022412a85832826033496790830aaa) (q (ReplayFast.packedGroup 6 0x92c66a89f287330a243c585a5064a027c13285a10b3a35fc6a085f314261a5428c92212a6208d468c4325884a4f920b2c265014609b42d0859d0b4a1afc01185e301d203d414485f301fa0c940b2820d21fe469c31486db001e006402e8939068222f496080bb03460efc52d8f56864b2edc9648c5118aa1cac62c424b8ada099476e8f491eca0b1caa141658aee008c07e85f30512099405193fb04da15b42d0859d0b4a1afc2f180e92442284c1928399005e3354125804127ca2e4c05d80b315d205947728c33101a3b9a0b2d385258216dc8c086db0a3205948828efb11763bf2125cedd1e0a3c5478b88530496146477b439981d20e6402093e5172602ec0598ae90b5e4e1496085b723021b6c28c8165220a367c45d8da0873336fc6b4872b1b790c96136826501d20c9466a8f211dc63c2442985191e5e2bec77c43259b822e4c12c8daf1b9a37246b78dd325820c841cc85ab0afe37641928d928aef17cc14480a327f6169401185e301d24884136826525761d643a8870f0ef2372c22e8d19042621e411e823718664e142bb85b70a323bd2619cedf08723b822bbc237047a4b0442983210a323bfc2bb8eec90f30e9495d87510ef211743a786c7007621e411a8d81270a363c2db8519186536066c184391b01363e9608853064214646d394071b1d346668c8dcf856e4baa6e5c03b04da15b41328dcb19aa3c847718f0925de214c28c954e9b9709b412c8daf2582214c19085191b263764aa792de9817375c6058dc49b2b36541308bb91b123f6a6cacf631dd636262b995e49af754e47bc4d779ee609847f54d6d87363b123b4cf231e4e10e422e87690fd11f4e3e98fda9ad7358c01795371ad601b436f875925764004801872b1e3935ae10a82371e3a3c8c79387f988721fe26b1cd771b961cac6e74c9fa0164064ab38f2d1bae15cc02792ee94b708340748c9f0a720cac6be8f511ea6296c7aa4d5580820ec40624d4181f6358a395d36d08721caa43ccd691ad635b401d88790755345621c8d0e99db00bc7758f671ed608dc1254cd584ca45cc11b8d148b5f36146c08d871b0616ac21c89f719aa13745a240978b5e025a66ad56f08b9330e1bd8377196f0b4c64b4cb38ad619848484097812e10e4832936c992714f40f4816119211f4e3e982611ece3dac21c8c0b8ea64aea3e9cf5f1fbe1f4c7f14c01858e421a5dcceeb04c23c4238bceeb04e208dc38b8a112a5a293a59ac0fb1b152bee11e82c72a790cae10c8bb719860caca1249878096261a4f9c2651dbe5554026823d29ad261e11b94d686570cac2158c6106ed09661328d8483ab09946bf40a381f6008e2d28a13004654140ea85a10b3a17d42f98289130e09644c38b350b4a284c01181e503aa16842ce85f30145261e2d285a1166a2bec0ea8bb9004634ecaaf8a13232e0794a82859d0bea17cc14480e9244246f423a8c010c6a146463a87ff13e61ddc10186a92816059c8d383731a1e24d415b84392a3a261c0a78e7522e63af2600cb3515f6008ca82847503aa46f49108d3b0b4a340c0b6823d1a212cd62d28a13004607940ea879921aa27cc3148635220a340a57dc5a51426008c8cb81e52a0a07542ce911d07ba1aa431389f2814718d428c89f30d2a080c051810084b3340c0b68258953316d432e49f38b4216742fa85f318ea1ffc65c81e386a2387a011c5a10b3a169450981e3282632b49658057187627cc01f92cd0112102401149f393e6078ca098c3b03aa169450985f30bea56dc28c85b5196e22824f9c1e30b4a167496585f519c1078e2d28a130b4207542ce85f50be60a249fd800d03c618d49108c7513e62bec18b8a992b6e221c66a940a95f750bc34a95b707c127ce8de91b1085e350459d8c01248a1c764cb84a3166d078e00685a5142607542d08289236203fc2ce85f50be6340c0f1871d00f6565c8d885a50b3a1684681871d180227cc6a04a13802a21824f9c7ab0822279e45a863a8f57208c0b4471dab02096688286db0b6a32ca0f1c42f13ce29320eac2890be617d43c58c3b048e083c2d0859d0b4a164c38e82f90c6a488463a82590b6e1b6c1f081e503aa01942178a1303c62a0c3d58b108e3b0a242f985f50f1630ec39085a10b3a169438e9505244205b423a89f321fe44146808d311a2127ce10786db0b6e32ca390c20f0b3a169467683dd0c4e0d0238ec78b0b3a16942f991b1280a0034217871d166a29344f38c0b1a351c763c5842f0b4a46c403282470b262cd45268a83162247d4390871d0e2a1d044f38245110a34a410d8b3f192631fc57349e7962255441808c0115cd0d4657d89e713b60d444f9406b80624a5c0354d519a0608f469d4d4180ca164c5268a8316222cec3d5c7ab15cd32ce1c3855d0c5a181ca574739840e1ce2605ccb31f75296e21c8c0a942728fc5308a5b2166284a69fc2371c0534d62db83e0822304447f94d319a623c0411b826f1c0134c66a4826f1b4934b61358e309a5309b41378e289a3b09bc7da4d1b9c5a09bc7e34d199436345651e8a55149e28441aa925a9a2702940134d1194aa256c2518a5097a70e141908bd29a0f029444b4d05870e050c492908a9a07377413782651c1134066898fce99ff55041368de499e32cec8b78b1086972bec1a544bd897a1202586c229004d279e1a1835d13cd) (ReplayFast.packedGroup 6 0x42c5f44cc1822607a201acfb31f7238bc7e78fc1006a3ef24f3c6bf13cd260e4c783011305265626e8b3e8b9b17344ca4a339466259a65cc2ab066d191e323838f8d620e3a64fcb5b13fa2c6466389fd23ca2c0a648c32f05ad2c1e40a849e868b0d145834c8783f2263a25ec4bd090931d64e68a9f06be2aea633d1b1286e0e7a62cc7350a31315678482371b5d162e2ea858a98a30b541b582b48837029c20d4c3b98ea0ad2619c0b1016e009a5bcc37b16f20dca0f8c1f10725309618b82d89817080c07b807700fa2e521bcc379048233da602c20301760402600cc01047e08f46db4c019f5609046cc4a43948608fc11a8f0e97df356411b8e70978301042148c2a976f060c44b4ba98ba20b5a38fce1d06f5104638f9481004e10442ae4b9f9f9a09046cf4165915a05925c8c23d046a35c25bfc6bf166b1e8c2fb451d976e147257dc1a30fa92bbe2fb90dd27b52a6635f85f30c6a0d02515c3e10c0a28ac54c4ae9814e009a572c03d1922309401342ab854a0aac18c48338672093c41949fba16227ec50084d916ad296e52c8a5509ba26e2105c20b0201290e77a82391f55284613582611c3127ce0eb80ab104d275e67189cb06ba275a4efc0a70ea527261a789ca930b0d0c1ad89de91d702c405b8878918b29641ae8a3c917b0cc408982b491770d0c1ad89c8916b3d6c9148e3e90f30e1c413802703d2044c17b46a99e0609ac1308e168b9b292c1828ae483cb20242e640d58176080c0f29505232e040435480d4901b02ec8cb8c888b9b26142e68aee901304b445247f9a2ae2c923e9ca43148d1ec65398967094629f238bc0a70e2e009a3b4c4850902069c25f850c8ea714f45f7472b89b22cea390c03f0f611c7e09e8cc88e2f22b40c183768d2b02ac456818706ed173609788a48b5f330451f4595914e0d022bbc38503d10f9613682651eb901a601780688273059c02f813907c91266132826d1db510362b3824a83ab07546c543dd8c3612021ccc6c90b29008e0118c44853300ec2be8298865709941378e1a853308e45f040a38ace028a144c26504da35f213bc2651ee1097e0d1832306ed028e01780a2849708ec5e042499c3e09ac5bf42339cb209ac7f541e784be38f20b2cb9f06ed034e1368e388147090497a40238be6008c06980a3118a0a240b285a50bc603a407d81e7086e302c1198387070a2edc47592d3046e44946438a2d053228d2119c0e90bc6008c2ce85a102ca0a24051930701a6231435f80fb0b4a284c0f3843718161e2c11986970b6a1ddc85d80bb19723652119c5a50d7e1b6c35085190c4e1264780816d244234448828fce83cf1694509878b013e23142d0859d07ba1a5431395b70d4107561308db881a7028c14485a10b3a16940118c3b223a0f74a5a80d303aa4f9405d88091142173c2dd80fd0d3a22f40ee41d58be60a240518c3b01a64c1c0b2802301d203f40ea81e7176e362447541e78b4a16741ee8627223a077435088bd034636520eac02301fa0a240518c3b01a6169488e9413260e05942ce8ba9166a092c0ee8261117a068c6dc40d38b4a447400c86bf299e1c82051c5a50046079c11983252b6e008c0b281d503ce028c2f985a504660c942ce809f27f61684509869505121afc36d90ff049603a4056824904c21a8428c88b524423c045278a11147a295406985cd04ee29346c480bb084e10348079011223622ea125cdc5175214646f38f0119ea3692124cc671ec6362c77587170a3244941618f4e8467008c07e85f301ea05940ea81e701460a242d286bf0bc603a4509823300824f9405d80b30656358c6768769046e28441248a3506822244125432b8b3a1afc1cc42338b4a284c01180fd0be603d40b281d503ce028c144859d0d7e178c074857704c216bc87f91a70c521b6c007801900ba1f4c19582328b5f178c0b281d5014603a46b545779ece3d8c6c58f6b0ae61fe21ccd0ff234e08cc45e86da83cf07549fd81650512169435f8023015a178c0748247259202743c594cf270a03ec2db86db0a3243fc7808a4f142228f48fa871f1ad6293438c8b93017609c48518c0483ab4fec0b282890b4216742d286bf004603a480c8d0901f617cc6eb804d1426075404f83250d2a402c2bb86db0a3215ccab38a2d1f8e28f417d908683ab05942d280e900460a2480c80fb0be607546bb8a1301fa03d468485a10b3a1afc0f393e5017632e434b824b8b7622d20f3cd0901d2327c87f91a7127218a436d800f0032017419541d59bae013468486bf270a16dc36d851921fe40f47808fc70ae230020b2c289004603a413281650b5e23143c5872b01f60e6446282650f1603eca2c93070bc603a412584370ea63b740ea82370096079a3a9c75307551cae14485af0f16008c0b288c5260e09940748f611dc603ec4c382588b5f0594144859d0b4a1afc0118c3b07ba52d42f9872104961a742dd88091141092e35f85f30e4203f42d2859d07ba189c88e9413260e09b413280e900161a8445e81a503464a846be8cd51db5059614485a10b3a008c9fd81650496027c106821921fe1a545db86290d4115de35f90ff0be61b6a125c0230b4a05941928265014603a4144878b04960e665db8b91130e23aa125c0e9004616949fd80a302ca0c94144878b013e16842ce83990be6284c34a85192442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce0f1807d00462ca41f7820f051a09f403986270ebe5214127825306ee1ae44ef407387de008c0f18247261e0c4c07b8b29089201f403b80ff01f60be48db85ed03d21d4c623861b1922134c30d847f129a0cfc26a807306d607922f6c247041e253419f82f9064e33440c481650c9a43e426a81e580ca07945e787f90716202c664874083cb53645d5838b03ca1d043998553161246fc5b8455389464ca45b641e587164d9c3a081e50e66262a1f7d30f01ee2ca4224807d01f6008c17c83ef03ae02ac2a98815002a217c435886f10ca43ac2f68c5a8aa70fbc0eb831303c603dc03b80ff01f61d4c30d91b708fe4c3c01180730ce61a9c338828d1c0e0a1a039c0250a1a318c039868d0cae0f741d987e70ab90fbe594847501fe03dc0f4831303c601f403b83ef041a442c0b286b90fcd0fbe594802301f603dc03b807d01fe46dc1f78c5b004e154c1ee43ef9652008c07d80f703c603fc1f7855396d251b45be43ef80420c4c98783ef199e168c2cf86350cc9078e03e807701fe03dc0de81e30de60c643148e1d0aa607a441380a90de60c6403e81bd01fe03dc03b81e30c523874409855383ae0bdc13c85532355204e03b81e301ee03fc03e81bd0de60c6470e82bb1652112498780fb00460be403281e9028646dc40949df8c7218145ed4233846609bc06946f381fe03dc0f1807d00ee2ca401181bd1892009c05281e906262ea43af828d049e4b4416b41e380fa01dc07f80fb1162078a124ce0b0491078e0de89df063218a40f186b90cee22a49de41e393be03dc07f8319004603ec14681bd00fa01dc5c780271c76029c37982e3066a078a71dce3b01552e3e660861b171e060c0f149df837a277c585d1031851277e59480fb01ee03fc03b807d13be008c14683131c7e06f4624802724ce38f4313847524f2075c5854e3f8a9e442c3374e3d81f603dc07f807700fa0c4c0de8c49004e1d4c71dc18703c5277e0de83b107de10bc2d1859f0822277a04bce811ce23a9404b8ea69c7339dc11c8ec29c6b08e47fb49df837a0c4c62489df004d386e70d8294957f2afc55089cf06be2b1a6ffcc5b13e5344e011828c96530fac622829507d636f4a368d13063231fc02b80fb01ee03fc03e887f1652302c17388271c6a22c2594c3eb1b7a51b4689831918fe21fc622828d00fa03fc07b80fb1bfe1c8402b806506f62ca417090db066e078a594c2f916520a1c70a83d3079e387405482bb085e204a71bc2e3064607a2409cabd1025344e1f58c45052a0c4c82b83eb0e42311407b80ff051a0faca368b6b00ae01f414383dd1a2638da667c01f0ea6029c2178e189893330416b4b299c2a0a1c0548e1d0896312255fcabf16520d944f54abf86ae414a491c923154225cc55f8ac3199e287271bc1e907ba12044f887529c6b008c146837316f2093c0a18e21050d38c612788269c4b2fec2254e21ab1e53aa70fcc61090938761718cc11a2607a2577caef085d386e8d4828a834f06b40d381e8897f121425f84809c33121424087690a1a385e23587529c2b18a443c45cda89616fc2e64e11842222b26e4c1a9034607a2660c10f198127c624b83ee93cb27944f84c4f92ae0bec4ac4ad383020c2a562c323034e0dd2185c4f119110bfe18582fe95672b644bd84a315a516d656285b492ff2adc4b884a3156516d64b9830d154115de240848517ca12ec9a142af8226043c2bb82ae897f12fc23b4307928e107a17ec30b060e0bf44bf45b18b6216d428c4b658c7a54fc6e44ac586160c1c4c749478b62313a4a2c9452182251c2298b64957b2af45628451158534665128a1f08a2289a676c72116d1087e676821f1a322a7a707d3192596176c3404e0998fe0c62703c6db18f538061b3835b15591c7638e8b3a9b47368c5304dffa8da1b0431e8dbd0db60c626f7c8ff135a115c4d54deb958a248c22b8ac29b8b37143c54b6380762d8a640c8a7252528ce0c484d1015632022e6ca330b9937762a785470aae2a9a6edc54f0a8e169a6e5d487103937261f587069b8b499c839429f85b20a7c16a4c918b6e4934648825c96c700cc01b8dee928b25145b1845516ed36fe34c86a7194936f634b868d0c7131de9718b3a98d710bc635843495e312f428c4983a50227f248ac35f15e123264c1954a918f245463b8915118e232264ec89b0899228e5058a0308a22822316c62d114531a655f812f12e5204e5508abf1586204c4b943418d7e0d020c9d2e7032522c60de88b098cf0fac63348bb86aa22ea0f0c1e1193931060588c4091b706f446d4b9b89e2493a0f9c1f321952da65cd800c8e070e245b444e98d7a13a22adc7030ab522f630588bc873f0fac1cf413d827a31a2039c65300e5365601188aa8a3b086428e48458b92211268fc35b1a3d19fe11d867e8c8f191c5844d8fa8de2982546c57d1519362e7bb901d1e6240bc04b90229b070b2c1668ea09b0300448874d7fa62a43426becd690aae20726b8c2d525a212026b5c481090a13c423b4cdb99b64a8a6b4c42f084213b421a4b7380222dca570c2d506e9260e57089829ac70c2c5544d419a820c2418389629a8325e41868a249a330c344b84d0989a611e42684cf7931a047c4f44ced843e286a66ac50d097e1202451d4a1114533265b892571611103e2698479081d331e302849e97d3) (ReplayFast.packedGroup 6 0x3e0ca71464b8d9e169c2c3941714b113d610f8cf321f213d43798717124225c455d80670c951c5e10986f39a22189c335c4330c7513d667990f9043e044c01184f512fe2aec55c85bf1fa6538c9f0837a8c97369c6d086611b4913d610f821309e917b62c285a689eb008c67990f91a22295452c8a570b7e3f4c26b8a5b27c2294a20dc96712ca258c4af89590b7e07fc2e495068227106c10f8113052a1afc31d862712fe13d227bcd9904da3692089c63d19e6042ca9f8f7f052a079c35f85a118fa1b6c30387fd05620944089833a88671afc14a441b883610cc05d821f004633cc3df81e709ee17b455d8b510fe2462c20b45ed9f5209b47e944f799c630bc109895a8867087c67987bf2b460e7220eccc10565106e20e953f19e6087c2199303052a1afc31d86db0c46189c1588f7f083510ce21984f59f4e09b47e74433955e18f40118ddb087a042c7bf80fd01ea330415882b30e3a50dc9228d0511a24c5485d441d8cfa087c0dc8abf073b38a41378fac871350d45314337866e0ce41278a8086b314346508482865b0e74240430b86b22c741b289e880a7014c145c38903cf344c14541e5a1ee112a039c26b1ccd014e039808b00460a3407d952f285e014c31481e50d724ef46ed843d1102079c92287212826480c5f2844a83cf0e7c23b8b6909010796029831300e6022c9878023051a03fc07b80fb285e56040f2833f06f62de40eb813f05ce209c41f905f061613540f3844b0bbe2fec14341e798ee33c20f2c053062601cc0458023051a03fc07b80fb03ca17b40f38143187207a420e90db18320cb485641e780e60794390808b2a5e50bc9658e0f0aa220742bb41e580e6022c011828d00a60c4c314930f01fe03dc07d952f285e56043258b69007e51b4013935b0a7a50b4143832d1a99014e039808b01fe03dca97942f0632014c35c913d0d4e07941b58881031a14f43a980890c4e00fc70f41e580e654bc04580f701fe008c146805306321a9c27b82d680a701cc045930f00460a3407f80f701f654bc02981e50e42415c2f68481050e079c219876883cb0c64029807301164c3c011828d01fe03dc07d952f285e5604933866b0c4e11d424d948503ae00fc0f284f5098231ac652466b80e6022c011828d24ce014c07f80f701f654bc3a9866b16d200fca36935b050e334419385470b720ddc42192cc8cd701cc04580f700a603fca978319261e03eca1781e51afa3862029c31900e6022c011828d01fe03dca9780530e42415c2f6828705ae1204968832d03cf31c43a9405380e6022c9878023051a03ec074952f285e560493381e716d200fca36802726b6014c23a811104662c4ca4a8aeb18ee528c4c1835b2b065614a1e41e780e60c640458023051a499c98780ff01ee03eca97942f2b02079c3138475093652140eb88df09ea35a46358e3e83cf079c3a9464ba4ce08cc1248c771bba35a2323d5271ff5130621a842f09822e7220ec319050e0b9c20e45edab1e4f62285c65118fd079618982b700e6022c011828d01fe03dc07d927503ca415c917942f280a49f428541e580e6022c011828d01f650bc933850b21b6493413e90f7085e31dc28c87f703c9142e04580f701f6008ca178e3f0a1631dcaaf44f78d72192c3b2851b07c20a1c313832d0ea50d661ac8357140113d624084850a1a335470b44bfa92a047c4c141e785ae521c25f4111822209bc0f3441d96f2092220dcc6912450b3616694f887df35ac1bb42a9834e0dda0f1c5f721ba5352039c76700e50386070866e82972a347844073852a2ca417c802301ee03fc03b807d03c60cfc039841b06324c3c0a585ed083a0a3493383ef03d20b9c17182870cde0aa434c958906e60dc427b90f88553325c15484190d321c1a20ec02301ee03fc03b807d03c601cc20d831905f20cfc987814b0bda18a407d841d09ea4ef41f692028bdb02a486d8e14883b38dc20e44f581f646e41ba441d883a0aa619e82a915d1106e0f1807300fa01dc07f80f701f6008c5948313051a09cc93380170836189c3af8475290a075c0548e3f0aa613d459984bb237210622a9c6270d4e1ae488183e089eb0ddc652841d997e36f220dc023051a09cc00b9267062601f403b80ff01ee03ec20e855306d2302c59984f521ee311c20d441d84e6005c83983ef1c7e07a4623841c8aa7008c146831300fa01dc07f80f70aa60dac35386b921ee0a1c28d91511b79154e139801724ce0c4c38b837703d21d4c623861b26764a5499e841b9c7e10821f7c189083501ce0f1833f00fa03dc07d802305f201cc18c930f02960a341f7862900fa01dc07b80fb277a0fb42d188a90a3210bc13e955d106a37fca4382f687df2de41b98e3113e5052e032820d0422005442f8829183219ac6ba88a48157395c137903a80e703dc594807d00ee03fc07d802300e60a341398017181622b4599814b0c4e1d7c41780ab04a609f44ef863708f227c20f2cf2d20762a34762414b80fa01cc0f1807701f603fc011828d04e6005c59984d5181604ac1b78369031e0c4c98780f71652112419f82f9188e52fc30d8553048e436c13e8c910a322fd42f683ef179e07946d18e39029626ac0ff898e87df01941f745ed81f646e22a9c273002e2ccc0c7844900ca46e4aaf83ef89aa53645d588a50aa607dc9a790d70c8d)) (q (ReplayFast.packedGroup 6 0x179c60284dd1291184e23d8215037e07e4251815502a2044c1d88d5d0a46184c5e38a730aa716fc6af447b842a06fc23d855312ce473440d89488aa7115c0aa81511ab9085610a8a608a8705440aa8d5e8a5316fc3568bd0842b06fc53d821514fa124e6919292842b16fc6188962837f18f42c982150926256c0fc8d1114ae189c359929314b228f41ae81be8927085452a447b8a86246a10ac6e708f6085424983e71226298c6d186270ebe13dc949927908f2558c5ba8fc2892708541f88a631b46189c24992930711085623d83b10a8608544b2838d12be11446ce8fb10e9a3a6a1c6d3bb1292121428284ed0902259c4b08461100d08560898543056e08540a792eb1b35085625181f902263a6c2918529042a206c085861310de29c44e18553286229fc53b836727722924903838c8c27042c40d845110ca299c4de8553286229bc53485bf06ce477c5204215978e29c42428505042a29ca2a1c91d11f207e425189170c4e206c1d892932862240c48f891906ce13742df91df121d11ee53d847b14c113dea9f870689270f34ab18fc688f7044c15b83b108f6366c6ab881b090a12046d389c109da1184898880714e911ee0898963056e4bac74c446d9f8a09046ce436389ae4a2c46587b5038a1e848a642158b7e3a7a089c1130c79054e12881e68227054c08985930b4a08541b1846d144a289c4aa8cf32a7e285c50c8c7f0db628a42df835d18e620048898a23143e135491e8a1c88db054c1b182ff042a044c2d28cf32a7e31fc23642ff85fe313a236cc9b067e21fc1bd846d12c625944ac950f08ae257406a88f888db0c245248a4b0b7e532a20dc5bf18610d8e10a81130b4a054c6cf802f0fe23f442b882170e161f2c1b1865f0c390d8e5138a290b7e3f3a180c09d05f709f4a674215822616940a9821505f628944aa8a1709460554510957d248a34641f392eb1b810bee2d2859319e654fc180896312ca256417d835524b2255c3a18c7f0db61f7c4b3841b24d2257423689608603169417f815506121f4c5248a472afa491452083e708a2370467a8dd885fb3d2c1328fc6842b042ca9f81130b3e16942d1859302a60854414895512c625944ac86b706aa07fc0df89670a1e348c4ae4215aa7e044c2d2859302a608545128a271432128c8758a212b56287a10ac153042a0b7e35c863b0c4e348c6d14215aa7e33cc08985a502a621fc10a81f909460bf4524940314fe29c48a187490f7a1bec16f83012516298c65e8a768603231cab280d507621e544e19431277229da16fc5a505bd0bf6a9f8cf30b260bf43e98a4b06c616fcad58a4108a234948a484dd148a4f844db42fd8b4a215c2c9835521d606fc3d88a6f05bf1cdc14a41bfa2861d1c3f287430fbe16fc0df95110a4648c210ac59310da291c53d8a7d06aa07dca8a85bf0e8a1d0ca88878f0fbe1a2434385c90b8e17142e5917f071e29ac50a86130c22135493386ff07820f9c3ce847b08c21d720a9c63d02a6044c10a82df05d70bf4175896f060225b2175c30d060a2a4216fc153022608542d282df052a54fc6798c7f172208340f390db045209fc1758c9b0d5203f43b18c33092625bc4be894b06ba34ca249c30d155a272c11e83671b650b7e6a08d63132108562d29417042a43fc13c8e64842b33cca9f8c7f03ce0a5486d827f1e9a0bac1308fa682a7044c38b821502260b7c3d190f31aca0a540f390db04fe084c0a9896f060225b463f897d06ba3004175d3f705d62de20a9c23f02a50b7e2c98215022633cca9f821302a625e44bd896f060207fc4b68c7f12fa42d41ae839109ee541a0a9c30d060a054c5548aab1522128c63f8aa5155a55f491985bf154627546924215842a044c31e859f0b4a168ca9f8cf30426124c32f86b918fe18ec30f86271566150c4bc882d105625bc4b6897717d2450c09882de8a871ae431d86270c3e33cca9f8c7f0cbe1cbc251888d111e2a9454983a90a86450a397c6b90c76187c679953f18fe197c449889515522a545f481f72a2a150e09682df8b521d1439782df05ba08dc1108da70c3a18042a14493822618f42d285930426124c4bc897b12de25f485a81ff0ff2450a27bc7e70e8d124e089863d0b4a0a540f380d919e621fc089863d0b4a164ca9f8213092607e42518813027a20bc6d284f704de0dec5bc8d49028230ca417c59f046e053c4178e6f107f415ca268474905f079c06c85a5286e050c86d8b791d2e098473f481395662a9456a91430b7e1fe61ae87472a221f9e3f28687037e148c8f044938b262aa456c8adb03ee22142df835d0e8a54443c786890d0e17248f08acb09aa39f43838ad107820f9c09790a709251c5e96d85a50c5248546b2449d81b2079a10fc49d2339044e10f8717022613543f38a5526ce28f23f8ce9d1fa11f9e3678d9f282e2e7c109858712e2169c03387218046248238bc11309aa1c5c688895b14aa189c0fc929314b2304c31e863b0b261afc51e86f314ad1c5e08984d50c7a164c109897112fe2adc31381f90c761afc35c8a9f2b462ae455d86f38b7e163ea888687071d12768409057093612742c7944c8c97368411b8efc89eb09cc0f341bf8b7e17aa089c21f09ea3f447e5863d0d9e54fc679811321f23f3c330864b00461afc455863b0db6099413788a71e9a38bc2dc89b1037e) (ReplayFast.packedGroup 6 0x519c061410f821e1b0414b917b05290a5e08786c1166a043cacb810f261e4a240e881cf23220bd437386c10f1a0a542ce81e704e6005c145837b06ee279c44882f304a219bc882829685eb043c37581e7261e4a248c881cf018609241ce827905ea2322375c87d021d1b9e08786c10dce4c3c70d46e78b4a043c354d30f05291a2662983728cbb16dc32e464b94ae16fc52c420b83ce0364105462d99820ac230fd0ab0529184e7408ded04d23ac22e6cc5306e1166e71085bc8a87098c69c44f79222293c2298a54821f05ac08743898b0a3232154c253050d097e93381e6836f113407191a682ab02e40db41138b4a0a52087c63d021e05545ec81130552124c30b825f23790aa62cd8575021e055430983892a7e0aa42d38585052a03a45758bce855305542cd83890c26043c1f38bcf0a8613dc1544543851e499c463438982aa166c3098575021e0104679953f0712376c5c993e50b4e43e42aa8585052a03a40598aeb0c5a3f042e69032871354fc0aa859b0c26150c08783e70b7a33cc2cd8041022602741c490f906de51221c4c59b0082043c0aa83b1281e3714a7383888c272e44a0b459b8c7a166c2498155237a0554089859b0926043c5ec861704bf083412f459b822605542cd8b91056e184c9758dc28c27184c8078f1b0ada012c9568eb68c272e446e7459b856e166a1c4c3892aca40ca154c3b12ac908562ef8612821f18f410a86bf004622ac0aa8bd9022616942d089e70be6192c30f91bd022216dc36d8bd305aa1d949688013003e043c1df8257295a11fc13d82a88c97124c8de461f8226008c45589e70b4216742d2821502aa0adc2ab859b237a2e445538a4c842b18f435f80231156044c2d289e70be633cc36d82148c3b40cc1328f6c8c2f35ec13682651eb1184e07282868b37505c9758fb28aa7120424284952a0114ee2838484894b148c4cf449384f2079a1c6c44b03cd085616c802305aa08542dd832125a235c45c9847e842b2b5c192848482ab055431e85a50d7e54fc67986db220a085214bc22d071a0944938421582aa18f42d286bf0c76189c6888113052e0b6435f863b0c4e188ca9f8cf30db6044c01188ab0c7a279c2ce85a502160b5401184a52b9a0f8c0f3954f24ce577c10a83b909260da428392d108fd124e1bb82a309251296007801b09260da415a449386ee0e340f380e184a203821c6c02318f608b499c82511a050a5e35f863b0c4e18f42d28d230e39075614481d4845709e4115428d8032006ca41800a82ab055431e41bfa4a209e4392415582260b642cd829702aa06fc0898015051633cca9f825f051614ec0f38bd304f64f042a98557035e0e341bb425f85aa54fc679858709260a34252805d2672097c3ea45e7800e1c6a2dec1e7052a0364143459b837e0a5c6a890db1e0208d411e826f1a89154eaa68523047a08d46b94297852e150e16c8112852f0a5c31e447b935a0a9e2df89ae852f05540df811308f60a9c04e82fb0516436c4298bd327824b042ab827b071a0ddc0d78296854f11ec153953f0a77079c14a80f5050d0a3614681af0352068c14a827f20be02c465d42a78b0e0a9c0df801508f60a2c08982d519e654fc24985430a7610f4252801b00c20174a6384751039150e14681a903460a5413f8cc1127230ca29dd53f19e6044c16a81bf002a14ec2a1948717b5150e2dd8427090914eea6384a5853e5732249d29318fe0a54311944d10ce1f52153c47b0aea06fc00a815502260a9c14b81af08522f042cd8cf309265382153c47b0aea06fc00a828b0226161c2d384a50b0e01042ba82d519e654fc24985bb17b60a8415282a7289a20446e48376894b15d42c385a707ce01049f78425013e249c14681a904fe32ea249d53f19e60dbc64093ef0b7511ee0df8d0321b634c21cecd291a5a0e7220dd443164d0e9e66082b4871b0b5463f8c51052a03f46604367813a031214bd54f0a46192a0aac63d06ce0a5c0aa89b5136616fc0df84ad0f3e1bc408982b7071a063c091823d1abd0e364c8829f2b250d9e14b8155136a26cc2df899f095a1e6c3aa838d076226aa16fc1e701b2301214bd29302aa1a5c87c8505135505560df8113052e0b7c1b3830d165e0d9c1868b3102a205542a9436796b24a0c182c5bf16b50b7e6799293190a18942d3857518520dac6b84297837e0a5c18282df06ce0c3459743679036283c1d88b87090a12042768461170a23545974305852e124c5bb4297837e0a5c6428367061a0c145714367822633cc2d1859f052e124c1b3928286db187429d861686cf1ae432f90f9186e220426a934f067e0dac5b88b09164a0db43248b990d6a09a49044297852e0b7e86b8c3121ae4a0a14bd53f0b2606fc1d8881b052e121ca1884a50f361e5c3aa87ef2b560b7c1868b31165627bc59685bf0b920d9c26d87e285bf0ec408982b705be0e366d28fd527d63ed216fc5bf0b7a18741d38fb6852f044c1d88481042a183416a4215903a045c16a41c18dd6048a0dfc63d022606fc10a82970382256c08981bf042a0a5c0e08d110c4e4a4c20d8a58852f25942518a710c4e4a4c53f944b1492500c662923321160e4451d8b0f14ee0a5c3a08179216d070616f81c1286a06fc2a1895c8383164c10a847b0c26259c1d885bf07e20e341e0895f0ee211442e480c90382))) (q (q (ReplayFast.packedGroup 6 0x182e14581e88b372d7c2a1c4f5002d0d36063834d093b081c0b388db1882079a20cc28b1b91103e20c889e869b1cec063433b86e6314c6de8b88866b208c60d90db0a9e106434a42b58ac61852133c28b1929074e94a90f704ba195c26541358a86337a079c49d0201031e36981bd040e03cc0b38133236a43bc5c6929d10be01049f78c0f0166027409a907527ca0c5c13382bb066a15d40de82f903aa167c31b888f081e031c4028237069904d6369820701e643bc8da8b8d02ce217c0de8041181e027415a8135253a166c0e942678c161e320e9c207037a0104607809d0166059c8da90ef171a074c1df85450a92306c31682bb04ce286a15ac207037a0104607809d0166059c8da90ef253a0b5c09a8207171a0ad42cd907a856b04cc01185450a92306c15a8917067508ae124822b19fd0cae1958f7c90bf03cc39c46d3862e1b4a2cdc02307ee415c2cd484184ee40ea369c0f310820ec41da833f040e46d48778b8d03a60be498781e706f60dc462986b90ca2571c36981bb042a11fc26a886910e2217c47548718046084c55e485f920a08dc42f486980465594ab4485f9bb20b446ae4841840e03cc0b38135236a43bc5c681d300460dec1b886b90ca231ec4208575199921060f38273002e51b49de85bd18a609441de88a689f30dec1b885050ca243e2079c3171082008c04085ed01e636f461440f3804602042f692b101e621040de8161062a51b427c80f711324c3c28644f9837a008c0408207084613e4214868101ee07a448d88670576105c1194841862e008c04088410bdb15d42f64841862a03cc03d8075040e008c958946d1b7a0dec3398c7b06e203dc0f38c530b791c0e00a884110be21a446a88708ddb01ec03a820701ee079c30d81e9112e11dc0528551046225a2079c31701e50d2e0b282098e06079a0eecf43100503ce23f808100f601d40b0820700460c5410488c7037a0d2c2a285490aea0edc118867d256251b46de8803151e03cc2378475112e077419bc0a50b7903ce103833708ee03cc30d434b88fe0c540b088c7037a08240408075040e008c44485ed256236f43df8803069602044fd8336869703cc0598c930dda186c0c64337837601ec03a8147066e0d2c7568ff71f12223495f822b11b10cde0de833703cd200e10384731006225a463c91f0aea2472376c0f30dda231a48fc081004617b448ecdbd21f20dea2f6c5ed16d1246e0c38bb69233294c26c89b8922f1a642de48f9830a23e2488c185122207d449744db89b6137453a4915943245bc512413982720fc2489c91318a9037606e81e6922709b4ab34911830a23e44c8483b84ca3d42133cde51076099caa0490f803e11bc583462ba48a18aa0d5c0c303562eb2482cf2f05a239da481ce0113ad23ee72d82d11be523e60fe88fa91e30d748f048ad9156009c45680be9027204c5e540ed83f645dc07648eb9542419c56148df9ab2090475748d99c6a3c32268c69909a111b6236823d047e3752469c3cf193901be36e800700dd22b645681188b2b16842ca48b5841e22d21d0cd9507410f4e31783d28d8313c436042a98d62454a06ec0dd05510a162d98284919f22ac01188d8919722ac01188ce90df22ac011886e8d2b006434a48c7870a2b9245dc20d183d22de10188ea88e311c4aef440f8eee103a32ac6551971165635f8594906720cc19d48b595f2533a2b7c56f20e120261818808854b0f4440d42a3854a0a8a1a4c36111760d244ed48a585f60f8244ac75f07c1224e7128214911f22ec4e48a96850b0a14a3d488d942222d243fcac715420d1c54d42c38586360c5f5486da2560db2435c1fd12090b0e16282c3058e3aca433ccc10559126e54e8bd687a70f4c24d482b9d523f946d7814f012236bc7f6882b1e11176e38984490bb60f8a432c9fd13f2128c4a7485780aa420a421c01f023211cc20f433188964c1c198482f81be226c38941c1829e0702416c037006637ca415c57113a520a608b8dca869b299452f8a5d145e28dc1a68a1c903b0454013481b81be1132409c3850559204601380df191d048e37881228c170ab4305833a900f32fc19c41c1838201ba1a9c44b12890cc6224844701c65582171c2e305ca0cc429c81e8868b22dc1a2891506360d4c45b480196362d741af89fe8f932d745ad84511691172e2e587c881bf037c47847f99bb208dc79747f1a0922cf23f7cd7f21591f9e588835713e903c60fa80f08fc7364411b8eee8f473c6411b8dc0866307a4198841c8f3f209c17b4345868a2c7239bc73714051e766ad82371ce513360c084cc85470a8c4ba47979b8e08dc78f478d856204cc0b34771822a55da3b0c31700a50abe15782b0859b499c82b821481230b340484333814a0cca3afc5b7065e334c3b2475d930a54844f5474d93fa114c4fb4677807200c46ac40c7818e19da0eec00b03d2077406f802681430284469472f84ca3a0a384d38b0e1102f605e80b510451c965a4893d08a62d6a32ec32f0cb91c5e35f802311560d043b0430b861631d237fd2c91a6a4f022c1c58316311bae20a80268dcf07440d945d18ba22492360c47327bd16b626e8c568aa7120424b855289c321f41df42ff996215742708cc680b70f8c2b0805b08121c4a175c2eb05fe285a17ad59f0ac10bce88885ad21ed0a5e01186c32282) (ReplayFast.packedGroup 6 0x31fc55e95650d561534a6c83930e8a1c5412282191a020bc4150848505b235ac1ac8c650b3e28ca06ec0a501f6340403b80a501f603749288d0281bb029c31482f101fe4a2403a80a7248a0084a9f8cf318fe03dc3b1807700fa316c67680fb090a0b0c24094871ad631942cf8a3321a1029e0108c5b01fe4a2403a8ced01ee03742c080a70e3a01f403b810b07ba1d4c013817d03120f0c7bd40a788ea04ac05382b70c5601d40528581004203fc94480fb00ca008ca9f8bb120961c1c5d5854d29b20e2c3a286f502ae0b4428d40dd814a01d407d80531a01029e03a8053014a03dc07d85551a06346c07d807519da0294029802101fe4a2407b802318ee01f403b802318ee0a2c62d81e70a36029c4a183dd0bf2009c1298bda814f347471540a580ea03dc07f80210b9a0fbc944871d00ee33b417c810b07ba316c03e8027014a368ca9f8707014e03ecaaf40a780ea008c2bb40a585f254fc0858c5b24a202942da87530d1e0bc405382a101ba2f6a2e6d2451191167e928810b01fe4a240108c5b00ea33b407b871d00fa167c2d183c309020f7401387690b6a1d4c34782f103ce094ca4643ef85f254fc67980ff004201d467680f701f6008c46480a7248a1d8c3148c7f237a044486d82f106420a841f745b5aa7e33cc0858ce10db61d4a2bbcbab061a5362210d24d1149029e2da8a3f12ba0c2450e402180ea33b407d842f0bda15dc99e8021014d10464548c28814f03ec1244021882215dc2f680210b9a4cf42ed807519da168c2cf8421014e23bc4148c6f00a62b82210c0ff0aee17b42e68077004201f4145807519da03dc1ee8026882315dc2f685cd00ee1044010c559004210822e6c07500461732208c07d0b46167c20845ed89da01d467686e28bb701d467680fb28f11736a178ddb084116266f482651bf5160603a8052863b0c748d1457780ea014c07b8555aa7e11322a6c54d164a07dc4d5454d83fe321a29cd1c90379146e719826f1fa913261d195ab113a168cadf44bf8116043a250c2c128010f5e009801b010d0ba61eb84a0845b0ba4116421b9516086c57644bd876a010a1a1c9e50686278a12dc5b704b512762ba83be88f701d401184be881f10a433e43d586b653621b0cb1906b627f206bc3d501ad0d5658d89ff16aa34bc5ae434f80ea008c23d434b8c4e4ef21a1c451069627841a189ec86970d3c1ad8af481af205406b43378c0e19741f04131a91e266c0988980866b33a45ce8674865709bc79643238d12079a185c9b902ea28d2103c58907c507962cf89530a31020605380810a7107763f38aae830f15542a685a68307327463b416d9a0608fc195413983ca0b3209bc573202504661068061004d038606b8118813309947ba40818992107a03dc28118f101d609c80fb02720204509809902da2b4c65a85070a12081c0b4813901ee01d403d88b1295602040118823026e04cc0f3834b066a146c1b98c5301c2103a0b6c13902c2026410380f7051607a40f381dd110d04e604c849d0e710466a5d8878818f0f649224099823203ec04c810e8137338c4814099823203d410380c702da0a2c1fc83f10b0a0f7404d81bd253a059c09c818303ce563c22580990aed05b618b80c7040e4a740b38119013606f40c18133028e008c0c3832302d9060e05980b9104505b618587f71d623e2c47e8fda82cb0d541b089e88137046407d809b021d04a639188ce8137046407a811901f60464094809d0136007c05680c7040e4a74366816d090a12f40b2848082db0464094809b018e081c04e81870e3d04a618b820721de031c08c80ad253a1b340c3837b0e3e1ae424082fb025104660c1811903be03dc0b641198306081c8948183040e52ac0c1820710b60cdc03d8119037a1eac04081e70696031c0118233049202a4217930f18ed0f0e94986b909021a7c094c8810785046619b808100f601d40948183018e081c01180f705162e340f481330232146ea9f863d087a573416a89dd0b790d2e2ed80a9059904665c68119037612021a4c02306910cde0c1810e8253060c0eb812883bb09cc00b4183a61e0a2c39c8337030606f40b080c70046020424088030c6a0c5421e820701ee07741ee85812b1e509c23b4337862a1ce40c181bd02c24ac4a3681dd818e12044018207004603dc37683dd03d2425c19b889683071ce40408161018e081c0118183062e0dc41bd83150c6a0e14240848518c206ec40b94b70e3e153448d41838e7201ec0b0820703ba0c441c380f703ce07a4672818283bb1ce40b080c70696173424284810a3614341bb838503b9146e06384850d4e19cc338851b051605840638207004603dc0f385bd07ba07a45b58d068b9b0d2c19f873901020584063820700460dc41bd838509024ef435c946d03ba189c1e180db18ee17321a5c73900f601d40b082f9018e121424088ef09da1184381834a8b9b33c44fa872b1671166e69193bc869b4674143821529b90d268698c76864712f4614418782ce04dca43878c82cb32946df867309de0f0a031c06302c9060e1b883270306061c1918b0d23d508261a4888e818f008c10480810bda031c31e4209818e043a08cc1e70b9a1c7a063c34d01f60d3403d807502c2031c08c8e11041104661a6807b040e031c03a808102c2166c966854d110e2ccc23c81191106)) (q (ReplayFast.packedGroup 6 0xa642bc8e7b069a345c8d541e981523b4c610823f04723a8473d90c90b2211641178e8903d214ca1ccceb901523b4c95d87510bc6159c1cc454983ce09e42628e888a6737f41348ed4898b099476a43998af60e62224c4491da63084137826d1bfa3acc04e924d05f61462224c3df0495079649f87b304f20cc42db81e4886735846108e7b0496043c11b8ed325d617cc13682b703123aca1efc26509263a221cbc03f010d0d6628c810e800b02a4769856706b21e2475d83970af60f246fe84251daa3afc2d592fd087200143e643c984de3b521acced5069a09bc6758dfc869b10443b38294844b104414a40a9844a008476a8c2104ca09b41378e891d6637f405485b90f1643dc07c8831007a44b46294225844a0084225828f19ba0d6476a803d057309bc6fe422585c63ae42b9803b1d8e504c75d82251d7e10e41d7874f0d8e1d6c9b687e91cf61b5c744422585c63ae4a098ebb0ae600ec01083af0e9e1b1c76a82251d9a0ae473d8c2d1d920d3401e809f04ca09b405f8e891d6606a42dc90f7225a13143c5434d9daa37f47498c6b20e5089676a82e31d72504c75d82251cf60ae602a925104ca3a22112cea1007615cc1d7874f20c608d4975822504de099415b82c305720b6c6fe8e8913620a42171c02105c5092e0178ec71cf6159c2c98ed50bca092c33f80e904e63114147433d8a96043a158c1d90dcd05763ad86c7009a10e40ae83c883c3467410a83df0699059e35f863a82a747e4886850e82670a540f385d5050d02f611d8711178901fe100816902d602f46954079840201d4455807f00f205840d38b3281cf080403a838502fe04cc0a981670f8205a429e863502fa22ac2d283410ba617545b980e682a704cc03a88ab02a605ac54c817c82a70ac409981df0402332c0bf807502c24544679953f02a60cf41438e0503c1054e0b0953f026601d4455829502a61652158c36918490a0e2ce8294826704cc31e40bd80ea22ac01e80bd281d04ce0bf813302c21f041418dbd06720cf2141c07511560a0c2ab8549194e1afc0be4283826601d41008ccb062e0ac41eb81610f82079c1418ba1262d0ce613d81e6826746d418b8201070a01d4a36813308660912191c8bf14d504ce88390fd026614cc8da831702fe080403a88ab02fa1afc6de8639067a0ce431286231ad6079c1918251077a1572142c447050a11222bbc27d0bc1155614586048a3b1044087451b87f210462c08410848b181c12244f58bca0a62208c0210c790fbe03a861e845b1a5c347851d04590e76011825a867741d43ea82e121fe22f41408518855f0be4087429188220e74779833b1b2e0abc7ce856709ea146c33f827305221afc7cf85f704ca527c7a2433b867600dc74a433b89ea0e7477982af1f3a15f411c85671f323484713803d1f3e17942cb87d70e1e4234132826d056e0fbc7a28f8d1a16317c42981e700a60a54851827b0675146e7cc82af1f3a17947cf44f589ea03ec20844f581d20e7477982af1f3a15f411c85671b2e00bc0258c1700d90f0e2c283e70b4d03ae0758d8886b300841f5959c855f0f0c15784f51b2e0d647c8857507ce146c83d84108a370f9c2ba839d1de608dc2c28f991a42389c0208a130b4e2a14270802305ea13dc1ec813d10210abe1e184f51b2e0d647c8857507ce0abc2084359873a3bcc74a8359253113d61e1802107d6567401e84119a42389a1e1c39d1de63e4c0278e9508223e7c1e18f8509ea365c11b851b0e1a1b7445c8f9a8a373e7c2b685f31d2a00dc6458217056e062415d44f59d2a3e7c7c9856d07863e1401b8f99073a3bcc5b48f91075e1d3c363936d1f2a09bc132826d1c4e3d147c6803d013e03e42dc9385225a0974262cc5300a50f0e2b6839d1de63e4c0278037046a4e843868757255a365c5b483c288233e4c2088f91098a3e4c5b48d97073a3bcc0278e95006e079c1398295261603a49c444c5873a3bcc11b8b691b2d104674a839d1de6104411b8d97092b008414a4411806e15cc1d7874f20c613d498543ef9f0a217474a43c387563e421cec1e704f23d141328f9e86b3053c7cd41e980aa083401e939f01f605840b182f1115a20740f440898c5218fa043c08700ea0222035c5e700d50bc65ee8d8085c71e245b442af884a41ea150c03d288e2dcc07c86e8830b06141c9429f837a104212dc57519f5094e8798674848b0b8c157419f83764a54924405b804622ac2fa857507ce1614302855d128e12541f1805b25c9062601188ab0c6a31641a0837281bb19f492690f8814f029c06e4183868a327c833873c82fb01d414a41578e6a428a085c30d072503fe26a95b081ef0be425f40dd879a0e8c64c844c814f0f34348869f28ad0296032810e80fb09b4ac2407784b60f82010c07500a601dc03a802107d6504c1cf858519da03dc07d8ce10d72079c82b8075042a04e40cf82eb00fa56cc240407d96f20e7203bc07500420faca09839f07b2008c6ed942f19da03fc07d838718ce50dc0a1844b24a24f1c03b84352116338428386b9053e2b141244077883e131461c402181fe03dc03a8023004202949448c5b014e49140298077087a1c747e086cf030501de03a805300ee01f40538629248a0e1c0108c5b01fe4a24052807519da03dc07d859300ca008c3b180dd1a3633cca9f8b650c76) (q (ReplayFast.packedGroup 6 0xfc2e640cba4ce1e2c14240978ba6499c0db404f851606f475880a3009e3a8c0658eaf0aea184c0208ea9012e161c11680ef12823ab4198815309c207d423840ef809e3a8c1d880ee845b013c75186130082028c0754097809e3a8c30980410146025c075c42519f9025e0658eaf009e3a8c1718bef0c263aa402080a31d4e03ac1f38eab1d4a025c21c940f011a0a14214919b1d5a148c53540eb81963abc0278ea305c62fbc3098ea9008215d40518eb127ca25041328e81013a023417d8c090e26095485584f681973aa40758ead1d6215b40278ea30bca09bc6f682651d02064c75385ab01961f443ed85c103eb198400240cb8196164c46f8eb104de37b41328e81013a0bec0278ea301d6064c02080a3011a3024389940f0bca15b497e88e51d4a39c41d895d681d703ac077ceb1009e3a8c051826f04ca37b47408041281d03ae0278ea301de3ac2065c04f1d463ac406580eb01df10a419140eb809e3a8c07583b1019503ae0278ea3014603ac0658eb10ada013c7518ead01de37b42128ea70b563aa42f280050cc217043ec86c90fba1f2c15a40ef84de3ac2075c23910ae39c2065ceb10aca013c751803f01463ac4137940f1bd9013e758804f019637b413484931d01032e75880cb1ab2013c02a8265175e3a02027ce7101d63a9475892bb0e9e1b1c9a884371d524db4753804f20e61592027c0eb1d4a39c495d874f0d8e3aa49b68ea70afe013c1e58487074a20a47588265078a3a02075cea91ce23ac407584f51d5d03ae0658d5901463ac41f5959d007a0c8a065c0651d6215ac0758eaf11be09bc1328e8127e21d3c3ac875120c61b7c3648bbd1d4a116473882990b6a4dac68685e50196439c0fa86e101dd03ae07580a3052903ae0328eb1037a17cc2fa8ea9021e099474080771ce203ac6f6863506821bfa03bc28b24a209e400c822d00ed07962ba83c281473aa411d841101460fe4074823b082235640518ea31b1239c4309828b1d4610441f8810f20ae0cec16d8e8b000a0aec2b740a38c2608ec2088d59005e03a405183e71d4a01340f28e7117de15fc03686d50d8e2f8c9b6860483cb0a2c11d8613014610440118eb1021e07942b240a38822356401780e91d623abc2f2840d014639c475282650c59184e1918eb08c0b10dc4608ea684773ac411d80fb064709bc6f6423b8476008c75883231d5e179446f8a568647008c2ba8cfb0aea008ca5b85a7021e2fbc31b8585064508ee7588ea3047600846ac802301d218146f682691d02436c4c38e708c0b3ac40108d59004603a46c48e7119f6151c3d9856584ca3a0211dcea3004603a47588eaf0bca2cf411d80fb1ab219dc5f98605086e39c4aeb8ea511be159211dc0231d621794309842f0f1609e452b8e71082208ec6ac462d88b23a022f0c28b0bc105960b28a9f06b62732315c62b04d609bc7ff462b9cd209b472245cb8ba60bd466e4529935226b44a888ff0a5226ba2bec45f080e312a1c1c3830b9502f62be80bc8c4b17e45ed41c1805a07020f8c6b503e1188e31587ee84c309b41308e868b2f165ca9d461fa5520ec44a24615804601d44b24605847631320c1c9fb030517b682b81e702660b34a6845e78272079a2f0d09d01f60bc2041c4110105176e2c08294835730ac3ea81aa878b43dc3c583c518b917465fd83c521ed173602b83e9010d16d6025823b25dd167e2df8a288b2f09b441d451f8e5e3b121c3c3870c66147a15acbff056915e6214941e8aef0274852406f806e0e6c95e806f0e1901a695e800700d1152638587cb05a24bc2299c5b30aed042e0fb810a8a03004c48742a5803a0a921d0c68d0741135e20891ba898b10448ec43df88222f1a117c6bd07bd016602c822e85d318bc174447b9222148447c444f8042022a0ffc1ff0a42253403a886a870b0e142e8436388ae0d8a194c32917a50a8e10882a28893080c45742a5801e0a92219c1bd100d0bd62c282f487431a643af40b5830213c446591d5231e101c27383a116ba1a6434e84cd17be2d6422486af08be1184235843312762d3c22781fd078202d41009211134102d646591d30d2602d49cb4449830213c420b92a9231e101c34c8bdf20aa10ce0e891d301bd105e20880d487bf193ca7a43c9956e2ac420b84530e410e6603a8318872f2cfc26b8b38857311ec20b424b8b4618f20f4c4d508622a3a04cc099207902a601780371ab901462b385732011001676a82b91daa014475c800503d202a46b083df1cf60a540748d8883d33b4c00281e90f523582028ced5072e0144054824b1ac10e5e02880a9021d0c8e074917b15d5092e13284491d110146191824b1ac200fc7698ed51d8e17941cb80871d7e3b1c002805700a24de475d43979da60f246fe83231daa10942f2800516790d3640a943a8647092c1a68d6084973b4c0f4c5490495001600281e91d723b541ef843283d33b5415c8023098a3a24020940f0852027476a81e9084a3afc0028d6104da3acc92690a3017e46847688ec70a020bec61083df04963b4c2fa86a1072e3aec142843906450e5e35283e705ea18d467041e9800a35842a482371cf5001601180a91da607a402b80551d7639ec1cc8239000907a61a681e91d760e5c1cc41e983d2008c2998eb9000b0014763453383d20f246fe803d007602a476985e317c2) (ReplayFast.packedGroup 6 0xc5c4cc814f00ce3cdc1ce8932829b0e8c0348325008215d4815814d1faa08f411b8f3d04b62344198907509c20c5c80f84751a2a410211ecb93208601a4020823c87671114223423d8aea138452a85232081053600283a305c60be411e814d02d6256a1d1c2e31bce09941368d8d1b76027417d885307460b4c08743a3881a0b52034c3b3000a0e8c7e4903d0ada0adc04c82e309263764aa7814d00d203a40b584be874700dc81e856d056e0b8c1698dd905220e8c10b8099046e124c79743a382121c3437783a302490ece81e826d1fd90e8e002814f20690e061c0837d06fe2b72159d2bd0e1a001c6bc422d81f2511c233857f19ae08b212bc321278202744d8855704ae0acca19841d002604ec2da8d0a80c3164403085c086c740dc331903885d7493415040f78046169407b425385f20224011825281130be414a944501120084087408986de0be404482ea84a7142435c867504a622ac39a8294861b069405b80b1104e16d2145c6b90497440c33a4239ab06008490c410ba42e0ff2078c6a90dda282c35986ff12a226ec07887eb0e96042a078c3630d521484376824b061a1bfc4a884a3140a27d407884110516213411c862705f2282c35985ef0b264ef41e9880b13d50d8e07886a9061a1bfc4a889f5094628143768a0b0b86172439b428b8c4e168c1d993bd0aa60fd211cc4c9114503c64dd86ed12121bfc4a8824b05f2019c078828b13d503c637f895100ce1aa43768a0b08ae0c342518a050c4e27d42908239109a55f4a5389d908c211ac0788a07138e0d8c2ef86cd14190c361868909074601d44a843a38d521484376824b05f227ac69e88a313ea4d9c1868909109a14b450286272afa56ac1d1863907321a9c2d183d28a5b0c3448486a90a421bb412582f913d634f445180db1416351c3a2878f13ea4d9c26a884d025e11fc24284610766123424783c113b23274189860d1776273a186c24b05f21aa43768a0b0f0a27aa125c6ed14161aa437f8951061a27644f583031a8e1d243de824b0a5e1912125c9eb0dfe25443768a0b0d520c344ec83031a8e1d243de89f50a4208e4359884d09462814313824b25260f4c29688a3113a56aa1e9c4d5151e0f0c23583d30eed0c363768a0b0d520c3422b86458a3a2422186c9eb0c8a1bfc4a886a91a7a0c344dd46458d52148437f895104721bb450584a3140a27d49229081246655f464283c108c2281c50188a3141a2a3c32285c925161dcc60e87b48dff1bb40be46a98d521bb63b389f48d531aa4504428b9212282c35a8a0305162372374c5bf11e1042e08589ea839b073469346e7806e0b441cd91f30e1614fc3e5931080d7053c03546e3957616fc55c4299804622ac34b82990dfd1b460ef94290cdd173e2b282d6892f008c45585cf187511f620c849708f91a166a9826d1a9515a61b481b88ac3008c45587130b96140406f449fa922127c0ef876e8a9340bc81990350ada0e6c330870887c346d43b7430787c21ddc1834085a81a00f4042944701f2119a28bc09d24a90d5e08f8357009d126624c8bb88a2b16d48de451385c6043a25dd2cf021d12ae3a6890684af09ec12b446580361592231c0f50891101607d810e870709cc00b8834814f029c1c143fd814e1c020e5c0a703950b3e05386d0848b029c3e341c788320dda0cac245057503362c280cd0ac1029e2558515109220f440f80a710a2010421481c71042118c3c387830ed61fb40ca82cf194615dc0d7884b080a4fbc41241c78956029c23c8850814f12ac26a881f107a15a428a88490a26071c342803b08ca20841d7874f0eb60ff413688251946109c25d81af140e4824053446580761192255c84f107a207c0ca82d10cc212ac3d787f506d91456137883c80df053c03745118ae215221d3c2d705b20c4c1d340a78a2e2c7c2888b250a2a2c840538b108dc3435ca87841a8daf268c1868b1c8dab499485146d3807a06945c546cf88c2540a366c6b922060f82364c00b22391aae355867c8d7b09bc2c446ab86e2194433a40a181424932352c11f009d1a86aba8235047e3caa145c9091406115450541ab851606aa34ec28b17850e9e14583a68d2b0a2ca344079851601e2178c28b05e1016e145805a81430a2c050433b85160cea0c4c28b031110861458420840f0a2c103424585160912349c28b1c6d0cde145833680f70a2c03d468f8516219a344c28b15e119fe14588948cef0a2c38b42ff85160bfa339c28b180519ae1458bac87430a2c1d0441d851610721c4c28b07110a36145828c860f0a2c18343dd85160f72332c28b1981069e14581a688930a2c22445b1851616c232ec28b0cc9195e14589468c7f0a2c62c462f8516339a316c28b1455186e1458afa8c270a2c630460785163232302c28b0f9d173614589388b830a2c45d45b585161f52005c28b001515fe14588b28adf0a2c3ff456b85161ff22b2c28b0ec914f614586a08a330a2c303450f85161a4a279c28b0c35119e145853c881b0a2c28c43eb8516143a1f0c28b07c10f160bb84f28787494c235957880af015c9ca4359815e27fa191c0e706e50ad6314831500ea19aa150c28b06b10a6634b8466850b31dc01195de84770a2c2f98716847307e40f68a08845b208c1458201172907d62ef85d917b631da0dbc62724a5054e14582a081df))))) (q (q (q (ReplayFast.packedGroup 6 0x3a443b74037886a130474881a6806700840458cd7056a4544099802101160ad42d08a8507ae1afc01988132b2e0b8c455863b075232b42dc8ddd05da2ed455740338b422a14010808b056a00dc66b83d70d7e00cc194856505a900ce0108033011500de01b80210116073417185a10b3a1afc54281e705e6565c225842f2bbe08ca01bc0210116335c019c2b522a204ca014c3e7019900065b18d4305c618f45b18d4300020b8c08a802907d220b409a8037006637d46fc8df11bf61a8c24485e50af61e9c1e54135806e37da014c1a916c6350c014882d026a0b0c16c413585c651b42c095a0822b350c5b180ef1a8610445b184792b6220b419d8d430ec20c9414c81bb035200a4455861f088e206c226811508e60f5c0e881b3233e37ac5fd8a8f02690cee5b18d4305c636f423c90f8864b2d8c6a182e328d906a65b18d4305c651b46a18b630d7e0b8c2fb419396b64d9c58e409f835e0bec0d48193013d06a60d781a903460c943b6847d0c0d0c9617d8dc5013f027c14a81e701ea186c89d944d050d0bee0118ad701d61212176c7f119ba577a175c5d50ba651d207cc019001e03e407d944708cd0b06214857682970b04a04400d85da160417682eb001a0c9442b814b05860bea0a5c04f0122052a192c3b105da0bac00685e1058608cc17dcc450c3d0bb6175800d0c790bae17583e904bd0bae01f82e301de51b459142d988224aa2161d59700a508fe7f4823f1f49052e0a58fe88547423c1cd4299862a014a039c64704da01ca149c16b037a34ac01e866685070854a68426783fe07bc4f7422d912609e416640a580ea265a042c3b109ed00d601a8fb31a023f3c0528d9f007e099c732808d281e02740528d9f007e22ac1d88667010a09b47d34035845a3f347e080a51b3e0e947e784f51df601541328f4d08b224fc5d7803484cf02946cf80fb1a0108b668080a51b3e3f3c01088ab007a09947a6809d0a2e09b41168fa684ab565c954405d8b0e017412a823105da008c611907525b612fa12ad075092a043a11ec6bd0b12098c74341d3883e305426181d3208908e601181e483d3465c26741c18162209c20c41958ba656820c3c2b7032a0b0a0bcc61b035219aa0a2c14f1be5028e99e81e880d301a40bc9191029a02c407a80fd0762008c0a283ed07ce01042ba8187037a0b5c16c94450676199461994db0382079c1518af31056559403a8023014620ac11c8f0b1756053c14441c185f60e84150418780d205e48c8814d016203d407e83b1028a0fb41f38041056e0cfc20c836f035e0da423f84f3030e0b5417c81e720ea070413e82ea838309cc00b8c33008a02c40c780410aea164c4b4866f0b861a6485e8ac9234201d4011823d04aa07041a790d70836148c0fc84a31d1a02643308b828383099c76295670382375a133d4d90a4619ec5bb425584aa40cc6ef8f35046e559212ad0d70dc22dec2df845116cd08f67218bab047a09540a78d8a84ab3a141328ece847b378c1328d86830f084441392d082f301a46aa83b10082053407e826706ce01d401183ed07ce15d4087907503ce16f41c194812912311a0a6c11300d1051603483e724ce05140758cdd052503ae02080ea828b01a41f387070aea539c21288190d3e49e434886a70d3e036c03a863b0626053400e8025037a3d0c0a281c6829b226ca2f93ee81bf368c2d7406980d2032619280410aea11141d986810e260bd445580de80d30534006806919e60a82034c57520f621f40a680c900d205e401184f680d315d483d887d01922184034814d081a214c5c981870046096c2de4187881a214c141847f081a182418b83130b4e15742f185a903ce17b436884751a2215247604069829a03242ba907b00d205e4011887d09ed01a65c9867d019201a40c38fe71fd6198452c4187972619f406488c482f3079443e825501d22baa098cfeb0cc23f9a093c4470e260bd406fc13d01bd0326171810f030e03240988041288e049c0bc85cd03524ce2093c0c9026201042ba8a8503ce049c9cc808d12d1049e17180c903ce15d45429567015204c40348b9300820adc0c7823d0a3e25a472181030cc221b4093418781920b8c16b89130aea161c12d93d105c22f3431b86350baa006c317849682f30c4cae6413185c615d483d8041004601d405980bb04b6061ca4e8ddb03ca553c453887d081a16f4a428f29249a219449a835b18a903262ba907b0a26032401180b304b652742068c910b7903265c9851308fe0c5c189863700d215d483d8325008222ac11e82990b3a032441f95cd0b16006c20685550eee11da064c59d0aea41ec43e847b11560be431a8325172601040a6840d0c7e15841a085ed0eee11c42c1838103ce04cc49b88850192574c3a481790262362c0e58661096640920bcc7bd0262343c0e5817912564edc5814299871a095211ec09d1922023445a840c829b15d4542406985c6043c00283a305c601a42ba907b064a2e4c02082f9029a18dc43e8313062e218452a8a2d08fe256c51e8461029e40fc8a18a850e8a15543c7848f14a211bc235882f1232035427b414d829a00141d180690aea41ec1928b93047a16140f280230c6e0c4c31a8a850a7a0a642f6423d846e15d41d9823d1e4a161c9e8827904ca3da211ec23710fa0c5c11e8439204e40a40a784a4847b) (ReplayFast.packedGroup 6 0x16ea0eec28103120a520e9c3b1038507268d19453096d070e27691ac836714141454199813a10820c2d0a30e6a1b520bccbc1023e32920adc411041504b61b8812d06f504c60988fec82a713dc10983c882870fc403483f6827f1264254859682770c442f3412da2361902095ccb30a821b2a040c6570101029e2a280a6823f010416040338b4a00ca080c5f30a65038e07d82f0804b009428040d780360a92063c02305d5003e00780d6814f154446940a581f6054a04fc4070661022645592a9080e1e0400e8545076e10b401a8699231e132c99c8cf8806b101c82a95a703b2138a00ec40717be215441783b90855004e009800b09aa00d4203923d10aa117c2be878117be1a642358207001e007441783b7085500d6011800b09aa148420887c909ba20344c14013a296002e01a80130112193c0528b1100160c241818aaf013e2b9a005c0130046148426a80350112002c4fa8b11167a029432782850a4a148c0f887450f1e029c3538707078211fc230846b1e762cda053c023167a07c43a486fb0e8a1bd455781dd02b6047c345942100ca2cdc056846b03d1027e3538c7e8113002c4ca89f480171484142801300161c1c26a803503021a64360802311861a54063813f27be11849f080750a462b9c59b848f0f261d2c0448b3f07222c42044c08922862c42005c4d50a420a1401a801301b6027c29285231186002a04fc7130d324682005c023167a080c0c0800b07820a1434a84150826110c04f80c7233a2cdc360813b0c862b9c0e991c70c422a0c3c880a6818f30cc644409f81b611246444013806a148426a87f10026193c85140138a4200d429285270a46135459f84dd01e2027c59b8013018e0f0417c8b1107261d1437a878f238e2b9c18a82f901fe572c8d240c784be0a12009c28511561fc404f81810ba6038cad380c700261132071c28511561fc40c085d302021134176801383a2038c0d98013067904062a288ab013e08ec8ce83db021e2e6c03281812172040401e93dd037246342c6833f01fe2b9c4048b1082031bac417401383a2077c604801302f2491a063d2cb021d027e235847e806b0e5c29082850a4a149c29184d516721364078809f0fe2079c9338893045a467401a814305f242641294035806a293458881011262031c18a826a818f0e4c3a286f51186019c37b91a5039204ac59b80ed018e0e1ca4b82e9015a2ccc2ae83bd090904064988b390a420744100876f04a603fc0c283fb17f61bdc3a490fb038604b4097873f15fa2b9c59b86492102118425c409f850a036c04f93bf0e25027e5fd820300ea008c044803500a6040485d80b70a9e156430b81c1013d05663dc87b70dea1be40ac81c3033105263de81f323d21cfc37d81ed277205dc25b81490876072a0cfc0db08220f3434185f107e2062e9f7950481ff09ac4d6824b135e03fc4d5898f0a9a067c07892772396468c1af88ff0e861d1c8b787df0fca2e9c4cb84110b7e222c374926912ba043c4c486430d0e26a4a86818b0b260fe41fb8d0907a20f3c6f281e7127e08c41da8cc31065067e12589af131e0d74122819f048e263c07f89ab049626bc13589ad24b247148b7874311fe2e9c38c820301b60aa405685bf04e109160cf8247131e0df407f89ab04d626b412589af0d5a13545b082a7086e17242289073234213348c0864308d626244d3834724b2543c3a487410eea1ccc122831f0916071422042a7849626bc13589ad0b7e263c12589af06ba03fc13589a5054e37bc47f824b135e26ac5b084d5033e263c4d686ad10724964ad487430e8e1a1c2e385c50fbe1f9433485eb0ac6164c6de91a1055602b487b856912e6184410987c48557263c07f89ab24b21d0c38c819f048e09c2153c0ff1356067c123898f04060aac06d92590e861c6415480ad04e1067e07f89ab0496067c15a8203054e1354a3e8b60854f0ad410182a7033e03fc4c789ab04d626b442289a501b60aa2153c26b135a092c15342a9882204020cfc26b135a092c4d785bf01fe15344c7826b135a067c4d28bab0b920aac8aa419f815a03fc2a6898f1356092c4d7826b135a20dc161896b0a6e23fc10180b70162036c1ae925d055226243a186790fbe209c93489a9262a325c1b481af033d0b0e07285df042a0ad410180b70162018438342b584d60a5207fd19101e24c3c125826b11fe03fc4d689af0a52030c2df80af09ca398a155c24b06ba26ba125c24b132d0a6631388d68497092c4c4883716160dac14c4275855632ba125c8370496142488187bf06de0a62125c8371616092c18d837084972e944d48649106e440c87c84d504962c2c19f89ab01e21ae413589ad131e09d48b8916f173225ac47f8bab048e1a9c93382150db6415a125c6b9106e13ec125429992e6084c4ae426b932e52e435f85f70b4a265a11dc4bb0c790736915956483770274a6041a98d0a09bc1358db8826b35dc136920e822b15c42b6903c806f16cc2db840c806700840458b7307ae0b8c2d0859d115600cc17c8635062e2a1454c853d0ade08ecacb8037057604d426095df022904d631a8021115615bc54c82e30d7e097c066839f0c5a43c208ac77709822b0443f88ea806f16742d08021115600cc31a853d01160c5c1eb856f15322a140b08b7305c61afc1ba8037060e0334a138688819b)) (q (ReplayFast.packedGroup 6 0x42143ac87550e62048c3cd810f2abe0e9401188ab0a96187421584ad09aa23a41874167828a044c08780d30046335c09941458226008c455810f002200f4069809d1046342c0b4413180f2210424986a0822701e407b903b04da08fa07bc0ef01ee3f1c1368fa481df08cc09a809d004622ac087803d0cce145a069c29b0021021e2d280a48107021c098407f826a09e478440798b263112008c1e711c6557c03f82f911ee01e42d08023115616742ea80330d7e0a843bb87350476091c01b825d114200442aa849d010611fc283818280ff23dc01985d505421a5c0b34079804622ac01981e70baa08ec1508735021e008c03f80d3062e01e4aaf90f7085e572a069c373046501fe72d8e5901a603bc0898e2d11f6051471182d300fe197c34d8e5113a2557a03fc11300fe39620a2c0ef1be6051447a4113858e0be408980ee834f069c1bb416b83ce03bc6f992bb0eb21c3c72d839b02d6176c5d182792abd05ae6a780ef11f64bacaaf82370926380a0a2ce53028a38b40a88df2828b051c0a280531a9d03be72c8df31cb600fc1cd88fb0e161f2c2888e511c8e0db433084791ca901fe0f38e13046638b42498e0302d60adc1698df31c46042407792eb046e01fc0298147075903be08482731c8e00fc1cd87050e1a418c377930b1c9603bc6a7880f1ca505ae1b9837b26660c6c0c78e231be6128439487270dde1c2c3f9803f0735044e9758ba30926557a014c8ed28be49bc45582951142311200fc5bf18e5006e00d813d07c5006600f817d00322e8200fd46d003315d40898a8502d60b8c8da8637062a0c5c03a88ab081a0064409856b00360cbc56695cd2b4900660b580751156007c31f8075115605ac2068575003e16743bb82e3022646d48778637228a00640d8850d08f20ee42118127005106c610086050711006603a88ab02d6103400f801905c6044c8da90ef172618dc8a2831705f213541d2844d050608040d88c0f067e09541dc828484ab00fc9e58914803f05ac1718575022646d431b91450b260c5c26a83a500ea22ac21e81e5193a0954154401982d610342ba81130c6e45141718315062e0be426a80751156004400c801f077e204c282884710220a54141c8ab11220dd415d8282822701d408942a9807e4f2c01682a9121905ae31e82e302d50aa651290e3143d0a8e0ba81ca82df0e940b742578016444a11accf7153d08961b88671041e1a4c03d94a884130cfc1048c28844713e4470420f849e10820f8c5bf14f9077625795910b5a13644e241c786d638220dfd0d709462dba090c40d044a1b22043c4c706c5020e43e849c80ff01e46a7405d8732541417b40558926483201fc1e700a2017401f82e300a623dc0be403f807e0b8c35080550106021c5bf931680bb014403f81e700ba483413c812104ca04b68ca903a80bb01440f3805d037e09f4096840c837f559c1328502825b559c1368c5504de49344298d3f0551017602e858704fe0a0413c857504e6005c0968cfb0c6a0fac2068cbf2abe071c09a416385c211945e6412d80ba09fc140827902590586011806903b904b6011955f026a01a420c8579025904867b882411b09040e6ae80a1846e39da03fc51308d901460818f6100fe0144249951280a3402c0b181031ec2014415b80a11fae095c7c782bd1d6902861658eb480a3402c0288dc1005e3ad4090900680a301447eb826d201501460818f6101f63ad428b818f013a00f403f8051041e03e4050802680ff01fc7c781611f6240341648eb480ff040c7b0816100fe436c805826f1c8e09b47eb8301037e3ec478c8235201a0b1c2b8832125a240141518eb4837f214c0f886da80ff05840818f61021e1694011844f0066029403f851682c3040c7b0820f006e402c0b08a992782058e1378e4682c3402c0818f61006e05848068571037e3c642ed8dc10f4600bc02595330e0a1c2c83187cb03ce09cc9b4822282c340341688eb48207099480540a1820641fa03cc0ad2abe08cc9e685db03ce014c0b181610672008c2ea869d01420c9c66890f70a8e01e42068e1a80f3058435d837700f2069c21882ee85571afc11690dc84bb00dc12e41d984fa19fa031c1d703b2018a02fcc3300be19cc24242a99bae09bc132945b1a9d030602080c0853703e414d42a7818606a2130c261009d0a96975826d18a90a0e1e4909a84d7161401181e7050604ca0e4c1c92a0612c48ef42539ba240c2104c2090ca2026a125c3650d4906160c28294848b00cc0874185915614240c241b386123034291942083231b0cada41218ada053c1599532818f040c090406d818e15aa016c2951492147452b802d14e20be49878a7b22861d2453183df14da4c3c53d807500a60df430a886f076203540d989c314fe0d7ca18814914ed00b601682f904961d1437a807500a61854987824514f6128c69b93670f2a13544068a62805b0be412587450dea1d0430a812f00ea014c0fb837d01d24c3c53d84a31a7a34dc9b391a5005a1354026806d14c61b64406877b138611740c8843f059d092e30a81f70726450c3588a7b0a6a29fa122c2f90c2a4c3c1898a7b1462450c2518490847717cc44882a0818f0ab4063868e845b008c45586350681038e0719254844b16dc199420b82224f0430b420787aa228a0f8c68d0d22089415041e984a2) (ReplayFast.packedGroup 6 0x8ac01694bd00fa556c7884051882206a417c8045232e502c0108075004618ac079815b022207aca4a82851626260c0a7835b07162bdc3a492190df623843e486610b7e48ac0cd84ed16a9012687b91b6808f0a7c2198350808b124c124403f8ee2143a018c02108220fdc142402f8a1e11fa015c02100460ae2010c04700620adc02a92eb00a200841d88a3e80434c3c018851d007e00ac05681e700aa019415b80450ada00bc10b870520c609b40358265004216fc074870d0dba01c438587cb0f5e0be40fb8d4700de01240f8406f9a7a053c1b6800480d709cc03f936b001901263a087330e921bec1b5836f009246fc02689bf09d22702026c4df22c9012651c84ff146d011e02681e700620adc022856d0a3a0be40108075004603a48b98055147a256c843837d03ee351c136864b008e01243a4807f06de072c1b5830a80ab01340f38411008a00fc906824104f209da026c1e7082200fc032920d04f20152025c41107ed00c6025802b009a03d4106851d00ea079c18c803105020dec2858370809700ac28e807501ea03f4025809127960c64108808c8097104401f920d008a00ac0108a1d0b3e02ec1114045808a3b14168903c808b3b142088dd7005e00fc096903b0ace085c38686dd01d240cc0a7807080571044011816b279a557c249832b009600fc055824101d200ac36f87d70b3100fe2088023008a01ac0b583a5007e04545e493cd03b609bc76282d100dd01ae02283a5007e147411c811501d20104034806b085206ac83a80851e42421c04881af014101ae0228069074a00fc0f38273002e03e404a867d01050116028803b0822045401183af0eb21c3c022816b04c609bc7b9849301a5011628e8051008a005404a80c10c6a18dc0cc841101d2147c02a806b0c3903e628e80f500ea0c6401880a0818304d42498411054a559a050c51d01fa03d403a81e706320dec31480998d72089435540958a3a03f407a8075056e02449e58319011b1a4c0188370808b147407e80f5022a01d4074806525d64bbc97b82b7008a02449e5855b06320b8434982e5116e0dc200fc075004600b452a8a5914a628f4688801e810b00fc032c4111aba37646eb802105a20e6c38587cb0b7e0db2026c02321b604d2010c02300ea00b401f83a50042013409a833f00a6147c02a80650c6e12148bd861d09aa053c4c9916f136501960118021009a01d402980550a3e00b401f83a504a601d4011814f07f2268202ac2591bad0136011802d009a03ec02a804d013a008c07d8021005a18d431b90db0842244a026c021004600b401f80e902d6176c2499567279e0cac050804b1e52053c3074021804600b4202955f09261a84010954e807b193432c8376806302dc0e0400d80e63fec01e804d001a3f6401883e50206013a01ec03d0bb6013201ec04d007a00340188ffb07ca503c0468099010d013602680851fb203e403240859ff63fa401880f907ca01cc180809d01d617dc06086c303ce112c042404d852a00c6018800d01f23fec2b683e5022600c40068db701d2421caa1804d1e1e11647ee4031806210446db406582264baa018c03100ea025407f40319fb203a40188f0f00ca36dc0258ffb0c1e0256027814f1fe1019607d8646806310446db8ffb00ca025428d88d100610256032809507e611641f2409580ca00c409184591fee3d7421382691c8100c67f48fd91b6e00c41d587510ef21d3c36380e91fba0134a6b860f2a82025421b845b078e128c7f84095812a39042178269127e3d7204acfe91fb203a46db804d0c1e00c41d587510ef21d3c3638cab015a02e405d812b1fee458c7f0843902ba116c4fb83c7012a024c0fc812f021504ae26a842b127e0f92091d5d709aa10d42158fd91b6e03a42048265130e3d743d98f0e8227013c1688ffc81f3550407c8ffa82073eac0438c6d20d2290a07cc49307c9029601180a4810f383404340bf95b62b3c2298928814b0614191408796fe00cc011803d010e2dcc0528293017d03de2188479085d038e1428010818f004486e82848153064403c40878046022a03cc02328fe022a03bc023115600dc450401180f201dc07c801080ef00440118087026a02740488077074a0304034803f0852103c041c083145101de06380870152024409a85f50be601dc07182a500a1038e028903d2ace2fb476240a9810e04d400880c700460b8c2f080e30133079c01e809d004622ac13d80530d3a2f9c0d2920a810f004404380c70022079c01180a90206026428f80f702c241d42c3827f00a204dc20c933904622f3416d83af0e9e43644738f4104ca3e5a07bc11302de03da089c0c70be600440118051029a062207bc0c7020617cc28f809901ee0b4c0c440f781ee4212081c0c7002217cc429840c81ef00449e580a90046178c3a787590e1e034c10b81030ff204ac07b811315ae374a089d0d9072a03dc6c98d6f1b9a180447385ab04421f0a07bc23702963bc2069d03d2ace35b2063c011022603dc06380d2822701e407cc84101df0c045d040c781de00440a3811300f2008c091903b10823f142b68ec3058a043c04e88ab007a03e428b8027031e031a091c087021d044e089812301a7034c0874123822604c40b38cdb0b0e01640a2955f01320bf401f8023028e306c20c933901864e6411882db0a3e))) (q (q (ReplayFast.packedGroup 6 0x13405680db05f20214039840708be1a6404593670112489c0b884d301fa143a045c45f0bae008426a85232306320c10540858a3a0be4026808501124d9c26a89fb01164efc383408b809a022405980b901150236353848327de1a02045c3c10a3a0be49b384d500ea253c8a187450f1e006c4fc812f011e123200dc0db04860f6400d8026811302cc05c8075004a2192042c0b30172147417c91430e921bec3a286f5015a008403a835b078a26740d98ab5010a4d9c2518b4b004b189c012948507b20552042c4d513f61a9c340842509090136056851d05f2104403a8b3b133e2c649dd80b303ee351c35a89fd06c21d243a086fb0e6601345a98d2f02ee2d6c0cb83ff0d4e1a0421288ee809b10dc01080e908b61df43d6851d08222cec9dd89fd163201d44cf81f701b612bc203918b049a2a1c04284d523062c0c8f3804c810b0684a8d8ab7196e4c52041c4630c4e0f64a42400f81621044007846280ff0084011834280fb14645ed407381b65422038c1dd14f216b453a406f8042008c57b4067817600c2028c0f5016e0c340e08c10809f0dfc15140498d7e078a004c4110115001e0338485035213540338daf1b720abc02884271b5a36a41ca85731b760a2404e80491ace00ec1d5874f009e0b443ac870f073601bc378875b20c602b45cb8db3020a01c429f85ff0bf617f40f38273000e30fc09281ed001205cc049810a801316ac201840102ee10ec08540078012001c0838403044e12d439682dc80e32fc41d5406fa1b20424473860104424c32028c0671b5200ec6dc8dbb00a216fc1d587550f96013c168836c80a3019c6d48daf1b720abc6cc805100e200b41098289060200ec0378dad1b7615cc0de83ab0eaa1f2c03980fd0d024ec46d581210c3200dc3124073854e0a3c27e835280e336e402880671b5200ec1578d9900de008c2f9876700e20a241539385089613f40714071881a16dc0ea406f9b7636e42d890bb25aa12bc6d885ff07561d3c3c18469009d019e6dc806704de352a033c0511b5e01046dc8289013a36ec0348067281e06ec0758429081e36d4330804f18120b441268929017e2b3c1d890ab08aa004a033c0511b5e36e40348dbb05120274020802300ce4f9406283e7009e464406582d11579019e01180511b7201a46dd840f009e0b441d886e280a301446a5826f1b7101460ea80ef00ce36bc0ea80510352010404e940f037603ac2148c09049a46649b840679b5e008c0068db90bca0124032d541005901466dc8da9001a36bc27a8d670093124c1444047808e008ca0e40478daa008c4558156806b141c0714029927a008c00880352b2e2cfc39280291d2244fa014cb57006a565c02380291401011e59f85e31196011c423403580221afc52c81fb0bc6232c01189a30dae019c59f80490e4a174c86e85930b4224b410c803524da049c204840b114e165445090f70a3208543cf821a806b1afc59f80110046012439290dd0b3a174c02884ed006901460248a0116ae00a64fd8028809321f459f40478046004493681950e4900a60bb8d1e80270a5458d802900922d640098b5500ea268402889ff2b0e011c5ae8b3d078a2fe488984a3169e0d2c05680558822541423a81e508690146010841100922d640098b551196035410182850692206405b80b100a205ec0bf8119160a224c9318a8880a3012420888cb01aa00a45ea833f00a900a6024802916ba014403a84110042268458d80470a0e080c1a481a506ba0152028cb3d00922d6449d802916ba1abc26a801316aa141c4ff81771a3e2c6a014c5051679004e59e887d1636004c014835d16b900a6009833f09de193c3df401380262d64028950f22de1354014806516ba2cf42038c2708d62d3c251817d13410196014801316b207f435b90510e921ef402891e913fe02d459e402980262d640fe86b720a21d243de805100ca2d748f489ff00522cf2032c01301d206145ac801303fa1adc82887490dca2d1c1ac9204802724ec58d806516ba14d4009406b880e134422f4065927601d44d084111196011c10180d5030213c40da833f09d6015610180751342008420888cb16b20a141a482570d2a02dc058834c802713bc3278013067e1efa009cb1b00aa00845ac80132225015603a89a116b2128c14c8b4e80a303a49ea84ed0111011e0fb86b10cbe200482887490df61ef44ff804706aa01445ac81f309ba4a14251815f17fa07145a78151029e2c140db846b090203b43bf893b0822062a028c0470cbe0d5427295b0808f011c024c87d1679011e5ac81f70d62197c40090510e921ef44ff81f309462d3c056837d015e24ec59e8411008e54145a381b702922d52023c1f70d62197c40090510e921cfc3de89ff008e02b4057893b0822541479c8b5903e6128c5a781b718721b3c5aa404783ee1ac432f880120a21d2437d89ff06aa139c5ac84dd17fa13b48c18b04808b1474000c0510492015408080010626011420891972816008401181bd02b6079c31a8637053e00dc15081d917b6194c65f80470146012428681cc80ab0144000841106260084011822b02b61314ab24051800209241898411232e06f406d80a703ce04e42258b8104a244445ed8602800310441248313008a465ca05802100460adc02881e72b1e000409c824f00aa3244150405580e6) (ReplayFast.packedGroup 6 0x172433d8593003d005e00e83b70385004e32f80131499002e32f8001002e002c0094017804616fc016400b804600b4010851d05f24c3c00680ad0016091c03a894d0cbe2fdc00b8451013a1ab401289b714821bf407a824d080e2912012c00d015a147417c91752285005e32f8a4703e245d43fd400b8002197c00680ad261e147417c8075129a002c52389c106be1fec3a486fb23da067451c817102ee29d432d8ca52629002e00581e68027008c987851d05f2008403a9565033e037a005c021004600b42288075261e253432f800d015a147417c841117ee009400b85bf0b260fdc1fc801327de0e2c005844b0e921b9ca7993a2804b008c016802108a21ab432f800d015a4c3c28e82f90b5e4d9c4db8a410fc2085404f8a44802f197c5fb8075261e2534011802d0a3a0be437987d3033e2902009c7d3079a2902006d30f0a3a10448cb8013001a009c0f38273002e010c000804500960094015404b8042008c016800108a2147417c8075149629bc9b38e7d0f61011602288730001009628e800d0046009c01685bf0042010c228801317ee01d4987894d0b260be4012858f1481009600081e704e6005c0129266808b008428e8023004e00040f38013261e0be403a95651cfa037a021c0130a3a1044006802717ee01d4987894d004600b42c9919705f207c452389c114fa19ec34385c9071e29ac26d804314c1009e0008015004e079c006801306f6092428e86350c6e104413c803704fa01f402e40278a3a003431a86370026011401381e7041e0dda013c00d0822005428e80450002004c8cb80268057009c1244025801a168c28e86350822079c2c2801308b209f401b82a1197e1ddc62183770049009e1bb8cbf19490096022805c8037104400d401f88220fe4000400d800214740068411008a004c1bb81e7232e36f4652824f04a203cc43d930f08221474022849328da0b4c8cb950523b212f401287bb0d02210c013400d803e0034000804b08b20922006c0130136007c208851d0042001c006804d0bca00ac16d8398809b1044011806480573ffc78885630179007e009837a8037001c120800c8027004c00081bd1615004e009851d1906079c06c8b6b003643dc249844b003e19c4987840d0b3600960108411004655940128de4803f4c3c010843105160a1200dc51d03ce03640098c83050e0dc45b5831320ae000420883f70a3a008c31a840d0c2622a412d8484802710448cb930f0a3a008403a80230ca2079c079887b1852071c34f827d0bba176413a855d277a15d490181f48003008c009930f0001002e33693248003147417c802100ea008c0058285292a2c4c0fb86b52a2a1d243de800108a2007c3e4801b13ee00ac5a093c3174a2d0a015c021050a008c00f87c900561ae4011850500aa56fa015c02300422c4c14280ad017627dc1e2914b1685007e01180210a3a2c4c03a810d050a0be4208841713ee506c5a0813d003e54140a08154803f30e40db846111aa2d0a000c00b00420a14000801b003e088c01082850a0a10c420891972a0a01d401194950cfa0dac87b8d3b047a053c28a401f8042002c14280010a0a147400d83610046260c17c8b1300ea52540fb95150e921bec08680ad017202cc00f88150b6a05c40cb802b0cfa0dac5d2813d0319007e0108285016602b428280230036260c32f88cd168a1bec5898075292a07dc5a6812f04460adc33e836b03ce2c0c0ba804f032e10ec21f80cf01a2047408d86c50fda1ae406e836d066a078480b401b88220b7a000c00b168a172428e82f9004600845898075292a07dca8a87470fca1d0c38c87490e7e1ad418285e90b26008c010851d16261f241ae8075292a07dc08682850822105c4c181c916a600040568271048e330c003824114a9000601082850046043420b8983162601d4a4a8001156e0dec1ab40018a3a10440008cc300de124c6f2400b8a3a0be420880750036465c3cc894d00162c644fe95150e921cfc1b0801f16b60c140e48b5300862cea00fc01b0016007c59d84110f32088a021c4ed00d5002e005801f8a3a104400d800103ce499cac7833f0f32008c189813920ae0b341b58329003e192c012c26f10ed007e03a894d082237945268a3d14b629648c591df14a5002e208801b0f3201d4012804d001627a44c68a9f04962c72005c41100361e64012851d02ca01d418c862903ce112c02695050016462c4fd840924ce563c50980db05f24d9c00f824307b204f4a4b8043102215741dd8434803f18a428e841100ea467400f81e1177e0bdc19b85bf0c6e3792021c42308220f6409e80431021002e010807500462c4400582570fee3fe4a80871c809b01d447080ff162203c41ab8aae804b10443cc851d00ea0dec1b886512b1e382200dca130a3a0be40108075009a006c05d80b70162002cab980830e39006e02686b3010a2c444f4801b09b2022c58b401b804a14745888075131a27a44a680ad05f214ac3dc87b502b21e3c3d0823500361c1ca7380730d4e0fec58b84b70325006e28e80b301720f04044801b162902268e3831315bd009658880b3017201d40128934810b013435980ad0a3a0be4010841100ea450c3a486fb010a03fc00580f12ae645b438e8afd0c4e0d6c1e2815f1672053c32d8ba524f2001c1e181790aa5021628e80b30172)) (q (ReplayFast.packedGroup 6 0x195c243807b001634ec8de9081004e00bc2af8bb312020ebc3aa879b090a053c33881ad094e14842a94017801e41cc01c90f6801f043c005c00100660004004821d20e60924005805303ce51fc014400b801208740088001015205b40114009803a002400080330091002603c8003871a038a000c0010ece00749ff80010ece002400b8086800331142d2810f001e002c603800f0006000417d88d08003011c0f38001021e003c0058c450006161c83a8011015a025c02c816108320062007c0030022079c14b85d50926003c0878c450b0e17d400d8162801f0b5c622861703aa011cad182bb04c223cc1e4814f0212032438d85968007043c001800b180e000c0078c45021e011c2f9822d06e5003e087800300163114034853b021e3114001800b00d2011c0008011015a006400781e6803300b424284ed007a010a007c2fb0895000e008810f188a011c056804d001e006401b8025000200fc09d8002807f28f44dc8a5b19de28d2000cb1d16b61adc0004003821e31140238011009a003c00c8037068a4864789804b004a000c330922b007e0104588403f821e0be4056838b0e921bec01f80f10083109c066403f9a5e47b4580832d07c100960238345015a009401f802d0086010478992190d6219848b6404b868a0324012803f005a010c1e480411e260afc18e4037821e006c622400f821e311400d810f188a18d42ce85a10d7e013400880470be614f400a804f0632014401b85b1219e00446228047015a569c17a800f01c600fc01683c91a5e126c15d88650c46012a028c015188632a417b81d7039e077c1c4844d030e0f22027cc450be61afc027862f0025013e0878c45006e01a415b813f03a901360878c450d8641dc0e7921d17264504a3f85f3003601341898c0725fe173a026c5f30c6a0c6417b81170ced00f6697800e8073174c1554035843a172a017c5f300b5006600c85a5000900660028017802e039c18b803d06e5005e00b80190d7e0fbc1008035005e00cc00e8c35018e06045774035802e0fbc01a86bf1d22174c86e844d21de06c200bc315002e302466c81b901ce0fbc10086bf062e004403682bb21de0f2402b9114802f0c5c0524003802e07fc00180388097141c23f4045810e043a001c1fb0005002e00281e7001600a62ea88f711c6062411680e3062604e2005c005001606bc1024001800200a2021c001095501060008afe807f0004392403d8002061201dc00102a500e600082668063150c1d4402f80021b4a016c0010b0500ae0008132804f150c17f4025800213da011c0011b1d008600095ca803f150c31f401d80022dca00dc5431531005e00081ee802b150c3bb40138a862282007c001126d00362a183ea80170004061400580020a52001c90b0003000c8c88001000a1e9400140058006080c20880f3000a000400182030042002c094800d08220fdc01194d901ea02c405b807501fe5114ab280610036003c6f2837906ba06fa006c0f50006080c006823907ba017a006c0030a3a10440f380f5016202dc1018143073218a4028882704520382002c021001604a400180f5016e147403a81c1001a019c0028069063100360058003016e008409480b1040603d40d181af005d002e0008c5b0006080c20890d30162147405b80db00ea079cac7844b24ce035c0308c3300a20854332831902720da42e84003801a147403a80fd01ea079c00183190c52002c04c837a8017002c00180150026006a00ac2090135004e006800303ce002c00a80f501fa4c3c000801d053e004c9f782390896135c43880208027003498780210046001424283dd090242b414682bb02aa2af4632844a8007002c00a800d0006005c0098001003b079c28e841100ea168c65f82a1060219541c140138006002c006930f0042008c00d80010026131410340178006147418981e7001604e400b801b001a03d407e806905ae521c1d34017a61e01fa009c51d0626079c07a80fd00ea04e4166958f1cfa035c1c282d680071474189800320ae003420881430001000e0058015001a147420880230026010400b80030b7a1a6435380631949000e00684110006002c00981e727de112c9878017006210a46f080b301ba0ddc0a1918113f5005e00680130082002c00a80f501fa005c04e811f01ba18c401740178006008ca3685bc8027007c001c51d06260034034800520ae000a002c41107e20002001c0030b460002001c51d00160034034841100061e5c0028039026e0ebc3a790d905a60a4408485850c6a18dc15b801503ce008c32e83770636083c14e85bd0bf20e0a001c5850a3a002c00680690c6a0b4c15b801503ce104400187e30076000488085a30bf219745ed838306ee00f42d881e880071614000851d0016003403482b7026e4adc3fa87570fda43643008635002a10442d1865d06ee0c6c14e84a100060ebc3ce400b8016004c5268863002e13541458a64802f4c3c0108013149a008cab2851d05f201d45308a3f26ce067c6d14013a61e004c00b885900dd005e006801301b602cc05c80fd03ce499c2258875084e088c046867d06d600fa009d30f001a002c011802d015a008453e89c5149611441e2800114de074c53c400b80264c3c32f800b00e21354011802d0a3a0be40108bf70a72005c9d1806f0b7e13741d88a4714d6) (q (ReplayFast.packedGroup 3 0x400186350cae03da004c6bf21ba002c12f800d043e0022006c003000200bc07b400984be002435f90dd003618d42ce85d3001a43dc3b6802a801b127c17a400b8ba6002c748844c8017174c35f800321ba0004217840900261554004801b21ee087c13540098d7e000c86e85a119c200c42048034800f1b0ca3380038d7e30f43b38009000617d42f980450b3a168431a822d001a4644acb853120ee1d7401081cf03a2069c00340038b4a000c6228001001e005c12485f30016169407180192b32103200cd3e3045e330a005c001002e003c12485f303ce085416682e7047a03942fa821d24ce078431980810c16) (ReplayFast.packedGroup 2 0x143b38c450be6000400680070006092435f862f00ed000e004800d0b3a16842068015003e08b4005800303ce0ddc2838003000210c4158933d050d002e006801f045a002c2ce805920ea069c23f40078012001c01d80108017002c006c0010489002e35f85550026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31291 : (runProg 6 (evenMask 217) (s31291,get4 s31291 0) p31291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7739 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R Z5156 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),(R Z6131 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6920,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z185,Z4366,Z185,Z185⟩,⟨(R u88 Z1162 88),(R Z5421 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),Z6428,(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122)⟩,⟨(R u63 Z3232 63),(R Z7071 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4747,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1399,(R Z5667 u36 36),Z1399,Z1399⟩,⟨Z2389,(R Z6631 u104 104),Z2389,Z2389⟩,⟨Z3462,(R Z7341 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z648 79),(R Z4981 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5853,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6784,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3696,(R Z7571 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4010 u36 36),(R Z7806 u118 118),(R u65 Z29 65)⟩,⟨Z926,(R Z5229 u84 84),Z926,Z926⟩,⟨Z1923,(R (R Z6166 u74 74) u122 122),Z1923,Z1923⟩,⟨(R u63 Z3037 63),Z6960,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4466,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R (R Z5533 u38 38) u96 96),Z1265,Z1265⟩,⟨(R Z2240 u108 108),(R Z6506 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3258 127),(R (R Z7117 u74 74) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z480,(R Z4816 u36 36),Z480,Z480⟩,⟨Z1478,(R (R Z5719 u38 38) u96 96),Z1478,Z1478⟩,⟨Z2454,(R Z6676 u108 108),Z2454,Z2454⟩,⟨Z3539,(R Z7363 u104 104),Z3539,Z3539⟩⟩,⟨⟨Z697,(R Z5018 u36 36),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6011 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2684 124),Z6825,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3733,Z7634,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u84 84),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u65 Z68 65)⟩,⟨(R u18 Z986 18),(R (R Z5260 u84 84) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2002,(R Z6288 u118 118),Z2002,Z2002⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),Z6989,(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4550 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1298,(R Z5554 u38 38),Z1298,Z1298⟩,⟨Z2329,(R Z6551 u108 108),Z2329,Z2329⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4870 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R Z5762 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R (R Z6712 u118 118) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3614,(R Z7416 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z5069 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R Z6841 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3764,(R (R Z7668 u104 104) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4214 u36 36) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R (R Z5281 u38 38) u84 84),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2083,(R Z6332 u108 108),Z2083,Z2083⟩,⟨Z3194,(R (R Z7030 u108 108) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z343 79),Z4636,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5599 u38 38) u96 96),Z1369,Z1369⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6595 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3392,Z7299,Z3392,Z3392⟩⟩,⟨⟨Z599,(R Z4932 u84 84),Z599,Z599⟩,⟨(R u22 Z1517 22),(R Z5791 u38 38),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2542 49),(R (R Z6747 u74 74) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3647,(R Z7446 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z752 79),Z5130,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,Z6091,Z1814,Z1814⟩,⟨Z2855,Z6878,Z2855,Z2855⟩,⟨Z3826,Z7709,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7751 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R Z5161 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1900,(R Z6140 u74 74),Z1900,Z1900⟩,⟨(R u113 Z2955 113),Z6934,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4382 u36 36),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1218 88),(R Z5470 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,(R Z6444 u118 118),Z2191,Z2191⟩,⟨(R u63 Z3241 63),(R (R Z7081 u74 74) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4759 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z5676 u38 38),Z1406,Z1406⟩,⟨(R u106 Z2393 106),(R (R Z6646 u104 104) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3491,(R Z7346 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),(R Z4993 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5914,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6790,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3703,Z7584,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,(R Z4054 u84 84),(R Z7814 u122 122),Z35⟩,⟨Z960,(R Z5234 u84 84),Z960,Z960⟩,⟨Z1968,Z6244,Z1968,Z1968⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6971,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4482,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5538 u96 96),Z1273,Z1273⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6520,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3263 127),(R (R Z7121 u74 74) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4825,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1482,(R (R Z5724 u38 38) u96 96),Z1482,Z1482⟩,⟨Z2471,(R (R Z6684 u108 108) u118 118),Z2471,Z2471⟩,⟨Z3560,(R (R Z7378 u104 104) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z711,(R Z5024 u38 38),Z711,Z711⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6022 u118 118),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2700,Z6829,Z2700,Z2700⟩,⟨Z3743,Z7639,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1025 22),(R (R Z5265 u84 84) u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),Z6306,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3140 63),(R Z6999 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4570 u36 36),Z300,Z300⟩,⟨Z1304,Z5560,Z1304,Z1304⟩,⟨Z2341,(R Z6562 u118 118),Z2341,Z2341⟩,⟨Z3320,(R (R Z7162 u74 74) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z569,(R Z4904 u84 84),Z569,Z569⟩,⟨(R u22 Z1505 22),(R Z5767 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2527 113),Z6719,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3618,Z7424,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),Z5103,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),Z6064,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6849 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,(R (R Z7672 u104 104) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z162,(R Z4234 u84 84),Z162,Z162⟩,⟨(R u22 Z1086 22),(R Z5287 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2108 u42 42),(R Z6343 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3199,(R (R Z7036 u118 118) u122 122),Z3199,Z3199⟩⟩,⟨⟨Z353,Z4694,Z353,Z353⟩,⟨Z1376,(R Z5611 u36 36),Z1376,Z1376⟩,⟨Z2377,(R Z6603 u104 104),Z2377,Z2377⟩,⟨Z3412,Z7304,Z3412,Z3412⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4956 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1532,(R Z5802 u38 38),Z1532,Z1532⟩,⟨(R u49 Z2546 49),Z6769,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3663,(R Z7460 u122 122),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5138 u36 36) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,(R Z6098 u122 122),Z1848,Z1848⟩,⟨(R Z2881 u24 24),(R Z6886 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3831,(R Z7715 u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7764 u118 118),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5212 u36 36) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1907,(R Z6148 u74 74),Z1907,Z1907⟩,⟨Z2972,Z6938,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z201 1),Z4402,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5510 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2214,Z6460,Z2214,Z2214⟩,⟨(R u127 Z3250 127),(R (R Z7102 u74 74) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4774 u36 36) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1423,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6652 u104 104) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3498,(R Z7351 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z678,(R Z5008 u96 96),Z678,Z678⟩,⟨(R Z1630 u24 24),Z5970,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6808,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3722,(R Z7596 u122 122),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R (R Z7824 u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5244 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6260,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3062 127),(R Z6980 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,Z4510,Z275,Z275⟩,⟨Z1285,(R Z5543 u36 36),Z1285,Z1285⟩,⟨Z2300,(R Z6532 u122 122),Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R (R Z7126 u74 74) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4859 u36 36) u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5749 u96 96),Z1492,Z1492⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6695 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3587,(R Z7388 u108 108),Z3587,Z3587⟩⟩,⟨⟨(R Z718 u74 74),Z5047,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u106 Z1749 106),(R Z6028 u122 122),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2738 113),Z6833,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3749,(R Z7645 u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5271 u36 36) u84 84),Z1064,Z1064⟩,⟨Z2038,Z6314,Z2038,Z2038⟩,⟨(R u127 Z3154 127),(R Z7016 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4590 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1308 18),Z5573,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2345,(R Z6568 u122 122),Z2345,Z2345⟩,⟨Z3327,(R (R Z7169 u74 74) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z581,(R Z4912 u38 38),Z581,Z581⟩,⟨(R u22 Z1509 22),(R Z5778 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2531 113),Z6728,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3633,Z7434,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),Z5109,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z6075 u104 104),Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R (R Z6864 u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3795,(R (R Z7681 u108 108) u122 122),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4250 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5300 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2115 106),Z6404,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3213,(R Z7057 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R Z378 u24 24),Z4710,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1389,(R (R Z5653 u36 36) u96 96),Z1389,Z1389⟩,⟨(R u106 Z2381 106),(R Z6612 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3420,(R Z7325 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z618,(R Z4969 u36 36),Z618,Z618⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5807 u38 38),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6774 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3680,(R Z7471 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z761 15),(R Z5145 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6110 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2885 u24 24),(R Z6892 u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3845,(R Z7724 u108 108),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u84 84),(R (R Z7780 u104 104) u118 118),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5224 u84 84) u96 96),Z917,Z917⟩,⟨Z1918,(R Z6159 u74 74),Z1918,Z1918⟩,⟨(R (R Z2989 u42 42) u60 60),Z6942,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4426 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R Z5522 u36 36),Z1236,Z1236⟩,⟨Z2235,(R Z6476 u108 108),Z2235,Z2235⟩,⟨(R u127 Z3254 127),(R Z7108 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4779 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5713 u36 36) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3528,(R Z7355 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z693,(R Z5013 u36 36),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5991,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6818,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3727,(R (R Z7617 u104 104) u122 122),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4087 u38 38),(R (R Z7829 u104 104) u122 122),(R u1 Z44 1)⟩,⟨(R u18 Z974 18),(R Z5254 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1978,Z6280,Z1978,Z1978⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),(R Z6985 u104 104),(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨Z286,(R Z4530 u96 96),Z286,Z286⟩,⟨(R u18 Z1290 18),(R Z5548 u36 36),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2321,(R Z6543 u104 104),Z2321,Z2321⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7136 u74 74) u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4864 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1496,(R (R Z5756 u36 36) u38 38),Z1496,Z1496⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6703 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3594,Z7392,Z3594,Z3594⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z5063 u36 36) u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u106 Z1756 106),Z6042,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2745 113),(R Z6837 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3760,(R Z7655 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R (R Z5276 u36 36) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6322 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4610 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z5581,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨Z2352,(R Z6583 u108 108),Z2352,Z2352⟩,⟨Z3353,Z7295,Z3353,Z3353⟩⟩,⟨⟨Z588,(R (R Z4926 u84 84) u96 96),Z588,Z588⟩,⟨Z1513,(R Z5783 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R Z6737 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3641,(R Z7439 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z748 79),(R Z5118 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z6082 u108 108),Z1809,Z1809⟩,⟨(R u127 Z2847 127),(R (R Z6868 u104 104) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3811,Z7694,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z176,(R Z4330 u36 36),Z176,Z176⟩,⟨(R u88 Z1156 88),(R Z5306 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2167 106),Z6412,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3226 u122 122),(R (R Z7066 u74 74) u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z390,(R Z4734 u84 84),Z390,Z390⟩,⟨Z1394,(R Z5660 u96 96),Z1394,Z1394⟩,⟨(R u106 Z2385 106),(R Z6623 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3452,(R Z7336 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z4975,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1551 u86 86),(R Z5813 u38 38),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2594,Z6780,Z2594,Z2594⟩,⟨Z3690,(R (R Z7481 u108 108) u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z765 15),(R Z5151 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6124 u74 74),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2912,(R Z6898 u74 74),Z2912,Z2912⟩,⟨Z3854,(R Z7728 u118 118),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7746 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z5157 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R Z6132 u74 74),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6925 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4370,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z5464 u36 36) u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6432 u108 108),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u63 Z3234 63),(R (R Z7075 u74 74) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z406,(R Z4751 u84 84),Z406,Z406⟩,⟨Z1400,(R Z5668 u36 36),Z1400,Z1400⟩,⟨Z2390,(R Z6632 u104 104),Z2390,Z2390⟩,⟨Z3465,(R Z7342 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),(R Z4982 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5861,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6785,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3697,(R Z7573 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4014 u38 38),(R Z7808 u108 108),(R u65 Z30 65)⟩,⟨(R Z940 u17 17),(R Z5230 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1955,(R (R Z6167 u74 74) u122 122),Z1955,Z1955⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6964 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4470 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5534 u96 96),Z1267,Z1267⟩,⟨Z2249,(R Z6507 u104 104),Z2249,Z2249⟩,⟨(R u127 Z3259 127),(R Z7118 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4817 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1479,(R (R Z5720 u38 38) u96 96),Z1479,Z1479⟩,⟨Z2465,(R Z6679 u108 108),Z2465,Z2465⟩,⟨Z3540,(R Z7368 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z705,(R Z5020 u36 36),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6012 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2687 124),Z6826,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3735,Z7635,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4130,(R (R Z7851 u118 118) u122 122),(R (R Z87 u74 74) u82 82)⟩,⟨Z990,(R (R Z5262 u84 84) u96 96),Z990,Z990⟩,⟨Z2015,(R Z6292 u122 122),Z2015,Z2015⟩,⟨Z3124,(R Z6990 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4554 u36 36) u38 38),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u18 Z1299 18),(R Z5555 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2338,(R Z6552 u108 108),Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R (R Z7155 u74 74) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4871 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),(R Z5763 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6713 u74 74),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3615,Z7419,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z731 15),(R Z5070 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z6058,Z1782,Z1782⟩,⟨Z2806,(R Z6843 u108 108),Z2806,Z2806⟩,⟨Z3765,(R Z7669 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4218 u38 38) u84 84),Z139,Z139⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5282 u38 38) u84 84),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2104 u42 42),Z6336,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3195,(R Z7032 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z344 79),Z4646,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5604 u96 96),Z1370,Z1370⟩,⟨(R Z2372 u38 38),(R Z6596 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3395,(R Z7300 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z608,(R Z4933 u84 84),Z608,Z608⟩,⟨(R u22 Z1518 22),(R Z5792 u38 38),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2543 49),Z6764,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3649,(R Z7451 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z753 79),Z5134,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,(R Z6094 u118 118),Z1815,Z1815⟩,⟨Z2859,(R Z6879 u118 118),Z2859,Z2859⟩,⟨Z3827,(R Z7710 u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R (R Z7752 u104 104) u118 118),(R u1 Z16 1)⟩,⟨(R u79 Z793 79),(R Z5162 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,(R (R Z6143 u74 74) u104 104),Z1901,Z1901⟩,⟨(R u113 Z2956 113),Z6935,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4390,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5472 u36 36),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2197,(R Z6446 u122 122),Z2197,Z2197⟩,⟨(R u63 Z3247 63),(R Z7096 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4764,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z5677 u38 38),Z1408,Z1408⟩,⟨Z2394,(R (R Z6647 u104 104) u118 118),Z2394,Z2394⟩,⟨Z3493,(R Z7348 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),Z4998,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5915,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6791 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3706,(R Z7586 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4066,(R (R Z7817 u118 118) u122 122),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5236 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6248,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),Z6972,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,Z4494,Z244,Z244⟩,⟨Z1274,(R Z5539 u96 96),Z1274,Z1274⟩,⟨(R (R Z2267 u36 36) u60 60),Z6521,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3264,(R (R Z7123 u74 74) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z512,(R Z4839 u36 36),Z512,Z512⟩,⟨Z1483,(R Z5728 u96 96),Z1483,Z1483⟩,⟨Z2477,(R (R Z6687 u108 108) u122 122),Z2477,Z2477⟩,⟨Z3561,(R Z7380 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z712,(R Z5025 u38 38),Z712,Z712⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6023 u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6830,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3745,Z7640,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1027 22),(R (R Z5267 u84 84) u96 96),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),Z6310,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7002 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4574 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1305 18),Z5562,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2342,(R Z6563 u118 118),Z2342,Z2342⟩,⟨Z3324,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z578,Z4907,Z578,Z578⟩,⟨Z1506,(R Z5774 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2528 113),Z6720,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3619,(R Z7427 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),(R Z5104 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z6068,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R Z6854 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,(R Z7678 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4238 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5288 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u106 Z2110 106),(R Z6344 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3201,(R Z7053 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z366,Z4696,Z366,Z366⟩,⟨Z1381,(R Z5613 u36 36),Z1381,Z1381⟩,⟨Z2378,(R Z6604 u104 104),Z2378,Z2378⟩,⟨Z3413,(R Z7305 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4957 u38 38),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1533,(R Z5803 u38 38),Z1533,Z1533⟩,⟨(R u49 Z2547 49),Z6770,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3665,(R Z7466 u118 118),Z3665,Z3665⟩⟩,⟨⟨Z758,(R (R Z5139 u38 38) u96 96),Z758,Z758⟩,⟨Z1854,(R Z6099 u122 122),Z1854,Z1854⟩,⟨(R Z2882 u24 24),(R Z6888 u74 74),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3832,(R (R Z7716 u104 104) u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R (R Z7768 u118 118) u122 122),(R u65 Z21 65)⟩,⟨(R u22 (R u18 Z875 18) 22),(R (R Z5213 u38 38) u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1911,(R (R Z6152 u74 74) u108 108),Z1911,Z1911⟩,⟨Z2983,(R Z6939 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z207 1),Z4406,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5515,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2215,(R Z6468 u104 104),Z2215,Z2215⟩,⟨(R u127 Z3251 127),(R (R Z7105 u74 74) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4775 u38 38) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1424 124),(R (R Z5709 u36 36) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3506,(R Z7352 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z684,(R Z5009 u96 96),Z684,Z684⟩,⟨(R Z1631 u24 24),Z5980,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R Z6811 u104 104),Z2647,Z2647⟩,⟨Z3724,(R Z7604 u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4078 u96 96),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨Z969,(R Z5246 u84 84),Z969,Z969⟩,⟨(R Z1975 u118 118),(R Z6268 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3063 127),(R Z6981 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z277,(R (R Z4514 u36 36) u96 96),Z277,Z277⟩,⟨Z1286,(R Z5545 u36 36),Z1286,Z1286⟩,⟨Z2304,Z6536,Z2304,Z2304⟩,⟨(R u63 Z3272 63),(R (R Z7127 u74 74) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4860 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1493,(R Z5751 u96 96),Z1493,Z1493⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6696 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3589,(R Z7389 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z719 u74 74),Z5051,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u106 Z1752 106),(R Z6030 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2739 113),(R Z6834 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3756,(R Z7647 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4174,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z5272 u36 36) u84 84),Z1065,Z1065⟩,⟨Z2039,Z6316,Z2039,Z2039⟩,⟨(R u127 Z3162 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4598 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1315,Z5574,Z1315,Z1315⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨Z3328,(R (R Z7171 u74 74) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z584,Z4917,Z584,Z584⟩,⟨Z1510,(R Z5779 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6729 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3635,Z7435,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z745 79),Z5110,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z6076 u104 104),Z1799,Z1799⟩,⟨(R u127 Z2840 127),(R Z6865 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3797,(R Z7683 u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4314,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1129,(R Z5302 u84 84),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6406,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3219,(R Z7058 u74 74),Z3219,Z3219⟩⟩,⟨⟨Z380,Z4718,Z380,Z380⟩,⟨Z1390,(R (R Z5654 u38 38) u96 96),Z1390,Z1390⟩,⟨Z2382,Z6615,Z2382,Z2382⟩,⟨Z3432,(R Z7331 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z620 15),(R Z4970 u38 38),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5808 u38 38),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6775,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3684,(R (R Z7472 u104 104) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z762 15),(R Z5147 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1867 u104 104),(R Z6112 u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6894 u74 74) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3847,(R (R Z7725 u108 108) u118 118),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R Z7785 u118 118),(R u65 Z25 65)⟩,⟨Z922,(R (R Z5225 u36 36) u84 84),Z922,Z922⟩,⟨Z1919,(R (R Z6162 u74 74) u118 118),Z1919,Z1919⟩,⟨(R Z2990 u42 42),Z6943,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4446,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u17 17),(R Z5523 u38 38),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2236 u108 108),(R Z6491 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7111 u74 74) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z460,(R Z4780 u84 84),Z460,Z460⟩,⟨Z1447,(R (R Z5714 u36 36) u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6671 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3531,(R Z7357 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z694,(R Z5015 u36 36),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6819,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3729,(R (R Z7626 u108 108) u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4102,(R (R Z7830 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,(R Z5255 u84 84),Z980,Z980⟩,⟨Z1981,Z6283,Z1981,Z1981⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),Z6986,(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨Z288,(R Z4534 u96 96),Z288,Z288⟩,⟨(R u18 Z1293 18),(R Z5550 u36 36),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2326,(R Z6544 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3292 127),(R (R Z7144 u74 74) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4865 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5757 u36 36) u38 38),Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6707 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3595,(R Z7395 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z5064 u38 38) u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1757,Z6044,Z1757,Z1757⟩,⟨(R Z2750 u118 118),(R Z6838 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3761,(R Z7658 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4202 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R (R Z5277 u38 38) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6323 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7021 u104 104) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4626,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,Z5583,Z1341,Z1341⟩,⟨Z2358,(R Z6584 u108 108),Z2358,Z2358⟩,⟨Z3355,Z7296,Z3355,Z3355⟩⟩,⟨⟨Z589,(R (R Z4927 u36 36) u84 84),Z589,Z589⟩,⟨(R u22 Z1514 22),(R Z5785 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),(R Z6738 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3642,Z7440,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z749 79),(R Z5127 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,(R Z6083 u108 108),Z1810,Z1810⟩,⟨(R u127 Z2849 127),(R Z6872 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3813,(R Z7695 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z178,(R Z4334 u38 38),Z178,Z178⟩,⟨(R u88 Z1158 88),(R Z5307 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6416,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R Z3227 u118 118),(R (R Z7067 u74 74) u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4740 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R Z5662 u96 96),Z1395,Z1395⟩,⟨(R u106 Z2386 106),(R Z6624 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3456,(R Z7338 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),Z4976,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5815 u38 38),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2597 49),Z6781,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3691,(R Z7485 u122 122),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z766 15),(R Z5152 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z6126 u74 74),Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R (R Z6899 u74 74) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3861,(R Z7730 u118 118),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R Z7748 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R Z5159 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R Z6136 u74 74),Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z6929,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z189,Z4374,Z189,Z189⟩,⟨Z1171,(R Z5467 u36 36),Z1171,Z1171⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),Z6436,(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122)⟩,⟨(R u63 Z3235 63),(R Z7078 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4757 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R Z5669 u36 36),Z1402,Z1402⟩,⟨(R u106 Z2391 106),(R (R Z6636 u104 104) u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3488,Z7343,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),Z4987,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5863,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6786 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3699,(R Z7577 u122 122),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R (R Z7810 u108 108) u118 118),(R u65 Z31 65)⟩,⟨(R Z941 u17 17),(R Z5231 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1957,(R (R Z6168 u74 74) u122 122),Z1957,Z1957⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6967,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4474 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5536 u96 96),Z1268,Z1268⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z6512,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3260 127),(R Z7119 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4818,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1480,(R (R Z5721 u38 38) u96 96),Z1480,Z1480⟩,⟨Z2468,(R (R Z6682 u108 108) u118 118),Z2468,Z2468⟩,⟨Z3553,(R Z7369 u122 122),Z3553,Z3553⟩⟩,⟨⟨Z706,(R Z5021 u38 38),Z706,Z706⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨(R u124 Z2690 124),(R Z6827 u118 118),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3739,(R Z7636 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,⟨(R Z995 u24 24),(R (R Z5263 u84 84) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2016,Z6298,Z2016,Z2016⟩,⟨(R u63 Z3127 63),(R Z6991 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4558 u36 36),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1302 18),(R Z5556 u38 38),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2339,Z6555,Z2339,Z2339⟩,⟨Z3317,(R (R (R Z7156 u74 74) u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z562,(R Z4872 u38 38),Z562,Z562⟩,⟨Z1503,(R Z5764 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6715,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3616,(R Z7422 u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z732 15),(R Z5072 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),Z6062,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6846 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3767,(R Z7670 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(R Z4222 u84 84),Z141,Z141⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5284 u38 38) u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2105 u42 42),Z6339,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3196,(R Z7033 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z346 79),Z4678,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5607 u96 96),Z1371,Z1371⟩,⟨(R u106 Z2375 106),(R Z6599 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3397,(R Z7302 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z612 u74 74),(R Z4934 u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,(R Z5793 u38 38),Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z6767,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3651,(R Z7452 u122 122),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z754 79),Z5135,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z6095 u118 118),Z1817,Z1817⟩,⟨Z2871,(R Z6881 u118 118),Z2871,Z2871⟩,⟨Z3829,(R (R Z7713 u104 104) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3881,(R (R Z7753 u104 104) u122 122),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5164 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1905,(R (R Z6144 u74 74) u104 104),Z1905,Z1905⟩,⟨(R u113 Z2958 113),Z6936,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4398,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5476 u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2211,(R Z6448 u122 122),Z2211,Z2211⟩,⟨(R u127 Z3248 127),(R Z7097 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4770 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z5679 u38 38),Z1411,Z1411⟩,⟨Z2398,(R (R Z6648 u104 104) u118 118),Z2398,Z2398⟩,⟨Z3495,Z7349,Z3495,Z3495⟩⟩,⟨⟨Z669,(R (R Z5002 u36 36) u96 96),Z669,Z669⟩,⟨(R Z1628 u24 24),(R Z5960 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6792 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3716,(R Z7587 u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4067,(R (R Z7821 u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R Z965 u84 84),(R (R Z5237 u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1972 u104 104),Z6252,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6975 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4498,Z247,Z247⟩,⟨Z1282,(R Z5541 u96 96),Z1282,Z1282⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z6523,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3266 63),(R Z7124 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4849 u36 36) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R Z5743 u96 96),Z1490,Z1490⟩,⟨Z2478,(R (R Z6688 u108 108) u122 122),Z2478,Z2478⟩,⟨Z3574,(R (R Z7381 u104 104) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z713,(R Z5026 u38 38),Z713,Z713⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6024 u118 118),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6831,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3746,(R Z7641 u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4154 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1032 22),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2028 u104 104),Z6311,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7007 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4575 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1306 18),Z5563,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2343,(R Z6564 u118 118),Z2343,Z2343⟩,⟨Z3325,(R (R (R Z7166 u74 74) u108 108) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z579,(R Z4910 u96 96),Z579,Z579⟩,⟨Z1507,(R Z5775 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2529 113),Z6721,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3620,(R Z7429 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R Z5105 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,Z6070,Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z6856 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3793,(R Z7679 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4239 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5289 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u106 Z2112 106),(R Z6346 u122 122),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3202,(R Z7055 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R Z374 u24 24),Z4698,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,(R Z5616 u36 36),Z1387,Z1387⟩,⟨(R u106 Z2379 106),Z6608,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨(R Z616 u108 108),Z4966,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1536,(R Z5804 u38 38),Z1536,Z1536⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6771,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3666,(R (R Z7469 u104 104) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z759 15),(R Z5140 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1860,(R Z6100 u122 122),Z1860,Z1860⟩,⟨(R Z2883 u24 24),(R Z6890 u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3842,(R (R Z7717 u104 104) u122 122),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3927,(R Z7774 u118 118),(R u65 Z22 65)⟩,⟨(R u22 (R u18 Z877 18) 22),(R Z5218 u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1912,(R Z6155 u74 74),Z1912,Z1912⟩,⟨(R (R Z2986 u42 42) u60 60),Z6940,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z212 1),Z4407,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5517,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨(R u127 Z3252 127),(R (R Z7106 u74 74) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4776 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1430 124),(R (R Z5711 u36 36) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6660,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3510,Z7353,Z3510,Z3510⟩⟩,⟨⟨Z689,(R Z5011 u96 96),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5984,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6816 u118 118),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3725,(R Z7611 u122 122),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4082 u36 36),(R (R (R Z7826 u104 104) u108 108) u122 122),(R u1 Z42 1)⟩,⟨(R u18 Z972 18),(R (R Z5248 u36 36) u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6272,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u124 Z3106 124),Z6983,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z282,(R (R Z4518 u38 38) u96 96),Z282,Z282⟩,⟨Z1287,(R Z5546 u36 36),Z1287,Z1287⟩,⟨Z2318,Z6539,Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z7130 u74 74) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4862 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1494,(R (R Z5753 u36 36) u38 38),Z1494,Z1494⟩,⟨(R Z2503 u108 108),(R Z6699 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3591,(R (R Z7390 u108 108) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z720 u74 74),Z5053,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u106 Z1753 106),(R Z6032 u74 74),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2743 113),Z6835,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,(R Z7650 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,(R (R Z5273 u36 36) u84 84),Z1069,Z1069⟩,⟨Z2040,Z6318,Z2040,Z2040⟩,⟨(R u127 Z3163 127),(R Z7018 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4602 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z5576,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨Z2348,(R Z6576 u104 104),Z2348,Z2348⟩,⟨Z3351,(R (R (R Z7172 u74 74) u118 118) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z585,(R Z4923 u84 84),Z585,Z585⟩,⟨(R u22 Z1511 22),(R Z5780 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2533 113),(R Z6733 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3637,Z7436,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z746 79),Z5111,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,Z6079,Z1800,Z1800⟩,⟨(R u127 Z2841 127),(R Z6866 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3799,(R (R Z7687 u118 118) u122 122),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z172,Z4322,Z172,Z172⟩,⟨(R Z1153 u24 24),(R Z5303 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,Z6408,Z2128,Z2128⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7060 u74 74),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u88 Z382 88),Z4719,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1392,(R Z5655 u96 96),Z1392,Z1392⟩,⟨Z2383,Z6616,Z2383,Z2383⟩,⟨Z3434,Z7332,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z4971,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u96 96),(R Z5810 u38 38),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),Z6776,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3686,(R (R Z7473 u104 104) u122 122),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5148 u36 36) u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1868 u108 108),(R Z6118 u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u88 Z2903 88),(R Z6895 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3848,(R (R Z7726 u108 108) u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R Z7787 u108 108),(R u65 Z26 65)⟩,⟨Z924,(R (R Z5226 u38 38) u84 84),Z924,Z924⟩,⟨Z1920,(R (R Z6163 u74 74) u118 118),Z1920,Z1920⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z6944 u118 118),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4450,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u17 17),Z5531,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2237 u108 108),(R Z6492 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7113 u74 74) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z470,(R Z4781 u84 84),Z470,Z470⟩,⟨Z1470,(R (R Z5716 u36 36) u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6672 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R Z7360 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z695,(R Z5016 u36 36),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2678 124),(R Z6822 u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3730,(R Z7631 u122 122),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4106,(R (R (R Z7832 u104 104) u118 118) u122 122),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1983,(R Z6286 u118 118),Z1983,Z1983⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R Z6987 u108 108),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨Z291,(R Z4538 u96 96),Z291,Z291⟩,⟨(R u18 Z1296 18),(R Z5551 u38 38),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2327,Z6547,Z2327,Z2327⟩,⟨(R u127 Z3293 127),(R (R Z7150 u74 74) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4867 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5758 u36 36) u38 38),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z6710 u118 118) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3596,(R (R Z7397 u118 118) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z726 15),(R Z5065 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1758 106),Z6050,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u22 Z2766 22),Z6839,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3762,(R Z7662 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4206 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R (R Z5279 u38 38) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6328,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3175,(R Z7025 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),Z4630,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5587 u96 96),Z1364,Z1364⟩,⟨Z2364,Z6588,Z2364,Z2364⟩,⟨Z3357,Z7297,Z3357,Z3357⟩⟩,⟨⟨Z590,(R (R Z4928 u38 38) u84 84),Z590,Z590⟩,⟨(R u22 Z1515 22),(R Z5787 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3644,Z7441,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z750 79),(R Z5128 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R Z6084 u108 108),Z1812,Z1812⟩,⟨(R u127 Z2850 127),(R Z6875 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3814,Z7702,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z180,Z4350,Z180,Z180⟩,⟨(R u88 Z1159 88),(R Z5309 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6420,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7069 u74 74),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4741 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1396,(R (R Z5663 u36 36) u38 38),Z1396,Z1396⟩,⟨(R u106 Z2387 106),(R Z6627 u122 122),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3458,Z7339,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),Z4978,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5824,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6782,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3692,(R Z7486 u118 118),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z767 15),(R Z5153 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R Z6127 u74 74),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),(R (R Z6900 u74 74) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3866,(R Z7731 u122 122),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R (R Z7749 u104 104) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),(R Z5160 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1899,(R Z6139 u74 74),Z1899,Z1899⟩,⟨(R u113 Z2953 113),(R Z6930 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4378 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1181,(R Z5469 u36 36),Z1181,Z1181⟩,⟨Z2189,(R Z6442 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R (R Z7080 u74 74) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4758 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1405,(R Z5671 u36 36),Z1405,Z1405⟩,⟨(R u106 Z2392 106),(R Z6639 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z658 79),(R Z4992 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5870,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z6789,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3701,(R Z7581 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4050,(R (R Z7811 u108 108) u122 122),(R u65 Z34 65)⟩,⟨(R Z943 u17 17),(R Z5232 u84 84),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1959,Z6234,Z1959,Z1959⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6970 u122 122),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4478 u38 38),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1271,(R Z5537 u96 96),Z1271,Z1271⟩,⟨(R (R Z2264 u36 36) u42 42),Z6518,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3261 127),(R Z7120 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4823,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1481,(R (R Z5722 u38 38) u96 96),Z1481,Z1481⟩,⟨Z2469,(R (R Z6683 u108 108) u118 118),Z2469,Z2469⟩,⟨Z3559,(R Z7375 u118 118),Z3559,Z3559⟩⟩,⟨⟨Z707,(R Z5023 u38 38),Z707,Z707⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6019,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2696 u84 84),(R Z6828 u122 122),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3742,(R Z7638 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z5264 u84 84) u96 96),Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3128 63),(R Z6994 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4566 u36 36),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u18 Z1303 18),(R Z5558 u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2340,Z6556,Z2340,Z2340⟩,⟨Z3318,(R (R (R Z7157 u74 74) u104 104) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z565,(R Z4873 u38 38),Z565,Z565⟩,⟨Z1504,(R Z5765 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6716,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3617,Z7423,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z734 15),(R Z5093 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),Z6063,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6847 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3771,(R (R Z7671 u104 104) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z158,(R Z4230 u84 84),Z158,Z158⟩,⟨(R u22 Z1085 22),(R Z5286 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2107 u42 42),(R Z6342 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3197,(R Z7034 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z349,Z4691,Z349,Z349⟩,⟨Z1375,(R (R Z5608 u36 36) u38 38),Z1375,Z1375⟩,⟨Z2376,(R Z6600 u122 122),Z2376,Z2376⟩,⟨Z3399,Z7303,Z3399,Z3399⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4936 u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u22 Z1520 22),(R Z5795 u38 38),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6768,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3661,(R Z7459 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z755 79),Z5137,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,(R Z6096 u118 118),Z1847,Z1847⟩,⟨Z2880,(R (R Z6883 u118 118) u122 122),Z2880,Z2880⟩,⟨Z3830,(R Z7714 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7761 u108 108) u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5187,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1906,(R Z6147 u74 74),Z1906,Z1906⟩,⟨(R Z2961 u122 122),Z6937,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z194,Z4399,Z194,Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5477 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2212,Z6456,Z2212,Z2212⟩,⟨(R u127 Z3249 127),(R (R Z7100 u74 74) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4773 u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1417 u60 60),Z5699,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2401,(R (R Z6651 u104 104) u122 122),Z2401,Z2401⟩,⟨Z3496,Z7350,Z3496,Z3496⟩⟩,⟨⟨Z671,(R (R Z5003 u38 38) u96 96),Z671,Z671⟩,⟨Z1629,Z5968,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6806,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3719,(R Z7590 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4070,(R (R Z7823 u104 104) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z966 u84 84),(R (R Z5238 u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6256,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3061 127),(R Z6977 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4502,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1283,(R (R Z5542 u36 36) u38 38),Z1283,Z1283⟩,⟨Z2295,(R Z6526 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3267 63),(R Z7125 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4855 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5747 u96 96),Z1491,Z1491⟩,⟨Z2479,Z6691,Z2479,Z2479⟩,⟨Z3575,(R (R Z7382 u104 104) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z717,(R Z5028 u38 38),Z717,Z717⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6027 u122 122),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6832 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3747,(R Z7642 u122 122),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5269 u36 36) u84 84),Z1063,Z1063⟩,⟨Z2029,Z6312,Z2029,Z2029⟩,⟨(R u127 Z3153 127),(R Z7009 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4578 u36 36),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,Z5565,Z1307,Z1307⟩,⟨Z2344,(R Z6567 u122 122),Z2344,Z2344⟩,⟨Z3326,(R (R Z7168 u74 74) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z580,(R Z4911 u36 36),Z580,Z580⟩,⟨(R u22 Z1508 22),(R Z5776 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2530 113),(R Z6724 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3632,(R Z7432 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R Z5106 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,Z6072,Z1797,Z1797⟩,⟨(R u127 Z2834 127),(R Z6861 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R (R Z7680 u108 108) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4242 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5291 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2113 106),(R Z6348 u122 122),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3203,(R Z7056 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R Z377 u24 24),Z4706,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1388,Z5639,Z1388,Z1388⟩,⟨(R u106 Z2380 106),(R Z6611 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3418,Z7322,Z3418,Z3418⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4968 u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1545,(R Z5806 u38 38),Z1545,Z1545⟩,⟨(R u49 Z2549 49),(R Z6772 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3670,(R Z7470 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z760 15),(R Z5144 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6108 u74 74),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2884 u24 24),(R Z6891 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3843,(R Z7721 u118 118),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R Z7775 u122 122),(R u65 Z23 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5222 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1917,(R Z6156 u74 74),Z1917,Z1917⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z6941 u108 108),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z4422,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z5521 u96 96),Z1235,Z1235⟩,⟨Z2230,(R Z6474 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3253 127),(R Z7107 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4778 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1436 124),(R (R Z5712 u36 36) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3527,Z7354,Z3527,Z3527⟩⟩,⟨⟨Z692,(R (R Z5012 u36 36) u38 38),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5985,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6817 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3726,(R (R Z7616 u104 104) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4086 u38 38),(R (R Z7828 u104 104) u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z973 18),(R (R Z5249 u38 38) u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1977,(R Z6276 u108 108),Z1977,Z1977⟩,⟨(R u124 Z3115 124),Z6984,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z284,(R Z4522 u96 96),Z284,Z284⟩,⟨Z1288,(R Z5547 u36 36),Z1288,Z1288⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R (R Z7132 u74 74) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4863 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1495,(R (R Z5755 u36 36) u38 38),Z1495,Z1495⟩,⟨(R Z2504 u104 104),(R Z6700 u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,(R (R Z7391 u108 108) u122 122),Z3593,Z3593⟩⟩,⟨⟨Z721,(R (R Z5062 u84 84) u96 96),Z721,Z721⟩,⟨(R u106 Z1755 106),Z6038,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2744 113),Z6836,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3759,(R Z7651 u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4186,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R Z5274 u36 36) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,Z6320,Z2050,Z2050⟩,⟨(R u127 Z3164 127),(R Z7019 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4606 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z5577,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨Z3352,Z7294,Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4924 u84 84),Z586,Z586⟩,⟨Z1512,(R Z5782 u36 36),Z1512,Z1512⟩,⟨(R u113 Z2534 113),(R Z6736 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3639,(R Z7437 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z747 79),Z5114,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨(R u127 Z2846 127),(R (R Z6867 u104 104) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3800,(R Z7690 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z174,(R Z4326 u96 96),Z174,Z174⟩,⟨(R Z1154 u24 24),(R Z5304 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6411,Z2135,Z2135⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7061 u74 74) u104 104),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u88 Z385 88),Z4726,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1393,(R Z5659 u96 96),Z1393,Z1393⟩,⟨Z2384,Z6619,Z2384,Z2384⟩,⟨Z3437,Z7333,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z622 15),Z4973,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5811 u38 38),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6777 u118 118),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3689,(R Z7479 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z764 15),(R Z5149 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6120 u74 74),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6896 u74 74) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3849,Z7727,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u96 96),(R (R Z7796 u118 118) u122 122),(R u65 Z28 65)⟩,⟨Z925,(R Z5227 u84 84),Z925,Z925⟩,⟨Z1922,(R (R Z6164 u74 74) u118 118),Z1922,Z1922⟩,⟨Z3018,(R Z6945 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),Z4454,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R (R Z5532 u36 36) u96 96),Z1262,Z1262⟩,⟨(R Z2238 u108 108),Z6495,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R Z4783 u84 84),Z471,Z471⟩,⟨Z1471,(R (R Z5717 u38 38) u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3538,(R Z7361 u122 122),Z3538,Z3538⟩⟩,⟨⟨Z696,(R Z5017 u36 36),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2681 124),(R Z6824 u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3732,(R (R Z7632 u118 118) u122 122),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R (R Z7845 u108 108) u122 122),(R u65 Z65 65)⟩,⟨(R u18 Z985 18),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1984,(R Z6287 u118 118),Z1984,Z1984⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6988,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4542 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1297 18),(R Z5553 u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2328,Z6548,Z2328,Z2328⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7151 u74 74) u122 122),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4868 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5760 u36 36) u38 38),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R (R Z6711 u118 118) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z5068 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨(R u22 Z2768 22),Z6840,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3763,(R Z7665 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4210 u84 84) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z5280 u38 38) u84 84),Z1075,Z1075⟩,⟨(R Z2055 u36 36),(R Z6330 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3177,(R (R Z7029 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4634,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5598 u36 36) u96 96),Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u42 42),Z6591,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨Z591,(R Z4929 u84 84),Z591,Z591⟩,⟨Z1516,(R Z5790 u38 38),Z1516,Z1516⟩,⟨Z2541,(R (R Z6746 u74 74) u118 118),Z2541,Z2541⟩,⟨Z3645,(R Z7442 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z751 79),(R Z5129 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z6088,Z1813,Z1813⟩,⟨(R u127 Z2852 127),(R (R Z6876 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3823,(R Z7703 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z182,Z4354,Z182,Z182⟩,⟨(R u88 Z1161 88),(R Z5311 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R Z6424 u104 104),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7070 u74 74),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4742 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1397,(R Z5664 u36 36),Z1397,Z1397⟩,⟨Z2388,(R Z6628 u122 122),Z2388,Z2388⟩,⟨Z3460,Z7340,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z4980 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5828,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6783,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3694,Z7567,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z768 15),(R Z5154 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),(R Z6128 u74 74),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6917,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,(R (R Z7732 u118 118) u122 122),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31291 ok31291)
