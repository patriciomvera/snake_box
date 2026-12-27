import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 891820484265033796) (lf 57349)) (node (lf 6778429481) (lf 119860458373144) (lf 6778429481) (lf 6778429481)) (node (lf 12175328519692063694914) (lf 113263120416846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 1044957722653294666) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 109960827576452) (lf 3539327) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 1008892086491807772) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 882810539452432392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 801715505831755784) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 107214866939962) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 122606687453222) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 7453313359374526644262) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 963880281084444688) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 112162266153012) (lf 1564735) (lf 1564735)) (node (lf 860261) (lf 1004410481660166204) (lf 860261) (lf 860261)) (node (lf 3326247) (lf 1098976173398786098) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3375457) (lf 127550328864848) (lf 1335431)) (node (lf 127005875364007) (lf 1135030259721961496) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 963883583645859918) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 115461539430482) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 123156241842200) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 98960341893160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 1004393985764278284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 8117414143935113560072) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 13691805816) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 131953878499386) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 1004418177033715754) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 6936804527508742930474) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684861581) (lf 85769960259608) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 109963377573942) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1098981670956818492) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 7453376419664914595896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 131955086524528) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 7248535640) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 13086752808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622771) (lf 138551887888424) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 122604942458892) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 7453250294686092181516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 123158389522528) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 16107765872) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668572) (lf 122607492530226) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 909820589123387434) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 1638424) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 13691846720) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044900) (lf 1004423676336767044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 990893079266000952) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 1008916278163537948) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 981902374564741206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13724936103172250566708) (lf 6789032397843495747592) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1004410480183771174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 891789697402585100) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 14362280022) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 909832140437930040) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 846774592386596914) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 1008906378532012056) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 981902372551442496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 990900776048754758) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 103359999246396) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 90119) (lf 3342681) (lf 107758045757508) (lf 90119)) (node (lf 1315106070263562244) (lf 963883575726948376) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99740291233317385788735498) (lf 1080981571735781462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 115455096930384) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 13086556184) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 12214255656) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400389) (lf 74773166686216) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122665) (lf 7231952413996934955016) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 117661167280214) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 12214337590) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 1004400584847409194) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 828753598149492774) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020038606860) (lf 927853683088670736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516143) (lf 1135017069340753972) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 122608163618876) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 7748479288848530505784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3490145) (lf 120953527566416) (lf 1597579)) (node (lf 1035927981061849222) (lf 981870486713860124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 113263388852302) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 1004423677276291154) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 100063611633704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 846753702135431180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 882780299124572168) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286291) (lf 1008919579315667022) (lf 1286291) (lf 1286291)) (node (lf 12416630964) (lf 1671232) (lf 12416630964) (lf 12416630964)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 828755795830571050) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 100059182333976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 909834889686761540) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 891813888537444408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 1342130966965346314) (lf 900818891990007836) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1071978770998051014) (lf 8265105228598277226574) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 1044956066809110620) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095555379332) (lf 12080144436) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443154611) (lf 131955086458920) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357961242) (lf 76973062479884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 79167521751056) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 14362968150) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668512) (lf 1004423675128807474) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326221) (lf 9002920928561263624234) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 14630469656) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 131954818023488) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 107759388057668) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 9003002001051137835064) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452175) (lf 927853683893977116) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 1008926171352268890) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461493) (lf 6789149491433807593480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 15033983072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 13691633710) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605853) (lf 105014501179430) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 76973062357004) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 13691387920) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 14630715482) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 1004418177973239864) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9002902918560800620594) (lf 3408159) (lf 3408159))) (node (node (lf 6509830169) (lf 123151745286168) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147973) (lf 1135030259721961536) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255266891) (lf 108858899685446) (lf 8255266891) (lf 8255266891)) (node (lf 3211601) (lf 1098981670956695612) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490139) (lf 1098986069003206724) (lf 9518817189505810874372)) (node (lf 30239724199943) (lf 981902372551442456) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314784459) (lf 1080983770759037018) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 120952655151184) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 107214597963800) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158069854226) (lf 1671208) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810629) (lf 122604674023432) (lf 1810629) (lf 1810629)) (node (lf 66528305946681) (lf 8560117987306438590472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 123158725681248) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 131953610063926) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218701) (lf 1004406082405629994) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 882796791798988838) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345243) (lf 8265105194513416765456) (lf 14832345243) (lf 14832345243)) (node (lf 11806208975238779568160) (lf 109963377115190) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 990896933999181884) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 846777892263657528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3195235) (lf 134148204101712) (lf 872488965)) (node (lf 7046766631) (lf 98966515908636) (lf 7046766631) (lf 7046766631)) (node (lf 990904631520952460) (lf 117661435363414) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663541480) (lf 122609640243282) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206980094371930116) (lf 963877533110681628) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094074931) (lf 123151745286184) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 1004410478438940684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 1044909887320621064) (lf 16846315707) (lf 16846315707))) (node (node (lf 1482909) (lf 1008923977362178134) (lf 1482909) (lf 1482909)) (node (lf 1531963) (lf 16107044928) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 846770194340085802) (lf 3252619) (lf 3252619))) (node (node (lf 778273) (lf 113254932480024) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 112162668806202) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 107758515519556) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 909828287046959160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 129205167022219) (lf 8264979100320919928860) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 8265123242996786741326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1098999263142862940) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 1335360) (lf 5301723147) (lf 5301723147)) (node (lf 16443220149) (lf 113257751363624) (lf 16443220149) (lf 16443220149)) (node (lf 121510733373595) (lf 1004396186532397094) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 828739303156154380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48930482233353) (lf 112159849906192) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227824150619963546) (lf 1671288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 6936804531906789441586) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 16912449560) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 117661435084864) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 1099000917779185732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227975) (lf 882808886963765308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403384971407) (lf 112160655999004) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 127558314950719) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 44532435656717) (lf 16912769148) (lf 44532435656717) (lf 44532435656717)) (node (lf 7010591510958326464662) (lf 100067638165556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 105014501244966) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 6936741474914936373286) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 819734301314039824) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021045) (lf 138553498501216) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925283) (lf 1044940129259290680) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1044932977064804402) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 117661166649368) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325892) (lf 123158994157664) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250187) (lf 111057050402890) (lf 16846250187) (lf 16846250187)) (node (lf 3342673) (lf 1044938474623008828) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 1044946171204337738) (lf 1335429)) (node (lf 10847144912193109426215) (lf 1008926169741606936) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410416439435) (lf 123158725066848) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 7248535632) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 13691543576) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 15033172008) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 122604674187272) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 7305757404690416893960) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1466515) (lf 117661435977814) (lf 1466515) (lf 1466515)) (node (lf 66524279119913) (lf 13423296570) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832738461) (lf 1004411579963850794) (lf 14832738461) (lf 14832738461)) (node (lf 8658034753) (lf 91266713518118) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684894365) (lf 10469212184) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705568800) (lf 100063611715638) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 105015977803836) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 882806687940509752) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 13691486236) (lf 3825541129) (lf 3825541129)) (node (lf 120960037978252) (lf 119860458618970) (lf 120960037978252) (lf 120960037978252)) (node (lf 8255332403) (lf 120952655151192) (lf 8255332403) (lf 8255332403))) (node (node (lf 112709673787525) (lf 107212853674012) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852204085) (lf 117661166649384) (lf 7852204085) (lf 7852204085)) (node (lf 66526963769369) (lf 945832893937762316) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 74774039166984) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 1008926176385433690) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 13826064462) (lf 67623924949035) (lf 67623924949035)) (node (lf 70925010280529) (lf 1004410480989077554) (lf 70925010280529) (lf 70925010280529)) (node (lf 3350935) (lf 882798990822244394) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 12080021528) (lf 188431) (lf 188431)) (node (lf 125907840344261) (lf 8265069188806141919290) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243881) (lf 1004418178778546244) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473729) (lf 101162318168120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 1008892084880932892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 1008919574282502222) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582389300) (lf 1099005860212703327) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956871) (lf 1671331) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 123153356161064) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 1004403883113906214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 846753701665669132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10330573028833030774806) (lf 900805697044971536) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 13060808272824844976194) (lf 882810542673657912) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408153) (lf 828760193877082162) (lf 3408153) (lf 3408153))) (node (node (lf 1826959) (lf 98964099989528) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 138552156323904) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957033582792) (lf 945864779774967878) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162443) (lf 8560181066288524214332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1966254) (lf 8265069172313467502620) (lf 1966254) (lf 1966254)) (node (lf 14430134419) (lf 1004400582565707784) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 7453250292487068925960) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512712200) (lf 112163273752630) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653868811560468630) (lf 113261777895476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 1044926379995160614) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056431) (lf 9002812839971183280166) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1008885487811166224) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198964) (lf 819754092523339828) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 1098983324787834936) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 990889780731117618) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 13422755864) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 963883583377424462) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788193594314408036) (lf 111057050468426) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 990895279363031100) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 909834882237677636) (lf 90117)) (node (lf 160532187643908) (lf 123158993305624) (lf 160532187643908) (lf 160532187643908)) (node (lf 12175256455500754599946) (lf 1135020369217814606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 122609103372362) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1138699) (lf 10939924496) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 9298167905236374257692) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787653) (lf 882780300131205128) (lf 14832787653) (lf 14832787653)) (node (lf 1112522164304265398) (lf 801715506368626696) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10805715085) (lf 1135009371618508858) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 12080578612) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1098983323579875366) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 828753596270444582) (lf 2023615) (lf 2023615))) (node (node (lf 10478020867438799962124) (lf 981894679593959440) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 532543) (lf 98964100087860) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1004411581171810364) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 7231970454783723536440) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7248478288) (lf 1597575)) (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 981897982155374670) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722695761) (lf 115455096979538) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 123158389325848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 1135006070465789992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 1004400582834143244) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8560136001704948105224) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 138552156905596) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 12483231802) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 105014769680426) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 7231952432688632627242) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345229) (lf 1134992876326060056) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 112162400829494) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1099000917242314812) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 891813886658396216) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3195245) (lf 1155205) (lf 1155205)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1135039061183922288) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 14966161496) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 13087211560) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 113263388508200) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 990868890211549196) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 801717704855011340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1638520) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709958095008) (lf 1004418177570586674) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178765) (lf 8117477213021594533930) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 1671192) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 113263120072768) (lf 13758931077) (lf 13758931077)) (node (lf 108807751488355205487820840) (lf 1044942872669577284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 1044936275599753272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 1080973872201596956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890756624) (lf 9298140915524447191126) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549875) (lf 6936606350433440595976) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 14631067738) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 102266258800686) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004411579695415334) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 945832893065330700) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 100065222246416) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 138552827412566) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 1004413779926663224) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 9002857882564526833714) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 100063611633688) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 1135024762163740736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 990895278289190972) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 990899676335702084) (lf 155655)) (node (lf 160535408967684) (lf 981897974504865816) (lf 160535408967684) (lf 160535408967684)) (node (lf 120410416455883) (lf 117661166927958) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 122609640030288) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 1335320) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 12482723880) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728709) (lf 122604673957896) (lf 1728709) (lf 1728709)) (node (lf 70926621122617) (lf 7453313342881852227592) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3422740499) (lf 117661167542358) (lf 3422740499) (lf 3422740499)) (node (lf 31339772715033) (lf 13423263798) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 828755794152849450) (lf 15101305037) (lf 15101305037)) (node (lf 2105473) (lf 7231970444888118886438) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958028) (lf 963882480107700240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564859) (lf 8265069185507607035956) (lf 1564859) (lf 1564859)) (node (lf 958565) (lf 1004418178241675324) (lf 958565) (lf 958565)) (node (lf 3244331) (lf 846777890921480248) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1098999263142838352) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1008892084880736284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 981902380201885782) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323209296) (lf 1044950569250971730) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1206973497100812292) (lf 837759151358033948) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1482805) (lf 13422297128) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1004406080392364044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 909801897425715208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1482899) (lf 981902377450422358) (lf 1482899) (lf 1482899)) (node (lf 12416630964) (lf 13825065024) (lf 12416630964) (lf 12416630964)) (node (lf 1843423) (lf 122606955888682) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 4295295000) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 963870383869182006) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 909834883244310596) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 909828285167910968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601226) (lf 9297969746852769595420) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 999912930287337614) (lf 8855401038958056620110) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 1044957723861254236) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 12685090997) (lf 13691191336) (lf 12685090997) (lf 12685090997)) (node (lf 104576584825608357357895706) (lf 1098955282677751820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 7305739392490930634764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 9663873040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 14631403610) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 1044957721042681906) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 93464394596394) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 15033171992) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 13422755904) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860028456) (lf 122608700719172) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 1044936275868319800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 963882480913006620) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 122608163479612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 6936723444023752441864) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 123156980039726) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 122606687223846) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 1098955282677628940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 123154966773776) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 138553095848026) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892515) (lf 105015709204536) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 909824987169898546) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 8053587992) (lf 4362346513) (lf 4362346513)) (node (lf 110514274869385) (lf 113263389507662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 122608834936902) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 945859281747066940) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 945863679793578052) (lf 1106053)) (node (lf 56628540203047) (lf 1008923970718318616) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221707) (lf 119860190183514) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194287) (lf 122610311200848) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 107214866432024) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357093109778) (lf 13825065000) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 2007261) (lf 1004423672310235144) (lf 2007261) (lf 2007261)) (node (lf 66527500640313) (lf 828737105475076104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10109185075051814371347) (lf 13423370360) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737953542169) (lf 12214796342) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890863261) (lf 882810541734133802) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 891803991053746214) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186381) (lf 963849493148254224) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 112162400370742) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 990895278490615868) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 9002857885863061717048) (lf 3408175) (lf 3408175)))) (node (node (node (lf 73733) (lf 3342691) (lf 1098993765584666706) (lf 73733)) (node (lf 31338833174537) (lf 100066027552796) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713499443340) (lf 1135024767532761174) (lf 112713499443340) (lf 112713499443340)) (node (lf 1990771) (lf 1098993765584724050) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 981891931620196380) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299827) (lf 8053588008) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 891789698409218060) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 74774039101448) (lf 16846250203) (lf 16846250203))) (node (node (lf 1482885) (lf 117660831383638) (lf 1482885) (lf 1482885)) (node (lf 33539064487979) (lf 983104) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1004406082942500914) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8560136020396645777450) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 123151745089560) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 1008908577555349562) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 122608700489796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 101160975990840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 9297996768450533867548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 8855419053356566134862) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306159669) (lf 1099000919389798492) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301723143) (lf 1597504) (lf 5301723143) (lf 5301723143)) (node (lf 1098981675520925874) (lf 981902372551442472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003407855819) (lf 860285396503117862) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 8560117989505461846028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48932092846089) (lf 79172890460176) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 16913105020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 1098976173398679602) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 7231952437086679138354) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 819754091852234776) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 123158993305664) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957033582820) (lf 1004413780866187334) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260743) (lf 8560172059089269456956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 1135019266753396764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 630578720997998600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 747672312182259720) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389073414974177288) (lf 112163273687086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 12080119860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 122606687289382) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105567) (lf 7453250308979743342630) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 819734305072136208) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 16107110512) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 1044957721445335096) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098976173398556722) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 119860189937688) (lf 15100813469) (lf 15100813469)) (node (lf 110514207752328) (lf 131955087179888) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846250155) (lf 122609103142986) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 103361341489212) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1098989367538090058) (lf 1597573)) (node (lf 10847144907794660253702) (lf 119854821228568) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314768011) (lf 1135030264822464608) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 14966161488) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 13691805720) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 16107044904) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 1098953083654496264) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 846751502105542664) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1728659) (lf 119860459233370) (lf 1728659) (lf 1728659)) (node (lf 66524279119897) (lf 13691732026) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 909832139498405930) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 1044926379995103270) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832378013) (lf 85766202163224) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 927851486615552054) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 103361341546556) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 8117450199120411656248) (lf 3162419) (lf 3162419)))) (node (node (node (lf 565253) (lf 3260777) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 113260167282716) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 1135026966556016730) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 122610311200856) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479126669) (lf 1134996726765027356) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852236853) (lf 123158724870184) (lf 7852236853) (lf 7852236853)) (node (lf 1549304248956297302) (lf 1004418175020449804) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1080983768276009050) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 14362935382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 1004411580500721714) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 7453376411968333201450) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 12214255640) (lf 778263) (lf 778263)) (node (lf 112713432342661) (lf 8043744288718243676218) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 107758515585092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 1098979471933440056) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 112163609083932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756686) (lf 9298167932724164952142) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724936103172250681396) (lf 1099005867393450088) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745239183) (lf 1671363) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 1135030259721961512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 860290894061338662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 8560136003903971360780) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10330573028832560988168) (lf 9664004112) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311931) (lf 119861129461846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 882806688410271800) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 8560118010396182773810) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 100059853537304) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 963883575726948416) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033566408) (lf 1004418178912763974) (lf 131957033566408) (lf 131957033566408)) (node (lf 3195211) (lf 909830484728037436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 8043744272225569259548) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 860288693024784392) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 765686708812726280) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 1008913531129298998) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 1044957720237375526) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 6936804525309719674918) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 79172890787856) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429913244) (lf 819754096281436212) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315726437) (lf 1099000916973879352) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1098976173398622258) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 138551887888408) (lf 1400995) (lf 1400995)) (node (lf 127556839309448) (lf 981897981886939214) (lf 127556839309448) (lf 127556839309448)) (node (lf 13429788193594314408036) (lf 122609103208522) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 1044938474891575356) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 909834882774548548) (lf 155653)) (node (lf 160535408967720) (lf 131955086458904) (lf 160535408967720) (lf 160535408967720)) (node (lf 12175328513094792527882) (lf 981902379933450326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1098989367538212938) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 112163273441296) (lf 1006739467) (lf 1006739467)) (node (lf 32439150206995) (lf 11677319208) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482323) (lf 1004410478170505224) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393817) (lf 9002812823478508863496) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10805715081) (lf 13087211584) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766861) (lf 1098969576328912934) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 828753596807315494) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020239958042) (lf 1008916277358231568) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516155) (lf 1135006070465888308) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004413780195098684) (lf 7315693637) (lf 7315693637)) (node (lf 3457321) (lf 7453331383668640809016) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3440993) (lf 134148203937872) (lf 1204363)) (node (lf 1035927981531652258) (lf 109961632088092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1008919579919646798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 122609640079442) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155085) (lf 13087211544) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 100059853537320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 860288693293219852) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 846751503984590856) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 963883580894396494) (lf 14161436819) (lf 14161436819)) (node (lf 12416630964) (lf 138550948364346) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 122606955724842) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 7453313361573549899818) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832607389) (lf 327704) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 891813887195267128) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370923) (lf 10469965852) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 113813078204559) (lf 138552156323960) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 134153237332056) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379338) (lf 11678277678) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058227) (lf 117661435084840) (lf 12685058227) (lf 12685058227)) (node (lf 67626072694859) (lf 1004423672578670604) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 9002812825677532119052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 1135039058432458864) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 16913072252) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 105015306551346) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 8560199070791429079082) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 13825064984) (lf 1564833) (lf 1564833)) (node (lf 8412634141899923931268) (lf 119860189937728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 1044957722250641476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 101162318233656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 109961632743452) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 9298167937122211463254) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 630578719991365640) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706439) (lf 14631329882) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 11677466670) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 909832139229970470) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 76971720179724) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 9664200720) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 123159932829786) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 101161445752888) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 882803388868755506) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 13690732568) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 1080987063388209216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1044943972181205062) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 1044938474622943292) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 1044942872669454404) (lf 155659)) (node (lf 1368103) (lf 1008919572671741976) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1135024767264325718) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 6376063056) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 1597464) (lf 2885804043) (lf 2885804043)) (node (lf 11289668611578937106450) (lf 524328) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 2007251) (lf 1004418174752014344) (lf 2007251) (lf 2007251)) (node (lf 66528306077785) (lf 828737103596027912) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570224147) (lf 119860190535770) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136297) (lf 13691699254) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 860288695306485802) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 846767995316830246) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361549) (lf 981896878617214992) (lf 10537361549) (lf 10537361549)) (node (lf 1564855) (lf 8043744285419708792884) (lf 1564855) (lf 1564855)) (node (lf 827461) (lf 105015977639996) (lf 827461) (lf 827461)) (node (lf 3309867) (lf 8117414170323392626744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 127550597431376) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1134992876326158364) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 1008923977966157910) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194345) (lf 1044957723190165586) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206980094371930122) (lf 89620667170844) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3825639475) (lf 13690732584) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553951382) (lf 882810539720867852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 74772696924168) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990661) (lf 981902379597906006) (lf 12147990661) (lf 12147990661)) (node (lf 1515702) (lf 14362001472) (lf 1515702) (lf 1515702)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 828755797172748330) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 13422100504) (lf 270359) (lf 270359)) (node (lf 178127595151426) (lf 1008906380142968886) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 909828285704781880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 900822190524940316) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 963883578008715342) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 120953527591004) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 12215148598) (lf 3154255887) (lf 3154255887)) (node (lf 134702859493557) (lf 138552156323880) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 7453313345080875483148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 819734300642705424) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 15034056800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 97863783407666) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 1044928579018293290) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 16107044888) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 138551887888448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404873) (lf 1098986074036666436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 9003056044246666379320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 981896879422521372) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 107764958093380) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 747672310303211528) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361898509) (lf 1335416) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 11677925422) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 945860936248999974) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105595) (lf 1044912086612508684) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 9664659472) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 131956428636256) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990891) (lf 122607895248952) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 13691846680) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147913) (lf 117661436018774) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1098987168514957382) (lf 16040943819) (lf 16040943819)) (node (lf 3260753) (lf 8560235109484052758588) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 990899676335767620) (lf 1138821)) (node (lf 56628003266567) (lf 1080981565829988376) (lf 56628003266567) (lf 56628003266567)) (node (lf 129206375243915) (lf 1135026966287581274) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 127550328922192) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 13086752792) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 14362001448) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 1044957718224109576) (lf 2007237) (lf 2007237)) (node (lf 113643749955258445950943288) (lf 9002839845076273135624) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237139) (lf 113263389466702) (lf 1237139) (lf 1237139)) (node (lf 66524816023605) (lf 138550679928886) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 882798991828877354) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 91265371340838) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 8265123208911926280208) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 927841584031465526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155989721284) (lf 1004423675799896124) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457327) (lf 882806687403638840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 10469507100) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960038027404) (lf 1008926176989413466) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679251) (lf 1099000918718709842) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787531) (lf 1008913529384468508) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171315) (lf 13691846696) (lf 7852171315) (lf 7852171315)) (node (lf 53332287348761) (lf 1004411577950584844) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 1098953083654373384) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516678788) (lf 1135024766928781398) (lf 98966516678788) (lf 98966516678788)) (node (lf 67624059232299) (lf 16912449600) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555800657) (lf 882810542271004722) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 846770195682263082) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 8053391384) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 1135017069743407162) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 945863686705791044) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 990893079265935416) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 109961632284700) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412305) (lf 981897976518230094) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 127550597431391) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 1638563) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1004400584578973734) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 828739304498331660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330428900450345598984) (lf 85771570872336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 123159127523406) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1099000916571226162) (lf 843843) (lf 843843)) (node (lf 3424531) (lf 7305739413381651562546) (lf 3424531) (lf 3424531))) (node (node (lf 1826967) (lf 98960341893144) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 131955086458944) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080992019110461640) (lf 108858027147334) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293511) (lf 891816085681651772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174669969) (lf 7896134290838605381660) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 1004393985495842824) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728588) (lf 112163273736244) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 13423247412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067548) (lf 990896932522786854) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105535) (lf 6789203551122010554406) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 109960826978320) (lf 14698111123) (lf 14698111123)) (node (lf 139100905971869) (lf 138554572243056) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990819) (lf 101162318291000) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 945853784188928050) (lf 3260709) (lf 3260709))) (node (node (lf 15100813457) (lf 123158724870168) (lf 15100813457) (lf 15100813457)) (node (lf 1044945627757707400) (lf 13691846776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 1004418179181199434) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 1098981670956761148) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3293533) (lf 1098989367538155594) (lf 1138823)) (node (lf 10847144912192706764806) (lf 1135026961187029016) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478226456770) (lf 131954818089072) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 134148203995216) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 117658683621400) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 983080) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254343) (lf 1099000913752653832) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 7748479262460251439112) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013723795) (lf 123158994116704) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 113262180548666) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053652125) (lf 93464864358442) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 7453286339975785627690) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638221) (lf 981870486713761816) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1008916279908368438) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 122608163848252) (lf 7986798663) (lf 7986798663)) (node (lf 3227955) (lf 8560172056890246201400) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 117658213859356) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139655) (lf 123158993502304) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 127558314950744) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093893) (lf 1135014318951071772) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716799950966136882) (lf 131954818023464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549291054346977304) (lf 105012756414476) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727732084845) (lf 747674509326467084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659603) (lf 1135026963804553306) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 14631370842) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 1004413779524010034) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 909820588586516522) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 12482723864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 9298140900131284402234) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 122608700555332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 945857082723811384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 927851484870721564) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 8265123247394833252438) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724918087124272316468) (lf 134148204101727) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892722831) (lf 13825761358) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 138546787581992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004406082137194534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 846753703007846412) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 84628054252200188107210760) (lf 79169132494864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 1004410481391730744) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 9002839868166017318962) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 112162400288792) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 981897974504865856) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 108858027212870) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 8560199080687033729084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 16107552912) (lf 8265105201110486532124) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 1004403881100640264) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 765686709349597192) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 107214598504502) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 119858847760436) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 105014501408806) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 7231952430489609371686) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 112163608985616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198940) (lf 9297996781644673400884) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 882810542942093372) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 9003001997752602951730) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 113263388508184) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1008919579651211342) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 990902975072010314) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359063) (lf 9003056046445689634876) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 945863679390908484) (lf 548869)) (node (lf 160535408869380) (lf 13691191320) (lf 160535408869380) (lf 160535408869380)) (node (lf 12175328519691862294538) (lf 1008923977697722454) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 107212852920344) (lf 1812045835) (lf 1812045835)) (node (lf 63225878454323) (lf 12080021544) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810643) (lf 1004411577682149384) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 6936804508817045258248) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720655664502898824) (lf 138549404860480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733389981) (lf 1099000915765919782) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 8560118003799113007142) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 1080973871396290576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 981894682009878580) (lf 516151) (lf 516151)) (node (lf 893029) (lf 103360469008444) (lf 893029) (lf 893029)) (node (lf 3162411) (lf 846777890384609336) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1044956066809086032) (lf 1335435)) (node (lf 1035923583015338118) (lf 112160655343644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 1080977173957705806) (lf 121509793849541) (lf 121509793849541)) (node (lf 70926084153425) (lf 990907373118521426) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9887580933094851559428) (lf 10940022812) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 109963377033256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 1004403881369075724) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 9002857859474782650376) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990675) (lf 1008919577168183374) (lf 12147990675) (lf 12147990675)) (node (lf 12416630964) (lf 1638464) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 1004423674591936554) (lf 778327) (lf 778327)) (node (lf 141304157569248) (lf 828755795293700138) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 121508719730829) (lf 98959536488472) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 927841586850152502) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004411581708681284) (lf 15638257831) (lf 15638257831)) (node (lf 3473719) (lf 8560181064089500958776) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3309933) (lf 1613957) (lf 1613957)) (node (lf 1342130966160039946) (lf 138548935098396) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131405532717199) (lf 8043744299713359953998) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 134155384815704) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 12080930868) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460787) (lf 123158993305640) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961290) (lf 1044957718492545036) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 6936804511016068513804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 702640708586242064) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 13826097230) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564941984) (lf 122607492595762) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 909820590465564714) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 14362001432) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 123158724870208) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 107764958199876) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 1098979471933505592) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 1135017067730141212) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 8855446081551400173658) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 630578720528236552) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 15033720928) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 13423198254) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1004413778718703654) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1044912086343876620) (lf 974943) (lf 974943))) (node (node (lf 3959644179) (lf 13422952464) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 122607895183416) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 113254932676632) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 123153356161088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1044957722384859206) (lf 7449960523) (lf 7449960523)) (node (lf 3178833) (lf 103361341423676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 107759387934788) (lf 548875)) (node (lf 30239724216359) (lf 113257751363608) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 1008926176720978010) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 14965997648) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 107214463729688) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357227335731) (lf 1638440) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16443482309) (lf 74773166751752) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077753) (lf 828737104132898824) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 123158725419104) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 1004403883382341674) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 8560136018197622521894) (lf 8658067569) (lf 8658067569))) (node (node (lf 12684861595) (lf 112159850692624) (lf 12684861595) (lf 12684861595)) (node (lf 1564847) (lf 8265105214304626065460) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 122608163684412) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 8560136028093227171896) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1099005860212703312) (lf 1089541)) (node (lf 2751782921) (lf 95667980976156) (lf 2751782921) (lf 2751782921)) (node (lf 120960038027460) (lf 1080981572004216918) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952553) (lf 115455969452114) (lf 17248952553) (lf 17248952553))) (node (node (lf 1206980094170578948) (lf 112163273539612) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864371) (lf 113254932676648) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 882782499154460684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 990866690986868744) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286277) (lf 1008923975214694486) (lf 1286277) (lf 1286277)) (node (lf 1515700) (lf 15033172032) (lf 1515700) (lf 1515700)) (node (lf 1827031) (lf 860288695843356722) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 7453331375972059414570) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 13690535960) (lf 270351) (lf 270351)) (node (lf 178125514752004) (lf 109963645550650) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577781927) (lf 107757508788287) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 8560199078488010473528) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 918836589034422300) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 9298122896727891165262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 122610311331932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 12483584058) (lf 5301739535) (lf 5301739535)) (node (lf 16443187381) (lf 1008919572671741992) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 860280998456541222) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 828739302619283468) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31338296188937) (lf 79169132363792) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029082) (lf 16107798640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 122607492759602) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 1098971775352045610) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 983064) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 113263388508224) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 1098986069003329604) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 882808886426894396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 1008918477186793500) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 122610311200831) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135041812513980596) (lf 747672310840082440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44531361882121) (lf 1597560) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 138550143057966) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105591) (lf 6789167522324991524902) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 138548129792016) (lf 12550643867) (lf 12550643867)) (node (lf 103916399665309) (lf 15033368672) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925315) (lf 1004423675531460664) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 97862441107506) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 113263120072728) (lf 6510092321) (lf 6510092321)) (node (lf 128106595131529) (lf 119860459274330) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1099000917913403462) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 990895278289256508) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1044942872938086468) (lf 1204357)) (node (lf 10846928735012546469894) (lf 1135024762163740696) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314800843) (lf 1080987069293920352) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 127558314950736) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 13423370264) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 14630469672) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259268) (lf 74774039224328) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950812216) (lf 7231970428395444469768) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269907) (lf 117661435715670) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 12482773050) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353229) (lf 1004410480452206634) (lf 16980353229) (lf 16980353229)) (node (lf 8658034785) (lf 1044926379995037734) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813389) (lf 1008885489422041104) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705601568) (lf 1008906378532094006) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1044957721713770556) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 7748515317645549535288) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 57727112241161) (lf 13423050780) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 1080983771027472474) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 120959097602136) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 1080953531236483100) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094107701) (lf 113263120072744) (lf 4094107701) (lf 4094107701)) (node (lf 66526426882073) (lf 76972189941772) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 1044909887320686600) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 1008926174237950042) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1671368) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555735073) (lf 882803389875388466) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 11677319192) (lf 778267) (lf 778267)) (node (lf 13758963909) (lf 1135019268766662714) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 945863680263340100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 1044936275599687736) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 112160655540252) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 9298140911126400680014) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 127558314983528) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956875) (lf 1638595) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1135026961187029032) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 860288695038050342) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 846753701128798220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573015638421454856) (lf 702640711002193936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738222026805) (lf 13825409102) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 860290895269298232) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 828760193340211250) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 112162266054680) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 13691191360) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 122608834707526) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342663) (lf 891816086218522684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (node (lf 1425552) (lf 8043708243428550230044) (lf 1425552) (lf 1425552)) (node (lf 16309215443) (lf 1004396184519131144) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 6936741458422261956616) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728584) (lf 107214598045750) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 13691682868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1004423674323501094) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 6936777503711955402790) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 112159850233872) (lf 12550627467) (lf 12550627467)) (node (lf 103916332548252) (lf 16912449656) (lf 103916332548252) (lf 103916332548252)) (node (lf 8929278100447367282850) (lf 122607895412792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 9002956961756329164850) (lf 3309861) (lf 3309861))) (node (node (lf 123156108116112) (lf 131954818023448) (lf 123156108116112) (lf 123156108116112)) (node (lf 1044945627757707400) (lf 138552156946556) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1126030764498567338) (lf 111063492919370) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227987) (lf 8560280145480326545468) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 115454627168336) (lf 1204359)) (node (lf 100617059360903) (lf 123153356161048) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043708269824413548682) (lf 1135039060915486832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 134155384815696) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 117660831105048) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 16912449576) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106488855) (lf 860278797688422412) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 846751502642413576) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 131955087138928) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 123157785346106) (lf 66524816023593) (lf 66524816023593)) (node (lf 9298167940976811278492) (lf 122606955659306) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8657838145) (lf 9002812842170206535722) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 1008892084880637976) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 1080973873946427446) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1098983325056270396) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 882806689282687032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 10920940896786378440712) (lf 119857237147676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644900102929465358) (lf 1135030265090900064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 12818677848) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 1335336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916265447603) (lf 13422755880) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549304248956297240) (lf 76972190007308) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 70926889558125) (lf 6789167508031340363788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 1135026965952036954) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 15034024032) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 97862910869554) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293449) (lf 7748542331546732412970) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 524312) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 9298167921729048674362) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 990899676537126980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 8560235107285029503032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 981894680399265820) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271052884099088) (lf 8855419057754612645974) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936101522781798452) (lf 134155384815724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222795) (lf 13826023502) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 882810541465698342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 882782498147827724) (lf 1056887) (lf 1056887))) (node (node (lf 10330573028833030774792) (lf 79172890591248) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 68723570860085) (lf 131955757547606) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1004411580903374904) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 846774591849726002) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 927841584031383576) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 113257751363648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 122608834773062) (lf 7449976939) (lf 7449976939)) (node (lf 3260747) (lf 945859281344397372) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109960827576454) (lf 3506559) (lf 109960827576454) (lf 109960827576454)) (node (lf 1966224) (lf 9298122869240100470812) (lf 1966224) (lf 1966224)) (node (lf 120410953375891) (lf 1004406080123928584) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 6936777487219280986120) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 102265520652346) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 91266713640998) (lf 14832853197) (lf 14832853197)) (node (lf 2023663) (lf 7305739406784581795878) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 927851484065415184) (lf 1286173) (lf 1286173)) (node (lf 138551150149788) (lf 109963242897460) (lf 138551150149788) (lf 138551150149788)) (node (lf 7047258181) (lf 882808887433527356) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 9003056040948131495986) (lf 3309863) (lf 3309863))) (node (node (lf 3557105669) (lf 117661435084824) (lf 3557105669) (lf 3557105669)) (node (lf 58829979639883) (lf 1080977173689270350) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 1004423676739420234) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424599) (lf 891820483728162884) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p30693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f42bc90d11f8a081c3b98731108a178c8588fc7219a427c2fd50d588ca125a869c25d01d609ea854c6ad0e11416639086d28e5b41642518e8f21623f1c2bc85610aba434c7cc8fc5047a435421090a91da201141038fb30c4615842ae9059084210ec3b8872d0fd2117c86bc0eb018542a621d823d040e1dc439687e921523eca86ac4271f823ecc3608623040e17fc85ad0bb0ee51d5e3fe887b0ead42a6077862308bd417e11e8206a0b3128c74780991da200c40418579047a081c3b987310e8a1ccc7d94fbd8d821802399c03101de02aa251d0b11f8e158c2b0855f0ab635ac399801d004a020c82f85530aae18d431b8fbd1eb2434c7cc8fc520b23eb405080991e523b4401b90a90ede1cac3bd8787049242d41988f05055208c416a821d009e3e941f583e5094a128c17b50598e66434c7cc8fc5077a4162869c3ab21a342c42da8594a0bf417c7e243ad87360eb282fc733216216d42bc859520be0e7c2f1905907d63ecc7d286230b3217f4864c559218b2104437882ea0b3178c82c505f8b6a42c42ca87331f8e15e47d680991da200dc82f8f05216a1e1c395876f2152433c15a8f58a16b1ccc7d680a11e521794041801d0ac6156c123825d044d417e39980991da200dc0508f290bca16d485885950af2166c11882070ede1cac41785590742122c7de4733a1623f1c82f90c90ac615848628f99008200b408c8f590c6e15e47e290b50e66081285ad05f0ac6156c6b58d6d046242d478250cf806e082a399c7750e66216c32f90cd8d8212447e050cb8bc617f2864c5630ac20ad47ac803f023200b2863c03d0202030a862c03f0076417c8588fc70af2158c2b0802d076a1f2439b8777007642de10582b5216d42f615d820aa16f04647ac43b587360ed2851c5e50bf9417e85180371da23f1482f90bd1f15417e85b8f292146015c7d2859900aa3c14024801f0bca000c8588fc70af2158c2af8231057608143b7872b0ef61e1c3cd821d0492417c16a833105523d6285bc0551e0a42c47e3857904620aec85b8204a18702fc0c6819703b543061d88601217f1f1485dc8611089428e851805521763c1285ec05300a2004c6b58d6d217903fe0ce80ff017d42f608080bf033a064c0ed50bb8af242e61188206a147007c02480571f4a428c7cc8fc50ede1cac41787870ef601547828599073a004c8588fc70af2158c2af8231043a0b5485b8f290bca156431b8f5905520cc4124808901223b447d681010852030a851c7770e6e1f241ce90a2a16f15742b180571f4a166402a8f050ede1cac3bd80490462086c12e8256a1670aec361865ea16342c485985931f3200ec2bc85630ab635ac6b68207046208f47828e8f00aa42d6113826d216942868508786a16b158c2b0803f005a04540828076a167164c7cc803b073615e41d88fc5010600742c98f99007615e42b1855b0f821f2439587370f0e1ddc10382311e0a089c133825d20ca3ca2858c7770e6e1f242c990af9f3200ec1cd90a2a15b1ccc42d865ea15316447e185790ac615842af855b1ad635b4103820b047a08c415582bb008e04647478f05054e0a947c5805505d6089c1a0802d01be076c0cc8134a14f00dc7e385790ac6157c1cd83ab0b2a42a4853820b1eb20aac15d8119054e3e2c198833f1e5202242f290ab84921e1c39587c1076942a61cd85790eee1cdc3e483b4a14f15e42c78fc7056a082a852c68102920bd2851c57907691f663ec90a190de1f0284fc6231f6541667e285911f8615e42ad8083073e3ecc311909f0bfa4164202509f8052007421d843d07c63e9284ec7d910de1dba84dc0390b1a081a84cc64b0d6e0a9a84bc681029212b284ac0cf0c0217f438784570d9603dc43988750e99424e02283c4a12304ec339815d0d36423e3ae882b10d542361c381390cea0b7434d908b8f4221ec43150898d561372040c097017d01fe040801300fd421e2958548a1030e9c84046038b4e0b9402e82288bff180c2a685fea10b045409a50838bc61802840c5f50142108283fc5510b8941e60029078a0fb025c1338256822f04d40128115020602fa08ac117022a076a836d06d0ef51b7630e844c8db71b6c37686dca0f7017c016504583fa0b24822505d800e000c82e50798c6e0a423c0c53108991ce639c87808fab207c3ea47898f121e1a83bc6eb0c5621e483ac87b109941ce43787d88f9b1cac3e650718002166c10d505f800a0acc82f506f8f9a41b64378834a0d721bc3c350698f9e1f6a833c00320cb179412347f98e661fe2831c007000241862cc83cc906f1cb441b505f866618dc14947cf8e5a1f3a82ec5e30809416e30090598fb21e2643788408efb1df443887888f3b21bc3bd478b8f3a21843c55057800e0014237505581f2414e413874f90a21d3a828c143028e00b2827c145028200b2826c6ab02e21372825c06104514126296840b08990e5e1c18396a08f0b0408c82a485fb0bf4823831b0606276a823c2fd17320c044f542fd862a0bf418989e2a08b046432182a4a08707040e481a8a083281c61e84b5186140fe0b68171084540ee0b7816d207540e60e181cb035140de81c903705720ab47b15039856e40e281ec6f50dda05bc1a75037a07240da81dc119005a15cc153503985760ac47ae50379ea20ad47c943af87360eba81ac1ef0729) (ReplayFast.packedGroup 6 0x1e5642887948f0b21443c2411390ce044a3ffc8670ffd212e43a8872901b21d440647ab90ea1eaa3cfc8750f3d1db643d876c8e6b21ec39a480b90f6202a3fec87b0ff91f8e43d87e28f5321ec3d447a190f61e82419c84b10b5206e425881a900f212c40347af90961eba40cc86110311fae43087ea8fbb21843ee474590c21d12401c87110051fa643887e88ed721bc3b5472990de1ca23f9c86f0fe51bae44086ea906321f4375482f90fe1baa3b6c8790dd5156641885588ed720bc2ac4767906615620dec76b03791d563b681bc8e6b1d9c0de41138eaa044a008c73500211cbe39780108e531ca4008515b8b0642f219dc38506750cf61c2833c8993149426444a18a4e1282220c5290881100e1cf8402880f0e7c2034401873e1002238c3a108e114ee291853aa28b07bc8a2513f871644fa844c52d211115262958548a25f1be4897512d83f244b2591c1fb164544a61c59128a1eb16c487a511183da4442866c71f2199445e2f59116a1e30e9c87850f3874e43ca87cc64d21f143761d390dca2b3161c86750e583e642ba84cc1fd213105a61c28168a1b70e9c8724787873a1e1a84fc3a3213d424e1d19092a09b14b486d45098a124132139c38f04e51146298845084a707ec129425783f6095a12ac1fb04a90f161d183c489b314b426c4425874e109220fc3a7083d10761d3841ca08f07f4823444b8a62112a224c5310891113e298844e85e70e3417942f7871a0bda17cc38d05f10d4e1c58352869b0e2c1a6434b87160d2a114c1f9045108960fc8224845707e4115425983f60962150c1fd05410a960fe82a489030ea4240422383f2088a1f2c3a507c912c629784b0895f14bc25744ad8a5e12b2178c38d05e10bd61c682f4855307f415442a383fa0a8a153c1fd054d096e0fd825a87cf0e941f343e3874a0f8a1efc3a507bd0f861d283e088430e9c2104423874e108a254c52f095112ae29784aaa093184482444e18a5a138226ec52d09b9136e29684da89bf14b426f503f874e40fa2a1c52b0a85150629585408a8f14ac2a35149874a452288ec1fb2239425e2979096a14b0e34852460383f2180a8abc03f226604d28aac15922a720943adc8670eb51da63b481bca2a3163c2e985670cdd1e0e43387828f4b219c3d2514f8cba45361da87c910b9452e02a806107ed452603085b107cd038e07180df0059451e2b48023044d4516291871f0a7515162868544a287114c5ab514183c20d640b181848ecb1efc3b24b9983de2e6289fc6ad069944f6127834c8a7f148c29f4aa58b4e175a4edc60f0c1a15da4d5c16b005926a6412886590ce2192460c8c113b626ac18489a893b70c841878aa491830c8c186831f13b5222689e88890642230289ec323063e225289dc5a70ba544e602a89e3807e01da4dac9e313692ace5598a44a26f14bc33e83d7095d230e4618905063a22925ccc5230e3e14ec868839696470e9c2fa857695672ccc1ac8b229553010c040434f87160d3a3c7c7b10f1d278e4f1831d060e2aa24f1cab306162e624dac9e3136a0c144f551358036008c03b5133803e01da898c2a9005a09340bb8350a25f1bc436c512d80aa08a2895c5af0b561c22894c6ad069d42c639090b0a24f20f439fc81f0e7d449617b814500f941d60fc85a704491e4631590750f21448e066826486a30e2c1a8512187161ab41a8511f82de06a288ec5f50142096288dc70d0caa1b2a88cc9d316f52e0e2bf85c68c37186c30b857696f7022412445498e4a15225bcc4b7096a30621d9c57f076527662f28089221609244e9d06b0e850bf617e89d313b22de41908b7a93b30c1c1878b8293a70bf44ec89d3061227521d8c0390761445e0488248a15716142f2839b011200e485547c9903e1f2288ac62f0c5a1c22825c5b12095113629580dd0899444e3898394a223148c38d84590a79443e1cd83b18b0a0ec2886c583006642f2885c0890e6544262c186c30c01441e2c385e50112433c1239105a0d61dba881c3a50a6214bc1f351018122091a3cdc86f0f3543fe06e8106a1fb08e41178efca1f743ec8078589206143ee2c18585202143e6092848085b70e1c16d472b8e561f0a866c383219943de01a83b0a1eb0b7c825429f805a413c14f82f4a1e7026420f50f182e205b420f50ef8a5e4144016816b03b543b622c8453131143ae3d990e990f61e42873c1c503ae041a3b0c8750ec11a9e35486a70aed03262738b4a818b031400a80c8844f07e411350e581321082825c1f92095438e2f88421083a009c3578576a1c3163c2e941b5836a03d286fc16509951b7629880e70db9437604c8422a1b71abc23d84dca1b3148c0f790cd0a7a43463dd8829905620a2866c1ef073143160218115005905a63528169067542de1c586b52163183438450af8a56143c2a250a78a5a0e2c35b8708a13f011c1e24fc18ab2431430048458b0208223c3c59f009e0f3a3bdc22f0e7b081c39bc06d0e631dc4395c8710e79128e2af85630af2128c7e185910b1e3f147cc8fc70076429c7688737217a3e2c10590b705560ad484f804303423d643e087c5054e1cac3988331067e1e1c4228f290bca0924300808301221b047d68fc10856031a39bc4a31f861ddc39b87c90ef5427e2518fc30ef71644857472d8e561dec10d44a389463a3c019872d1f5a)) (q (ReplayFast.packedGroup 6 0x269e31882788617335c93989a7060a0c2c4ea49a7934e0c1c5505273a4de334c1c69271855a0c9466b526f87160e34910526d871a0e3c3b6c05504450e161c286a30ed9261e3d087b2930b261c4bfc97f17fa115c4c2497f88b2114c4bf4987930e2ffc22a8c16a4d700ec934c3ad24cf46cc10351cb8c96472a8aec72522b9499637784aea4c7070c3c052618a7626a434e525f839213828e7c0d5239d437e27286a10e22078c8de836921bd497605d81f1035141ee0ed811f20f5496e0bd86b709b9496606b80d90059495e8b48398a4ab058c351833aa3bf07b422a91dea4a719dc09f82dca4a3114c4e250c5a09e00b414b82f4983b025c0fd90c4980330742298c0094c7114c531524f861e04e433a82dca49b27d4925cb79180d492651f8b6b09ce291a51fc4e509d628fa429c5bf10a5491e0a484b0a36f07a48db49a389ca268a922c1e902b927c69218c0b097227c2921c4b3096a27e2920c1e9232948fe3398696824712e4820411f8246047c0ed523d88ea12a288fc1a9223e05b412c523b83ce0d943898313072948e61c5816f03b547a6072861123d148de0b78350a46b146405e83c3087148ce30e80e7089d48be9178b72a4631eac3da522f96de11644b65201a4020ed2890c3732241459e0f791668bb705bc89445d98bb2156c2ed41b583be1d443b181b4a45b414c07a522b807a02fa914c475095905563ad8154a44f012c10e47ad8f5a0612912c03f00f1488e0a082f0837b04ec0de522182320a8290fc149095d437e86f86ca8827104c90ec4750dee137290dc3a9074e136a0dcc1b901ed104e23a84db095a104c8285219803e04d290bc40b24251d663ac8182a42b1d8c0c252138dda1bc4908c4df241f072c3c047ad8ec61eb2906c7ab0f2521de43b8184a417010c05f52098396137a903c475212d481601c83b50156480e3a487caa403171c8ffc8370f85476e05d91daa3fb40e40d491fd020d26ae298844f03b60f544d551fd807e01cc0b551ada35a0e628e6c38b239947ee01f90c3005947e68618076a3ef1d6c3db8398a3eb07d42a451f38e4a15028f8c40b0a8615040df86ed09bd47be1db8430a3db07d42a251eb83ea150a3a5c043018510fe30280cf0e9610fa8f4c3d5089d479e39086d8a3cb3ac41188e6ca15f07cc39290aea3c70e5c0c3c18723c31d8c3dd51df819e03d28eec5170871476e36d8495087147668d983b4a1df02dc877416b82d605b401651d783b60bac139512182de44828eac0af23a718043a48848a3a319e438451cf8c1610fa8e6c6b1069e472e323870884c7182c13151c98b8e471e41b8770a38b1ad41a851c38d5613ec36c51c18ede082a2a2c7230a89464e1b391928e971d2c07a51bf8dfe09ca8dec4eb23771c4429e46cd872e1b34425c84b0f6946e61db83faa25b1c8c896516383de458a8dbc53f22a605728dac3fd087d1446391851122b946ce3bc87caa363414c29f51af872a46b63ae815ca357413c17b51a98d6e13828d3c043018121de3b087688ecb1d9443b46638cc61b4a8d2c3b707e5468e28c916aa3430edc219519f8b4e466a8cec40b085d466e02a8226836b06d40c3513d8e4a44f28ccc6130c61465e2d38226a32b04ec0ae51938e260e5a8c8c17109bd463e0528438a31b144c8c5c1f30a8546260e58106a30f059427486a10995461611e8eb2a30707cc2878542a30345648bfd0b50c0145f62888540a2f707cc2898546a2f307d48bbc50b0a8d45d60bd86b709bd45ce1e8844aa2e30f4422786ff095d45be38e8396a2db07d4843516b876e10e28b4c7510f7544b628a912ca2cf1c7c1cb51658cce1b4a8b1c71f072e434429e516181ba4122427c84f0c55457e04c80c690ab1ef442a515d83ea151a3acc7610eb144f60fa8544a2631f8c29f512d83e6151a3aec75d0f754496861807a90a7181431547e39052214a3a5c7e30e95448e3058264a227169c896475381ee1d4c31551018ff21f1a87bc6a10991438e30f827ea1bf212c41150d982760562861c05100a6076a094c12f025200b282ac45920aa4442417c1bd105d1d4e3a98854a183184422750bd807a02fc859c01d00ed42c62c4914ea123121c84b508d8c2218c283ec3d1095d4186388903b89d614ea81ac1fd2261045e02181169f7b010c861429f871a0a7a4dac39b2181230e1c691248ef700cc3bd48c1896e4242444c30f211922062c590b290ff160c7de487d8706436243dc1fd20751516295854490f30e3c89e43b3806a0eca354c6a9216121d644488c290e70e248914871918226d2437c3832225219e1cd90f690c317ac880485b8a4a437a428c39d20c120ae2c590bc81ff00f407f481f874e438a408c1fb20f90e661c1839884c70e241314409873e102229ec5230a790f261ce83c8879f0e741e742dd870e0b72132c38904c910161cf84048f7f0e0c81a439587060e521c9c38307250e461c1839088df0e8423743cb873a0f2a1e6c39d079911ae1d0846a88e70e84239446d874211b2265c525099510fe294843e898f149426347558f7e1d523dec7bf0f791e663df87988ea71efc3a941bd905606f23b1c82b0ec51f9641587e48f6320ac408475190561d423aec82b0eb91de63d887788e931ec43a447418f621d02008c81f0021207640f881c8fdf207c3f74747903e1d1a427c851109d) (ReplayFast.packedGroup 6 0x352c2b2825b084a130c70053518df61bcc3694a13942614ac4e59351139d288633586d6943b04c44cec99d144228642758a1c9443139c2748a20a6a312cc71e534f939213944e8426381aa098a9a6c66b0da54d2e315853c897b12f49a4c8030f85260629585310a5e2604603845517f128560d180c4909f14bc4c5852f0a62213c22a8c20909f14ac2978c2c8fc7213c1cc462b8fc618aa509c52b0a5e14c45048a13269228542298e16a6931c143798630909f213c3dc46cb90961b2a925c52b0a5e12e49255347823612029a2c2df06494d0e1d490f8a68332d48a48ca08d9b1c4c35086cca5d7178c531c58525d5268e5318a5c933b26744d1899ea1531c84854533fa3fe171299ec57f23131a4c11a85c6932f06fc8c44993932e264a99dc04f04354ce62d39310a66f099c11352e381164b8a99ac8310f560cea958c08b0bc64ac2999c5a507c54cc637c84d8a65f1bfc318532d88de002c1e7532ba1924c62951c58b05764a8c10553298d1a12ea993c6ab09b14c962b28226a64717d421153218af6449c98fd1c7040d4c7604580aaa637178c98cc6230bf94c5e19f82a6a62b022c2f18404a627166402683cca6230b7c114530f8b36489a986c5990b8d4c2e16f82a4a61319a436a5307813e02841a852478d02491a982c3df07ce015c1fd52ff8076082a149c11105620a4c97f820aa6070e341925301a2020ed297dc2d10716069497d52ff8f361dba97ed1930e6a1eca8f1c1e123c5096e088825aa5f71b441bd425b8c7611c2109c30b07160e3c10982110ece1ca42ee808304b54be60068292977b1ef44364a53977a2efc2738a52a53710ac94d52f78e320e62592c36716494bd60bf8376a5e70b441bd52f18c760444420879b05214bbe85d9108a5db0fb41f24c81990216342c38dc6a56700f495952eb876a42fc2fe52e5876a4af6880846ea503005c01280c69aaf149c2374d2f80964b52640d29106160e2c1c6904525924884319856d05560b041628d2f195a36d46e68d591afa4af41d0822d1a2608143b787770eea1dcc39f883321764b946408033250235f46e6838f04fa187c6ab8dc6a5030c2c025879d07160e34075806925024bac1838321160e0d6c32c52eb86160e2c1c68b09162e090e10982430ed54a06185838f042e0c1c5724d578d8617942fd4d2f871a0e2c91082c105560c2c1c7803b1a5e217c3bc8209045a4ba49408ca49a5f0e341c59221058a0b04155828125d634bc9768d570d223632976c03b23b220aa697c03b06164bb469752bd87160e3c95e52eb871a00ec1c5922105560c2c97592ed845a4afa975c38d0716488416082ab259218cc140865d1a5d4ba6185822d18f708bc63d52e78d1e1972972c38f250121fe2f2887ea5c7130c20352e18b3201342e2806d08ae0f3296fc205134f42d42fe430b8e0e1bd418589a6a24f1664834c6230b89418e05784e9210521ce03691270b891e46044876f0eee1dcc83587472176091c05587330bfa1804303870f0f2221ca3c5c3330f15417621e905d20d2418a96ec5990b894ade423874725751e3693c878d0e8e49f26bcc6c7256d34be1c68d79208a34ba96dc1a1018d4b66044808b1a264ae46d452d78572082296ac035076a1cac03652d38f9a4b463e083b4a59f1d0403752cd861e0c8458452cb82221ca2964c38b071a046415452c7827648fc8478158a58b013403752c38ada19ba960c03b257f476410452bd812e096a95dc08901554ae61c5838f256b17d4050825aa55f00cc15a8844a393471c2e24c9f99ea30b409189fe8617327c185505b80260f12681c5eb080933f65038cf199e22e8a67ac499208212cc25b8a0299e30c1c1878bd699db12e462e4ce9879e11bc672c7f90fa5337e2c091c91089336e25a8c68932f12dc25c89909327264c4a984b5132d1cc63988206929b2534184894e999f1dbc3e68850802300443bb4c9f871a0e3c83a430ba55e337c18586f5038a340c2a38ce919ea074c381848b19e212b429a8c2d140612dc820430b99fa161c6678cdb20b64abc66f830b006e327c67e8ccf1a0610a4672800319da33d2185c30b19f933b620384c3091633b2185d2af19be0c2c15592b5193e10a46728cdb256f161c10590b52105336e6818cf506161b0466d52b5999e161c6818cf506160aac8ac87732176180443f8cdb8d8e336a959c079003a0302681c30b0556124494f8cde99b7336c1688d02a5631dbc3bb877320e61d1c85d84050156115c2fe52af86164ab6155929f8b1a4a7a955d1e103094aa611c92a782a601ba952c08b25471ddc3a380aea543160494fc03b23b2082a94ec59907914a6e26690dca533015c1f25297812217ac203529586c22c5a4d3c38f134d4a4e3ba88330cb14a461c5838d024b049432682a8a51f0fbc946c04107894a2e098837ca51342b43ba527ba1761802667c5e524f6333a943d0bb0bf54a161019283a4ea02aa3c5c003000a09243c58292909b21343155281820209da939c38b071e49ca93fc1a106ed49f604480aea4f70e2c1c785dd0bc6096c0508ce4a4f30ccc93bc5e516f549d63a28772a4e7025c12952718b3249be02683ce970716645c14cd780760eba669c63b022211ba185c30b24de334a550c65d10661dd2185c38d24e20e341858af093ab02bc35d817f06f50c2e1c683250615))) (q (q (ReplayFast.packedGroup 6 0x33c0f691b101ed31a629785310b361664506cce12292369a422c3c707e91566133822287ff2e3c08680d107fe36b46e88dbd0d1a31a46708559108a36f22acc59b0d1a15f41cf84c31b72331c50686330ab220dc638c2310b8d31a66e88dbd0d1a15f41cf852f0a5a14c48a48da70b3221142618db9075243e46638d39141a18cc3b58857056a1972422c52b0a5e14b46308c69096a286a1ffc10d171e03442bf8039076a1f043e587cd0ef20ffc638868d19f608c442282b526e6351a67dc0d10a5e14c4679914907e232546798dfb1a5232449898ced887a383a638cced18e13256297853119e645246ef43ff81a20ffc2cd859919b50ffe0688e47007215fc1da87c120e6381c64a87cb0e821f341cd8c71092e331c2b38cfb078e1dac1ff8d0707e2492c6948c9d1a7b08f49624d29807e286602a807c87ff14ac296878708de12cc25b83ff143133ee2978531260a37ba676c57f0aa6166c2cc8cdb007214bc29883b50f8e20cc32b86c119d334048a48dea99b714bc2988d07229237ba638c0390afe0e6c052852d18e2381c72383b50f8241cc64a876b141a10c461c4a0d8a5614bc29883ff18b2313425a8a0c998f14bc2969346992b14bc29685570c664b8c9a38e3498e300e42bf83b50f8e20cc24b857f0a5e14b41d490f90236120431986570cba1b0415a8d4e971f0434068852f0a5a37fc729808b0afa2e3c6388dc1192a38a41d490f91a9238ec31b868d056a453a64acdff021a022c0688e53171e4354638c0d11ca615f42458e291c761a345bc839f0a5614bc296853118d6126c6f1914926e233dc649804b046e171c41a883d0e521cfc2348cdb00dd31ae2978c0b076e30c25c7cb790002001401c80311b82324c24593711c5238ec6f18635093633a25bcc52f0a62166c2cc8a8199ee45246f147698b02433a27ac4c304b51316321811905920a9a086c48d092a0294295852f0a5a10dc3b4810d1b7a36e46d684f51b8104360688a811bfe38a4045839b07621f0483985e3080e131498a87c521761f2c3a480390af61944086926b263a02bc1aa823d03be4252540c39b07621f1485d87cb0e921f04839803901a215ec2978531150237d46fd926b0462339c8a48b490936374a540c08b0bc6101c04590628ed3029421b852b0a5e14b47018e4f1c8638c427ac4c3185630d425a8a00821b00dc2c087c10f9641cc3f987490ef24bfc103823b046208f427a808b015e02ac07587691b2a362c261810c89eb361415884f4821b194412d810d09eb339c6b18d3d021f0b7c822410d84b6022c20180af080e02ac2ab80eb03be033c238810d021e13d43b4c181192644e467b44f58a4231ac15e879f0ed103460688cec8247163497f40d181a2048c27a484b802e44ca091c12301a2130c2468e2c8247380406884f50246331c9b38d290112212c6e28039075e1f2c3a48e570b0a179405784e91369048e0918e3c9427301c4c9c4531811048e068812309eb124c725412381a214b429889930f821fcc09184f5091a010c716849b16f2379c9a9813489eb284c09184b513261f1c40d817f09ea06846cb86c71cad048e4c987c10fe6010c0918b79026a06845404b7981a2075438082c9059e35cc17a8870824703442468e2d021204640914a819cae138c37d86f30a5e365c36c86c716c5264e4258dc5075a161472b484b892a0342237c04f0b3e0f32091cd4b0c7611ba068ce3d132603446e28e5b14261bec379852b0a5e212c091842d171d212e0688dc5142614ac425499381a23714509852b1c7a264c425c84b076e2de24c9ce5b01a237144c98e3d0de633b45408e0114261bec295852f0246109c5c7ce4b1c2e395c36985350d823192091c52b0a5e048a540d3711bce284c5408e4b090638b424d8b8f087a385a5c7c52f0a62308462683b724952a06261848b1c59264e71e8c95198e284c0ec852b0a5e071c70b810701de264a4c4c3b71311034601d80d094fb07a44d4c7170a7621de4d4869a81a3396c2c483b50f961de4509852b0a5e034443b8e3d096e12e49ad8b8e90ef034453e84650756125c72d865510ed048e0918c2c90ef284c295852f1c7a12dc25c8c2d0a2e3192068ce5b14fa18d46768589076a1f1c41987c10fe60e6c5098c710a56148429886570cba4d647258e570d86365c0d28e3d19f60424237813b096a316454080d103ba059443b4cfb857235cc1558589026a00fc64a82b51a9649ac117832b05be33ea53ecced1cb616241da87c7106614bc2968e2d075243e46a58637090e38f47258a7d26b2195a53ece4b1cb618dc50984b709720ad4295852f0cbe2e3c274813114f933b6509852b0a5e14b471e8ced19b63182676c52b0a5e14b425b8ceca6f704ec0f484b50e22455429d5379864623023eec5e30fee1fe43ee87c7080e000c887537780ae440a9bac58507594dc6297853126e142b685687c6a6e74d5424b537180ae0fac1f0536f876e303a9b6c0eb04ed4dae297852d0a62107c20e802526d315b424053678a5a14c49b2c0a10bea10929b1c2ab0d760dea9b0c643054d4d7e6008c18a6bb007405f535b85564bfa506c52b0a622832069c4531409034606880d30e51212e295884a941b28342598a0e909733d471e46c990961b229acc6c11cad4d5e19f8378a6ab14bc2969342a6a7009400f81192206) (ReplayFast.packedGroup 6 0x20d42e04c7783da415210cc2d704312dee72f8e530d8e368a3c6c4c31ac5195e18981590eba0e52233c45516b10d763608656821b04341d380d10a5e14b42c0803708ce0d745bd878d1c6243e42458d4f1b9612341da8e5f0f960ad43bc876896f714bc298859b0b3233a23c6c0370f1a3264700823d1c061ddc39f806d01de386a3c6c52d0a6216045bd878d0bba107401b852b18ee081c3bb87710e8e1f2441b92bb076a17140758dcb0c3e386c1db898498ef00dc2c082311a0234a489c80eb25761d243e583b5076e372a5bdc0370b021d0c3b782071c0608c464c8d01227203ac95d478d874241ac3b58b7b0c7618d41988d4f098a397a3bdc04b0ef50d76233810d06ba14b4298841d0aca107c012801d002a4d9c06887050de618c42f280370b0214ac296878d0eee1dcc3a387c9217649f41da93190c0205fc6d986bb0a3e31da3c6c5e5006e16041039159047608c41558d090f1a33441da4d09908e1d1c93e817f02691e3605286fb038e073c98c86011ace33ac6d986bb2622124409a835306f206a21aec4670bca00dc068858106ba05fc93e87490e8e1f2c42487772632081c7018231076a36cc6458e4b19d50d7623385e5021a00dc068858106ba1e3493e87430e921d1c83588490eee49dc98c860122b20cc435d82ab06f636223c6c10d0f1a119a63bc5e5011200dc7098d091082211c835874718ed342643f84951c3d33462f28089006e1f043e5906b0e9231de12390d325751e361ae85e5006e03442c087050de631dc3c684270c62145c24980d11be6379c5b986231c3e359c6d982b925411e362f2858119a24c64300878d1c253346420884920d61de493b915906620aac1bb4c778df61bcc295852d18ee1b646ca878d16e2139c5b54c77884e36246c08c67a63242fc1da478d8a5614b42748a3f16c90d769b386fb039e0d541a88089006e034438286f30c620d7452192a30f1a188c70f84c51a810d762f2858103020d7498c91091c26124c70f435d90822124835877924ee0d748ac4467821a4d9c06887050df61bcc0e78d2b1a12119c1a88d110c62347c3118a4316420d841ae85ff216a4562233d36701a21604296853118ce4dac20f841d1a4200742ee8565220634642cc83a11a56034438286f30a5e14b43188d1f0c464cac6178467186d319e9b380371a5603446848d0f1a4e38b42c087050de6463c3188d1f0c46319c2ff88490ef2081c701823118ee3344725c3b71a51319e295852d09d213ac6334d0f81a216049b38e4b084e345c935823b1c7a343a725d3670a5614b4298841d0a3e177424886bb136a345a716c0370b024d9c29685311c961ddc3b98747217602bc04184250bba38b2725c0370b02081c8ac823b05560cbc6874e2da6ce38b2684c0370b024d9c296853102fe342471e8d0f0476392c1034d0982fe00dc2c09367014a1bec0e381cf03520d446888e570eee45648ad82b11a5a13146844e57a6ce1d1c3e48e57084e0ed468b4e578a5a14c420f8083015d392e3bb87730e8e42ec0578083084a1774716d3191a3d37d615d87689b0b046409a45b9887a11ba2acd1ff076904360868d851bea12442ac85e3006e03442bd84870b720e7c3b787770f920ed46dc8dd118d218d43b545b981a215642bd8037040e08c411d85e3073e029438286f30c6238b4219915b1c9618d472b85bb0b72310272bc57b0ed64cac3e083b51b65392e2438d8b1c7a35a2716c57b1c3e336c98d843d108241cc98a4df5892604326c2c0370ab2124c0688e071bea38b46c24df5890e37d431a857b0d86456c15d92889c5b121c6fa80d10af638b471ec2cb065d38b6703863501a2358c11d868f05722a841034b8f8b36012c11b821a8ab300dc068855919322e3c3e587791c07160482f45598ab2380a70bc581040d2e3e70b80d08ab300fc2ac80d10a5614bc716801f026a124c28c8e5f171e390a716c0d1007e022c03b80eb01561d243e58e178922372c2bf83b48ab3022c1cf84871c62034415585590582353c01b876902221dbc3bb87290e8e01247008c99007e01dc07580aa9c0314bc298804d009633a22acc2ab090e38c406881d50e0235dc70082d10592367417a8d4f0b0200dc3b481110c760a4c3b7872906661e6c0248d2b05220b5c2ac8d009c0335dc15584871c62034472f857d0c6a1a3c55087689be70b2c1bf4d97951a33b60f7871f073243448a24bffa4060ed25c7c68d208129c625985c094cb0edc5ff498d8866147a344ca7109ce30f21ffca6509ce3062086c10d171e0ffc6cb868909162634500c52b0a5e37141db9040931b14b471284c318720edc6094689971e04341ff8d9709160344297852d1bce37cc34686891c4a130c7008ced1c2e26346158a010a7d26362968531184610f44c68dde940314b470b82fb104a1d6c86c8a009c2f07a4500498d814a07640e3852d26e23244707810701de2632676c4c3014a07640e3852d0a620edc5fd8ced1bbe4dc46488e0f020e03bc4c14e018a5614b47004df38a5614b47238e35098637cc700d36f186937ce297852d096630141db8c2a9bcf379c347868d1ad9379e72386931af5365e0688e071b2e1a346fd4d979b2e37ea6e2c52b0a5e30649218c0a9b2f14ac6f9853518320edc61e4d738a5e14c42cd859919ce45246e94d4b8aae15449964cfb88aa)) (q (ReplayFast.packedGroup 6 0x28028a7c1012455453601b8206a1530e2c8545133859e4c0a893c59b2679440e01c83b4a1ff161484150f98af64c6a879c51722c9380e0198e02a1b308dc98750d586c24952869c50b0a85241e0f091929207078c8de48798d6a21e21d8c39b07611efe38f87be915b037486045098a5a1422455c8ad1156240c1ac88ba91570d6c1b388aa915b23fc4838361115942d61bc837f02de0d4a84ac57f10cd4196022842922bd418e0449064a0ab16241da44cd899a108a72dc1f123f9392e20780e10895386e340921e9c1f169c99b4e0b8b224a3a6f5c5031bd5381e33a82da9bd711d46ed4983981e260c22a8bfa9bb705c426e4dd78dfe1be432789da87c3017c1f04dd38bda10926e2c5a907c536ce02d81da9aef07c406c81da8f2317943c84d6f861608c41168d709a97472c1534d3d83ce056244fc4e70a75227644e889f0aed251e0f081eb03ce251a635c4b318d51fde40c87f6857b0a0c15e4d2d8c2a15da690c4f923e121f638f887c99cf025c12c4cdb8de21be43694cbb83e202ec87f4ca183c60612645c309060e287a635c717247d309e41687bd2199306621e8c269817381c9b38d2c981314ac2968c0f14be13ac60a43f7876e01f21d9c49507650f3e1db8c0487670ecc1ce84710b6a32842bf810d091a0f3c1fb8cc11c8638946a3803b0c7630243b592d0981317742f18d0f1bf50fde1e785b5091a0434650857f07660fdc6518cbb0c76044424d8b8380764b921fbc3cf0b6a12341d98ca1078e0fc41fb83b30bd634a45c14c01893618ec08892bc970715fc01d83b50f821f2c3f987411a7a323463c89098936334a1fbc57f076617ac1fb924b1a52242441e87c9075924262bf8471170617046358623047a322a1fbc3b30bd60f1c2da83f6879f16d40868ca10bd6411416f8c01079e15fc2388ca7007608ec72d43cf87660f1c65085b50bd6411416f848d121230042bf84711ba630246b48d771ac600ec24d85e3076a1f043e69073079e002420384c3092635ba604cca10bd6411416f8c010d2615fc238803b04764802600c57f1ada00ec11d9268921315fc6008e431ada00ec11d8e0f1212443a600c7050de614ac29785310b6a18c4604869318163064600849b1c15302638286f30b6a18c42978d691aee359c24d8623181132c62298b38994336f41d985eb078e16d40868cb1091a36e424d84931b8232841fbcd1107ed3286295852f180e14d46d94c9983422aa2635c23d19311ff63fe886292171dac2ee8d0e92131f0c41b91268bd733cc1d985b518d62424670852f0a620434650848b19d233bc673849b0bd62fe2484cc6b076611c42da857f00760434650890919de123466d8dc492130e74297849b1212242c1da87c10f9a1fcc6a583cf0ed6012431a863b1a0e33541648d2098d70ecc1e385b518d60fc2680c025002e02fa675c001076931ae1d98ceb18d633da675cdd719ce33ac1d94c6b891e336c2418d0118d5375e1d983c70b6a374c0868ca09ba733a41f84d01893633ba675c52b0a6233ac21e8535076e309266dcd070d1a33ca634c26706a117ae21e8cea8aab0edc06143b38aaa31d411e85810a5e14b41d98ddb075243e4246848b1ae6336c50682b525810ece2da810d1c36155463a80330b0211c41d083b319b618d46348ce30bd61dac3b78a011c3e0aec82a8d730ace392a2f5c5dd1a1e17ac6e94c698a5e14c48a483b319b618d41d085b5021a386c2c084711a02375c3b5883518d1375e2ee85e31a1e339a1d9c3a10766125450643b38aaa31d411e858108e214bc29883b30f8620dc63491491bd641a46eb4c698aaa31d411e858108e234048348cea941b14bc2988a0c8aab1554298852f229233ac9b88ce118d215942da810d1c363404687803b0c464bac673505f8342482a2f5c5eb1022346282ac2b5057235cc71682df208d396e3499200992b0bd41144c69a6ee15522ddc03d020201ea2aacce30b6a04346888e1a88e316d42cb859b0b3211c42aa8c7526ee338c2dd8d73056a336c694849507e116ee2cb859b0b32155463a854b0b7638b464a823b18d116ee9bb85ba8aab08f42cd85990aaa35cc238854b056a31a666d849524d631a272bc2df054a007c98845558b32166c2a580331cae336c2aa8777040d15562aa87c9076612546344e578b6a166c2cc84710b2e0aec7254d738a5e14c472d4c95857211c62cc859b08e232525bcc0411431280611e82088b77338c02a931088e3166c2cc847119b61a342dd8a0118d116ee346854b0aa64102238c49518d211c42a582cf258216ec58144718b36166482a8ddb1c5a16d411d810d1c36152c2a992c118d233a46b9849519b6395c42b885f0fe61de4104800508e2130c2488b78a0ab166c2cc8e2d192a1a4c2a58553091a122c66d8c69208300ec8a74e5b9a76452466a4ddb8a5e14c467791491bb5395e2a5855325cd31d62978531190e452463a4e4b821a386c15582b91c5a392c9a28ce29c97010c297853122920f7c8818cdd003a015c0d091b9018d38b629785311abe452466c4e1f847a4aba70dc52f0a624d02700c2d50655362632f803b2299353e04b82569a8306846f94d2b820201da690c0430df6073c08c84c5005a025c1a881a10269347e3a087d69a23040489c4d0f8a5a14c404c84249a13099c13b4ce98a5a14c421490f299a3) (ReplayFast.packedGroup 6 0x503e51b835916312e561878b94a7f33f5c7f08ff11fe6459476c53df96a212e44e14cdba7f2336a645c35916351a6638c869907312f26378916c96432c8452149e18de24f7a4c3cc8b281e0c844f04905930e270244ac89512092f0e5e38bc3179150662c081aca82f1c741cc54158b1a49aa5dbc45317d52776184832113b922565db832111292f0e2298bc2a2530dc414d9128a827504c52048558816112a314c71d0c5221548b74b2186b22c82a09c359163d4f5605a80b9209d44a689f93d5225150460e081d1020d2efe59f84b913812a0e1d283a307e5267e9fc81e703c2267a528ca8306b60d9c5284a83977e0d6454144c98d42059427484c8a81f322c5d653ff82ea4ffa482c905114950363789086a81711545e14699977a1a62a04c06502a9501e027821ca0771c3425c903a8f4f0c6c25c88228f2b1e543d3418586d206124abc1e703ba255a812cfb70d1a3eea810cfb3204a1a3c810526183de14fa4b9c65109c6498243bc7170ce612cc43b49718cea0c2499b4079807a01e24a6c973129a0c84187897092e725ec4a9830712e550163b181888e631cc403753c38dfe4f0c6964be98236125a1b6c6c706d9198e37c86f10cc52ede44a8309112127d614187ac920b241418388fc93df27bc4fa4bb38e320e5252cca5917660d845f44a4f976e29cc1ad8a4e976f4e641ac8bb6a8070ac47b94f5f9ebe0ad47f44a4d86b62932a00c5a907cd4ffe23e84e0a7fb190c15253fb81ba112a5f2c7170e322f9299bc719266d1cf6019873ca67b1c6499e4ba98ce619d45d453f983de078c0f4899aa49b386c4f8c9f124991a769dd869c99b727a40ee8a5897ab2f545e98453179d199e3338cdaa7ef161496a511b83c20d8c88d91e10305061e0f08363030e446a9fac0950126076a9f9c045017d4fc6090834105414fbe2f78256a7db02740ed53eb831a031a9f4c3a90746125a9f3c013003a031a9e7c60d04aa095c1b8809d279d4f960e58352a7c7143c8ae45158a2a45720c2c6a109d205940c253e18bde09524f7c45313dd49561b7829b24a923de09c931c912b225418788f6a7bf19ac36a53dd91ae23542bb53db841e494a2d0c5a10ba9446e0f0836307291d960f684550a7d06160c2876522354f661898b02a7af0bd41798145044d4f560bb825690471c442758822a7a7145c36953cba7960be29e8c47709594f3e30686f9069e0d440fe829b04ae00a44ed5089839242229e6d1530a754f2e0e48352a79311ec20584d8a6ff010c09a52af8cd64aba418c1f903fa0bca411c1dd0a762094411875b0ec24dfc0ac43758df21bc41ba86d4901b203441853c78b42174a3d6d0d506c2058c3d653c580661cdc70153c387a24ed2696c6191a594f061b48a34a77f423c69e53bd85961b529ddc3a9074a12a2326c1fd075219342bb488d911622342bb48ef91da23bc2bb48e991ce23a42bb53b9832a031a9dbc29905e91b7e18480b08d3b414425746998d3a1b7c34c53b588ee12a29d9c477212d4ec604d82568eaf1d5c92251af827646ba9d7c519087121160328844a75b4eb4190831513714eb64df831b15e54eae1b38a40a75305c428384dea74f1c5c29f53a5852a42929d1c14905f14e8610788889a3f01349388d1f00d91d6609d8758a73f015c225539d837e13729cdc75702b94e6627583670f7d4e5e2858540a72b072417c44a18ce612829c9c71b0a7d1d660ee875902b10b763d282dca72319d4187869aa71f0ef43368594a71b19b41e08594a717138c21753898066380c0268736a70f12e438b815d211e1a5a9c2c14905ed4e0e01d82088e5b1cb43b75381803e01e2943d2870ee5419e420884920d61de48338206a677167c99d53338382421a972d2e516c14c260909332a4eb07841b3886e8f6b20343da509d88a62a620d6c037257649d4103418ba13a101a0c4c1890356062a0afc6f90de24c220adc15f035a056a9bfc1b303094df69a980610c3a37129b7c719235d4dae02e8228a6bb0b1c98b51af83ce46ba951c09525454d6e02984b0a6b305ec1a9535380c2089a395c72b00e14b8e02e92e2a683166c5c7906da0da1712431c71903ce218a99ec1e7266f0e545de869aa55f1be437892aea6670d04153532d83d212e409c871722a94cae27f8475092d4c763ad8158a63712e45b6531984ae4c3e00a801d00f94c1633a8139105d4c0e02a805305f14bfe38b81e9097214fa973c01326b9271e4e584b3138d4b9625c84b716b92d864e78b6f096a2d82951c193017d1df602192a284371df410d47d58efe1f543c352e385ca08a296fc0950326031a90fc015243d4b4602692d4930f2d0c1908b2690c7493c4c383948f43218c43687a10f7a0b740d68394a2ab455429f52c782320a9295ec1a70189451628b851b01891efe8a290d10f7d4abe28686d2a547068409a8025017d4a8608f848090ef21dc29f528f9532269425a8a94816319d434d40ad8162000c056528987da015c999525582de0d3a925c0830155436e21590daa487025c061521f803a01e2901c13b236d480699f83b4a3ff178c4da51fd953e288c1b38a8ca3e3007412b51db8afe48028dec58725bd0a4e31d8292a36312dc96351938a3a476a14fc573053d26d62c289b4a31f15f49735165806e4c821aec58306b941a62bd9068913f078c44f4a018b02)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc9ad93850cd215b42b88683209e26aa334d03f21ba076c28486450cd222fc34182e928a250fc9a553858e421aa438486ab21b94d6e37e81a303421b627accf59056a3f1a252c4a500be0f929a9c5ad0e114b960fc8272a55f44741395285a37e0be292ac5bf1f1d473e0f5839694b3182c8e78a5904c9475e92b80f4a2df1f2466b512980f6014402b844e80b70f9402d8780a0f7015c03d50558a361b6a3d5c6f90dda18c23c9c5cd0b9e1a9a19ec66b0db506ae3c990e90f561ecc19e81ab22dd2b6e13191cf14b31f943cb43b387660342008c011040529465288a5894572b6c2748a2a92af07944ab4dc58cf24f425f2c71517c933d633d93b6979719e49da4ba1806a4152500c03314012e462c3914c8e0b1ac492a469d8d024e122edc5b126a50dce1b985da8cd30e9483d4413a436104a2d5c38f23ad0bce02b935a82bf0bcc38386f90e0a1bfc0af91150bb1057e9de82f302be1bfc98794490b56010403e805500ae230c34e8871283e4a3495784a28b57057c17985ab0cd24c3c21c84330a0a2d846e946698de245b40af82f3289216ac9de80eb0dfe2d846e2943f0cd227c49dd84a908ee503c4ed945c96c3187430882788cd31aec2518fb31f863b447cc8fc50af6188c01c91d31e522fcc13593ce8c5718ac9c9430d8cd20c3418f8b9090eb3f0c1188f048cd32e841828bca85e7057c33483ef07464ef403986ff16c221c44188e6905e60a6443a938f13b521d613c938f10e92d862d5866902be4ef4378916d00e603ac734941f07d60fbc15586f90de21bfc5b08613271e19ac369848309524f3c64f928496c30fac1f782ab0df21bc437f94430cd61b4c24184a9250a271e5b092e5138d19a6334941f287d19a6a0f93bd0b56057c378916d00e61aec15580eb1cd233d433483f1281e0e942d4942503f609ac8945425a84a517a334c6f90de21bfc31683ed278e19a425186d3193e121c25454258af6509431185ff108e21243e4877919ae433c7644cf59f8a3e7c7848cf5213a335c11887c11f961f341f687871f5150fea1f946328ae2f5aa31c31f06462792a2fcf9d0b0a517aa30cfb704623c0aa12cecf1e4e50947ca545f9da63caca128f9ca8bb09e446d88d90c35516e38b853aa8b305c492e48758dfe21c443a883105e60a6430d52859e0a3b447e18f29187300dc11892848d131a2461c5457863a281aa2ac017003e01f2957d2af13e1514e2bb9451911a23a425a88e0a2bf10ac8af544f968e2d342298b4e8f071e0c3db544d84624272645cb29191628e2a25c2311dcd512600c802100f9371602b8dc4a88f0f4470d54139fe208c4786537d82ba1d741c8534d80aa3a2a8a3c1c909b942762c692c09e17427454d4ac99e1608c47e949e19e2208c4806460da8262b222d5c10102bf057c4f09411277a47d437f862d0c26183c30682ab01d64d342d582f710e2337c4d68f051f8a50a474745ab8dfe07e49be85ab228e386c9db89f10aee2414251534da69a2784316849107f5511654c89a509722a729dec6f90de20b3c9de5441863e287a2d5c5ab044950be786822f1d3d4d3637c86f1269932c65a08cb1167d39d6593887d167d1cde2c0804d0e6d27de54689a506422a724f0d44113c2057c07586ff282250bc13c944305ee097430e80db020e07d44fb82ab288a39b4a238e61220e39d2a23d4291dde274c75d544595362a645448a9d134a4274996544384d609e2a20c9e1285e09e430e80db288239cea218239045a39caa21ce93045e3c22a20c15f020e07d4a208a9b213a3ee2a20c6ff02be27daa1eceb7046239ba84ed09d1525504e56384531585274e88589d320c527860af942f0dfe2784a0882bf05f20cb255ecab71576114c55e4d03a8262cba4fbd41105ee21c24f7c9ef13ed2ede5db8bf2812302446814b2196422cc2a18ca4308a628ea738cac5096a26ba0afd43102be50f43358e70a87f26bc5658321155950f637c86ff0e0e1c1488a83faa3ff20cc748c7c719ad057e335815f1ce31bc437c84910da5057e0af93c707f650c266fd1ff19be08ec1168e7099bf337c74851ff847208f41178f06a02f16042c3858d202d3a2e2d582269cd316ac137822699bf08c473443758b3608c466f415fa8620ef42ae86f10df219a436982790c3a436c081942f01f6057c1b883750af250c435d80eb0dfe0fcca1e940105964e1443891ff1d163a4c74485e3007626d28ffc2ab285600cc7848f0123fe3bf2a1ec7070e0a007400f805f27ce076c282817c8fbb1f7412d542b845e50aaa1dc6370cbd50e631a865ea86f50dc75182311cd550de117823d1e1d10163ec8404a85308bca1454358b021deaa18d41f166d4d2e747822f1e09278637c89e09e2b1c6c9a54ead9d5a08bc78a4ab9957e2aec2598ab89cdb39b4a18543397820c744f64e6d847239b2a18cf03045e3a328f2d42d23c939b61168e6c935b2afc55d84b9135950be1378278a85b08f41178f1693bf0c244ef542b80961cda894c5ef04aa44a42bb54298096509e2c3873780661cdc104472b90ce00d439554258072474a942c0892509508e2c3820880e300cc03851d38bca02248e980aaa84300d484a91b314013c4e026804b1e25507e37c86f127a719ac9e9541d8c462fcaa07c6690b29336ea078b26933f267c66d462b8e3618aaa0dd0e904c5) (ReplayFast.packedGroup 6 0x210c41e91590bfa17fc2a886550b81205e2668591080639541e088171c921fdc2458e2a902f149429183bd17e213dc5f747e18a4a148c2838513181d1f7e0d1804322bd1e3e1e888ac8e9708ec96b44cd8e96376420185290a46372426687df0fce210422e845b01d6187c40b842b1b56178c8848d7f034e10043f0878f155234547288860902f03ac50a47df8aba41cc3f984011b564a6c3ef44cd9bb237243a584030a52148c65784cd086620646e1862308b61fb440388169033157c40c80ef1906142c01f85630ac214a429285270a4613fc2438c51181e317420783ed20a212aa40cc0370a52148c22e87f10e921de440c44cd9bb23724201855f0a52148c266845d0fe21d243bc80371033456495d915b05560ad468a8d7f1a6e046498b48178b2a36ea3efcda11b6d16562938523265113366ec8dc90e96100c2ca80ef190603ac03f84cd22b20aac15c832f1ab513360778c8307da369401b80eb0aba15e429485270ede4ac43e687f31b560f2c6d080491b6e133400a80768e9737642018dbf1cb2370c6e4874b195e2d6c6e486c10af214a429186010aa21f7c6f6845c8fbf14a429380eb01de320c03f83ed1b4a0f2427688190fa11d2e6ec84031b9236fc36085290a4a148c3a58dab085e10043ef87db10361fa4278845d02fe03ac062474b81323764201874b102e320a5adcb6b108d205e0808dbf1b921b048638817034248aa3a5cdd9080636fc6e487f71b6e1b045ad874a96d720742764b5b813237242ae85290a462d6c2128b5916aa134c39186d296b71494293840b1cba2cf41e88b5a902f14a429285230db62dc45ac8d2116d51d2e04c84031bb236fc6e485290a4613b440b87e908ba03ac3a54e5d8aba15e429485271b4a48cc0268d4f079634543e885e524f539666ec84031b7e38146e44e338132030a702c5290a46188c22d8ded8fda206c2764de19bda37826e7cdcf0a52148c311845a9bdb149c291868d075a4d2425d4de18a52148c1d687c30fd2116c3118e409bb337646f0857910ce4dd464b4de18f861fa42bc85290a4637b422d80eb21c537662018e330af214a42938e050092015c1d687c10f8e1f343f9881b079636842768dd9090e3782702ce0513c5394612e827a9c67381466b87c10f9a278c29485270092015c1e58de89c0b03ac2bc8ded8a52148c22e8dcfa79e0eb26d0c6350a4a149c23547f78a4a149c31a84ed0fee11aa276c5250a4613b26a9c0990059341629285270c6a341488744ed8d8213b2682d10108d5332e3f988009823024c04c8780880314a429285e3080120562948527253911ce02083ef00f5100e72e8d051b9e304470285290a4a178c20087df0ff2100c40a80470a4e148c248848b1ca238cc27784ed09ea11b40bf86c71aa604246d082c50269100e29485250a4e41cc3f984010806155c0068473091638ca608cd051b9e12446084c9b823600b261bc7cd24e1304672e8d051b9e1494291848b1936496c608861f0c4639642c88c37076e303c29485250a4e15042a186ef0de207040e185d1095a16942278c46986f14a429285270a4630d46118c2b213e150c1e881c1095530466828dcf0916326c92d85250a46304461a91f3186d30466828dcf0916326c92d85250a460edc60791f31821326e6828dcf091638cc72e8ded076e10a466594690a52148c22e80eb01de01fc64d54698fce1fc43f9877928d20aac8ac4ded9a0a373c72e80470a52148c6f683c50b2239643118bf397e62fac5f88725211937b66828dcf091638cc72e85250a4e37b43fa846b0c6651aa6f6cd051b9e14a429385230f9e1fa422d86231cb2382c1f48c9b1bda01341e5546b9c66397472885250a4e11b412d94690212354c16282a91b421b6c84b86c7186551a6292852708da11ac12d81090c660a9c6a94d058a52149c2c69469193634146f6804d07961f343e088669a0b51a464d94671a0a01841d281f90a5214942918cd70f821f0c83987f30fd211740778ccb008651ac01680830132100c702546b8a4a149c084811b08da38caa34c03f0a52148c66b87c10f861f343f4845d01d601dc29485270092015c1e58deca8cf08bca0a4d2f8b1a08bc6974167a0d6023c12481670e51519631d8290880f178c2035463806201b2a2fc6c30b0617ea52cc0d514b151764be8bf108aa2faa9bcc1e500ce4de2991c0a126450f8e03083e2a4c7498c2a143e38b620f8a882d1050415515e33e84aea88715942ae85d6a84b19243228708a83f169c114540f93da25f40338ab4a7a3118c9e7c7eb0f8918f631f863d0e114f2635793c8a77b1ab41a951238d6a17d41a84d6d81aa448a6b5cd6d1ad6076a837c13b06421c7c0f783990f6e1d6c69e47658f6e1eec3ff882909421d9496e906f10a11d7618e875c81ef07ac07b53b78ce612dc34d53b58a1a15029c9c3d120fa4e160e8844ea4af07ac03380f7a4ae03da3aec067248a1d7486644a1827612dc25050dd8e3643729adc3d1246543760f684590a7d26ae19090cc8cd3010403e44a5915a129402b86690a1300fc03e44a58cd203743088781115a14c40f88107197612942988611270a1c849ad44a58e0616b44d5903f21ba076c252850893571c842ae85d70c6119a606e88ad074a18443c085310e4214540f883d107a618c42e783ed04ea176c0838cbb0166)) (q (ReplayFast.packedGroup 6 0x466c67c441b88860f3c05485290a4e148c62489271252106c25d8475077e16541eb86af0922136225dc41b0a52148c49489270a4e312422183cf015211d41df859507b20f5c357849109ba027c210c1750059106e5f985270a4614a46248443079e02a420183fb07e616941ec85230a52249c49486af0a4e31240d8920708ea125c6f58ba509c6140453c8c5b08361acc27093ff177205e401687ad02660a0c5c5441b8a52148c2808c5b124e24a43578527189237ac53c84ff09c6481c5d281b12102134420d84210ada12ec00b813317160a941a989f5177112ee29485231252249c016812b1716195462c441b8a4614a449389290d5e149c6248deb14f211d40d88015004a106c2bb84bb0c9e04d4140829b0f5a2ee25f9c5290a46149c6248443079e02a45f98475092e13fc6124bf38a52148c49489270a4e31241f580410b2b11d45e5923d09561bdc33e81c920a215dc20d84e0888714a42918bfd079e110c23a8594902f18442d044438a4e148c60383cf0c52205c37f86f90886497c2564817902e0f3c0e887810816243e2918bf0902f18a41ed83a5079e02a429184ad0dee19e42228781082e243c2bb4445839611142704629895612a40e886ff089d0f3e2918525079e24dc2948c510a4e317449c86290152205c1de93c3270a12aa40bc3cf0a4a148c60743cf8a4e149440b86291032142c1e784969033149c2928c2a902f14a4292881717e6308c40b8bf30c5212a4292881897e718a425681c121a5205e31486ef210e070425585410a4a142c40b881987a22fba40bc5290a4a308a314c5250a4e205c6238629191e318a314c8170a4e14946238be10802100c37481b119061c9462f918314f60d9c40c86c10c51206662388171032320c39280a917e6100464b85d31c91325e29385250a1630aa641c5250a4e4e5c6154c47903202a440b8bf3188e0f4429485251906315c647c7232769320e2948819080602a4200881717e6311c1e885251416460c53b8bdd0dd206dc0d8836718464e5c3928c5518a60c845d98c738c521eec3609214988f311c2a185490906174c1f84c478a5214940e081c3095e1bbc37f939718e52fce5fd90870de214a42928bf3188e44dc1eb81d118e7113c6114c478ace159429485250a4e311c24083d3004a108c2244bfb8a52149429381c1038644dc62383d30c32113a5f9c56721a6070489b93469033205c0548bf31032142c2a085430dde1bc40e083a90a5214942938c0517f6243423b84af0f020f6c4044bf3838628562a1881d8a1620662928bee902f14942918c0f0a46149449b852918a2149c62e83a901520ef49e18815889e074461a945720fa1bfc33c8449101310342bb480783a212c2402c44908961be4904480189b2136c37c920e8d6705ec8d446af8d5e1acc2bb47f18c221e023f6c58b0d8a0aeca1c47e781ba113a2cac5270a46301a2bcc7791721133637f8443096112ee2d186790aed116e13385da8803100c20087e70c4614a429385230fda133424885790fee388c346845b0b2a12ea266c5270a4636ec6db868d099a12ea3f6c4030802188c29485230fe2100c20087e71b761fb42018e0508011fb62418e388fcf15f46e747e181ca00b22fcc5290a4e31322cac7eb100915e671c8e270b2a13366658da088c31fac3e844019c82100c29385230d1a12ec20088010fe636842458e2e88033724201857d1bc10ef629485250a4e148c62e83d118a102a62668403102e1f842bc80a9077a124431184010bf21f9c02285290a4637f404c87ed0eee1fbc86b84608fdb44346c981a120c9100629485230802116c3edc7e90fb517e631185290a461b0422d87e90fde210c41e85f90aa208f483447e78c4614a4291842d0852116c3f387ed20e6206c20084ed1bf91f8640b8403099a0ef431185290a461f843f8c45b0fda201c2ca47e18b2202a41de8623191e1f84294852308b628543f383eb0f9a20546ee47e18a52148c214845b1bf21f9c839840089df015c1f5807c877b02a42af85791c82011434685951002202440387cd0ef220ec40a8de9077a00cc11e8e1f0e96171c6a68d750b36411c16f8cfe877b325c0808b5a8153157c2bc83bd1032188c05485250a4613bc3f08bf109fa2fba277ccc902fe39343f885250a461ddc40e84ee8fe300dc3a590cf1aea0aac15a8d4d02320a9416f90b919fd02a640c862319920ef40bf85250a4602a46f488150fae1f4c3bc881b1966320a054c8190c46332401b83bd02fe0fac64b823d01de14a4291845d0fe21d043a49463001202a240cc3bd0af214a42918caf08b61f9c3f787cd107a205440c8de907d6325c720823d0d1a172a40cc5290a46116c3f6881b02fe2fcc40c8c73057606946544cb39bea06946cd4caf995e164450a4caf877a05fc2bc85290a4a148c1dc845b0fc21fb440d8bf3190713bc7264bf38a4a148c40c8cc30d8213c250ac5290a462fca1deca150a4a149c1de83c119061fcc6d08cb917da11d45f74c838a4e148c4009329197d31ce6418c73006608f4a118771106e172c3468cbe99070fac6598cbf0b32205434687cd19a128562bc88190a52148c50a876f0eee1f343f7881508ba37a407580ef192e2dae0208b5b87d641ea50ac579103215e486782ab056a35340238d84903314a4291862308b61fc43f487ef0ef2) (ReplayFast.packedGroup 6 0x274c0b3876b0d861afc35e9159050a18242ce933488ff12ec729858b198a00dc29785310116134c1178cf72292378c26a847f1b8113561fe8065198a07640e38531088a13547098107087a262226ac1d9038e041c21a897c89a7133401b82070eee1cfc222806c899b14bc298804b009a2a0225dccc5099a37fc9b38d27011212ea266ccc5011612ee25d84951b81111e01b872f0e8a111a25dc0370b1a11fe43387cb0e92111e055844581de384a210c43d19ae1f043e6907308de33dc2d38055044e02441338d26880b101466b441b81a208f41188c930bd604346888cc4880718dc31a8d4926aa38a2060c429008a030210dc089080615342a5821b048d100e10381bb0ede15448358246872b160411e8e03238e4c320ddc72d040d06de86e90d1282d06c62d283de815306ec05481b70362134c2a181bf091210820d8c0a9036e123c0d841b7837606dc2948525072a06c42858c22836314a40db852503762f7405486510dc606c4370918b0a82282c53b87250e463154629841b18ad0e560dd8445072a06fc22384030841111e27b81ba872b0e540dd444583760e540dd81bf088a149c0dd84d5036e14a453a847f088e13e453444478152111c2c781b70a5206ec26a8a5d07e20fec02b85630ac215043768a6909be0f3c21c4447837613540db85290a4e13341ca84470382100c53a913714b9100e23a81bb097606dc05486510dc614a40d886e10a4e2f6c6278a0906ce13dc2a085f90e4a0c842018c4a899b06ec05484cd0c7e190427b939d0a85135627e918a899b06ec0db85290a4e111c2668475124913362938529036e06ec22383a9072a06fc357857709ee11d426f8411184112ee39184fb0a81111e1ca81bf088b13dc210c4dd0dda15021edc17908410f3e01e8d52837706dc294852316a906de1ed83cf080206ec0db8523088a102c5f8444583760f6c1e784010a4606dc2239212879f06dc1ed83cf0a4e148c0dd8c2c879f13fc90b41bb836e34841ed87230e4a149c0dd83cf185e2f4461984f70152194437181b10dc2149c8c589ff14d6106e19083670807106c3648bb2879f06ec0db8d210a4e30c20ddc1b708060f6a0dbc3db0a4a11140db84bb080227cc1908bc4836f0f6c29285270a4606dc62e8401181d06de2928527036e3014222852707b61c9429281b718be2f8420d80a90376163c72a85bf15a506ee2938525125624b41ed81bb0de22064869850b17f6202493141b787b602a429281b70dc210045e283cf099a2fba20dc0a90ca21b9c0d886e10c46106a266c5930cda142c5c3918b0872297c052911a879f0f6c2008525121a1bbc9dd81bb0de2133428592630a8610340e183cf0aed13361ed852508022fba222c4450a4a149c630444587b614942008c12882f142c8f541bb87b6105c3918445099a149c2928c6117c2318c05486510dce06c43708a11097613540dd85b50d2a21b43de923b10de2e341b3835b14f61c145dd41bb8a4e149463180a9036206ec3328819171a0edc91d83fb28121eda26ac5270a4a3012266c3db082e111405486410de21bbc26683d1095a070450a4417888a02a432083db0de21bbc29285270a46317420b84cc888b02a432083db0de21bb4222840b09a613740df81c90a86149c2918dc51859134e24980a8888b11242228780899b201c227444789fe2fc21edc0a90926135426985250a460f6c20b84d50152111c3208628888f134c1ed85250a46303c29284d30a460f6c49c893709aa111c6968814888f02a429285230b26163c1f88c0e882f0f4460743db89aa0f6c23a880087b71354269840b082e072c223921d07b5105e20584d509a6133437c8417089d133620584d509a6148c23a84dd0392133422783d117e1135626a84d30a46149c2928c5d015216542058801091210ba2cac4d30a4e148c61644d589a6148c29385250b2a3172269c54109a613dc64b44d38a82421c0e081c322e213dc40e44bb8a4a149c5f08321142111ee0bd86b7069d110e2d2929888370e645de869487b7075c0e885210e120f6c20bc3d1121d0f6e25884d308910f3e30c83db089d02a61e7841b088602a420d83cf08071bbc27b92290382150a200c6f10dde4e4a054c41b079e14a429380a9189a3484618439589ee150a054c41b079e100420186e90a5206dc0d886e10a4e02a45ed84f7191e15048c58c4f14121c9453a832118960d9c6398394815311ec20d83cf0152149c69084f727d215042a19213037e070c20b904d089e245c2bb83d317d911ee20d83cf0de2110e27b8540883712ec20d8443079e149c291847b0f5a0f4426a47ad88f60f3c20d84bb0a46149c31484d58b2a125a23dc4bb0836110c1e780a90a42149c29183a90f5a0fcc23a892f08fa11ec6968449089e106426a81c303ae47ea3d6c3a90836110c1e780a90a4e148c1e883d3125e1abc23d8d2d0aee105c3c081cb09be165627f8c2c8977106c22183cf0152149c29183a3097616541e883d5125e11f423d83bf005a34b420c80e10f0116561d185270a4611d4497847d08f60efc2418d2d100a113c20c87e08977149c291841b088602a420083cf080612ec2ca83e90c520edc61645958746149c29183f907a20f541e9892f0d5e1244023880109ba106421044bb8a52149c1f583ef246637947158da10fea1f3c1e487870b2e))) (q (q (ReplayFast.packedGroup 6 0xaac15a92211a89136e2b3855f0bad03d63dd87e508ae181406791b5019e115c3dd875101ea029421a447d8a5e47420bac17508fa136a253c4a707cd11365e4844c89bb03748b883d128220fcc21493fa835f00fc64d40f984ce4c9440840f381e606bc07c44d5870e04e43aa40d39406034c4fe44d383920d3a266c71302ca13a48f142998cf60bdc17c8299065d132e11982370d35131e11282230aca47c204dc25301364fb225dc31f2199127e160832e893b226c44c802c891316fc11f4315862a4f645034315862a0c844eb447f82b611be0f391f688d30444a32441b8b020812203c6ff269a0bda1cfcbff01590e061398278866f15942ae85d2852f15a42b085d2851715ac2b185d2851307ec9724243a12e412a109ce1b0bb61a72108c38f0e4a184c3844203852e0bc20d5c5910b4a0fa42eb410b8e3204ec9df93b6802306ac01b92d90216106c185838b071a488469a820300222bc415a82ad1b9a44cc6ac401185120a0c107821111920042101c38d071e2b7c1418ae08357042c20d838b195a32049398d351a260ccc93f8d7c82170aac20d8c6d06160e041c6838f040634d41098ae1161206ac65692731a260ccc19b825f1afa0b2c16881a11ab23734519822d0b1618dc0f0820503061dbc3af879b0e6a042c14841ab855606ac8ac8dc683574b641c6821316120e3c57082ab08360e2c3b7877320e642ec1218d13223a09546d48dc70bba161c98a9181080e17f4131835b0d4206aa121c38d0426080c69a841b06160ccc6be82cb1ab208b45444213840634d4155830b05ae356410982cb1af9084e20d828b05120e2c1c783331a26447493982551b52371c65685dd073e161c8ac803723021dbc3bc835b04262b92101c2ab08360c2c1c5838d071e04946408db5006e0e8416082c525920b246ac8d7d0c6615b46e6822d04aa162c1018d130ede1dd4419846908de090c572446f86b60c2432c446985560e34584835b0cb24b344dd441b88360c2c1c5838f15c610861078a8a88370e341c58b068807161c4d38b90836f12e43db88650ffe1d6c19081ef036e1c5c250813b276e31ac3ae92450afa01343b241678bca1802078c0890e5103b6709816701a203c46e084031bc64dc46498e030ee642ec0768ce91bfe43e4727440382ce106c06880ed01e237046748dff1c9e384c82e932082cf059c07680f11b8214ac2988e13080a378c2018c9307de04044c244058a5e14c41f481b0880703b40788dc119d237fc709843d02ce14c42018a651831100e07680f11b8233a46ff8e13087a14ac298840508060edc5fe4403880a03c46e08e13080616440b384590ef633dc2d383b70ba9101670981670a5614c4a27416782ce100e2c38e4e82cf187c07680f11b8233a46ff81670806324c01982070ee642ec8658e4e880703c46e080ed0c3e059c20180d11c2633a46ff853126e20fbc6f1843d156d100e07680f11b8233a46ff84710b8a20d441f87cd0ef2081c701800119264dc46f18851087a384a0b3c41b01e237040768e130c3e33a46ff80451c9e178c2fe8841108e1f3483987ef02ce324c9b883ef0202378c03d843d00aa11bc67b416781e237040768e1319d237fc2978531045e33dc8a48de3087a117c04880eb1a12349a078c0ed0b1a03c464981670c3e219c93587c5045e42ec67b8e4f214617f469385dd1021059e0788c930b1a03b4433926b0f96106c117877919ee048c2d382ab21c2394c15d82b51b2a3524089c04303423612078c58d007603c420d926881e303b40808e130a624a246f180650b1a00ec0768c6f0a5614bc290852d01e237fc9b38d0f1a4e177472789b5076a1f043e287cd2176428c31286211c76044c0b384531322265424d849d0d42203426341678a624a246f1846f1a2233da089c0ed014a14ac2988c7708ae2d52078ce130a624a242108de281db31bc29585210a5a14c4662803702ce324c201841b2512378c0898dc10b1a0ed47098e3b0f961d2423480eb01e203b423f8dff0862022c21e884f015e10146118c25093a127c2f385e902ca14e4417447f998a00dc0898dc10b1a0ed43e5874908d21f1485d93671a4e03ac709852b0a62393c21c90a321da115c612446981564aec0458d2726ce37fa223ccc7092d11163a4924a827b42ec851411382ce324c201841b1c1610d40b38c93198a00dc201841b07de010429892891bc60e74295852d07fa4d9c6938e4f1c2602242c385e5088a4564223861f21462104423906b0e8e092405580af01d6058c4c0807b13060124352872909960a1409e84690226203a223c1671926100c20d859107de14c429685d50aca4c3c2124445811214ac29887770ee61d1c85d80ab214603ac4bf4403998a100c6ff8e4f17221dcc85d93671a4e17942c3852b0a6217f40d68e1308ae1164567440382ce324c2018dc126e2378c2978531088a162c2c08e5301a212241f78e131c5238ec21e849b17f1111666281671926100c6e08037040e1ddc3a3808b26e2378c086848b07de38ec714849b015603ac4c08e128807331401b858d040e1ddc3e483b11c9d059e66284bb1ca6162c23f8dff02ce00dc10387770e8e4d9c693910b1c25059e9b38d270112100c2c584cd006e31bc29785210a6208bc11e8cf72292378c1ce8445088e02ac7278e130e8617948e9879113b2) (ReplayFast.packedGroup 6 0x15842b78569113a1e9c4994023901a1f641c3802b004600a400d886c8fb30e1c3bd84518056008c014801b096e114224ec3a3074a12723bdc50b124112768fa884e870f1f641c388190056008c014801b0a1a21bc24e450d8a1a1dec28c88868ef712e428c88b48a1b146445c4387874a4eec1d383a90956072437b84e102fe14341c3877a8d43244425c8912870f00ac011802900360e1c228c50b09390e1e40a850b03ba0e949dd86ff074e0ea425581d108a2072437b84e1070e0704377892112362454491852502ca1c34350854922da247c44287dd019e4c12286c50d0056008c014801b10f6145c24e487b8a2e21be48e84b9124121b648e84b50939214615d929e909f44d41f9481d8ae615842b7856911d12066285850f115d20561d283a9248e224447e84b911f6142c47c4807a142335a3ecc3a3074e10cc48c47a7897224c428589188ebb48c486a44f58076163498084f48eaf16349c1472d887a440c3ec93148e0b0adc091451b91b6146c38283a3074e14640d084308e0b1cb43ae451b8e5a15cc2b087050a361e9c33783a91fd60e9c7ed87570a2e20547f747a787460ea43ae8519092d146e1d18fd119ae1f2c3bc81230f8a42ec3e087cd07520e947eb802b004600a42b4801b0eba1e9c7fa82b9056a3e2c7b09311092e146c786849d09c6143c491878726f624723d3c5730ac219bc1d38fdb07463f4435d90ff1fe51d76015801b02691c1639688cb0e0a22a41b188d28e0b1cb440380230746006c1d387a70e0a401466b87cb0ef2048c15d82b1203a1d747b547a7900e008c1d1801b0752404c66b87cb0ef2048c15d82b120663dd43aec87b226a124c3ae47058e5a1c143d3851911e91e9e15b82bb0562146427185730056008c014801b074a0ea424e851b0926143c4918f7b123a0a949bd924712311c1638287a7102b130c47247a7900e008c1d1801b202a335c3e5877902460ac47bc887b226a1d7692e88da8e5b4ab41d183a7200a0e948009009087a237c39687a70eba09ea10dc0370435203e0198587134e081a406c3a3074e10ca404c22f1e35201e54188d690030ae484e47ed83ce1a623f0c2b521611f76303860511e61cb448a47ad8b3e501a3abc5050ead1e9e1d283a727f514f60f6922d0a791d761d283a70e511d563aa875d11791d4e38a80cf08ae18142df87528f2312d48db477b87460e9c4c647658ae615841d183a90e8a125a3aec94309ce24fa3abc3a707524c9a3aac75509d213ac49c4755916a13944594745826219ba397c75101e50a5e1d183a5052e0fc2396c61d074a0e9c07384508e531844224470582e2486a370c6e1158d1ba67dd82b71fd11b9e9e7845e8dc74e6451246e1944e4e6456646d7852a0cba209c4ff08251b2625c8139061e491235fc3690f4d1af615c82b71fe91a96167832e8d2b269454c8a8d14462a7454f84b9273119b636e82428ccb4f7c5a646418aba4b0a31fd31b1399037e1c780df013e076a314c0a1086518960d0937e8c430e941eb93b30aed18262c4857f1f9918062cd92008bf71c8c8be45f986664be412445e9896e04ec9cd84a08bcf12cc191813b0eae12822cec6112801165606e87f08a9b17341f8453984723a6a290c4a30ba63f0a27dc1ed274d13e6547896700ce270226fc681274510861e887e686db166c8c44233809608ca121c243229108ce11992a6842b02842fa825682ab05543db41d7a2d203ca0e2c61107ba113a057c23d2711029e0578d8d014e32f40d0836c814f0e3c27d8d23011200dc71f84df038a1ddc3a380a701d60e2c10a80af1b1a10842c38773217609f430f84f90bf5071671f82150616074c0eb81c5039a0e345c8822d064e35aa27dce3f006e161c21084df015e363410a838b071e4ad46fb837901161aec8ea44df815e363410a838b25e910861c5838f0bca178c69192b51bed0db610a838b015e0ddc6c640af815e0044248838b042a0e349108d4506da391415983550dfa1bd40e281cd1c6e1b5c3628b7d170a0ccc1ac8d23149649cc0d4436d815e125400842158616074c0eb81c5039a0aac1b68d45252238842108e37042a363416082c91ad6391411687ed0b16217c3bc8204884302bc248801086db08546c682ab015e00441c5838f06da348c95a825524e638fc6fb85dd197a161c01b91811af21b0c71b848f1c890db610a8d8d06160e2c1c6838f06662b8c2108b06842b074c0eb81c5039a0b2c6b5838d10e102be71f838b071a137c72280af1a8a190c95682a2815f08540578d230b0a00ec290820b0eea1ebc27d817f0342068c6c68e3706660db227dc0af1a46161401d852104161dcc85d84df1c8a059c35d85391b1a0ccc27d453987164bca290c4df1c8a074c0eb81c5039a0ab48998d6a842b02bc69185e50b0a0e6c1858cbd00720224290817f24fa1d0c3a3906b0eee49dc8318215041514860578d23197a13f46c68089007217942c2839b06161484835927720c608548ec9158842b0a1c142876b042a1ca2290c38b0ede2104105936302cd13f693c82b120d61dbc8ac44f98d760de2057c0af007249cc65e40af89f236341c7838b256a37dc26f8e450b0a49cc65e808b0bc60ac48ac91810eee1d1c057836109f712341498e2089f30e3c1c592b51bee137c72292fb1c6e123471084c30fb9137e1c5838d253e)) (q (ReplayFast.packedGroup 6 0x238a2cac33107ee058c098837887ef058c1aa801904c2145425288d111ce237430580d5037a083c46680cb1732138c46a88d9017645aa12fc42907d211220b1c8d902c6097c8c98260871303743c04163914e058c12f8389227a1f721c4c8830b2a23441fb81650a4a077c1c481fd03f21cd446684df11c204ec44547358272222a2cac16304be16544714389803203341c487350f66473c38c88ec8b2b1c8c8e143f787ee0d6446843f783fa07ec12f913f101a23fa1c2c0a91a7d098e271833c837b459c875826482c7058c0fe81fb04be44fc40a416391ce229c0f181fd03f6097c89f88cf02c6098c0fc8261037a3bdc19c88a7003223448b387bb0f661ec48748d6d11ba03743ee859507fa0e14471904911b10e16273885a837b234445f9167037a1eea131c1fd03f6097c89f801904ba07e446888e7117e09dc13c880d0e3e3bc43b183f7041e1ecc73b88cd21d2137c1318385115a237240ec25d26d920660548d86899b1c948bc42618032097413b425f84c2097c00c825d114e09dc00c825d27c609e2130c25f099a006412e85750ac615c42b588d111e222fc45388cf11ce1c4c1ad91670f6643a43ee827704c235b446e88ad10320f449ee4819870a32ec46c4385803600842b583e50aea158c2b881f907da2072130d0e9003207f401081f90ad607ec10788cd09be09841fb8263046239dc46e8f3325da22b2130c1fd03f2006410788cd09be238447385230aea158c2b8856b04c20e1433988ee8ec70e5c8b381e71141097e266817f115623c412f88d1119e239c483816309d61eec3b18ca084bf23c4266801904ba234446789070f761d8c3ee827722ba138c8a041bd80320e240fe81f9041e097c46684df11c2222c29381bc8fbb006412e82788f471c949cb44cd91e207f40fd834b02de133445346cd8a92147a266c4cd06ce2342286c63b0f160a4a266c0190a1a133410788be8a1b1e8c46644cd83f207f477b81fb1de20d2c0b7834d0d3e127419888d1117e238c453830509d20784266850d0d9a00dc15a858b220a49da3d1c1fd03f207ec1a6834b0dee4e523cfc13b0e220c8c3399387248a1b149e643f783f207ec1178ef0819707f40fc84df0aea158c2b8856b28a1006645f87dd11ce1e7c1fb88c5003223440fc81fb0c2609cc065871f0f461ff62ba85630ae215ac44647e3a8963af23cfc8c50f3e00621fbc8c500320fdc3cfc27511050fde46287dd0f3e0fdc4734507a77a0dda1fbc45511b90a2639086308033006446c40f7819e03da013c3b707e1006613f8027051223ac46283f70fba1e7c00c88dd11a2229c47888e708a613ac8b14019918a036c05d81f10a0e041c00c843887ef0d543f1850728b10c9e78482311f950a26013849d118a036c14486f90de2057c28283270db210e405d8376864f009c28288c501b60a240af849d0df21bc436c8377017607c40838019804200641fb4027918a213c05d87e3014a009c2b8879f084a0c9c21784e30a2e2062193c0bb0fc6040406d828903fa158c0fc856b03f60edc2ea8cdf286e37cc0af8377064e1ff49de484f918a009c2b8879f084a10cc1db88d4903b514ca0947dd918a23643ee80db05121bc48bc481991a2206445b8945099a24ea40cc71d103222ec49e816523c5206645384cd11c51f8e1aa87e3102b2344406c8a706b2233a3fec1fd03f207ec0e481cb25091f7646288d90fba09fa3f1c1fd03f60d2c1a681cb0df20a223eec1f903f6184c3928273038645da3eccebb045e39823d1c31d24ad1e7e073861d05111dee271916a8ecb0df424ec17b09391d7e20592108c2f185c13944518b7e11423aac1e309d6516a365c71701611a8610e8553051d1a5e1a7834b0be6353a228c1ef08a618142284573a76e1ff42504283896a0a0a2b7c26704f115a60d18099234d158660d8a6109d2303a28dc59b0b0231c203dc04100f5143638986cb072512ce0f181e103be25e224ec1fd03f61adc1a944518e3a1f8a1d1c71f07450e0e1c1816525f9060e39a875f03050ea6388853a874f19d41848696874b079ca0b43a3984e49821b9c717113d0b6e8a9945a857b07a48aa4297a47e422c7034283827634f2015c31f2731008e2df93b68037146c01583a300360e941d383a900460a5c92393bb09561bbc37b81c10a8e136424b8283026a0aac33582cf0eaa225494f8f9a8507008c0988765052e0e941d49247004615cc01583a3054a125c1b9865105fa0e941d4829709564eec09b8671248e114447e8b0312020a0c15e82da88a311441d283a9052e12ac09b92470972224444788930506381c15ec7a30f3e0af41ab88d288a30e941d482970956070401193bb0dde151c40e438785fe4f6a14bc023070e0a5c498845100460e1c14b88d30ade15a42b08573113a00ac1d1801b074e0ea44588497026a24cc33582cf05a20b24190893506ce3e0c7c28f511f1a13d47c442978a1a127425b82971225127644b8297893a0a5a228d12d0ec90e1e25985730ac215bc2b4889d097224ca011c45100460e1c259850d914612dc4a044b3896612d445244518ef6008c228838680530d9c26640238fb2143c35083a3074a0fcc28680230052431a286c7d902fe144c28647d9874a0ea425581c127761bbc01180290746421c350914f07e51a8635088968f4f145c06343878ae6) (q (ReplayFast.packedGroup 6 0x3394669430d8de60c34261c1cf03b207540e388f71ad50c3626d84c30de61c040ea82f7061a14ac2978ab88987136c67988f51bbe1bcc38081d505ee08b44748e470572162c96084c31b7923f637981d903aa071c0e78d6b11d3125482288e79b7a351c2c682ad258121762c7885c8de71bcc19748df807e04d246ac8e71b460ac46aa48c78176468a42ec4e30abe231a26dc85d09c62a9426d88c78b22111a42ec20d0766163c55246f38de60b3c16588de8de70b2c42e84e311aa1bec29581cf0a5a0b3c09882c1133a0d3c52988c711d2391c6de8d4723fe1bca474c52b0a5e294425a8a7f06b22f8a463c13109c6235406483b711d1217627188d51b1e0b3c1608da31a66162c379885d0f920eb44638d8091bf138c46f8b7a91f70edc2eb450d8666143247cc52f0a5a14c400e801f26d2109247bc52b0a5e27c247ac52f0a6206c241cc08300590ffe1ff8c128b3f03442c0851b107a20e43e490bb19ae36046e586c72106059c2cf48f389ca28a2478ccdd045e31fa477c49b0f0d15e62bc87d691db14ac29789c691d7138c22386331c8e23946de48e98a5614b42b08c0909ce139453348e7856a0aec69946f38b160ad4a1d459f9b5a4d9c68b44c38de61bec27186d3019214ac29783b70986122c7188e430936167c46344c38b0e03241db86f30df6138c369852b0a5e130c723848b118e38d424d859f8b3e1394603459f8a5e14b460244c381920edc1ce852d0d82231c679859f0916389431a8c1509864d9c69285e51f81231e06483b70a5614bc4638c6511ce285a463c0c9076e14ac46384b513f5101606484e3080a10ba469c8d314cd239e25a8c0c91cb1624820465783ce195a0dec0d50c1606f2471cd43093634ea470cccd056a328a0b4c169241a35b246fc6c10d8a367246ec23900dd235637d86f31441158e71a82b51a850c5618a8bd713ca0c6c5c044f3891a130e6fd84c31c4903262958b4d09e614b406444f38a5a13cc46a852b169913ce35d84e30a5a14c446e88df11c212346de8e25007616341da87c7103613cc2618dfb26ce107472185631a492386271935091bf1bec37984950da52376295852f193d236e6de8d471c4a13d46fd48d991ae30fc61a84e914dd235e46b8a7309ca29b246bc4e709d630ea46acb4b09ca2d4a469ca4d14a923461ad87be919f005485948cd807a47e2465c5db1c3523260ce8080918f0edc60d48578c6e160c36185e50cbe215c835879b0bf123162c68d88917f162436090ad221d22f621592bc9177380c3b7879d1c02436232bc13b0cad22e625b91ae8ceb13a433a48b7827204ec2e548b5819622fa02fc05f1b6522ce41687bd13551ed6072802c8f43145c36d450188ea48a428090888ceb059487b87b524e919062ed86dd07c5158e2c387cb0f8a1de485d812302ce0aac35d864086131c642b183090cea1e82458c09527d51ace92d90db0d651f5627b8547038248a22e5c7d50f5917262e5854b0b9106be2d493528037006c0d743cf80360f3a357c01b0d5d0f6e00d83da915f006c877416b803605aa455c01b23551e4e00d87929153006c9ea48a5803634b2451c01b1bad228600d8e5a9137006c92c47fd80364312094c01b02511f7600d8c1c8c37006c30d4791803647ea353c01b13b515de00d90348ad7006c353449d8036413a1c3c01b20a100b600d802c86e3006c2bb436f82761c7c3c842ff8076048c8d9910e8197006412e82770ad6032c18288d085bb102c1c440cb81960bfc1b7856b02c60d5400c825d04f2234416e88a1114e057c0f083910f6e1ecc3d290e924a635b447088dd084223521b7c16306aa0dbc1b8849d114e23c447188d103c2241c274816525550bfe2b580cb02c60d5400c825d118e0bfc13c827711a20b7445381e107221edc3d987a521d20e1c6b688e111ba22b41e888d48ad707e40fe88cd09be23843fe88ed096e19cc09d816306aa2344406823d0e69032e3ee856b0032083c0b1835503fa07e43fe8261119a226c46880cb05e223b409b941100ca1cd2450c16305ba0df244ec231205915ae0fc81fd0032083c46684df11c209742b5888b11364f5c4768671096e09dc0b188ed06aa07e40808cdf0b6a2034468489b83f207f400c820f119a137c470888b0276058c1aa825d05f609e413b88d111da032c0f387350ce608dc99b40cba3ea032a44cc15f0511225e0f3937c912b468c03e489389be0cb23a5cebb04623b4a228c31f08a11cb62c2872c8aeb16043a5429f8aea0a7a253c5ad094d071607281c48183026406042118a560842101c1410405224627f93c8815302a46d8488f81523222446c0a91c29221e0548e10910b02a46b248838152347243dc0a9196d21be0548e1890db02a46f848638152382242dc0a91c39213e0548dd4904702a470640e38036097400c80e2902b0c0c47b480d86424cf23b1c36910451cde11e93c48e6b0c849b746df8b0e419a14fc67b053d19de11e87368b2b077481d4571860e218a2b1c7190dbd0fde18d932c85bb0b7485788e685bb058c1aa82dd07ee459c46843f7803207f40fc84df119a083c2ba85630ae215ac3d990e91ada2374308842127b90b761fb816306aa006447088cd041e04fc33b88d122ce0c1416e87b687ef0fdc0b183550b2a23440f791670f7620a429988f1119e032c1d4849d09ca) (ReplayFast.packedGroup 6 0x38d415d8d8a83ab01bc24380ec838f08d40ec81d5038e073c4768d6a84970a04125830d06010c5e0099218862301bc24880ec861b01bc07681a50926121c140823505560ad42b18d7b1c8e12446e8858d00760c34470937f003e16246f7930112110c3603780ed092612446e8858d034a14ac296830d0a3e1aec72f83b10f8a42ec87f816718150c3603780ed034a145c6f9430180de03b4249823506020ad46bd4301821a01bc07684930502238403780ed0086069415586fb039e37cc1bb8353012e1e9a125c0c911a908d611a831706220c644f5423581920ae4089c06f01da1244a0a8dd0819301bc24980ec80df0754295852f0e021bcc037811301920ecc10682f7046a092c180831706362eac5d684b511f9092e06486f303aa01bc1d980d103b214ac29781c7039e35ac118928e846b032424a806f076603443798235289a357211ac6f30e02075403780c90766083417b849501a208d447e869316060b442cf40c98192138c295852f075a092c1868497076e27c415c8e46861b01bc1d6824b055a0aac08686f326aa046c81b86251945092e1d686f309c60c346bd8497056a092a1d6c6f300de03446f384e3075a0c346bd8d5d088e18cc47243ad8de601bc0688de7160604c42c0847109c60754295852f07fe111c47585670c6633d44f883ad231217ac8a58228875b01bc0688581107a20ec3e48833075a463c6e843ff819214ac29683b707fd0c3606483b70de6130a089c30d0de61c040ea806f02260ecc10682f701a21604238810d092a12348228ca71aba35a4698839b075a13d431d87c11216358a186c6f30e02075403781130766083417b80d1046211c424a904511ce1a4c1868b03055a34e401d91da861b044c295852d0cd62872089c4050226138c297852d09b60ae4156830d1aa9136e03780d1080a08ec08985810a5614b49608dd10d1e2c0c09889a11436139c50f4405822601bc06885810de635746bd83ad0f8e20cc2028d31056a18dc6f3865c880b138c9b9430da686125a125d3551a61044e06483b700de1bcc0688de713f101be37980c903aa14bc3808531061a0edc26d84f302264524944858905ee01241258405091a1ce4037803b19ae1f043cd877b191a31e43828c748f1b0b5c234477b84724a9c47e406f9b7a2834642822d02a600cc03747398e761d043cd87cb19ae283469c8db90e0b0b5c1568468880b044c2c484e301920c341db849711f21012125c4e30a5e14b447b411389e6136c064830d076e1bcc27181d50a5e1c042968ddf1b4e044c024824b2686125c82282f70076335c02a87cb190e1d04954424b89e6032418683b71b4e136c37981d50e020bd439c411389e6136c3828113055a34ea089c705055613cc064830d076e369c3bd84db10ba1bcc27181d50a5e1c0429681fd2686125c82284c50c860bdc1988cd7056e169c3e087cb1b060dc48358779067e177468c824b190e044c11c909b1969092e2d3803f044e00b412e808304951c1627980c9061a0edc6d3877b09b6217437984e303aa14bc380852d0e0a34ec0fe9343092e4114262864305ee0cc466b909d0b4e1f0411c837120d6089c6438e0f0bba097401f8d191072092a382c4f301920c341db8da709b61bcc0ea870105020bd4382477b89e6136c064830d076e1bcc0ea8701003e04642c482f51b4e1ce669d82ad0e0b4274116823919c6444c64345898a5e14c447444f389e6032418683b7271513ce2798cc70ada343c064877b061913ce26d80c9061a0edc42e86f309c60754380852d0a62125c2c4873919e636f40fc85a719ae1f043e590730ef213cc3828371084a190c00e8c948e0b07e40648415253e505415682391a8e324408c8055007e00b2279cdbd09c6125c46d8dfb09e6131494b8d25067e1c146c7473990ba0c3427180c9076e125c26d85890de61ce40fc85a703aa1c043c682f50c860dc408c83c707e607e406483b709c6015401f802d082a10ba3c6c30d09c603241db849709b6162439c904522261e346dc8d43191a0ab411c909c8f1b1e3469c8c851212054c026823900664b3c3fd478d8076335c3e087cb0fe61d044848c7902a6013446e473981920edc37981d50e020bdc6778ce1208a335c6008cd48b13138c06483b7092e0f1c37981d50e02083417b90450e721e1c2c488ef11c636e416b822d0f5a1dfc3e483ad0b0a38c22c4c4e301920edc24b86f30e02075410682f7208a36f46a382d70f1a0eb43e0879d0b111e3606483b70f1a36f239cc4e3092e1f343e087391b7a0eb43c6c5851c851ce63e687c10fa61fe4379870103aa083417b9045078e1ce44718d391a860eb41d7854f20ad1ce63eb873905ae162611687ac89b71bcc0ec81d5038e073c6b588f50f1a34c447f8cd90b12136c6b445898de623fc66c88f501920c341db8d5d09c612346638d7b0ada16241d687c10f9a359c2dc8d631a1e10e247fc6f30f1a075438082f511ea0f1c064830d076e444c1f9478d91ea0f1c37980c9061a0edc0e781d903aa071c6b5885d09c614bc380852d03fa4d0c08c84971ad24114321849b05ee169c1b886f3039e07640ea81c71ad603241db852b0a5e14b41f98d6700aa00fc29a802d18ba10543c648f7a686411424b48f58de60c3406483b71aba38b46af85312512519c63e48e98b4a0f9a26dc49b11de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c3ed80908d070e1c24e8682934307bc34c499d897229f2230c5b9087a118235bc37f06fa0afc35b4995a61e127448e4991809608bc9fb498d80ae14224c4c1150059260e3a087cb19ad26061c081ab0fad14be1c683710cfe14bc9eb401b80ae006a4bfc5cf0b9a07ec317862d1c1e0b9c00e83ff04a51f7621e93150fb6117a1a3d44113d1094611c8eb2813707ec1a3832f01360a541ff86f70cfe0d3c12887dc92f3510c98c4929813a00b21a3c09b071a0d1c1a2892885d3137c1f18e1a84ab27c492683e309bd026e1c68255013617cc1744975844a088c2ad905a8d07168c3414967843e00b24a2c7210da91efe67e87bf13ba27923dfc7bf19e1250e3388a7c92830b2c3be493f867e0a8c2b68ce6927b17dc1b8493186fe24c41be493b83e20df249cc09d04b124de23c84aa8d6b1c5434d46b186a61ac435a466f8b1e16ac33748b1808622c233ec0d702510ffe1c583b307fe19f20e9c70303a612ba49ac12b005924be37b892e9217242c04d49339f2a1a3c8084931857e0d4a1a3c5f3068d24be2fb867e8d6f1adc9ac4763896a1d8a496c63d018d24ae0b981db023a0d4a494c1db05d30ba41d94347868e0952493c35306f924962078780853b0a7444d492380b2088a490c67f0765247e37b834305e908a605b8228923b0bdc17c82bf065d1b8e55c8aab15821b8c55d491b85ca1c9c0fa81da92334a049bf491789d64dea48ac1f7065a0b940ed4913822a13d233ec6b106e111f623e867d06e1244622a8bce92132e5c4848be68d6b1ad41b847bf8f7e0c3c5c9467f8cfe19ec1b84555808a15522f8c5f10765243e1278370921b0ad4761490b868a076a35cc64b0d71242618789e8920324044848ffd0d223fc2484c68f0d263fd2480cf931f1e1a347c54697812e1a5c1294095812a02fa47fc1630e421e4c36a48fd812a4ee247cc681029218f43fe48f782e6076a114c22902d612740ed48f5833e06540ed46b3812e17d488e86b308491186230845e8297052c0ed48f185320cb2476c57f240123ae2bf933f220521ce025859b10e5239e31e80c291cb05ac0ed48e3823200b2470c10301f6076a46ec051273d236e2c085871dd9235e88c92ba91ab15ac36948cd8d5e0c123d3c7a712cd231604f81da90bb2f7c1838ba6907b1b1c36290308f4f2ce422a8b3e8f230e1c25546fd816a00b20c5c5e303151686826842481e34aec0788742870312441c044d78a5e0a921c0c85d020a20f41c084c30dea1bf41c583ef1c16125436984d724ba336c37e86f50da6367c6c88d990d822d1226bd28b06f10e062c883ef09ae217441e81cd0202168402a80511c16010421a87a70701135e0e6885d020220f400e8e0b086a1e442b184d706091e462d187908b4318b42d043058be2109211fc305041e08fa459d40b12e921761f7807e907b01041f7807c90773af41168ece90733b440ea8fc4903b13ac2728a5e8ff705dc3eec17300591f5e2c883ef102e01043d647d38a8615040e092648f7f0c1c1908ba28f0722cc97f423f847e1e0c86647ad8fce44a23d3c10526ca01f4261817b22391536591843287af0f5c2a647918b220fbc2eb478d81c609ca157c26704290176157878c80b3017402c81da8c2b072c878903f0c2a113a3bdc05300e601442384739831a076a384c03f0cb91c1646b8cec8e0312e438b9391211e1b2237dc1db0de705ac32e406f8b0e081202fc06f00bd1aa603788cc835f01bc0d7465d80de421206fc06f01bd026e037809a8c8701bc6a5463d80de4fd22f5c06f284916ae037863c8b3f01bc892458980de35da2b1c06f222914c603790a88a5f01bc8e5452d80de48e2295c06f0fb9047e037811e89eb01bc3c844f380de16aa26dc06f2399130e03790c288e301bc7de444780de1aa2202c06f22550ffe03790b6822b01bc08a411780de045a1d9c06f0e11076e03781da875f01bca1292a0875b00f4695431980de063484241d9801a0014055406f80de0762188c62321450c36321935c849730a44c784551879076618881d8846b1a3424d8c30842f4a0c3b441d991da36f20ead159006e4a0a0e7c6351189071e57987bf15fd044e0f48673135104363b8883725b903b62af85d280df01bc94f40d1a2760be2037c8ed00dd0326117820680df092c6a38119022601bc07681a5019232440e382ab062e4dfc2488cc11b7a043499c946719e5032606881d50192044c12582ab00de03b40d2803f026a361424881091aaa350c69c86350b162e0a068c1d50192044c12582ab00de03b429881a5007e36142488d551a86351c69c88e3093600ec94493771ae603442cb82310d1a476a089c0c9042e0c64723824b1aaa07640e3806f01da14c42488dd10076044c0e78c9d251237bc1d787c10f9a23bc1868d06839f085c18c824b1aaa071c15586fb039e08bc11a8d068633092c6aa82ab00de03b40868ccd0086068c6c24301847a505210bc2bb1b1e0aec180824b1a6607640e382ab00de03b42988217007e4a246c28d83034612446558d81006e0ebc3e087cd11de3374186c0552671085e15d806f01da085c2488d80842f0aec63f8ba10f821e742c5824b1a66071c18682d505be3374478804b042e207496a430d838e0aac1924301849634cc08c82ab00de03b40868cab03464dfa11ac2df20ea31a491041d983aa) (ReplayFast.packedGroup 6 0x36671e829b0b6a18b406c823f934a2a74546871906420e4c3db87b310ca43a411f8a8e8a6f08342ed8d6d115a2a4a11fca9d151a0c8438c93b7152a09d454291f508422a6454984b91ada1b2c106823e899b10cc5484309952a08fe34e8a8881b30a6c2da8e3d116a09d406c823f130216442eb8aa50b462cdc49b84cd061227ec17b44cd8c5e45e2184ca690a6e0c2211fc937047e0a6c06c8e3d23ea29a426684a3154913368fa8a69269508fe266829b01b2510c71e82750202467c5358433047e1a7422188ad261e13fc212423f853603648fa82750b6a019411f452f89c609d48cf80651c7a24dc13a91f514d228847828b09041e2b92266c0d9166d129e3398b4881b303641db829b01b226042e685cf0c5e18b41558e3d116a09d430f893713ba14bc10985dd144e3f1474783af8066080e2c389a70415036614d8e3d0406129c36485cd116a18b413a862f0b9e14bc2ee89371342465c06c867904ea22d426689fb0a5e15b42ee838d05aa0aac30f867d06fa0a5448f8a7b02062384485817b075e26a449d8f231ea63e5c2c392f1214526a694f8f9e9343187c7398839127716142fe916f108d1b2614d85cd116a18b471e82750c5e173c253852f071a16d43648447101b19c43408a2710191b26253838d04060a6c2e68e3d04ea1b2434e93a5127627e2364c4a7071a080c14d85cd0c5e38f413a8a27134227e40fa86c8934324dc2da916d1ce62d4c5948b51169a287c36089a0894f27cc14d862f116a129c33cc79327a5129e4f9829b040638f453a83f307b218b421089370b9a173c31788b5135219f41be83ff0dee129c33c82c514f602e41eb88e094f7265c2a6835294eb24dc13a907514e7289c9a549f384ea27724d4cc7b061520e687e8e8884070a6c1558e3d116a09d40758101233e01cc03a89371352080c34e802d144e020c41c49a9853604048fa83ed00ea01cc03285cd0b9e16d445a827514e629ac21984e3132b26540a18bcb005a10541b84995944e2884089429b93520a6c54744cda74a19f41be429b93520a6c71e89f314ea265449b84cd14f329a453bcfc3047a3a3a53ac9f3126e13344d48e3d055629a44b84995916a01044ca49f3966e26a64f989a9144b0edc54849a9935238f45128cde880b09d40fa8725080a27e2512c2750bb60fe24f9c3fb13530a6c1c682ab1c7a22d40758065020a040407e807300ea22641eb81db026e052424e8a27010626a449b8fc31da2085e01b821693532a3454e8735134925d625c8a98926f24dc599831d139d24de18f8323137d248e5768d6d16ad1bd666f8d6f0446248c00989368d9307c45124571964e2c2c50189c087af05ac4d4429b9c7a09d48fa829b07ae1b242b8887114d23f0c747823d151d1b2615583b704ea1db408091f50c3e21c453486f487af0a6c8fa8e3d04ea0f5c2b8897519be2a3a2b8c0eb07f2176c66f8a99151a2a7454491670f6e1d6c43289a50e3e12e49c88571286a1b221ebc2ab00820f5c1e291f510e229a425143d784ea1db4080861f07d621c41eb86f59f863b4478285810ed2166c11891c887af47d44e389e5091612a214dd1f51c7a29d414d83fb10e229a47478fc3164e2a3c5a18b0b138208dc2b8429b853609d43b691f50c3e21c45348a76853709d43b680fd0202041444c91f5116a187c039807510e21bd43d58433042a27cc0ed8a77138e0f5c1c391a3082a0df41a9938f05360dc253bcfc31e0a23b47cc4a7584ea29ce54889dd95d22ca45a88b0d13ba270a534cbbf16852936943820a92e34a7c7cc423f964e2a3c5738b3f047e2c2a3cac239045a39ba333c7951ad914de29b8a4c8cc7199c3314309965e2bac54c8b0f16de083c184453794d214dc5938b4312e22c2a537c30b08091b4e4cf86d2838f2bfc57e8a3109ce071a0c3cb33148a2da438f84e7030d29b628b90f30cc7198c3534a6b8202260421c46d38da60ecc271867102264cdc6768b6e94d30e8c5934a6583262382510cced1442272c09c8b0e94bf1584526cb2719da2cfa525cb45164e28dc0148b3c932b27944ca4a29932e28a421a48cb9196137a514c21506a520364e18b29101a2d42513d1f5138d28965a98a1f169a13ac51c4113938e2cbc5968b33022626fa44bc9c3169204ec4e18897165128866768a208bd3270c5948b4916a2079c2f44a21912e272a50fcb4d17322ca2466c20d0616040c47088a912450a764cb90e7020e0a7449145618ac2207453384e71829089e113801d119928760fa810694373bec1188f8e942f058c0d4803f02d5285633f86d694233a8411e8ff6941b0724051849c94170a541a54a0998220f9a503c38d093a00b40ed812105f119f605d81f121ce50444cb81070b1219f2501c139112d27ce04f89f30059052e261814a93ff083c6b649fb915250424fcc2270026016449bd2df132d13be02084ee8287050c49b49f59dfa08c47ce49f382d605cc1be41bd841e06f2370c6e1155927ae1c581da924f0684493837e8deb1bd4383863093d308dc2cd906d21b12796377932e93bb083c2b849db86fa0dfc14a83528daf0bdc36b82f893b34f4488148ed8076166c11888ec93af12741964873846e21ca493c2c5124d26d64d88ad106422aba4caca19132926a63fd837c89a3109426884388fb7027c1ed84248dcf1b9c887445f887a)) (q (ReplayFast.packedGroup 6 0xe5e4e5839716e1141e8fa832f113206cc297832d065e00e413a833b0a6214dc28383f88a6f09d401c832d065e0cec29888b5020a040407e807300ea386c1968149071a076c1ed868105f6176c27786d7140e340c04f84330e0914c646582951a0612e4559452f865a05241c6832f00720d5445a81f10a3a035c45080fb016622bc1ec83f88a3b07c407e807300ea2392288ca3d06ce2d8a0d9d1f50365035e2889411132e041c2c480d7024e04b40164511816602dc0ca89d711c1132e38c871316ed06ce17d845f219a06cc3db875b13820a0c59d445f944e09d45b78aeb13962d7422f871903ce19cc1cc87b70f661ffc43290e90942132c1e38d6d115a2d520d9c2fb065e06cc1fc82fb065e06cc513850784ea14162ed8407a87a08f440441b3944e00e41aa88b500ca040422f8ced0366138c450840711320cea22fcb6f13962d7438c81e7027646b2203c71f08fd0e7e8fa8b2e872f1c4c23f435386b2291a19dc9d106ce266214ed25d0176265a14dcb4506ce28da11fc36506c6291a0d9d0cd0f6e1d6c4e092411675026e4e289ff137500e60d98039013616d4316823e813700e404d89a481b302ec450409b80722a3454e87190366026c06c80eb03ce0c841cb8e871f1e1ecc874829b286a3bea0d9c03905f62a3454e84070f6643a414d87b710ca1c640d985b5134a0cb419793b7053a2a520d9c039134a0bec54e8187151a079c1c887b321d20a6c04d80d901d63a7c7f894351e19026e01c89a5153a026c0328039151a0c840c38719080e22e450187b3152a2a24874829b0d39026e0328039151a0bec4d281e707221ecc874829b0f52036454e832d065e061c38c8735117204dc0d98a950d02137c36b828105862a2c19d869f0d46251454f40398072026c06c82750c3e24dc74383531f220e7c0d5822f1df6141483a439f9d0e3e0c01a8585221e1f1485d90a32196117a1a9c39f00730404032809b01b209d430f80eb126e3b1c01c919f13023e441a98f830b0a10cc01d82151e424adc85140398202036404d89371d8e09d40758f8f00723e0c277817f0eda141670d8a271f1500e601c857f22061f2c3a480ab2576022c22fcf21042a3e121cfc0d901360c26184823b04723a8a184cf8f047a3a1a0e3c039073d05fe50d823b045a3c3a04dc17f05f609d404d820d0bb622b40e34227a3ea29a20bfc17f0612026c45a8275115a173c2e6820d061641d41738563044e25fc06c861f01d647d42028fe11fae3cc422f8fda880f1c641c9409b81b2026c18491f5285e10161968e1b138d0c2613a85db01360364a1791f504ea176c196832f138e0a7616084de82ff026c06c827502fd06f6022842d11f9026e0de809b0202036413a80eb23ea25e41978a6905560a7204dc62f0c5a03f4080810501b209d407585cf0b9a01cc03a83ed065a0cbc70d809b0556289c14ecf311db23fcc04481d4838f2d0c5938ae716721c646b690eb072506f60e388ad01b209d48fa829d037a386c4f88d2928250a760e3810101b20fc4196832f05aa386c1558a271fe2504c76c876905be1dbc7b0879b08d2122c7f541c7865e071c8fa82750bb603645349412838f0fac15582750bb6036494f8ac8837b2c9c5738b0b167e06f459c417f87f2176ca1b40d981b205fc5438a8d1c7a26940f3831307221edc3d990e905362a740c38815038e0c2214dc2750a6e2a120e3c7190cad061e25c91f5153105fe202829d0c5a16d406c8e3d116a09d449b850502fe101c14d80a5119a02ec0b0837f06ee1444298817b133e19c43408a27038e141c99b818716dd141e59689bf0eb228d214dc275053a38f406c84050a0a05fc2039197116a27ec974862d132e16241bf83770a621ab41768517145105fe2828e3d01b21014974817f01f602ec08b417f853a03642028e3d04ea41d47398505126e18b430f80eb0fb20a6c35d85ff108e1d1c3e480ad02fe0ddc29885a30a0e164447d45078fb239cc1d8883885370364202829b0a0b38f406c829d080a4ba431685b504ea27cc20385a713f207c41bf8377101a14c2203c9370d3a29ca202c29d04ea467c032862f0c5a16d471e893706a629ac202838d0ae21a7428886cf0da2147451386d2880b138c0808981086624dc03285b5116a14bc2e785cd00e601d41f691f513290d4e49b8b2916a2270c4ee871911721a745a4429d81b2101c14e88b505361c8414486f914d90a7620380d91c7a09d46b78cdf053a1c84318860f1d1627e40f88316853b09d471e80d9080e141466f8d6f06fe0de40f8816f0f5627e42028565053a353c53282eb06a50a7613a8cdf0bb627940f88937116a504417a829d0a0e0efc53c450787ea2cda282ccdf0446089437a801d003e15942b381bf03e2095c15284458a0e0dfa203c9371c7a09d40808d6f080e14142b882890dfe4d342228041076e230a2b8c0fd0202041406c88b506fe0de40b7852d028213d48d1930e8a0b101c0808065126e38f413a876d0c12144422283b714d215c2222c721211a0a243a580eb086610e44fa86d10a0a00e42eb8dd3088a1f2a304c0d91c7a04042038d6f020a0dfc1bc816f09864ebc02088948baf1824881440780ca24dc71e82750cf21c844ee86310bae101a33cc0d901fa0414032893704ea0dfc1bc852d13ba175e0a48a27112d0a6e45a867d06fd) (ReplayFast.packedGroup 6 0x8de11b93408cf320c43fe46678dba176a32bc97712222f4a1d1cb4d12d22ca45a384550745183e4ba8a9c8c17067c0ca86a88c130c8c4bd45d781b22cca2d1cb51169a25a45a48b4703da115443b45a1926e27da2c4cf9b0a6a3e521cfc03904c20e7a268c4d1086515c621984250a6313fc21c4347868e14c229bc31f063a283a1a3c347063a0c8c5f3453195622b6419089b28a3b20c44554515930e2422288c12103b5090612085f6872f0e5c52845079f323e947688fc51f66140e3968fac894b058c44d4397949e0e5a23ed1e10311117e1c384ac883f0d645da43a783e2140c0d4439f8d4e24f21cbcbb114ae0d845ec435794922dfc1b38b8886a74eb44e793d916650cee23e83b281ab2c1406a8af286270c4c4e5423f847e4f0459a4313937e27449cc8998853b28dc5a28b3f27322c9a13ac571165d098e02192da8483027c20f42278b9e0dc2107c5a106e106ce3618eb4830f02cc05b802c82e34a7c7e8402b96a22d345948b53005628e204dc33b137d00e604d8a8d00720d544d28227153e06cc04d8227153e2a3413a8a85007214542528a991526061c543835706262a2c866912102e21eca0c3c09b151a089c54f85151532061c4d58a9c830f026c1138a9f0a2a2a6454681e700720d543dd8829153a061c107422781362a3411380388367288c1ac8a8b0d5a0d8c0d98a86844f0d941b38a870262288a107c26328b506ce335894482e30904a0d40d9948a0d9c5bb40d786b22c9206ac3671461026e8fa81b30c5e00e41aa88b501362cbc06a8b35164e26fc0f485b50f2624dc59986d9128a12e438b897281ab026c59781b30c5e18b401c88b501aa28d42758361162e2c9c4df85b50b9e173449b8b3307fe12e44a140d581362c9c0f8809b00720d5445a85a301b20cb4197838d0292147406b829d1651026e0d9862f0b6a00e41aa809b02e224dc107899f044e0d4c2718ced01aa340c32886ad12890d4e1aa86d90db61ab432886991565083e0b881b300720d5404d85b5044e27040f3820f16de1a643289054841f33b42718b3714d60a720b8c09b00720a6c49b809b167e132c01c809b044e05c204dc1b30c5e16d401c8355116a24dc04d87930db22514271865101aa141c335832e81ab33b44e587ed16dd026e0d989370b9a173c317862d007222d426580d5133e15c41cc87b70eb6083c04d83a719da0cb41c6868107fe158c3578a3f06a6294a04dc93701aa00e42b884cb133e0e643db875b041e0cec1cf82750a0e026c298832e841f083c01c40d5836624dc2da8039072e117c06a88c70a2103560d985cd0b9e18bc3168039116a03545b8832d06b61a041ff8b1e8a23132c0f383990f7620a45a884b90d32516c3628b5288bf06cc2658937072e079c1cc87b710ca16d401c8355116a117c5138ced09c6228405d8b51276e2d221cbc39f036624dc2e685cf0c5e18b401c88b504ea272c1cb853707fe271c340809a873f06cc49b862d007209d4456842107da176c22f8a27219a4d2c3db832f0eb604c4107c33b050614420d9c20f164e47d4107803906aa24dc11385890c12267c1078227126e06cc01c8275099615c42eb839919da1edc3d9886521d20e7c1078227126e2cdc8b08a5e8c13083c113893700720d543048589967e16246764609841e089c49b803909962cfc0b8c35519da138c0b845d786760c742b890cd0f7620a44f88b4520c228da0b8cb3701760a7492e9043039a05c229bc35513960e5c676816f09c649744e1420fa3ea06cc01c835504ea24dc29b8b33137e2b9459784b903d2182451a860b166a1624a2d85d710421e3c10790e91ada2caa2ebcb2d137e2cbc0f48b33097209d4572945b0bae209459587ff115a0f1c250460b897209d457280390d7e1d541b0891715e6209458b8b2d0f4a4e94107924f1611182629b89bf165e07a45998717097209d457281b300720d5406c8b35094a2cac304820f1ada1e5c41485890a75182629b81b301b22cd42528b2b04ea2b9401c83550bae162627185888baf26fc596813b165e07a459984b9126e516c089882510421d6c874815d046e35b206cc9bf165e07a45998717097209d4572803906aa22d42d1878f1656083c6b68797105214ec27180d91651083e106820f0d3a2c222d1c9bf165e07a459984b9007222d4596879f00ca19f45944537926e06cc01c83550a0e0354676853709c60e9c2c4c72105121be436c43a7926e43343d990e90f6e21943ad8ced0e3e00e413a833b050614443c7839f84260e7c1d38aef16b227fc58a43a786ce1b141d38a3281ab24dc13a8b6f15d6272c22f871903ce1e3c1cc8b550f66182c06a90e904ca0834107869d161d14de49b81b300720d5445a8ced09c622840808a768a0f24dc13a89c704261e3c04d8b6f15d6272c5878b55041e199c927409ba19a1ecc874839f0972026c4db439f95da2c4c1078922836706cc1cf81b3137e0cb419782fb0a5e28d42c48b2d0d020524283827515ca26fc59980390b2a0d844108b1721d21b5c10685db1ada14da2c4c9170a0d14de4568b2a8a0f226459a439793a20d6c4de41b38a0e089c0d9832f007209d4297889905f614dc1cb4571a7562dc21cbc397065914de19d84cb00ca11fa297c131065d14161ad8b1e872f141470d417183e2019407e81db02e20e5c676847f269d))) (q (q (ReplayFast.packedGroup 6 0x2d447c68625087116be5a884dd228639b22d1c35312da48bc0338e8c82a3271c19e835305160cdc2d18151030b104c332415196de0a2c8a88b710caa3a545a68151076e4cac5b2867d030a29022d1cb6f138e0cf41a983f712d6019c0f2875304f64d6c5aa43f78b6a2a745438a9903d212e42518521278e44ec2d28f051f4a168c1fb88770b95168e54c8f0b08b21f9c4ad454d84723ada267c4591cd91226109848b07f51096251841da2764d2a209c3b709ba145c1ed867d085e02d405c83170fb6104c212440581f6045a1edc3b723b90e9e3118fc48747093c015438f812e09ac9f74383856a3eea1b7ca91282a0edc7cc436989ba4944736405980b2465a1b1c0db00550cf65348353067a2a3a109d097209612a425585af26d5051e10982230bb608940a39456867b128c53b8aa526950c4e7c582bb1f8d0a7608e82a684f3164484f427786262f341b48a548037006c0bec38f00571c8c13b401b80565124987832d02fa1a040a48e1b003612b20bec32f05960cbc015817d067a145c59b417d865e0cb401582fb131a01fc01c8279020a0404a2a930f289201941b18041005a286424e84c3053a04c48f5916d09ee1bbc36b817c853b27c414e436380720dbc09883db06c50dbe9198cb106dd0d969d78708853b04c414e4305887210cc267830486c72fdc5fa89ed17822fb43628bf717820d9c52d431386ca0d8c5334299993e0e8a015c6a5005509067f98ff10c463f820cec89d1e3100ae19782410056386c1964113807a34443c6402b80560cb4089838307de17342e7862f0c5a0a641d680511a22098413b819d072e4aba14cc02b04ee044c1c1862d0c5e173c2e683ef065a00ac1308313210e43940e081c322720a641cb82730a9a323c155837d02b50c4e089824124660e0c2e785cd07de16d4196802b05f644e436583130cf615342d14397852a0ffc37b867f049e4f9430b438382262794196802b0d9d0c4e42588cf04c200fc89c82c1093a038c942411384fe00ae19782cb0055034e24485bf0f0a21a435a409d82760e0a015c32f0262041407e802b00ea01cc0b18115005a02740ed824105560bec19681490e46093408080a1234203f422581050072019406985450225034e07e844b007201940ad849123d6034c64f83971fc100ae0b1807500e6041407e81010072090413c9233005605ac08a802d01460c4c19285ed23460e9c30b841c862704c4015c60b048200e413c9233020a0bec032832d00561b6c24385450a2e425c089c0d30ed900ae07e8105022a0904196807500e6058c01682ab0072040413c810501fa019470d81130056421c8f586ed0de209cc16f8491069a056e645876902e100ae17d840500561a52089c2ab065a386c01c82fb076e105c1f88433087216d404f80df09c60b841a586d9080a0c4c0b881130e3a056c5284831a0220ad47b2480d9852308425b89fc81a7034c5ea8be50e3a31023f6c80d04fd1c8e01c82788c17041407e87088aef0b841a081da88ff17741b8444d823a15da1edc50b087109063f6860b065a13bc02b827904fe097408080fd020a01d48b680190dde090421983db04ce028450343db89de09fc0808057065a09e407e810522da1bc444c82728483015c196860b04f209fc07e810500ea1fb48b686f104ba00641e382fb00ca09041398831112d090602b832d0c1609e413f80fd020a01d43f6916d0dda1bc439183ed04ba006419782e50ade246c1ed938f0482452422680df131109061e882410c41034e64f8bd508fe034a3f6c60b065a13bc02b827904fe097408080fd020a01d400c8895113610cc42982730142447424e87ec90a7097400c86ff10a6281c0a480de91372254305827904fe01d408280fd02020cb4277805711330b9412e8019022a00b406f8431090e19b244ac32f065a0f1c17d8065112a0b0444bc4df0bd12256305827904ba006413f8075020a03f4196805704de0b940ed8115005a027c1c48857a89e1db2429cb61280120c6170811d1252076a269c29509a61b5a40ac039101b466413b4809881a0dc2305c0570072278a0cec8cf24560674305842e833b00f446780c2832706740c981da8cdb19b42ed47fd8dfe24ba3f6c8f700591446016811d823a14422f6c1f905ca1bea151ca8f168616fc5a04121824204744f582a2884717b421145f1940a30bc25b8c408bdb17b42f847d98bca235a0adc15b03d24f323ebc581263d1ece7388ac68f532cec4e084b716851dee3bd821485370a6c59341d383a60cea3d2c38d12411b6659086d88f3f15942ae856d0a991e5e2b2855d0ba91e3ea198ab48ef748cc840436f93822c9c59f836f16751db65a889c316521e0c5a6464f8dfe1be432788a48ed32d444e184b716911d6601386648d8b1c343624755976e2fc236ccb3116e6273436c8b5e81db159c076473593462982396c367175d1c1614a834f0deb1bdc36b46d98e321b12369cacb135e12dc562451d8cfe1472368c951131e12dc4c5463f8c7e2dca367d1390d97233c01f80770a3a127c98146c9803a1dea188c57b06211b1619088b885670acc42b438383c20e0a0b3c58702cd042e190810a8d7f1f5c1c04569885615a2221c3ed08851ab601c82608d4f083453746a383ca05521c1c52507051a7e38a8852838f15fc0e3410b896e042a34cc4b720dd) (ReplayFast.packedGroup 6 0x48609082a48b9748cc82580e68a6f444c82583f0816f14dc5ef8323016d16f6530845514b9168e2f285e31e5d153639088148a5b15ac36a452b89b6168a287c63d241511fe08c864286b72c9c58c835b1689031e06385ca86af29044aa8455147508a61148a9884ef09dc1ab444d8bca298a20ec8b3178d0f660e88a0c8453115454941ffa142440a0decb4d168e11544b441b18ef614c49b2411789d623ca063c0c7063a1822063c94f063e254a05bc53713cd016e02d81b0814f4a1c103405f80be2a3c05b80c70a9a337c053811700be1ea4109848323d5045e01580b7083a029a02fc8b502fa031c05b80a70b7a00ac13f83f90c1e47ac06d81f522da01140de86f103b6017c0ff904b04420524504849c818f031c08b827f0056029c0fa85450c1e47ac05284f70a1e292a08bc0b707f5031e05385bd016f02dc05385d923e6142c59b40b7814e02dc0158591022e09fc9e391eb0c1e460c0634117814e02dc24891f2816f22d405383f300560f1c2d285a1016e183c13f861f0b9e15240e087a312d2270c54880671d123a4c2f4893b1b8a11fa05bc0a7116a0fcc2d2802b02fa0f6430e827f0ba607d48b691eb01b6163c37885eb016e09cc8258061022e02cc11441179162045c27982d2816f22d41ec827f0bd61bb401580db014e07d4076833702fa025c673852b016e065481e852d093a017c226452ba7ce14aa30ec0390e4a43949cb80c4883b16dc13f43d9814e10742ec803907b11076053861d007245b48f586f1034e031c1f98043090e457c3368417083a18a604b8262818f10b4063461d814e09fc1ecc3d90e4a4e5c95e460f81b628721efc3e307bd031e02283e1018e025c20e45eb882e029a2dec02b0b6f1c948cc43d9a3e609fa1c1c3831ead0c4e35e8312877f184401c8c1124150ebe00e847080c70f640314369890e10e20ffc52b088104f6314802c814f04f4053836903fe16842a68a9d15363f0c2de85b7055608143b888371f6641a47e2436983fe029c2a6803903fe168474784f90056029c54c83bf12b507fe053836914d1029e05385d903fe029c01c84f90b423a3a137c3b7169d08064e592511399029e0ff85b5014e169c100813d014e16240ff82ab0c3e16847478fc51e5200cc0a3c587041617944d340a7814e07fc3078a9d1532269454a8699151902c6919802a814f07fc2da813d055602c42d38147042609bc05382018b421482053c8b5014e187c31785cf0bd616841b88e8f1f8a17741d740b183fe16d409e82ab0c1e1a7454e8a99134a2a2438b92cd016222243808fc510d650a441490dd04022a6a121c0b90df907fe53481ff0485131e8b18b288487168412184c70bb251144e388b502fa04f415583f307b218748258043026223e408181f6898f1684263824394d20fcc4e383d1288a04f41558665087218742438242898f168409e89c7288a29a41f983d9007205f4155861d098e412a30ed29f1071172631185c88c1f1e549a5460b834203121f0c59122750f7e34e83df07c216b417b43758d1e0dd22f6c3b70c19039e30e80e68a9b29dc11d854c81cf039c13945cb9292257c190895c8b5f0edc06245a3a38a0dc22c4c2670055133e36e802a898f0984098813303ee23e2244c3b70262031223cc267098d11de707826723e11106015827f01b609ca212c57f0b0a3f2a20ec02b04fe03ec13942a9823a0aa2209c097018d0fde04c842e867b19842a7865a84bf199c8a4415189fe1d7a0a1c133126904f619e81510c3e00e41a981431d1e00cc1fb8a77269618b47e28fb30b0e104c20e806701de115476889c51386097c09e441d86a63f142c3934b1d1e00cc01c861f12d20edc09ecf9907e60ed422d87c5027a3ca2209c9cb00ce25aa1fbc35302863a3c0a880390c3e0cf454c895b04023f0c70185810ee220dc96e85c51f4a166c78285db077f3a3c1fd8fb301de11547688a93152210a436e42018072256c7d980ef08aa3b445498a91282a18b412f8f988287050c1b4833c83ff0edc332414382a200e40ff894b13960cf42e685cf288a271c1a982610c3e050c4e284551cda084c23b83711f7217744df887d09c6199449d83b70b1107fea2283bf09722bfc1a98151007225ac033820103fe079419e89c70c3e050c5aa80cf0cca0edc1f98e89078e335c3e290bb165e1c641cc87bb1d261f942fe92eb0bbe11021dfd445138e0d4c0a88039067a273c5b7896d00ce00e44b681431d1a11545ab436f9f6e08f4746418585763e1a0a1c03904c247a430883d1089e050c1f980e1077e00b20a8c35302a226944e789cd0b7e0614251841d1f85061619e818506d346e43324185938e05444e689b9139626944458353067a0cdc1b783692276084c2c7859108ea272420983f7030a2742209c45307e60f444e24369938e272c1b4866486df271c0a889cd1372272c1a9833d129611641b7913b0426163c23a89c907ee274433285170db61df41ed43f7939e272c32a84e521be3f244cc85190cc90dbe0a889a5139a252c26789ca82a305441a9833d07ee29dc1b743f782a20cf44e3860f0912337a0a8c35302a218fc2128a9a82a30d4c1fb842502a22c0c25c8afe82a3271c19e835307ee0a2c19b81510972168c23c841316a111e625c835322a22ddc2d7913b0426164423c847516d213942438fc90576)) (q (ReplayFast.packedGroup 6 0x50c20dcca4514460c8c0118a410e2e0d5c0f4853f104a21940dc8a430b7e1ad4372862a8373008c5208a450e2e0d5c0f4853f104e1d3c51183230072255403381b9236d03d651183230046290438b835703d203d443b92030b7e019c1b240f594460c8c0118a410e2e05640ab8039148616fc22980f486af008c52084b91489055e4aa80231482056451b845906ae28e4521815707760ee207ac57314760f1c3f34023804625545118067146a0c740f380f5147a04ec1e9815d0eb61edc1cc8713191e291a1e9c0f5147a12dc5224023946a03d451e803914861c74511831d074a1edc4328023148903d652280f514861e8c51c40f5947228d419083a503ce28dc9cb84170a1610044aa80f5147505664cc81590de24e5c51c4159948a290425c83d3148618440ac8a3a87a710c44aa845907a510c60f480391486291451184b908622d8451d44318e36114c898869e87a70f4c25c899887a713ec41687bd146a12ec51141598072255438b8cfb00ce288a0abca4108620f4c521871b08b225542108999147a07a425a813b0a7620943ad815902ae0bec2684431876e28e21e9c99900720d5c51b83d3148106de0db89aa87a7288c1e98a3d26b60f44a238a45145e0fc45198717097216d49d043d3944600e44aa83d307e216d4522871726f10f4e511803912aa0f1c2f38a44877718440758c11245602fc1dd83f3078e0f445228a230bce28f21dcc4e30c22229c27a840b086248441e983b90d5d13d61ed924889a3019402f4365948600e44aa42db897207a416d8158851717bc1fd412d825a0eca12bc25707da4a2422183dd0a11095e14585b500720d942ad82570036148212bc28b04ae041426843658516095c082836509a319943b491830a8647b436a846509ee19d21b2c03922764f1c1b244158072215a1b2c28b04ae26040808039003611047e28fb31da23e647d2877b0a050a2ea1f825782fa0a2a100c0390c7e095c100428b8056097400c810501fa045401f828b13020404219841506ca4c3c26884f486cb00fc015825d0032260408084330872006c1b282ab020a03f4039802d0142434c2d084870eca1db610991bf09511d964e38970882b00e43cb841500e600b21b2c981020a03f4080817d06c91c1e24984388517392c3af80fd089e01d408280730e0e00e414589888ebb1d74483475f807217623a9c2ab206e361428c925c8e631d940b1472d80fe017a2a3c4f708ea1f542a386f727391c8e019873081d3014407446c580ae489231ec2e7044907ce0f9911e8c432a3454e89a50f062a621a0cb2b08a62cc212bc4b9228506a65098bf883232c841a08d02825b17cc12b412783e206a4093812d0321135e26b8b508b5b011447e88e08b3b00e4a2783d1138d135e5a689c316521a645a4434188a60d02100c0390401129694a8b348943166c10e4191834a12940c8447f927209ca1f2c58722fe2e420d7c1af07c90d660fc806100590d065958a3b06b22c7211fc63d1fc9035611f80d482ef0ddc1a2817302ee0d044b39284832705f40c944478b161cf21b1c17d12590ac62f282b0820f0d8c08343978df211021c6c75b0ffe465442284a086d32a7c2758a9884bf0ffc23f413382660cba0adc7930f5505162d683e6826704c4165859d065a0e3400d83f3058204ac09981450f4607dc0ad8149212e143c1b4415b8b9e09840ad92e7077e23a20adc531234210e424388a30d8a45249b2878d005505162ce832d071a006c1f985cf05f609840a292070d02425c3108465088e19d20a2c2c10b3a006c1f983c70b9e17341558261028a135c8f9854909ee06fc99186b102b5051600d83f3078e0cb4155826104be051426b8725072e056a33acb5314722ca433a8b4a8b3b006c1fd44e5952e2a642728a9e89af2d344e18b5112d22d242f38a90872f00ac1ff82e7072d119e5b8846712dd067e062819f11cd0e2e1c584d6828b1bfc26f82f9028a1672324c94713350a964ef89e683a70a9432481d28b671bbc2d945ef91d20fca1b7c36f047208ec75843198e4621720e6c1cd063109c62f782708a1b07f44714319837e0c62158c2b10a191b161ea86c48e470c845ca43d587aa1b2a336c1c903a219b2374ce65047a3b9a32dcd0126fd0a8608c92c70cb60a8219dc9c7067509c613893b0854b1bbc1524185830a0ae4374470387e20fec02b89e28e0340843809024830b061437447018d221a4c81746fd9266403230cc11d05410f4e1e98619089105b60b680a28deb015403d441f8dba176c20f45e98bd222943c046d988ca19d236bc6d509061f4a36ac4a909561bbc999411b82361e420c7c199031e130a367c0172701192632484a88d9717a4227438b87160a82362c02d0bd224922d4c5a925310f3e2f483cf08951af60198068892f0a5437a834c8903125c5f484808d2b14a406784d51025179e03385e68cff1a3432c441f889611240728e8a86c3234c20f872d06620d84469467d983e306c2298c028bd303843da45b38de216ca0cdc5e91ebd06460cd819103b519ee788822f1d5119b605183868ccf162c949820a87370e6c1d090068cc3166c0dd465b8c9648da32ac49d05f118f611e8e9a883f107c5e640d18cfe0342304d0991bb517ae16093448bd30aeca01433b86760aec1588f7a86773fd415a8f60854b1bdc37f87030675) (q (ReplayFast.packedGroup 6 0x1b477980391a360eac2c680611d823cf488187cb0ef2024473c80e91e8a00bc20f80591e4a08e409f860d0e0e3d22074c091060239e2048c09100363c92048c2571e8a08eca0a4071805e3d12030c0611e8a01c473c858d00da3bcc0178f250472067c0484061820603ec030409181d61caa030c0711cf208f42c6806d1de603ac68d811500c24b4479d4061808607e40308359030e02d448c82ab284101c60368d111de501b6038801b00d901c603680711e6e00ec12b8f450b023c9407487cb0ef215d40488f4881d304048818ec0812301b412b8f45046201c479b8d1b0eae0aac15b82ad020203f408287091e5e3c7401f8115031e07f49fe83d90df501b673c822f009602447a281cf01d201b47a440e981d6111a036c033009603ac117806d0e761e7401c90e10b2e087416a80e90655073e019804b01d608bc10680911e8a01b439d879d00723c940ff8f490b1e174c2cb821d05aa0bf4074c2ab284e3d1a048c22f0066012c075859b0b0250ac03682ab0e761d043ce883f21b2171c16a830306563c92038c2571e8a08c40808ec1006e01c47a4801b1e4a0ae41ba40719e7a13bc9fd81050072123c7a085431e86183429a83b7157500be68d85a70072095c73c90e11e9217ac78e802f1e5e0b2c04883251d820b54074402f8072169c8708f4904ae39e403885eb1e3a18dc7a380330d860f8479b81cf117e00bc79f40e98c6e03ac03880e90ede1ddc3cd874703b20a4202cc257132e183c0fa8058846712547a4869109163cfc31a84911e86054c79e8535097e200c42c835d1e8d082617d805e83ff3c9411c80eb027e1ddc39f8ef300961af40cfc1531e8104fe2c58033057208e410440e98b1600cc1058071856a17ac78e402f890e3d0a000c19f1efe01c477c82310b3600047428581005e187c2e2883f0ef2380a017c19f1efe000474280711df216040ff823704ba04fc13d40019f0208cc01b8ec500763d9c000802f027e09840388ef9033e3dfc2cd82310b023dcc6a886230b8a20d43e6879d20e209745ad8f690b720f347b6843b013210a406080e90c2a065c489423380e23be40cf8f7f0b3608c42c08f731f02188c3eb85c483ff3dcc0cf8f7f0c463e0209fc13f033e3dfc7b982331ed201c477c823102023b148b28f80827f067c7bf8f7304663da40388ef9009e03ac2cd82310b023a140ff803300da50ac4398d1f0e761d04313879d107e489c986813f06060a5a119c2d304663d9a169c19f1efe01c477c8231282908ce7bd84ef03ff03ac0388ef9033e3dfc2cd82310b023a14019804b00da50ac39d874105561e7441f922706da0b541958f5c833f07fc075803905a63d9c2c8819f1ed216941f485d4833f067c742803300e23be411781ff01d6012c1698f6705fe3dea0ffc23303fe3da2169c0711df2067c6978e84846701c477c819f1d0a012c117803305a63d9c7bd823305ff0ebc036423385a63d9c7bd819f1d0a00cc0388ef905fe3d7411983af8e761f34477848b1eed0bfe0cf8e851ee603bc76284911f023df40388ef9033e3a1411789411ec61b6c3638a9e85a7067c742807128ce3be20ffc0711df2067c742822f035650547b3419f84ae00fc0cf8f670b220fbc1c088172251067e0388ef9282a08b400d8f5c815f095c1f6907a80e301c47bf802b04ce3c7c12e8f810b0e02bc742805504ae11cc6888f671d8a07fc83140af80e23dfc7c080af07c23d9c25d82ab05fd02be6a8802b00e23dfc0578f8108fe3b1401982671e3e1794301826d0c3e00e45318f67008a06ac7bd82d31c36271c8f9842d033d0b4e30183af283d02be01582671e3e09740578ec507763a147c08f5d04720b4c01985870bca081c3b7877720d61f2443082471eda020c13180330852443c7b343bb880a02be0388f7f0056099c78f825d08fe3a1488990a508861afc7b38f81100e418a038c0af07763a1411e802b041a0b4c7c08e030ede41ac1e380711d890b4e1699037150d02be27a83bb1d0a08f401985810056099c78f825d1c061dbc3bb877120d61f3439f883710c211c47b4810d015e0f4c98992e103ca10fa238c3bb1d0a00ac1338f1f04ba380c3b7906b10c23db427a8ec5013209b46a885b125c63e042f2824700121cdc075847089eb0eec742823d0b0200ac8a6876f20d60f1c7c043bb9f0200ac1338f1f04ba0eec202cd111d890eee831906b10820eea086c581047a043470143d38b0208f4026872282d3101432d4091834210143be4071808606841aa8e030ede1ddc83590730e7e01c405f8aa901323c7c7b69297012221840b4911680e308f40d08d5101d610141658f5d07a601c225dc32f06a63d7223fc02b1f0209741338f1f13a63dca22cc7470e6510c631686ca87a7054c7bd43c78b1209748318f1e87770c447b943b9862e014400981cd032e130a1b2c42921250d5e01e92a3243e03fc2cf42bd809608bc39140a78b0e029a0dcc037254a45320dbc9b909721c5c09d81b716024eb415e845908a6258457b8af9037216fc54341b981ba19cc25c81e90e2e23042b9869b00ca0f1c4358cbb10aa20a4011889f15f906de4dc803912c206dc5794159876e18441e883f108922f2c2e785cd1011055e0e5816f08fd04ce2af855b1cad03d601c81328047266451b80231482056452280f5147a06e40ab80390842) (ReplayFast.packedGroup 6 0x1684080810504ae004427780271f523f147848ed51f960c9c2c0914d0ede1f343c3849901221b4a013c01109de009c06985a10202041407e807300ea095c04f802f1eae3d6c77a80ab1ea900be04f80eb014603ac065839d005e02240278f070c4615ec2cc8217006e016414387d8809f02241ce804f006e075407882850fb1032e7d38eff0c4615ec2cd823123922e42017c0eb01960c2c7838eef0c4607ec3ee802f1e01032e07580ab1e563f0c0fd80cb056a12547e640cb9ae207548ac80830ede00b43e6811f11de3efa055c23122c9028e7818fb71f4615ec0279461026a00dc0d686611722022c56d8cce813f03ac7678ed11d963b4c2bd86231d7632942308ecd013e428c75f81fb005d027e2cd8841108e210c3e687ef106e1e1c53884628023034c2d0810104ae00447698ecf1daa3aec76480878c4623b2042d2330ae101662f290c9214500be05089888023168401380d300e601d408280fd04ae040401781fb0022020c016808b022a4ae46b04011807203ac05180ab002207ec08a813d169d00be075802f014602ac02c402f910a00e407580030106022c0438085011234347938f2b1dde342c0178f231e5a15fc2cd83b5038e188c63388eb0f86276437385dd0bc2177c065883703c610ec3ed802d0b82076c9118717026e0e1c5d4882e804f034c2d08101020a03f4039807504ae03ac0fe802709de027c09080df010600b408e8ca50112343206fc0590156028c7698ecf0c463b52055cf951f3e188c7ce40a3884a481202cd01700b23b4c75d88ed1d91016690289f500b1027e01385a101a601cc03a80e9099e07f407e810502fa0474016808309de04042198257013e0f9c0e48567014602ac14e82ab01d605ac06f40e980ea07f403980fd020a16840be811d005a009c27781010866034c34e83d1013e19b4041817d0202041407e8257152202ac30c82ab02d60c9a055c24d0055027e0fe81db0ff6027c34e814505ed027e15481250ace191c25683e6804f009c06985a10202041407e807300ea095c075809f01563b3a04fc0fd020a0484080825701d603a47db8f071f4e3f2c7d785b9013e15e2074c0fd020a04849fd810104ae03ac0748fa91f723c247d885b9087a027c3e887cd13622b0c3f58835116e10d422e851b09c60b6a074c0fd020a048412b80eb01d23eac0458135a8c200dc9418b9081d303f408281210202095c075809f01d104860fe92b901421442074c57b006e2e448b292b11f4102ae0fe8ed31d96329476a8ebb0c460474230802d01423b3204fc1fd1ade1d2c08e802d01060284193803701561d0c3a487cd1092027c7838fa70b723eba04fc23121f23c0202ccf9d28323c8a013c0d30b42040412b80eb004e51847678fb728323c9a013c25700ea01cc07e81050202034c0748135055607f40be811d005a016401381211796052a013c0d30d3a009c01c8b4f0b42095c3b483a71f85009e12b802680b307f49f8809f2612157c02c4135855607f401c817d023a0e5c37982ab06a24d843a98a91163604d40bf835f20aa2d4a074c5a1020207f4069810501fa01cc03a825701d603a408e802d0106037c013816b81d62a440ea874a81d30c2c6b88ca51872343206fcfcb042e3b52069c0390ade037c0808073020a39a493685a101fa01d412b80eb02d603a4069816d09de1d647c58f291da23f0c7e28089006e161c2f2821711ae0d7c8e9416d886605e485289c702da45241f8417983f2047417588c5005905de5818aff036e2bea0b6c1f9089e103c20685b1053e128c1b840d38b4203a40398e69041a019401c841515222d3c5a886650842129c06940e981d205b408080df0b4204140398257007205e450b843902ee008a0bcc0df0b42095c8c180390046142c0bbcb5315222ca45a78b5106ce49520b6c1050a8905ae29b80730446172c07483b7082903a624891ea81bf49b40fc810501fa01cc03a80df08f2412c0749183191e45b41be83d70dda14dc49586d7029503a612b80df00e6088c82584790b96009c20a40dfa4da07e408280fd00e601d401c802b0ade037c07481c905d6052422291830202468c26b40df8056088401c856f020201cc0828e6903f201d412b80df0dde1bb433c816b0a8a0f6c0b681c9013e0bd426b85f7271e193484b416d820200e403a807303f215bc06f816b020a49b41ed854501fa076c0a484d682d71bb41eb87272306276a06fc02b044200e42b78073020a39a493681f904ae05ac9c7856b0f4a0ecc2fb82ef01be050a0b5c02b044200e42b78073020a39a40fc80fd00ea095c1eb84f3271e1ac494540e983b605ac0bb40618056018412682950dfe1be49e54091a1a64a3a038c6f70dde1a9c31e406d8dde0b8c1c54061804a0054126878c80b30f643fe82f6805f01640178e7880b3006c02c402f80da3bcc0308f3b0b62019402c802f1e6e346c04885db25c601c430781f50a8610b42d6407180da3bcc20f8f3d00e200bc79b80390bd902460368ef300c2190479d407180b201b4779823d00e1018603082ab065e0162030c05900da3bcc075867700e1016679280591cf23d0401782331e6d016679280591e8a00bc79b804700da3bcc0fc8d1b1a22015408280fd022a01f4016816d014605e42488f411e8647ac34983b70d1101660178f3704ae39e41198f40805f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca492182c7005e463488787c52176187c2688e8f04ae09842518a6302f202a42ee8fad0b9a339c59186b30c8a0ffa186c44d1e5105760ae805e835313dc0d44271820209c204ecbeb13da008c5f78bc112fa2fb45fb80cf0139030626c8ddb01810c2e3089128849f08cc1a1824e80030ae400042f782620bdc1db80450616040c1b1841300720fbc2c8805f0c064f1c220430b89120bda181c5f1101a115c36840e385ee16bc181826105ee0fbc022802b01c6064c13f85cd00be4b8c4eb809701450c0e17b80250aa907e602281f886031ecc37042ff9fce0bf63608fe285ef04c43af80450b224fcc0408093154a028a14cc7a30bb105ae3cc816a84a7161c0054141988a0a946204017867e339c04b893f0ada094c15393090532005c0a0828511910bd631b803b0fc10bce021811506b10bc60778587229a1cf43bb800908b1078622a81e085df40a4361902a85d7033c1504155857e224a088d21f02224894028815485b72dac36542d790ee2cb2064c96d12c603244b541d38ada074a169ceb50d823aca03cc2f300f10b1e04b922a856342fc0b3426b9302017a12dc5bd12b1094e13482528033097400c861a829b09ac9f04005800a05320c3c00520ed060600284d482d70014375411180a64892084c6ed0e4242d2064c94b061e04e425c81e9263a25943db89aa81531e9c01c8cb0800b00144114091807a02ba002c0a905621234064818702a6024466b87c10fe605ac01c82b10b1e00140c085250a4e218c427888508da04442d282cf092604241c285d123d64dfc30483bc82d7061c66b87c10fe641cc15880910b1e03240a981810086001429485250a4e0984431884f110a11b423581110b4a0b3c00681090aae18cc1c2816b0c4a10241b884c5224621b2048c0911119061e048888d111e024412d8005109e0fb40c3425b911e095c4464187911e00149128057109d03262938523097a335a048c0c903020ac40c382d1059e040404890bc830f03240c0818707590326180888e800b001412d82b0801700cc0644005815214a42928527058e11b4235800500150b1e29485270fea1fe43e787c707920f2c2a58cea8017002c2a792d3079506a62a386ef058d0606158849310de02a4443887b05620ec43e3881b030220640d4825b891a218a0d4c0a910f60ec43e087f305621494293846d04b604241c281a9061a0cc48558882858f1bb411540a98562125405441818a4a148c0c086c709e1044631d81111aad052e029805102950ac616382b1092202a2158c2c710b621bc158803b1a090b1e42d886f110e0b1c05484ed10363a42163c88710de216c24587f710c50ac6243886285530b5c15686a0854b1eac82c42a183d6475a031c21f00c5060e2c3917f040d05360a6818282fb5184116823b1e2d02ce0be80b2813f05f404f418f82fa063a093c17d024d06be0be81ae853f05f42bb425f82fa097a14ec17d11e90a660be829c852f05f4211429182fa19ba143c17d12290a160be88e084e305f4354425982fa1972127c17d0c8509360be85aa848f05f42b1423782fa130a08ac17d022908ce0be83b2846328640089138845748a423a91468447439401140d78046035c252422181c204a209bc61309b6173c2e6890f026d08363aa803928b907fe0be835683f7124c805402fa466085401741f9885238ca055c0ab238e2e42096d313109901c60be8e0f04ce0074038812c83e710f459c405b8c22016c39441e785ba102c99841e588de34f20f0c319054a283a078c0f112ae19220efc559224d0776348833c83b70154694801113c507663608c4283ab0cc488e41cf83c24bda035c01100ed00c607780310e821d2403580090e650736991847b22390726835879b0c6e17e20e3c789048d06f63e48ba0816702cc0c6849d11c106e64198880836f161c15841ada89e00e40de41a9858e4d820cfc2d50455062e1d092ca8117161c045418782fa0ee20bcc585219505663568158826b008409a416f802246920b6c17d0d9105ae0e581cc82d3004426e406d8dfe01b20aec25700fd055602180bf0297065c0be8738828b05f40b4413d807a0f3a09bc1630a5504d600983d4824b15f433f412182fa143a02dc5a500b5047e0b1852c823b0dc4208839e821b00dc10140f183ba077c0f0894e81d3006c074801101e20f7c70d40f18022019401c935f13de2f0c4388be503ce0e643db875b01e204e4534815c81e32a9c5cf8b9d08a22e6a074c01100722f0c01c801101d227bc18e8abc81d3004401c89ef1786079c0d4813b00ca05541d290cd182d037e4c98bf881a72cbc5b8875d163d022e0458b910316178c0dc84e907c9032e11e804d00661c8c103873d072a04340f2876f0e2a46c461b40ab8b02188c83f840280030ab4000409f80f24acc028805311e9024601f809100fe01dc0be86c9013d02460808090813f00fc048807700ae233c89c807f092640e424a80a3005602ac127809e815740e4051827f2182410c12c81f302de02ac178847b069e12349b286f7096210dc3df8298815707cc12c8163059241141a48e1b091a14746ed835309464d948f78c9e814709fc015861304e5027e12c85f304fe479c2ae856d0e8902462498495087201d60088b3680e71c3c38e836a809f05bc150834a805f1124138844a804f017c008c01b01a6) (ReplayFast.packedGroup 6 0x402435d812503e61964303871501f107f615a80370b0e082c3b990bb10fe121c805415d8b123ce20a7c4c51ec900160a780048227019c54840518bea185a00ec01d002a01aa013c0270d4a00e4317862d04c209340ae80e903fa017c1f681ff272e01442fa8112813f027c1d64113909600ac0898439090a168401789c7095607443b640518072233c2178433075a014c028829d245507fe0ae86a500be0fb41078221040207fa110c7bf0cca00ba107c15d0d4a017c1f68e1b03ff1a94a1f81fe840347cc24286d483ff1da401741fd8d4a09aa0aec0390d4a1cb2013c6a502ba009c13f415d8d4a05720f7c1eb03de25aa0f9c587149906de7b78f4b203e408c0db8fe081cb039411041e9a2ea46441bb41e7921a3baa0f2d00d1e222e3c75441e38a5e05120f0ca150659072e0e581bf022906d61698eae835f14bc55441a9836a1eea0c7c32f005d04fe5c88e03205904e601f806b031e0c5a06ac16d00d501e606b8a0b01a900a65a78b3100f22db45b98717139a07a40148b5f064226ac5a087b7076e21940d785b5276d01e65b98b310bf62dd4386802916be273425b813b06420792014c9cd168200a413f88c7169d00a6011807916ea2cc40d48b11060e04fc5b68029027104fe27581e08053241c3dd87b1005213a48c380a503c20ff45b6813f169d06a65b9807916ea008c59889070f7620a42ca832116da06a484b86d916cd04e60d48b6680f301e46478b6c80f32dcc03c802302722c440f1882d0f7a26ac59841e389720dcc9038b6682730c3c2808b6709ce078a03cc68116222dcc09c830f166201e4647863f03c9078e59881e199da14cc31f4181820205a6297805e82b313fc8ce40cd819a13fc54840cd819a145c54840cd952e008c54f851f019a2a5454c81e309c6269425a81e10751033654c81e309c603344ad8a8f00722a6c54c83b700220fec0b485b515263c2c3028f14819b056406680cf150a2a4c9ad8a8e82b32a645478181120644441148159153506060b28a9903c62084416880b0992119484b8a89030226920f0c82d0f7a241c546411f823e069c46a40d1866e03420bac2c1023201b40ba4177867605da0efc2ff1fd1046e012811a83b3161c8514135820242f2057c015015d007e00f8134835f12dc1c6411d8d5a04720bac1fd04bd05462998200829704040ff4141929a078428a40df87160bb41274021881605d444885e9078610ba009c0df166e138c0a0840b242e224416e81e7100a05d437c8475035e004c01085e9078210ba0a0c0390a6619f427581310e69037e35584e3166e19ac82c85330296057c16e89ef1786050419090cd0f6e1d6c9e986ef04560a0c06f414b8d5609844c292171122054487988a48283057c16e935e827f142c21a40dd81ba00441e8917322e20fcc8329410827b198c14440af804a025c3c6403d807a0b1c64c814b015d03fe2bf81de81f31a140c340e98b9a089a000c0010705030e01d80371dbd03063f380e8816300e404c905e813f007400980ff02024a8c11b4087966200e44b240798e321c545984077803601e41c0849509161244480808700220edc1f5809f00ee27948f984a904963f547f48fdf046a3f9203bc079070212542488087002224041db809f07d6122c020816300ee233c058879106063f8a058c079070212542488901010e0edc04f83eb00221b6c245804102c6007402a879102fe0c0c56e8fe90d823f9a04fcff31fde3fd412086c10281021e24a807907022404334805502fe2afa03cc07907d602c203cc04102c6021c06180f90dfe1bc437c80790782122c03e801d11ba0a5c080809f018101e61b288dd21261bfc020848b0c9e01e408c85a9027903e602084ef02c61f9c36786ca8187021c2c9836511ba16ea03cc45f016a01e2043c491010e164c2c883c1018601040b186db01f2076409f854123d61b3c37882da83b33fe4a0e8ff6827f07cc09f81d91fe507ce7fa81d98a6a2fc209fc1d90d82090429a8c3e81f31b6c7f38fe31fd21b045fb40c3808200e4185408780820f14061842702c62604277807d0f5a014c02a86f1114a37142a089f1010d030e02088dd00f902be0b18aa9012e06340cb850d005a1a5c1348114810f504c9fc407b8b160ae43488aa1027d01ae035807c805f3ecc0578fc3005e021c7cc402f83e61344747804104ae00bc07c80c2805f01ec01784d11d1e010412b80af1f863ecc2518ed11f8a083c1f58fa522ca21d402a8076841f4a343d187a683e7095c26888cf1d1d01ee2688e8f005e1844020825704c22dac42586ca805f1344747825704de1bd40f9802f01ce09f2017c4d11d1e07cc1378257005e015c03d41f389461344747826f251a095c13080af1f66261403d850b003a014402b80550a82150c7d286f10b6606fc0f9827d1f5a09cc2fa820e84df3ecc0578fc31f8a188c13740f989a23a3c1db8110810f134474783ab0afe3f143118cd7010e1f1478290bb00aa428c794845b055e03e4283425789a23a3c0088039015e3f0c7d98fc50c462d02057c4d11d1e02bc4c08f98815f1344747825704fe00ec7e2861f015e3b44186862d0c5e187c01d85850756440c53189710f8a178c15590bb1f5a17fc88e86bb05220c4c19f8f58815f18b4317861f09a23a3c01d8fc50b0a095c7d9803d015e443c3e290bb2146)) (q (ReplayFast.packedGroup 6 0x164400b832d0922150c8f981c101a1005e034800505822604756832d09be271a002c069003601a40028e3d047d001603491e5008e0d540028119058243d416f8133021e4c2c91083f90ace0f1411287a104ce013c13b4005892a01bc1aa819b002e3ac47598e810b0201c40028e7a80e316248f2401780de0d540cd91e5047a40b47b8910d0ede01c42c4801680e317940e4406fa05e08f475a406984d60dbc0ed817c80bb3acc0d98e9a8097161c105403da30a40b2004c36f004e002200bcf4d047a39ea007c62d0c5e093a006c5391f0d002e1288fb880133ad411c8fba800b1794007400380063ce400280090b122782004c017099a002480780171dbe2e443b7879d00063ce410a911d00160cfc7b2805d0095002680780171dbe00f47ca800d00123d9402e9003011607ea02ed00f002e3b7c5c8876f0f3a001480680031e720854157825d1e22166c10c400980120b24543400d807a403c00b8edf17221dd441980050dfa003201ecfcf0012403c00b8edf17221dd44198005201a00f416082cf1eca40443618637024a402201eca870013403c00b8edf17221dbc3ce803d1f2a0ae41568009029e404201ec01b0056002e002800300163ce200bc0031e7200f4155805d1f9e005c7b282ad02ce3e5202ec2ab056e078c7ca403d80063ce401e8005201a3aa4500876f0f3a01742fa806900de069c038851700063ce41d1837c80e3000c3148f3880df000c79c803d000a40347548a010ede1e7402e85f500d2025c217826280d3403c7e7803d1d5200cc80180691af2402a034d00f2006178c7e7900f007a00148068ea914021dcc85d91090926404202ec00500063ce46a7881100b900f60018f39020200f202ec25d03c9002e12e826703c900260018f39056e0ab47e7833f1ec9001600280090016012e00d8f948017000c79c822d0b123c42002c0272022162c7548033001615942cb85a50b4e3c4c788867b000a09740dd400da022403c7e786c305760cf2005cea90066403c01390110016187c316862f00ba01a4788805f009600ac12e800d0b161b0c0dd8551014d01a6001815c80bb3aa40018f39047219ec0388f948017000c79c85d30aba11dc33d8009a01e009c80880090015003671e8fce80172a7c647862080131b04548900b0a32142c066400580063ce410a8d4f0999000e80785e500ba001475480091f9e002c080800d1f2a0adc0349011004e403411d841b0ede41ac12491170006400c2b4900b0d8e060a034c5e50b0e01a483582490006061c105406990824422007c6370f1607248e0400d800a3aa4005810100123f3c297915705820b3c7b282b32021002e0048fcf00ba161c76f80c324ee13f48358f650ede081c8ac915b056e40447ca8027021e2782004c0051d5201740048edf24ee41ac3b79159055604e2004c0f9000b01742f285871b5e00cc0058edf00f63e5411c82070ede1ddc835873f04920024041808d011e00347e781a120be008c075800500d1003602e80330b0e01ec7ca8239040e1dbc835911700de1794122860704920234041800f00121dd43d7879b0f3a1f340058edf008636bc15b8073001a3d9408c80cb02d6154c10e8f1114b209941ac90e9025a3ffa0b5cf950066161c11c82070eea20cc3b7879d00861dac0b5900d004e2204808416b8942166478883591ffd032e16a90450195003615b8249011a003400482450bf20a3415482d90c7205ac13240cb9f2a00cc2c38239040e1dd441980cb202101ee0058edf02ce3f3c019805d0bca161c0c59011004e4034701876f20d61e74122825d00f63c4486c82d5208a3d94149848d200d062e0058edf02ce3f3c01985e51056061e977877282cf0b2c0f1400b806601742c3927720d61dbc701800b040e45648068f1104720aac0138f95268a20c2037c03300ba17940378239047a3e5480680272022059c76f927720d61dbc8ac82ab065d059e0b381f30556078a0b3c6bb0d8635047e7406f8bca203a02ec05d1dbe010c0c38f9500de08e41168ea904623c42065c6c31f2a404480482b903b901be0b39011030e3e5415c806f0ee642ec06585e503160b148848fce8317059c80881871f2a0ae454341878196017476f82c103c5059e06583310989032e7b2805d1dbe0ccc7e780cb006603e604f8ea88197017476f83331f9e0684198837d06ee1aec15582cb05a23e5480886370cce1a44804405d866201748088027201a032c7ca823b17221ddc3b98747217603e41688089006e27540b340f980ba404419880f8819701748088331019603e67e78333029d032e8088027201a032c12e906320d61dbc701801b1d51032e2c39011059a009c806801b1d5201ec45d8f1080f70bec8088027201a176c0658ffe80bb0cc42c3805d1eca046403d82c100da0a9c910864b05aa0b7c788801b1d5219ec025825304361dbc12e879d21b24034123827b01d61cf203dc05d1eca00dc19885e50b0e36bc7ca82b90416441c3ba8773106642ec43f900b00f63f3c19a86c328be181c19e86870d161a3c0c3407b9f2a046416281a5054e18cc46f900900f63aa202ec089006e0cc42f28587056a13f419c86370416441c7e7876f0ee61de412e879b217621fc80580f91f2a07f41cd90070ece062c02e84690b2e01240cf8f1081f306942c3820b0eea20cc6d782cb06f6) (ReplayFast.packedGroup 6 0x1cc00b8055075601c403f807300aa01a401380390db62cd44e8831d1d1a0eb40b6811080e300e482f83f70c1501a603f8039004e01c404181b509f201cc00b83ab0b4203d400480690015020e04f805480e301c40ef4073810a020c8f98a98809f013c03940838106000c01c807f12b600ac54680010e3e02940fc82f70dba0d4c1758a92810b020c001807f09c601740158a8d000221f417b8352810701fc01580010072256c54680a5153a1c642d083ab03d60e643dd875101e6134401380f5151d01fe042805d000a409c0158001014a184c144902d0c3e01fc17d887d151a2ca40418017085600cc9759018810b00ac30982890b6e000412e80050f5601fc0428f4d04ce022c1b484e51522505401193a90852000a045c01b23c90216002902d0c3e076442386df0f92335c00b407f800a16847db40678a9a00ac03380270072098403f90591f6a1e4c482407f8002009c03f81a720a901fe01c85170189019e000802700ba14cc17d8e7502ce23fa02ec03900ba1c8401587ed0002009c033912d0bf60312033c0a50e4200e41308b2f153225ac0f78b3f0b9a173c47f8b6f023e0d5418f8bb30352008a02ec02b0b420214013800100ba2cbc03390af166a01c401c850b0189019e546861f010e000405290af0046019c079874d0ec20622033c067137d017600080a5007201740458a9912d62dc4389807f00ce272a045c001014a00e4857802301e211f41c8405d80ba2a6485791fc80bb0214045803d89960d540138001014a00e404690af16e200f402e80912465023601180d9039e0d9c3dd872f12dd022e042862f0072022c4b5896f06ce088a045c0850c5e019c04590e50135022e1aa80850c5e009c000803904c22dc413a808b1cea01c40ca8136810b0004052800500721eac81391990b6e1c2c5b78b2f153225ac0f7831f05420e6406787bb16aa1d4436e80f3117a10aca168fe5018a099c91b808a8107021c59a80f303da414c8dd407f965e25ac0eb8392807b2cbc4b580f716a900162da802b0c260a24000803d0f560014001803b00fe020c0cb818d0a5e09c41b74083808600e430f8aa9017e025404c892706a2298c06b85a280ff16d401586130512023c002c3ab000a01ce0398a9e80db0b3c0f140578072098409e403d807a005c54e90230d1a40c424a8002807b00ec2c085b50c3e00f478c819d0c0100f602a8d110b6a0eac01e83fb151d0156015800180aa015c03680010e4201542e6803904c2009c2e788d509c623fc1aa83db191e020a03ec027001d0006036802700aa0004007c0f500bd000602a806d004e43ec061800307da0ed43e290bb0f8241ac919825d0c3e003c000903120c605e47a781b12035000602a806d004e43ec0618003076a1f04835825d001e01f494f82ab01ea00049ab818480fb000c94f82b901ea3ee48318f2680db01f400d806c80fb015430f800f0b423ee401b80570006023c531817d0bca099c793406d80aa0fec02bc3ab002e289202ac05500da017a02ac0551522015c4c08039243e510c04280390d89015602a806f807201fa02ac017075601b402b80270c2639b431780d100aa2bd2036ca8f002e0eac02a832e80af2a3c02b817d1a520dba02bc017075616dc59b843909c60bec73a405585564a7c001400f80aa399407c800f03b61f8a007c00f0119015602a800f1dd601bc01390951dcd01560078eeb024a01bc2c683ab0186499a007c05500de0eac061865100ae399403e82ab05720aec0f38ecf1dae046403680a70f961de400786e9012d029e02b8e65174201ba03ec0571cca01bc03e81bd0eed01f6037858d0756030c105405780aa3ba430f806f0756030c03e8ed70576015a03ec07d00363b3a03ecee50d220ae40378b03058a0bd47614057a2b6029c3ba855703710156015806f00ae3b8412e80ff021e01547758801213a3b3c2f581e680ab043c02b812d04ba015c77080ff00de0eac01f805500fa009c1f8412584720492087c06f00ae0eac08783f30bb21ba2087c0571dc209740ed80ff9d7a03fc1178133107503fe087806e80af03fc02f8057027300fc03540ff803601bc732858d01fe0af475e85b121ea03e437490e103ce4a7a099c01b1cc904b603783ab1dc2030c07f8e6513064b12087d33b22de1dfa07fc06f01fe16341d580c3021e3b3c191831b257d043e3528eeb00de38f44288ed681ff3b940878eeb01fe04963528ece81ff054c732810f1dd601bc1d580c3004e076c77380ff1d79043e037810f1d9e054c73282b903b620ec84e410f81f2006c732806f05ea08bc76185eb1d7903e6a0a806f9dbe125477580731dbe005c0378ee90b063b5c15d82050eea20cca1c848b1dc5037e0a5805e81a30aac00081850232037a066c0e50f01032e0378073002e066c55140a78d8607ca04bc207027e236a047d415000502360138eea811714145b84083898e2d3203dc4c11456045c2738a2c809f000c037804e80e701cc037800300f6125403882fd1fd101ee7f3849500e101ce248800280e320f4177406f8006005c24a8e3d153a09ac38040698d823ed200bc003002e38f403440178006005c002806900de0b0403883e907c20cb470d848b0c5e16240db89c709221502038c591154901be1978068802f000c0348017065d013e24886da802f01a4160800502c6))) (q (q (ReplayFast.packedGroup 6 0x47ac009c003015201240088013002f0b2c00b4013802602ec59b4013964e2cdc00882fb167e43343dd88290e36000c0118a6919da227c9cc84e3167a2d14009840b05ba1aac0f4912e809b000c01c8190809701ec56b811715a90106853817b0d060a1201dc4f70d7100ce05b89b4800f001c74b82091d0e1a9475380331cfe0ad494f40338412127c74340079d4a001c0138ea700663a6c00380271d4e09e424883e91d421b6c74f848b1d321b0429a8e9d093630fc3e98c328067001c74f86511d360edc3d084911d421b0429a829916e1001e003804d0066398c74d803b1d4900ce003805f006606ba01dc0ab005900ce0168e9b1d4a188c0194007805a3a6c73b80071d2e00ec75286230899001e7528495005a160473b85e51d36188c2fe8843106e3a9c02085c9005a160473b8e9b0c46001c2f285fd1082210c41b8ea7008201442cc8e990f360c24025904b21ea398c16a8e7f009e41e40a34051805a3a6c31185c080831a3474f4007805a16042f285fd108620dc4248779286e39ac8de8e170b36001c02c85c30ca60102027c0451d4e0aac15a8e7f0a5e3612025c5db08b6097473b80890bca071c1884041892a3a9a018c03100724512018c031054a010401c80310db6012c071832e809700c403886da8083010401880df0db5010601c826102b64164018c02700ad00a60088017802e0cb200cc03900063c2c94780dd151d005e002810703ea504401889970e0a049c0018019029a44741c480170359006601180390052001408381f503865044478802b05f6000c22080e7250a057c00c81ad0502034c1e0853108a605441a09249163a23445ac4031800a50444cb8127000600e407582ab0082412c00882df0bb6116c1a5860f0052012c01883e1009e05c42ce89c7212210e2027c005132e013a018c2ab0062013e03c83db191500c601886231e6a3b7404482168097176466d82a300610106002802b0c1e00ac9198003015205bc0d64017886a1244219400380221a9400183ab002e013a001c003002201041658049865e0042020c0110d4a4a7c24f819a806b010c059849d06c5004602f80058036001408080750872142c0088905005e00445344005800a0044482400582020eac02080050069010601591ed020a0104035823701fa00445bc8049166e45ec28986f1086a01440ab4049853601dc1be8345281a09ca01ac01700690016020806b00a613bc00880c10dfe001201ac08f075612540274033807200a2016c02d00ee3f4ca0a803103b605fa018c01b005b00d475180331fca187c7fd8587005a3f4c43394150f821f2c3e187c5041250dc3e687490ef21fa485d812314c617fc85185510bba3ccc408845b1db63f640778031015a49bc3b18462805b3fec016804b00ca178c7ee81f9055e3b6ca1b804880cb3fec025861f1d46203c026c589286d012e7fd861f1d463ccc2f2804b101d01260528072806b09fc016c04d00ca3b6c7fd810301f604542c3803500ee3a8c0328edb008a03ac0b1873d009200b405a8a9080cb00d403b8ea31fca3fec178804d806a01dc0254035809a00d4751801100361e3c7c740359fa600d47f2806501d63fec88787cb0e922644787941506124ab42c48f3322163b6c19280fb02060b941428043031a0962026cfd301d6013478780691a5e3a8a034c01b009a3f4c0bf9414809b01340348ea3020210ca034c07f1ff50136026801100d23a8a026cffb009a076c75140699fa600d403283f51ff6443c3e587490bb6036c03480b502060bca034cfe51db6442c22d8f32809b3f4c2c28fe510ce1f2c3a48065009a01a422d8ff71e6610ac8858eda809b3f4c75180eb1fb201349fb94371d4601fe7e98fe5006a443c3e5874900fe3b6c219910b055e3cca03fc0bb1fa64ab40a2406987c6138c21c80bb085e3f947e98ea3006a443c3e187e901d610ec205840d08ba207403489911e662044787403f807e040406a811080e73fec76d80731fca01dc1788ea280e750547e940698562443a025c3091ff63a8c01994370756125424584911fe23ff47f6821314221b6c360804b03c63b6c03485db08b643d412e8f3313a6032a034cfd9093630cc1db8c0c80973ff47fd86c11fda18d42c382ab0cbe217c3bc804a80cf06b4000405d80ce00bc02e80090cc9019e02e813106290176037923501aa468a02ac00f26b600aa01ecb5709722712007c9c7005d003621a84830865002e1068000801301bc00487a3287d00263d1802f23e61c9400488152512121c36a8768800b12bc00240098e4a42341f6854903864302002c7a9005d0006039800f000200f402a80050012068c09a400580aa0294002800f09c6017401c82fb10fa2592002c00f09c600f402e81ed2376209c3a7800100e6477c079806500120bec00784e300ba21f42998005005639d4595935b05ae2cca004c00d00121b0c005403d801e138c033805d007225bc02a80a5166a1c7c29e80cf16b2068c1df4001801e138c02e835522c6019c01c861f00562cd404380010e22029445e853d0dba033c595400f80fe009c01c8261007a003c82c879309f1003e01e806500d201cc00b83ab00fe009c0078b44807b01a403f802701060bec04286db00fe0154052803912de03cc3a787b900562cd40f590cd007a0e42042c073002e0eac03880548107) (ReplayFast.packedGroup 5 0x4741fe80890046000c020801f13962d945878b5502ca1a548c3401f88aa00f200ac0470c5e00541db8068802b005402387250c22007c03183150802327c0c74015808e1c9402a801700d61c843768611002a009407080650fe20f449838419191623643668c9f1fdd01560988315065e011c392805480d7184400f807300d601b402f4073808e184400f80150e42018c097837e80db011c308801f05960ca4165872106fe06641bc861100da023c04680a1053e0422023c611003e025c3088631004e173c2e6801f0272017c0ba807d0356011c8608073038602142a4812b02ed01f63088631003e04e403e4099804e03d204bce3d0272017a002c9c30226001204ac1d104da2472010c52f0041000e00180c88123000c0d7408f916a0392046c8b50199022e001825a8113000c233408780060502042c8b50235020e45a80e88103000c04e407f916a074a03dc00301e101e6001841c80ef000c051407580064fca039c8b5086101c6001872c80db22d4094406980061c0a032c8b50d95018e45a814280b3000c09040578006092a029c003281d014600180c6809f000c32b404d916a275a025c003050d012600180948083000c2594039800613e201ac003010100a645a849c8043000c0624019800609fa00bc00303ed004e001897c8023000c4c5400592d2000e00181f1000a041c0c080038072004400185d9065a005c026816300260cbc352800513f60a140e582430056087c07d8063016a02e419b80ed05ee16d4014801905f60b0402592850caa1c9c1c78ce70ce2010424084e30042175c13a899d0135008600289c7285d004e00b8011065e0cb4026810300064f9c01582f7007217640b18005008600d41b1809902921b741454003809a00640248017009e0a14015804d02c60044196832f0052000c0098021035a0a5443c81730486087c9c681e08027005c5b0838920ca004a027c02b009a058c008832d002e00a400188a905ca0b8402780e70359013e02680290006073436e81ac809b38f400840218052013200cc029000600e400c80210c1a2ad45668ac7153a270c0088aad065e1a640af84211589008601080170097004403681670f41008654f8019809e00a435d80190096138c01c80030e623c2c01083c102b1013e35d804f1569006600882fb00522a6400c8d96809f00e4014801105f6000c30680dd060100660148018809300140274013800a0fec00940178092005c008404f800e08f40164029a3da00a2009c03900262d02014d1eb002238f402884e300220bec0278023009249d41b380290f760294a0240518a162ca2027c41716a5004e0098b370a16)) (q (ReplayFast.packedGroup 4 0x2600f8015001100860108015166d008659b8001035a1c9400490810042173c2e6881f0a92070c196862d04660b9c03b402180021eac4f281ad042200aa004c00900bd007e037805e802f00fc00b805f0d4a03d400f805f05ee0cba00bc0210c3a017c00f86030a5e005c02c402180420cbc02f402180be0b2c02f832f065a008403080430122013424b402180be0cbc010803105820cb417d84df13e214bc1b0942f0dc5008602f801f00621c948f9908721ca06fc0e081c328860cb419787050042137c17c86f7090e1f7c27087f10f460202010c2e30076091a00fc7ab00be007c2c4802f05be00941fd8021069a00c41ad8039000d00862c482e50f5627940008031014a0d54015809503261adc40a85b71262158438580b102c21fc403c91e30115007e017805f004a27941fd82fb00620cbc00f80210056055448e86130b6e02bc4f88029080e02f4371401f80be0cbc01782d5004a405c3d589e507f600c4269861f102a0d6c392802d286e26b400f402f865a017a012c169008a00d402f80750092024c40a80770e4a012a011c051068e1154019401f800e27a478640098012019a00ec01500b5000e2e785cd002a0004135805f00120fb4317862d1c3601fc041808700be0024000802f035a017400e914f0012000418284330f3e) (q (ReplayFast.packedGroup 3 0x155c73e879b03aa0a3a003c00b0012001400b924d13e2425c006800704aa103c1ee8062800f002c00d800505860afc14a87a1000e04c41b0400b865e01c2004c725272e001600286650e4a002c40a400580120cbc155801b00420014008c0170c3e3ae47338eab0bc60432005c00b0012004c00891f28027002c317800905f60084872908700f60cbc1968b290386270c02982c10fe20ba40098bf517da4bdc09d86a28023124404c400b800200242da800b04f200541f480571386013c196810b1c36308461684550021002e0048021003a007c00587f1038a0384031832e803b00243528021003a03d4005401f8132) (ReplayFast.packedGroup 2 0x32001c0048069000e00140008015002e009c1db87a301ea0f6c0118003001d002600383b70009001e038832d0072002c00d800705aa0aac00b861f0022399c75c8009006e051c14a911d1cf9002600b861f0022399c75c8e8322b200dc10181470ede)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30693 : (runProg 6 (evenMask 217) (s30693,get4 s30693 0) p30693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h76 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z7736 u108 108),(R u1 Z3 1)⟩,⟨(R u18 Z879 18),(R (R Z5024 u38 38) u76 76),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z1892 u38 38),(R (R Z5766 u36 36) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6620,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3886,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,(R Z5188 u124 124),Z1235,Z1235⟩,⟨Z2135,Z5990,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6811 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4508 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,(R (R Z5337 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u106 Z2380 106),(R Z6288 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z7335,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4862 u36 36),Z691,Z691⟩,⟨Z1553,(R (R Z5533 u38 38) u96 96),Z1553,Z1553⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6496,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3506,(R Z7632 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7824 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z961,(R Z5053 u76 76),Z961,Z961⟩,⟨Z1920,(R Z5790 u38 38),Z1920,Z1920⟩,⟨Z2862,(R Z6654 u108 108),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z239 65),(R Z4106 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1282,(R (R Z5224 u84 84) u96 96),Z1282,Z1282⟩,⟨Z2214,Z6040,Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z6835,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4616 u38 38) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R (R Z5360 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7423,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4919 u76 76) u124 124),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5615 u36 36) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6531,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7652,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5084 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2003,(R (R Z5814 u38 38) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2946 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,(R (R Z4212 u84 84) u96 96),Z295,Z295⟩,⟨(R u74 Z1317 74),(R (R Z5276 u36 36) u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2295,(R Z6084 u108 108),Z2295,Z2295⟩,⟨Z3194,Z6938,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4716 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1479,Z1479⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6424 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3359,(R Z7463 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2668 u36 36),Z6556,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,(R Z7678 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z5153 u36 36),Z1142,Z1142⟩,⟨(R Z2055 u36 36),(R Z5855 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2991 u42 42),Z6719,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4290 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5314 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2347,Z6256,Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z7002 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R (R Z4785 u22 22) u86 86),Z618,Z618⟩,⟨Z1510,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6462,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7583 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R Z4987 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5738 u96 96),Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6587,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3670,(R (R Z7713 u104 104) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R (R Z7749 u104 104) u108 108),(R u1 Z8 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5030 u76 76),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1897,(R Z5776 u36 36),Z1897,Z1897⟩,⟨(R u63 Z2824 63),(R Z6631 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4056 u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1247,Z1247⟩,⟨(R u106 Z2170 106),(R Z6003 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3082,Z6819,Z3082,Z3082⟩⟩,⟨⟨Z406,(R Z4566 u36 36),Z406,Z406⟩,⟨Z1401,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1401,Z1401⟩,⟨Z2384,Z6300,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7341 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4868 u38 38),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5550 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6508 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,Z7637,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7828 u104 104) u118 118),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R (R Z5794 u38 38) u124 124),Z1957,Z1957⟩,⟨(R Z2881 u24 24),Z6660,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4128 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1287,(R (R Z5245 u84 84) u124 124),Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z6059,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6841 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4636,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7429 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z721,(R (R Z4924 u76 76) u84 84),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6538,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7658 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5105 u36 36),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),Z5824,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6691,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4259 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u74 Z1324 74),(R (R Z5282 u38 38) u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2318,(R Z6095 u118 118),Z2318,Z2318⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4734 u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1491,Z1491⟩,⟨(R (R Z2505 u104 104) u108 108),Z6436,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3380,Z7467,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R Z5714 u36 36) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6563 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,Z7684,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,⟨(R u88 Z1158 88),(R Z5157 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R Z5864 u124 124),Z2096,Z2096⟩,⟨Z3009,Z6767,Z3009,Z3009⟩⟩,⟨⟨Z349,(R (R Z4300 u22 22) u86 86),Z349,Z349⟩,⟨Z1377,(R (R (R Z5318 u22 22) u38 38) u86 86),Z1377,Z1377⟩,⟨Z2358,(R Z6266 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4790 u22 22) u38 38) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2532 113),Z6472,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z7604,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5008 u76 76) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1847,(R Z5749 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2717 49),(R Z6595 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3690,(R Z7717 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3739,(R Z7753 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨Z934,(R Z5042 u76 76),Z934,Z934⟩,⟨Z1905,(R Z5780 u36 36),Z1905,Z1905⟩,⟨(R u127 Z2840 127),(R Z6639 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4072 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u17 17),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6012 u108 108),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3087,Z6826,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R Z4576 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R (R Z5349 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2388,Z6308,Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R Z7355 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u74 Z704 74),Z4890,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1627 u24 24),(R (R Z5598 u36 36) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),Z6518,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R Z7641 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R (R Z7832 u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R u18 Z974 18),(R (R Z5074 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1972 u104 104),(R (R Z5805 u38 38) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6668 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4168,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u18 Z1293 18),(R (R Z5264 u84 84) u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2241,Z6064,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z6866 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4680,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1447,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,(R Z7439 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4929 u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5654 u38 38) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6543 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7665 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1069,Z5134,Z1069,Z1069⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨Z2965,Z6699,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u74 Z1333 74),(R (R Z5290 u84 84) u124 124),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2330,Z6236,Z2330,Z2330⟩,⟨Z3222,(R Z6977 u108 108),Z3222,Z3222⟩⟩,⟨⟨Z583,(R (R Z4742 u38 38) u76 76),Z583,Z583⟩,⟨Z1497,(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7567,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z5719 u38 38) u96 96),Z1796,Z1796⟩,⟨(R Z2694 u124 124),Z6568,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3645,(R Z7692 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3868,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1171,(R (R Z5163 u38 38) u124 124),Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z5942,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨Z368,(R (R Z4310 u22 22) u86 86),Z368,Z368⟩,⟨Z1388,(R (R Z5327 u22 22) u86 86),Z1388,Z1388⟩,⟨(R Z2372 u38 38),(R Z6274 u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3250 127),Z7296,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4827 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1533,(R (R Z5414 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2536 113),Z6482,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z7615 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5015 u36 36) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5757 u36 36) u38 38),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6603 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3696,(R Z7724 u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,(R Z7800 u104 104),(R u65 Z22 65)⟩,⟨(R Z939 u17 17),(R Z5047 u76 76),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1912,(R (R Z5784 u36 36) u124 124),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4086 u38 38) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1265,Z1265⟩,⟨Z2189,(R Z6024 u118 118),Z2189,Z2189⟩,⟨Z3095,Z6830,Z3095,Z3095⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4600 u38 38),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1409,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1409,Z1409⟩,⟨(R u106 Z2392 106),Z6316,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3271 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1631 u24 24),(R (R Z5606 u96 96) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6526 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R Z7647 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z984 18),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5809 u38 38) u124 124),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6675 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z286,(R Z4184 u124 124),Z286,Z286⟩,⟨(R u18 Z1303 18),(R (R Z5271 u36 36) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2261,Z6079,Z2261,Z2261⟩,⟨Z3175,(R (R Z6876 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4696,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1465,Z1465⟩,⟨Z2471,Z6412,Z2471,Z2471⟩,⟨Z3328,(R Z7446 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1750,Z5683,Z1750,Z1750⟩,⟨Z2654,Z6548,Z2654,Z2654⟩,⟨Z3617,(R (R Z7671 u104 104) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R Z5144 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R Z5833 u124 124),Z2050,Z2050⟩,⟨Z2987,Z6707,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4278 u22 22) u38 38) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1345,(R (R Z5308 u84 84) u124 124),Z1345,Z1345⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z6987 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4758 u36 36),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1503,(R (R Z5396 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6454,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3433,(R Z7573 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4977 u76 76) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,(R (R Z5724 u38 38) u96 96),Z1800,Z1800⟩,⟨(R (R Z2698 u84 84) u124 124),Z6579,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3661,Z7702,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3880,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5168,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),Z5980,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),Z6785,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4436 u38 38),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1393,(R (R Z5332 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2376,Z6283,Z2376,Z2376⟩,⟨(R u127 Z3254 127),Z7331,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4855 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5510 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2541,Z6490,Z2541,Z2541⟩,⟨Z3496,(R Z7623 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5019 u36 36) u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5762 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2774 u38 38),(R Z6611 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3703,(R Z7728 u118 118),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R Z7741 u104 104),(R u1 Z4 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5025 u38 38) u76 76),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1893 u38 38),(R Z5767 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6624 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z194,(R (R Z3986 u22 22) u86 86),Z194,Z194⟩,⟨Z1236,Z5189,Z1236,Z1236⟩,⟨(R u106 Z2167 106),Z5991,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3068 u124 124),(R Z6813 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4510,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1398,Z1398⟩,⟨(R u106 Z2381 106),Z6290,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3259 127),(R Z7336 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4863 u36 36),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5540 u96 96) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6500,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z7633,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,(R Z5791 u38 38),Z1922,Z1922⟩,⟨Z2871,(R Z6655 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z244,(R Z4108 u76 76),Z244,Z244⟩,⟨Z1283,(R Z5234 u84 84),Z1283,Z1283⟩,⟨Z2229,Z6052,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6836,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4620 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z7424,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4920 u76 76),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5623 u38 38) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6532,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,(R Z7653 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3811,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1038,(R (R Z5085 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2015,(R Z5815 u38 38),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4248 u84 84) u124 124),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1318,(R (R Z5277 u38 38) u84 84),Z1318,Z1318⟩,⟨Z2300,Z6087,Z2300,Z2300⟩,⟨Z3195,(R Z6964 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4720,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),Z1480,Z1480⟩,⟨(R (R Z2502 u104 104) u108 108),Z6428,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3372,Z7464,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),(R (R Z5709 u36 36) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2669,Z6559,Z2669,Z2669⟩,⟨Z3633,(R Z7679 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R Z1153 u24 24),(R Z5154 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5856,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),Z6720,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4294 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z5315 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7016 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4786 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5407 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6464,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7587,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4989 u76 76) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1814,(R Z5742 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,(R Z7714 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7750 u104 104),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5031 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1899,(R (R Z5777 u36 36) u124 124),Z1899,Z1899⟩,⟨(R u63 Z2826 63),(R Z6632 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1248,Z1248⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6004 u104 104),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3084,Z6821,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z420 1),(R Z4568 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1402,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1402,Z1402⟩,⟨(R u106 Z2385 106),Z6301,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3264,Z7343,Z3264,Z3264⟩⟩,⟨⟨(R Z697 u10 10),(R Z4870 u38 38),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5562,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6512,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3521,(R Z7638 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7829 u104 104),(R u65 Z32 65)⟩,⟨Z969,(R Z5069 u84 84),Z969,Z969⟩,⟨Z1959,(R Z5802 u38 38),Z1959,Z1959⟩,⟨(R Z2884 u24 24),Z6663,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4142,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1288,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1288,Z1288⟩,⟨(R Z2237 u108 108),Z6060,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6858 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4674,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R Z5641 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6539,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7660 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1049 u17 17),Z5114,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2025 u104 104),Z5825,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6692,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z4260 u22 22) u86 86),Z300,Z300⟩,⟨(R u74 Z1326 74),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2319,Z6099,Z2319,Z2319⟩,⟨Z3200,Z6973,Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6440,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R (R Z7469 u104 104) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5715 u36 36) u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2673 u36 36),(R Z6564 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R Z7685 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1159 88),(R Z5159 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),Z5910,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),Z6768,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,(R (R Z4302 u22 22) u86 86),Z353,Z353⟩,⟨Z1381,(R (R Z5323 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2364,(R Z6268 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7021 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4795 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),(R (R Z5411 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2533 113),(R Z6474 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z7607 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1848,(R (R Z5753 u36 36) u38 38),Z1848,Z1848⟩,⟨(R u49 Z2719 49),(R Z6596 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,(R Z7718 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7754 u108 108),(R u65 Z19 65)⟩,⟨Z935,(R Z5043 u76 76),Z935,Z935⟩,⟨Z1906,(R (R Z5781 u36 36) u124 124),Z1906,Z1906⟩,⟨(R u127 Z2841 127),(R Z6640 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4076 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u17 17),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6016,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3091,(R Z6827 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4584 u36 36) u124 124),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1406,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1406,Z1406⟩,⟨Z2389,Z6310,Z2389,Z2389⟩,⟨(R u63 Z3268 63),(R Z7363 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z705,(R Z4892 u124 124),Z705,Z705⟩,⟨(R Z1628 u24 24),(R (R Z5599 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z6519,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3538,Z7642,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3774,(R Z7836 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨Z978,(R (R Z5075 u22 22) u86 86),Z978,Z978⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5806 u38 38),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2912,Z6671,Z2912,Z2912⟩⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨Z1295,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1295,Z1295⟩,⟨Z2248,Z6067,Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4688 u124 124),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1452,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1452,Z1452⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨Z3324,Z7441,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4933 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5659 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2645,(R Z6544 u104 104),Z2645,Z2645⟩,⟨Z3614,(R (R Z7668 u104 104) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),Z5137,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨Z2969,Z6700,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1336 u82 82),(R Z5298 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2338,Z6242,Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z6979,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z585,(R (R Z4749 u76 76) u124 124),Z585,Z585⟩,⟨Z1499,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6447,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7568,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),(R Z4966 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R (R Z5721 u38 38) u96 96),Z1797,Z1797⟩,⟨(R (R Z2695 u84 84) u124 124),Z6572,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3647,Z7694,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨Z1181,(R Z5164 u38 38),Z1181,Z1181⟩,⟨Z2109,Z5955,Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R Z6777 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4336 u38 38),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1389,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1389,Z1389⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6276 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z7299,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4836 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6484,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7617 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5016 u36 36) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5758 u36 36) u38 38),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R Z6604 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,(R (R Z7725 u108 108) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7802 u104 104),(R u65 Z23 65)⟩,⟨(R Z940 u17 17),(R (R Z5049 u76 76) u124 124),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1917,(R Z5785 u36 36),Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4088 u38 38) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1268,Z1268⟩,⟨Z2191,Z6027,Z2191,Z2191⟩,⟨Z3096,(R Z6832 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4604 u38 38),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1410,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1410,Z1410⟩,⟨(R u106 Z2393 106),Z6318,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3272 63),(R Z7389 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4910 u76 76) u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5609 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6527 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7648,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3797,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z5080 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1977,(R Z5810 u38 38),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6676 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z288,Z4186,Z288,Z288⟩,⟨(R u18 Z1306 18),(R (R Z5273 u36 36) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6080,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3177,Z6920,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4698,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1470,Z1470⟩,⟨Z2477,Z6416,Z2477,Z2477⟩,⟨Z3351,Z7453,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨Z2656,(R Z6551 u108 108),Z2656,Z2656⟩,⟨Z3618,(R Z7672 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5148 u36 36) u38 38),Z1075,Z1075⟩,⟨(R (R Z2051 u36 36) u38 38),Z5834,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2988 u42 42),Z6708,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4280 u22 22) u38 38) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5309 u84 84),Z1364,Z1364⟩,⟨Z2343,Z6250,Z2343,Z2343⟩,⟨(R Z3228 u118 118),Z6989,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z589 u10 10),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1504,(R (R Z5403 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6455,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z7575,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4980 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5726 u96 96),Z1808,Z1808⟩,⟨(R (R Z2699 u84 84) u124 124),Z6580,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3663,(R Z7707 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5178,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5982,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z6786 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4456,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,(R (R Z5334 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2377,Z6284,Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z7332,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4857 u96 96) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u96 96),(R Z5519 u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2542 49),Z6492,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7626 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5020 u36 36) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5763 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2775 u22 22),(R Z6612 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R Z7730 u118 118),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R Z7743 u108 108),(R u1 Z5 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5026 u38 38) u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1894 u38 38),(R Z5774 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6627,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4016 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1241,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1241,Z1241⟩,⟨(R u106 Z2168 106),Z5992,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3074,Z6817,Z3074,Z3074⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4548 u96 96) u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1399,(R (R Z5339 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2382,Z6291,Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R Z7338 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4864 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5541 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6504,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3512,Z7635,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7826 u104 104) u108 108),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R (R Z5063 u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z5792 u38 38),Z1923,Z1923⟩,⟨Z2873,(R Z6656 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z247,(R (R Z4116 u76 76) u124 124),Z247,Z247⟩,⟨Z1285,(R (R Z5236 u84 84) u96 96),Z1285,Z1285⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6837 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4626,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5362 u22 22) u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z7426,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u74 Z716 74),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7655 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2016,(R (R Z5816 u38 38) u124 124),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6686 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4254 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u74 Z1320 74),(R (R Z5279 u38 38) u84 84),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2312,Z6088,Z2312,Z2312⟩,⟨Z3196,Z6970,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4726,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1481,Z1481⟩,⟨(R Z2503 u108 108),(R Z6430 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3375,Z7465,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R (R Z5712 u36 36) u96 96),Z1761,Z1761⟩,⟨(R Z2670 u36 36),Z6560,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R (R Z7680 u108 108) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5155 u36 36) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R u106 Z3001 106),(R Z6724 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4296 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1375,Z1375⟩,⟨Z2351,Z6262,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5408 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z6467 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7590 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,(R Z5747 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6591,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R Z7715 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7751 u104 104),(R u1 Z12 1)⟩,⟨Z917,(R Z5032 u76 76),Z917,Z917⟩,⟨Z1900,(R Z5778 u36 36),Z1900,Z1900⟩,⟨(R u127 Z2834 127),(R (R Z6635 u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1256 u17 17),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6008,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3085,(R Z6822 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z421 1),(R Z4570 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1403,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1403,Z1403⟩,⟨(R u106 Z2386 106),Z6302,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3265 63),(R Z7348 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4871 u38 38),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5572,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6514 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7830 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u18 Z972 18),(R Z5072 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1968,(R Z5803 u38 38),Z1968,Z1968⟩,⟨(R u88 Z2892 88),Z6664,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4146 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u18 Z1290 18),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2238 u108 108),Z6062,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u74 Z502 74),Z4676,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5367 u22 22) u86 86) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7432 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5648 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R Z7662 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R Z5128 u36 36),Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z5826 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6695 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4262 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1327,(R (R Z5284 u38 38) u84 84),Z1327,Z1327⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨Z3201,Z6974,Z3201,Z3201⟩⟩,⟨⟨Z573,(R Z4738 u76 76),Z573,Z573⟩,⟨Z1495,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z6443 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,(R Z7471 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5716 u36 36) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,Z6566,Z2679,Z2679⟩,⟨Z3642,Z7686,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5160 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z5915,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),(R Z6772 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z357,(R (R (R Z4306 u22 22) u86 86) u124 124),Z357,Z357⟩,⟨Z1382,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),Z6270,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R Z7034 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),(R (R Z5412 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2534 113),(R Z6476 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1854,(R (R Z5755 u36 36) u38 38),Z1854,Z1854⟩,⟨(R u113 Z2738 113),Z6599,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3692,Z7720,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R Z7759 u108 108),(R u65 Z20 65)⟩,⟨Z936,(R Z5044 u76 76),Z936,Z936⟩,⟨Z1907,(R Z5782 u36 36),Z1907,Z1907⟩,⟨(R u127 Z2846 127),(R Z6643 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4080 u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1262,Z1262⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6020,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3093,Z6828,Z3093,Z3093⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4592 u38 38),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1407,(R (R Z5351 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2390,Z6311,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,Z4894,Z706,Z706⟩,⟨Z1629,(R Z5600 u96 96),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u118 118),Z6520,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3540,(R Z7645 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R (R Z5077 u22 22) u86 86) u96 96),Z979,Z979⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5807 u38 38),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z6672,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z277,Z4176,Z277,Z277⟩,⟨(R u18 Z1297 18),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2249,Z6068,Z2249,Z2249⟩,⟨(R u127 Z3165 127),(R Z6868 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4692,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1456,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1456,Z1456⟩,⟨Z2465,Z6410,Z2465,Z2465⟩,⟨Z3325,(R Z7442 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5671 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3615,(R Z7669 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R Z5138 u36 36) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2039,(R Z5830 u124 124),Z2039,Z2039⟩,⟨Z2978,(R Z6703 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4274 u22 22) u36 36) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5303 u84 84),Z1341,Z1341⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨(R Z3225 u118 118),(R Z6980 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4752 u22 22) u86 86),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1500,(R (R Z5393 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2516 49),Z6448,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3405,Z7569,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4968 u76 76) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R (R Z5722 u38 38) u96 96),Z1798,Z1798⟩,⟨(R Z2696 u84 84),(R Z6575 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3649,(R Z7698 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z180,Z3875,Z180,Z180⟩,⟨(R u88 Z1218 88),Z5166,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),Z5968,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),Z6781,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4388 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1390,Z1390⟩,⟨(R (R Z2374 u38 38) u42 42),Z6278,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7320,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4849 u36 36) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1545,(R (R Z5416 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2538 113),(R Z6487 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7618 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5017 u36 36) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1867 u104 104),(R (R (R Z5759 u36 36) u38 38) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2745 113),Z6608,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,(R Z7726 u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3747,(R Z7811 u108 108),(R u65 Z24 65)⟩,⟨(R Z941 u17 17),(R Z5050 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1918,(R (R Z5786 u36 36) u124 124),Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z6651 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4098 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1273,Z1273⟩,⟨Z2197,Z6028,Z2197,Z2197⟩,⟨Z3097,Z6833,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z446 65),(R Z4608 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R (R Z5355 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2394,(R Z6323 u104 104),Z2394,Z2394⟩,⟨(R u63 Z3273 63),Z7415,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z711,(R Z4916 u76 76),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5613 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6528 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3557,Z7649,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z986 18),(R (R Z5082 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1978,(R (R Z5812 u38 38) u124 124),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6680 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z291,Z4188,Z291,Z291⟩,⟨(R Z1311 u10 10),(R (R Z5274 u36 36) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6082 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3182,(R Z6925 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z525 15),Z4706,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1471,Z1471⟩,⟨Z2478,Z6420,Z2478,Z2478⟩,⟨Z3352,(R Z7461 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),Z5701,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R Z6552 u108 108),Z2658,Z2658⟩,⟨Z3619,(R Z7673 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R Z5149 u36 36),Z1129,Z1129⟩,⟨(R (R Z2052 u36 36) u38 38),Z5853,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2989 u42 42),(R Z6711 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4282 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5312 u84 84) u124 124),Z1366,Z1366⟩,⟨Z2344,Z6252,Z2344,Z2344⟩,⟨(R Z3229 u118 118),(R Z6990 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z590,(R (R Z4773 u84 84) u96 96),Z590,Z590⟩,⟨Z1506,(R (R Z5404 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6456,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7577,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4982 u38 38) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5727 u96 96),Z1809,Z1809⟩,⟨Z2700,(R Z6583 u108 108),Z2700,Z2700⟩,⟨Z3665,Z7709,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3882,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5179,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),Z5984,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z6788 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4464 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1395,(R (R Z5335 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2378,(R Z6286 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z7333,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R (R Z4859 u36 36) u38 38),Z669,Z669⟩,⟨(R (R Z1550 u86 86) u96 96),Z5531,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),Z6494,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5021 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5764 u36 36),Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z6615,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3716,Z7731,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7748 u104 104),(R u1 Z7 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z5027 u38 38) u76 76) u124 124),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1896 u38 38),(R Z5775 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4052 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1242,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1242,Z1242⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5996,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3075,Z6818,Z3075,Z3075⟩⟩,⟨⟨(R Z401 u104 104),(R Z4550 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R (R Z5340 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2383,Z6292,Z2383,Z2383⟩,⟨(R u127 Z3261 127),Z7340,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z4865 u36 36),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5546 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6507 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3517,(R Z7636 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R Z7827 u104 104),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5064 u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,(R Z5793 u38 38),Z1955,Z1955⟩,⟨Z2876,Z6659,Z2876,Z2876⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4126 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1286,(R (R Z5237 u36 36) u84 84),Z1286,Z1286⟩,⟨Z2235,Z6056,Z2235,Z2235⟩,⟨(R u127 Z3151 127),Z6838,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4634,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6336,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7427 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z717,(R (R Z4923 u76 76) u84 84),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5630 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6536,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3577,Z7657,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3816,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5087 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2019,Z5823,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6688 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4258 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1321,(R (R Z5281 u38 38) u84 84),Z1321,Z1321⟩,⟨Z2316,Z6092,Z2316,Z2316⟩,⟨Z3197,Z6971,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4733 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1482,Z1482⟩,⟨(R Z2504 u104 104),(R Z6432 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3378,(R Z7466 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5713 u36 36) u96 96),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6562 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,(R Z7681 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨(R u88 Z1156 88),(R Z5156 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,Z5863,Z2095,Z2095⟩,⟨(R u106 Z3008 106),(R Z6726 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4298 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1376,Z1376⟩,⟨Z2352,Z6264,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z7019 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,(R (R Z5409 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6468 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5004 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R (R Z5748 u96 96) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6592,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3689,(R (R Z7716 u104 104) u118 118),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R (R Z7752 u104 104) u118 118),(R u1 Z14 1)⟩,⟨Z922,(R (R Z5034 u76 76) u124 124),Z922,Z922⟩,⟨Z1901,(R Z5779 u36 36),Z1901,Z1901⟩,⟨(R u127 Z2837 127),(R (R Z6636 u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4068 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1257 u17 17),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u106 Z2179 106),(R Z6011 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3086,(R Z6824 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z4574 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,(R (R Z5348 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u106 Z2387 106),Z6304,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3266 63),Z7350,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4874 u38 38) u124 124),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5573,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6516 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,Z7640,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7831 u104 104),Z35⟩,⟨(R u18 Z973 18),(R (R Z5073 u22 22) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5804 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z6667 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4156 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1292,(R (R Z5260 u84 84) u96 96),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6063,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6865 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4678,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5369 u22 22) u86 86) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6402,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z7436,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5653 u36 36) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R Z6541 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,Z7664,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R Z5129 u38 38),Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z5827,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R Z6696 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4266 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1330 74),(R Z5288 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2329,Z6234,Z2329,Z2329⟩,⟨Z3213,(R Z6975 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z582,(R (R Z4740 u76 76) u96 96),Z582,Z582⟩,⟨Z1496,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z6444 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z7473 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R (R Z5717 u38 38) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2685,Z6567,Z2685,Z2685⟩,⟨Z3644,(R Z7690 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1162 88),(R Z5161 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z5938,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3013 u124 124),(R Z6774 u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z366,(R (R (R Z4308 u22 22) u86 86) u124 124),Z366,Z366⟩,⟨Z1387,(R (R Z5326 u22 22) u86 86),Z1387,Z1387⟩,⟨(R (R Z2370 u38 38) u42 42),Z6272,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),Z7295,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4798 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1532,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1532,Z1532⟩,⟨(R u113 Z2535 113),Z6480,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R (R Z7613 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5013 u36 36) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1860,(R (R Z5756 u36 36) u38 38),Z1860,Z1860⟩,⟨(R u113 Z2739 113),Z6600,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3694,(R Z7723 u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R Z7766 u118 118),(R u65 Z21 65)⟩,⟨(R Z938 u17 17),(R Z5046 u76 76),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1911,(R Z5783 u36 36),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6644 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4084 u36 36) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1264,Z1264⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6023 u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3094,Z6829,Z3094,Z3094⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4598 u38 38),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1408,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1408,Z1408⟩,⟨(R u106 Z2391 106),Z6312,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3270 63),(R Z7380 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4899 u124 124),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1630 u24 24),(R Z5604 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6524,Z2594,Z2594⟩,⟨Z3542,Z7646,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3794,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z980,(R (R (R Z5078 u22 22) u36 36) u86 86),Z980,Z980⟩,⟨(R Z1975 u118 118),(R Z5808 u38 38),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2921 49),(R Z6674 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z4178,Z284,Z284⟩,⟨(R u18 Z1299 18),(R (R Z5269 u36 36) u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2252,(R Z6075 u104 104),Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R Z6875 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4694,Z512,Z512⟩,⟨Z1464,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1464,Z1464⟩,⟨Z2469,Z6411,Z2469,Z2469⟩,⟨Z3326,Z7445,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1749 106),(R Z5679 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2652,Z6547,Z2652,Z2652⟩,⟨Z3616,(R Z7670 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R Z5139 u38 38) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,Z5831,Z2040,Z2040⟩,⟨(R Z2986 u42 42),(R Z6704 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z5306 u84 84),Z1343,Z1343⟩,⟨Z2341,Z6246,Z2341,Z2341⟩,⟨Z3226,(R Z6985 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z587 u10 10),(R Z4757 u96 96),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1501,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6450,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R Z7571 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4970 u38 38) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R (R (R Z5723 u38 38) u96 96) u124 124),Z1799,Z1799⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6576 u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3651,(R Z7700 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5167,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2112 106),Z5972,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6782,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4428 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,(R (R (R Z5331 u22 22) u38 38) u86 86),Z1392,Z1392⟩,⟨(R u106 Z2375 106),Z6280,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3253 127),Z7321,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4850 u38 38) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5417 u22 22) u86 86) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6488 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7622,Z3495,Z3495⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5018 u36 36) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1868 u108 108),(R (R Z5760 u36 36) u38 38),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2750 u118 118),(R Z6610 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3701,Z7727,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7818 u104 104) u108 108),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5052 u76 76) u124 124),Z960,Z960⟩,⟨Z1919,(R Z5787 u36 36),Z1919,Z1919⟩,⟨Z2859,(R Z6652 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R Z4100 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1277,Z1277⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z3124,(R Z6834 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4612 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5359 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2398,(R Z6324 u104 104),Z2398,Z2398⟩,⟨(R u63 Z3274 63),Z7422,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,(R Z4917 u76 76),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5614 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6530,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R Z7650 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3800,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z995 u24 24),(R (R Z5083 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2001,(R Z5813 u38 38),Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1315,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1315,Z1315⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6083 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3188,Z6934,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z531 15),Z4708,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1478,Z1478⟩,⟨Z2479,(R Z6423 u104 104),Z2479,Z2479⟩,⟨Z3357,Z7462,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),Z5704,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,Z6555,Z2665,Z2665⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R Z5152 u36 36),Z1141,Z1141⟩,⟨(R (R Z2053 u36 36) u38 38),Z5854,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2990 u42 42),(R Z6712 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4284 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5313 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2345,Z6254,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z6994 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z4782 u84 84) u124 124),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1507,(R (R Z5405 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6460,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z7581 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4983 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R (R Z5730 u96 96) u124 124),Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6584 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3666,(R Z7712 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3885,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5182,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2122,Z5988,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6807,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R Z4470 u96 96),Z390,Z390⟩,⟨Z1396,(R (R Z5336 u22 22) u86 86),Z1396,Z1396⟩,⟨(R u106 Z2379 106),(R Z6287 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3257 127),Z7334,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4860 u36 36),Z671,Z671⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5532 u36 36) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2544 49),Z6495,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z7631,Z3505,Z3505⟩⟩,⟨⟨(R u18 Z878 18),(R (R Z5023 u38 38) u76 76),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1885,(R Z5765 u36 36),Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),Z6616,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3719,(R Z7734 u104 104),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30693 ok30693)
