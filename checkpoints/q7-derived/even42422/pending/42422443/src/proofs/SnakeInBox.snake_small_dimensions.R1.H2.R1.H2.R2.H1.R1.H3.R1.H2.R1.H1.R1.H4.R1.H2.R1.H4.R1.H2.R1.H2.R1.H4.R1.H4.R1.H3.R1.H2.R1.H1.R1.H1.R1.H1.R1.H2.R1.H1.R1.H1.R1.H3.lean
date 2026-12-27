import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s16350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95665565057068) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 936856480001851428) (lf 26940786663433) (lf 26940786663433)) (lf 102158438020456222141603906) (lf 3285391)) (node (node (lf 756683911430455428) (lf 981894675969933364) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189333009) (lf 846777889042399280) (lf 26941189333009) (lf 26941189333009)) (lf 778319) (lf 100066497396790)) (node (node (lf 936836693155233932) (lf 846751500763267080) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515702) (lf 9002893916859104002108) (lf 1515702) (lf 1515702)) (lf 7852679251) (lf 79172890787856)) (node (node (lf 88521223348365) (lf 1062926485121990668) (lf 88521223348365) (lf 88521223348365)) (lf 954873085387358340) (lf 3162407) (lf 10469408796))) (node (node (node (lf 1335435) (lf 12482723884) (lf 1335435) (lf 1335435)) (node (lf 12349415590) (lf 129749620686884) (lf 12349415590) (lf 12349415590)) (lf 64327672045589) (lf 756694357259911184)) (node (node (lf 11476885643) (lf 900822188377571386) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1062952873400696880) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1876131) (lf 14228676692)) (node (node (lf 14161436819) (lf 114358336749576) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 120959433146436) (lf 1548349) (lf 1548349)) (lf 8121147479) (lf 92367298560024)) (node (node (lf 1319063) (lf 7231970434992514236436) (lf 1319063) (lf 1319063)) (lf 40136939708425) (lf 3424567) (lf 10469769244))) (node (node (node (lf 13221568645) (lf 786476) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 114360350015526) (lf 33538393350187) (lf 33538393350187)) (lf 12617996332616565440534) (lf 13087211544)) (node (node (lf 3154255887) (lf 116561655005256) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 14093533232) (lf 64324987297813) (lf 64324987297813)) (lf 7315693605) (lf 79171279847440)) (node (node (lf 5838675991) (lf 765688905688498188) (lf 5838675991) (lf 5838675991)) (lf 68723839311901) (lf 3219847) (lf 100059182432280)) (node (node (lf 1335331) (lf 846770192460890148) (lf 1335331) (lf 1335331)) (lf 114362699792520) (lf 3342661) (lf 783718700582027304))) (node (node (node (lf 13356032135) (lf 95665833639982) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 103365502009386) (lf 59926403915789) (lf 59926403915789)) (lf 53332555817045) (lf 102265520603180)) (node (node (lf 44531361882121) (lf 630578717843881992) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 846777891995222072) (lf 66524279136309) (lf 66524279136309)) (lf 13282196222757367775272) (lf 79168327221264)) (node (node (lf 12550643867) (lf 101164465455116) (lf 12550643867) (lf 12550643867)) (lf 11806208975238511067168) (lf 3277077) (lf 983064)) (node (node (lf 88859811120682653817520134) (lf 990889780730806308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 113813078204559) (lf 3318163) (lf 92365419708456)))) (node (node (node (node (lf 155655) (lf 109955995041836) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 1098986069003108388) (lf 57727112241161) (lf 57727112241161)) (lf 118211795902611) (lf 3375481)) (node (node (lf 900812294115631238) (lf 786484) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737416605713) (lf 936849882931986480) (lf 35737416605713) (lf 35737416605713)) (lf 1585320401457250336) (lf 102265521143866)) (node (node (lf 1812111379) (lf 990866690986606600) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 909830485801779260) (lf 1531963) (lf 1531963)) (lf 16309182643) (lf 9664462864)) (node (node (lf 121506840682637) (lf 846758097832935444) (lf 121506840682637) (lf 121506840682637)) (lf 47834058006599) (lf 3162411) (lf 837755296893321244))) (node (node (node (lf 7158066364012550996100) (lf 524332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 846767993437683750) (lf 1400875) (lf 1400875)) (lf 134704470319301) (lf 89619862126608)) (node (node (lf 9887652997286160605194) (lf 954873077803057216) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64325524299827) (lf 13153894448) (lf 64325524299827) (lf 64325524299827)) (lf 1990891) (lf 117658683703382)) (node (node (lf 46732801155093) (lf 6936642381429482881036) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 9003074065242245660740) (lf 68723839311931) (lf 68723839311931)) (lf 1693419988264484920) (lf 4295327768)) (node (node (lf 87971266216078) (lf 9002857866071852417044) (lf 87971266216078) (lf 87971266216078)) (lf 57729796874309) (lf 3350935) (lf 819747494782402600))) (node (node (node (lf 1105927) (lf 116556286296108) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 846770192460939306) (lf 24741897609229) (lf 24741897609229)) (lf 14430027926) (lf 107212853116956)) (node (node (lf 9731956871) (lf 13422788680) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 16375513136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443613413) (lf 756683905725431824)) (node (node (lf 12282159239) (lf 801717702841729036) (lf 12282159239) (lf 12282159239)) (lf 68723570745373) (lf 3318163) (lf 8053489688)) (node (node (lf 417827) (lf 1062942977795899428) (lf 417827) (lf 417827)) (lf 129206509461643) (lf 3162443) (lf 11274715176))) (node (node (node (lf 40133852274697) (lf 11677728814) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 107763548586026) (lf 26941189349415) (lf 26941189349415)) (lf 68725718605853) (lf 10939531308)) (node (node (lf 82209907356971112272592904) (lf 747672307484622856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772715033) (lf 111063023042616) (lf 31339772715033) (lf 31339772715033)) (lf 7181262891) (lf 954842291477250064)) (node (node (lf 12550627467) (lf 846753702739410956) (lf 12550627467) (lf 12550627467)) (lf 614467) (lf 3490073) (lf 756690507627036700)) (node (node (lf 100616656707719) (lf 936849882931986468) (lf 100616656707719) (lf 100616656707719)) (lf 1712209) (lf 3473761) (lf 900812290893873192)))) (node (node (node (node (lf 1204357) (lf 100059853537324) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 13959299108) (lf 31338833158153) (lf 31338833158153)) (lf 8929206034056095482002) (lf 3539321)) (node (node (lf 5033385995) (lf 981884780365217846) (lf 5033385995) (lf 5033385995)) (node (lf 11215908654132681310224) (lf 1098979471933243440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 942187) (lf 113260637044800)) (node (node (lf 10134659219) (lf 101164197019656) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 134153036005436) (lf 103916399648939) (lf 103916399648939)) (lf 68727329169461) (lf 85766202163224)) (node (node (lf 121508719730829) (lf 828743699055116308) (lf 121508719730829) (lf 121508719730829)) (lf 127008023060679) (lf 3359023) (lf 900805692213428252))) (node (node (node (lf 4630585349) (lf 8053588012) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 1098969576328527910) (lf 102816082649227) (lf 102816082649227)) (lf 134704470204565) (lf 107214597963800)) (node (node (lf 86321394720901) (lf 13825065024) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286629) (lf 936857579513495600) (lf 33538930286629) (lf 33538930286629)) (lf 1990819) (lf 13087211616)) (node (node (lf 117108525670533) (lf 828739301008506892) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064438813) (lf 13288407110) (lf 33539064438813) (lf 33539064438813)) (lf 68727329366077) (lf 117653515894808)) (node (node (lf 6509830173) (lf 134150351650836) (lf 6509830173) (lf 6509830173)) (lf 12101532530700077023240) (lf 3473729) (lf 927833887449907240))) (node (node (node (lf 9597689991) (lf 8322482220) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 93465468076074) (lf 33538393350181) (lf 33538393350181)) (lf 121510733439179) (lf 92369915838504)) (node (node (lf 13892706443) (lf 14227865684) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 103366038880306) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 92368640737296)) (node (node (lf 31337759285257) (lf 891789696731316236) (lf 31337759285257) (lf 31337759285257)) (lf 532543) (lf 3211529) (lf 109955995140120)) (node (node (lf 29140078370853) (lf 107756703318052) (lf 29140078370853) (lf 29140078370853)) (lf 1053962173196812426) (lf 3490127) (lf 819747497601056808))) (node (node (node (lf 79791760605869319544422404) (lf 102261024309300) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218677297294) (lf 129753781469226) (lf 96218677297294) (lf 96218677297294)) (lf 68725718556701) (lf 11678277678)) (node (node (lf 114908697059469) (lf 846751500763168776) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023605) (lf 12348883000) (lf 66524816023605) (lf 66524816023605)) (lf 1941613) (lf 783705504295010320)) (node (node (lf 33537050976269) (lf 8707745985290935238668) (lf 33537050976269) (lf 33537050976269)) (lf 1663171) (lf 3359007) (lf 85766202294300)) (node (node (lf 8486285992611741450374) (lf 1098979471933243428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 53331750363153) (lf 3162467) (lf 11275075624)))) (node (node (node (node (lf 1204359) (lf 100063611633708) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 852004) (lf 57728186064937) (lf 57728186064937)) (lf 46734814781461) (lf 3416479)) (node (node (lf 11476770955) (lf 900819989085880374) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 936852081955274800) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1892581) (lf 10939727936)) (node (node (lf 12013723795) (lf 103363220307976) (lf 12013723795) (lf 12013723795)) (node (lf 103366643826858) (lf 9002902928456405270596) (lf 103366643826858) (lf 103366643826858)) (lf 134706416615636) (lf 819747494782369816)) (node (node (lf 270359) (lf 1062930883168043028) (lf 270359) (lf 270359)) (lf 8486466157489704943750) (lf 3162419) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 109959216431148) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 828753597881057318) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1098995421161226388) (lf 117660831105048)) (node (node (lf 85771571798154) (lf 8053850176) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325255864341) (lf 13556596784) (lf 64325255864341) (lf 64325255864341)) (lf 7047258181) (lf 756683904919994384)) (node (node (lf 954848892909928580) (lf 9395535884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738221977629) (lf 134154512400466) (lf 35738221977629) (lf 35738221977629)) (lf 14020088509751603462204) (lf 819750793317302296)) (node (node (lf 4362346513) (lf 11140382756) (lf 4362346513) (lf 4362346513)) (lf 114912455598217) (lf 3178821) (lf 783718698434543656))) (node (node (node (lf 11208351879) (lf 11677466670) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 6936777505910978658346) (lf 59927477755949) (lf 59927477755949)) (lf 120960977617050) (lf 92369916461096)) (node (node (lf 7600842263877932630150) (lf 983136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617260679318) (lf 134152364916786) (lf 100617260679318) (lf 100617260679318)) (lf 15503777959) (lf 756683908678221840)) (node (node (lf 10330428900450345582600) (lf 76972793659404) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738222010417) (lf 3244301) (lf 8053587992)) (node (node (lf 88255274414894044026257412) (lf 6979715108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 100949364644900102929432590) (lf 3342673) (lf 11274813480))) (node (node (node (lf 92918464454789) (lf 8053588020) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189365801) (lf 891810587452260400) (lf 26941189365801) (lf 26941189365801)) (lf 121510666338460) (lf 10939531316)) (node (node (lf 114909770817677) (lf 1062924286098178056) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023593) (lf 7305793462074738245692) (lf 66524816023593) (lf 66524816023593)) (lf 15906717924) (lf 900799095143661584)) (node (node (lf 86322065875085) (lf 8117504218126684389388) (lf 86322065875085) (lf 86322065875085)) (lf 11953940559313576148996) (lf 3227941) (lf 85769960390684)) (node (node (lf 26940786663461) (lf 12616957988) (lf 26940786663461) (lf 26940786663461)) (lf 14027448465) (lf 3309929) (lf 95661806960684))))) (node (node (node (node (node (lf 90117) (lf 95665833492524) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 13153894436) (lf 57727649128487) (lf 57727649128487)) (lf 102158438020455122562727954) (lf 3482023)) (node (node (lf 900799099506311300) (lf 109957605818420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622097) (lf 882806686598234160) (lf 35737416622097) (lf 35737416622097)) (lf 1585320401457348688) (lf 100066497658934)) (node (node (lf 936836693155233928) (lf 882780298319101960) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416630952) (lf 7674737350748855124028) (lf 12416630952) (lf 12416630952)) (lf 7852679219) (lf 79173159223312)) (node (node (lf 103914654638229) (lf 81367081975828) (lf 103914654638229) (lf 103914654638229)) (lf 1026930679425286276) (lf 3211559) (lf 963856087936040988))) (node (node (node (lf 1597579) (lf 963872580610506796) (lf 1597579) (lf 1597579)) (node (lf 11342758024) (lf 134148204068900) (lf 11342758024) (lf 11342758024)) (lf 64327135043605) (lf 89619861700624)) (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1098981670956531760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925351) (lf 1335392)) (node (node (lf 1220629) (lf 8117504215927661133832) (lf 1220629) (lf 1220629)) (node (lf 35738222026805) (lf 13154189380) (lf 35738222026805) (lf 35738222026805)) (lf 8121147447) (lf 95660598984728)) (node (node (lf 1319055) (lf 7674692292762348781588) (lf 1319055) (lf 1319055)) (lf 57729796874311) (lf 3506487) (lf 10469998620))) (node (node (node (lf 10000375941) (lf 983084) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 11140923430) (lf 26941055131661) (lf 26941055131661)) (lf 12618104422856248573974) (lf 10939760664)) (node (node (lf 5301739535) (lf 117661166649416) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 14764703792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852564549) (lf 79172890460176)) (node (node (lf 5838659603) (lf 6789167508031340363788) (lf 5838659603) (lf 5838659603)) (lf 33538661785629) (lf 3227907) (lf 4295393304)) (node (node (lf 303139) (lf 891806189405683748) (lf 303139) (lf 303139)) (lf 114362699776136) (lf 3162439) (lf 783718702192640040))) (node (node (node (lf 1122313) (lf 109962840309806) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 8707709972986590625834) (lf 59927477723149) (lf 59927477723149)) (lf 68725987057755) (lf 10939269164)) (node (node (lf 44533509398541) (lf 6936606350433440595976) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558569) (lf 9002857885863061717048) (lf 35737953558569) (lf 35737953558569)) (lf 13282196222757233557544) (lf 819734300642869264)) (node (node (lf 14698127515) (lf 8707691942095406694412) (lf 14698127515) (lf 14698127515)) (lf 1597507) (lf 3375385) (lf 756690502258327580)) (node (node (lf 100617059377319) (lf 1098976173398310948) (lf 100617059377319) (lf 100617059377319)) (lf 114363102478534) (lf 3375457) (lf 92367030321192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 426028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 936857579513495588) (lf 31339370061861) (lf 31339370061861)) (lf 120410819158163) (lf 3424633)) (node (node (lf 900812294115631236) (lf 983092) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35737416572945) (lf 12348489776) (lf 35737416572945) (lf 35737416572945)) (lf 843877) (lf 109962102112320)) (node (node (lf 3422724115) (lf 74773770403848) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 936852083566051388) (lf 33539064487979) (lf 33539064487979)) (lf 2007157) (lf 9664659472)) (node (node (lf 103914386137229) (lf 81370840072212) (lf 103914386137229) (lf 103914386137229)) (lf 98531217821735768226848834) (lf 3195179) (lf 7379535384781250838556))) (node (node (node (lf 1089541) (lf 113254932676652) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 891803990382477350) (lf 32438747504683) (lf 32438747504683)) (lf 117112149942421) (lf 92369915805720)) (node (node (lf 9887652997285959254020) (lf 109957605818432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 29140480991253) (lf 107759119401008) (lf 29140480991253) (lf 29140480991253)) (lf 1925315) (lf 117660831416406)) (node (node (lf 83418980840614172431630340) (lf 81373255860236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504365) (lf 114362497499206) (lf 33539064504365) (lf 33539064504365)) (lf 8389615707) (lf 109955994976280)) (node (node (lf 1318945) (lf 107762072190996) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 3375425) (lf 92363272060968))) (node (node (node (lf 2617319431) (lf 117655797940268) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 882798990016774186) (lf 59926403964965) (lf 59926403964965)) (lf 118211594469526) (lf 89620667170844)) (node (node (lf 11745239183) (lf 13825212494) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 129749620686896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906676933) (lf 6715371526736136437776)) (node (node (lf 14429642887) (lf 828739301008605196) (lf 14429642887) (lf 14429642887)) (lf 1548474) (lf 3350935) (lf 100059853537304)) (node (node (lf 1368227) (lf 97859890708516) (lf 1368227) (lf 1368227)) (lf 1053962173398212802) (lf 3195211) (lf 92367298658344))) (node (node (node (lf 40134926082057) (lf 100059853537332) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122169870) (lf 7674737340853250474026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 68725987057749) (lf 10939727916)) (node (node (lf 82209907429036952849072140) (lf 765686706262540296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279136297) (lf 114361557975096) (lf 66524279136297) (lf 66524279136297)) (lf 15906726091) (lf 79171280011280)) (node (node (lf 14698111115) (lf 8707709956493916209164) (lf 14698111115) (lf 14698111115)) (lf 680003) (lf 3244315) (lf 783712100156801052)) (node (node (lf 100617059360903) (lf 12348489764) (lf 100617059360903) (lf 100617059360903)) (lf 53331750412361) (lf 3490145) (lf 900812292504485928)))) (node (node (node (node (lf 1335429) (lf 900819985864507436) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 990906273405468708) (lf 57728185999397) (lf 57728185999397)) (lf 1744981) (lf 3187075)) (node (node (lf 5033517067) (lf 100062001102902) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 882808885621522480) (lf 1466419) (lf 1466419)) (lf 942147) (lf 117658683621440)) (node (node (lf 10403094675) (lf 828737105206640648) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9003002003250161090620) (lf 103916399648923) (lf 103916399648923)) (lf 112434676543674628493180980) (lf 85768349646872)) (node (node (lf 6936696433977169445004) (lf 846758097833033748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7896134315035445444742) (lf 3211569) (lf 981870486714056732))) (node (node (node (lf 2483134469) (lf 8322023468) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 6789203551122010554406) (lf 129205167055019) (lf 129205167055019)) (lf 1098999269653364932) (lf 10939269144)) (node (node (lf 702640716170477700) (lf 786496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 13288128560) (lf 64325524332597) (lf 64325524332597)) (lf 8929278100447367282850) (lf 10939760736)) (node (node (lf 85771907383428) (lf 846753699786424332) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860077) (lf 1098987168515031110) (lf 68723570860077) (lf 68723570860077)) (lf 14020088513050675347516) (lf 6442811416)) (node (node (lf 2214797329) (lf 91262686642212) (lf 2214797329) (lf 2214797329)) (lf 114912455614661) (lf 3506497) (lf 92365419544616))) (node (node (node (lf 10134560903) (lf 819750796135940142) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 1062942977795948586) (lf 26941055082509) (lf 26941055082509)) (lf 120410684874907) (lf 783718705078321192)) (node (node (lf 11745222791) (lf 14228095060) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 8117414167024857743410) (lf 100617327796375) (lf 100617327796375)) (lf 7047274567) (lf 7600815242275805528080)) (node (node (lf 10330428900450345598996) (lf 909804095509233676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 516155) (lf 3293449) (lf 524312)) (node (node (lf 88255274414894044227608610) (lf 108856349163556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1695823) (lf 3211601) (lf 819747499211669544))) (node (node (node (lf 92918464454791) (lf 102262903357492) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745444006) (lf 828760191729549360) (lf 11745444006) (lf 11745444006)) (lf 121510733455517) (lf 13086752820)) (node (node (lf 114908697059465) (lf 882780298319003656) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638497305) (lf 129754720993336) (lf 31339638497305) (lf 31339638497305)) (lf 68726792478765) (lf 95667175669776)) (node (node (lf 51129237020685) (lf 108861046964236) (lf 51129237020685) (lf 51129237020685)) (lf 1728707) (lf 3490079) (lf 900805692213264412)) (node (node (lf 8486322021408760414342) (lf 882808885621522468) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1513254010252492816) (lf 3260771) (lf 11275272232)))) (node (node (node (node (lf 1335431) (lf 100063880069164) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 15838576676) (lf 57727649128457) (lf 57727649128457)) (lf 64327135158293) (lf 3359103)) (node (node (lf 13624254603) (lf 900822184887844922) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 12616958000) (lf 102816619585683) (lf 102816619585683)) (lf 1925349) (lf 13087211584)) (node (node (lf 14161207443) (lf 846751503716155400) (lf 14161207443) (lf 14161207443)) (node (lf 103366643826842) (lf 114362363281476) (lf 103366643826842) (lf 103366643826842)) (lf 16443539668) (lf 92363272028184)) (node (node (lf 221207) (lf 1098959680723877908) (lf 221207) (lf 221207)) (lf 1646665) (lf 3277107) (lf 900805695703154716))) (node (node (node (lf 4630814725) (lf 109959484866604) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 9002839861568947552294) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 9003002017000365523092) (lf 10939531288)) (node (node (lf 85771370446980) (lf 8322285632) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 13959299120) (lf 33538661720085) (lf 33538661720085)) (lf 7047258149) (lf 79167790186512)) (node (node (lf 1237015) (lf 76972793561100) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 14764802140) (lf 68723839311925) (lf 68723839311925)) (lf 1007735) (lf 95661806960664)) (node (node (lf 6509830161) (lf 91266444738596) (lf 6509830161) (lf 6509830161)) (lf 114362699792580) (lf 3195205) (lf 7379481348182792060968))) (node (node (node (lf 13355835527) (lf 954858784151830574) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 101166478721066) (lf 59926672416781) (lf 59926672416781)) (lf 120960977551514) (lf 10939170860)) (node (node (lf 1187857) (lf 1015904) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9003001997752602951730) (lf 1515577) (lf 1515577)) (lf 15503769766) (lf 756683910288834576)) (node (node (lf 85232590957988797898440714) (lf 1062926485121531916) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 96716463925156082222497824) (lf 3326221) (lf 13422362648)) (node (node (lf 1368103) (lf 129749620228132) (lf 1368103) (lf 1368103)) (lf 114912858300615) (lf 3162451) (lf 927833887450071080))) (node (node (node (lf 110510650499205) (lf 8322023476) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622125) (lf 936846584397054000) (lf 35737416622125) (lf 35737416622125)) (lf 14832795804) (lf 13087014964)) (node (node (lf 114909770817673) (lf 747672311913824264) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023577) (lf 7674728343549600366652) (lf 66524816023577) (lf 66524816023577)) (lf 7449731119) (lf 9664200720)) (node (node (lf 103914386186389) (lf 9396092940) (lf 103914386186389) (lf 103914386186389)) (lf 97926681115941660810297348) (lf 3260709) (lf 85770228826140)) (node (node (lf 31338833174565) (lf 990895278289027108) (lf 31338833174565) (lf 31338833174565)) (lf 14027399313) (lf 3342697) (lf 900815587817930796))))) (node (node (node (node (node (lf 155653) (lf 102258474123308) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 107759119400996) (lf 31338833174537) (lf 31338833174537)) (lf 120410953392339) (lf 3277173)) (node (node (lf 7379454313395251101828) (lf 109959484866612) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416605737) (lf 891813885987192880) (lf 35737416605737) (lf 35737416605737)) (lf 1585320401457348640) (lf 107214598537270)) (node (node (lf 936836693155217544) (lf 936823494652854280) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416630952) (lf 891816087292264508) (lf 12416630952) (lf 12416630952)) (lf 16443662547) (lf 109960827043856)) (node (node (lf 121506840682645) (lf 801722100888141844) (lf 121506840682645) (lf 121506840682645)) (lf 1026937276495052932) (lf 3309863) (lf 85768349843484))) (node (node (node (lf 1335443) (lf 102262903357484) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 801731996492890150) (lf 101166412513416) (lf 101166412513416)) (lf 121510330785989) (lf 89619861864464)) (node (node (lf 1155085) (lf 102262903668794) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 891820483057057840) (lf 33538661834789) (lf 33538661834789)) (lf 1990887) (lf 1015875)) (node (node (lf 29139004497941) (lf 120955406614536) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026797) (lf 134153572876356) (lf 35738222026797) (lf 35738222026797)) (lf 66528306077753) (lf 3490021400)) (node (node (lf 1269903) (lf 103364025614356) (lf 1269903) (lf 1269903)) (lf 44535120453641) (lf 3522871) (lf 783718697226567720))) (node (node (node (lf 13221601413) (lf 1015852) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 801734195516145706) (lf 59926672416811) (lf 59926672416811)) (lf 118211661586583) (lf 13087244312)) (node (node (lf 5301985295) (lf 13422559304) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 852016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7852564517) (lf 756683905188560912)) (node (node (lf 12282159251) (lf 93467883945996) (lf 12282159251) (lf 12282159251)) (lf 68723570810925) (lf 3252619) (lf 109955995041816)) (node (node (lf 319523) (lf 11408850980) (lf 319523) (lf 319523)) (lf 12175328513094792527882) (lf 3211591) (lf 783718702461075496))) (node (node (node (lf 13745036271623) (lf 900815591039369262) (lf 13745036271623) (lf 13745036271623)) (node (lf 90673421238059478307651596) (lf 9002857878166480322602) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332555816989) (lf 1597484)) (node (node (lf 44533509398537) (lf 76974940848136) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 107764488110136) (lf 35737953558553) (lf 35737953558553)) (lf 7315742795) (lf 79169132527632)) (node (node (lf 12550627475) (lf 7674692288364302270476) (lf 12550627475) (lf 12550627475)) (lf 565315) (lf 3408153) (lf 6420223628153316507676)) (node (node (lf 96218610196615) (lf 846777889042399268) (lf 96218610196615) (lf 96218610196615)) (lf 114363102478478) (lf 3408225) (lf 92367298756648)))) (node (node (node (node (lf 1106053) (lf 6442876972) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 13288128548) (lf 26940786647049) (lf 26940786647049)) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 1138699) (lf 1015860) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681343016) (lf 101162049536048) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 876647) (lf 1335360)) (node (node (lf 5570207763) (lf 1062924286098276360) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 9002947960054632546364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 68727597867093) (lf 9664692240)) (node (node (lf 121506572181645) (lf 1098959680723779604) (lf 121506572181645) (lf 121506572181645)) (lf 98531217785703672605851654) (lf 3440941) (lf 837755299040804892))) (node (node (node (lf 872488965) (lf 117653516058668) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 11140464678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 134705007206597) (lf 13086588952)) (node (node (lf 9887652997286160605188) (lf 109959216431168) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64324987412517) (lf 1062957271447273520) (lf 64324987412517) (lf 64324987412517)) (lf 1925283) (lf 119859854639194)) (node (node (lf 83418980840616371454885892) (lf 765688905285795852) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 9002947965552190685254) (lf 33539064504349) (lf 33539064504349)) (lf 8389615675) (lf 360472)) (node (node (lf 2214830105) (lf 114359142055956) (lf 2214830105) (lf 2214830105)) (lf 57729259970569) (lf 3408193) (lf 900812289283031080))) (node (node (node (lf 4764803079) (lf 8053850156) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898317) (lf 936842186350526506) (lf 33538124898317) (lf 33538124898317)) (lf 1794139) (lf 107212853674012)) (node (node (lf 13892722831) (lf 13825409102) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 134148204068912) (lf 101717107957927) (lf 101717107957927)) (lf 16443547845) (lf 756683906530738192)) (node (node (lf 14429905047) (lf 846753699786522636) (lf 14429905047) (lf 14429905047)) (lf 12685099164) (lf 3449251) (lf 981884780365135896)) (node (node (lf 1400995) (lf 101158828245028) (lf 1400995) (lf 1400995)) (lf 981897982089117834) (lf 3342667) (lf 819747495453573160))) (node (node (node (lf 79791760533807327459983364) (lf 100063611633716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91277957943850287122137102) (lf 936842187961401386) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 53332555767837) (lf 13087211564)) (node (node (lf 82209907429036952849072136) (lf 74770012209160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136281) (lf 115461069619256) (lf 66524279136281) (lf 66524279136281)) (lf 15906726059) (lf 79172890624016)) (node (node (lf 14698373275) (lf 9002857861673805905932) (lf 14698373275) (lf 14698373275)) (lf 1614019) (lf 3391773) (lf 85765396987932)) (node (node (lf 127005875364007) (lf 101162049536036) (lf 127005875364007) (lf 127005875364007)) (lf 44535523123217) (lf 3514795) (lf 900812292772921384)))) (node (node (node (node (lf 1597573) (lf 12214255660) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 114356189265956) (lf 57727112224777) (lf 57727112224777)) (lf 51132995625029) (lf 3219847)) (node (node (lf 9597722763) (lf 100063611715638) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 891816085010481200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 942115) (lf 119857706909760)) (node (node (lf 12013707411) (lf 7231970428395444469768) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 1098981670956892220) (lf 103916399583387) (lf 103916399583387)) (lf 16443654372) (lf 92361929850904)) (node (node (lf 8117288054694580748428) (lf 882786895388868628) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8486430125394151096454) (lf 3244337) (lf 85768349941788))) (node (node (node (lf 4630618117) (lf 13422362668) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 6936777503711955402790) (lf 837765199679471754) (lf 837765199679471754)) (lf 990909030104334484) (lf 13086752792)) (node (node (lf 702640716170477700) (lf 983104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 108858631045168) (lf 31339638464533) (lf 31339638464533)) (lf 1876069) (lf 13087244384)) (node (node (lf 954848892909928580) (lf 882782497342259212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 13959495760) (lf 68723570860061) (lf 68723570860061)) (lf 14020088513050675216444) (lf 8053424152)) (node (node (lf 4362346521) (lf 828753594659684388) (lf 4362346521) (lf 4362346521)) (lf 110514274869385) (lf 3522881) (lf 92367030157352))) (node (node (node (lf 11208302727) (lf 819750797746552878) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 1098971775351783466) (lf 59926672416805) (lf 59926672416805)) (lf 120960977617098) (lf 92369916002344)) (node (node (lf 13892706439) (lf 14630518874) (lf 13892706439) (lf 13892706439)) (node (lf 101167352135830) (lf 846774593460338738) (lf 101167352135830) (lf 101167352135830)) (lf 7047274535) (lf 7822176171160722800656)) (node (node (lf 10330428896601853558792) (lf 9395634188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 516151) (lf 3326217) (lf 119852807749656)) (node (node (lf 88255274378863047984037892) (lf 114354578391076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535523139655) (lf 3244369) (lf 7379535391378320605224))) (node (node (node (lf 110510650499207) (lf 109955995140148) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745443982) (lf 846774590507466800) (lf 11745443982) (lf 11745443982)) (lf 14832845012) (lf 1335348)) (node (node (lf 88520417976457) (lf 936823494652755976) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279119897) (lf 134152767569976) (lf 66524279119897) (lf 66524279119897)) (lf 1639370194860933164) (lf 79169132593168)) (node (node (lf 85837127663781805736280084) (lf 8707754992490189996044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1613893) (lf 3178789) (lf 10469343260)) (node (node (lf 8486322024707295297670) (lf 891816085010481188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12396644407632502259728) (lf 3178857) (lf 92367299215400)))) (node (node (node (node (lf 1597575) (lf 102258876825644) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 16375513124) (lf 57728185999369) (lf 57728185999369)) (lf 64327672045637) (lf 3383707)) (node (node (lf 11476787339) (lf 102261024358458) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 990895278289027120) (lf 133603213631667) (lf 133603213631667)) (lf 1990885) (lf 10939760704)) (node (node (lf 12013756563) (lf 107761266884616) (lf 12013756563) (lf 12013756563)) (node (lf 103366643761306) (lf 9002947964452679057476) (lf 103366643761306) (lf 103366643761306)) (lf 8121147507) (lf 11274616856)) (node (node (lf 86441664369572614215221262) (lf 9002812830075578630164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 44535120453701) (lf 3424565) (lf 116558702215196))) (node (node (node (lf 9463472261) (lf 13825065004) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 7674692302657953431590) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1098999269653250196) (lf 13087014936)) (node (node (lf 85771571798148) (lf 8322482240) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524299813) (lf 990906273405468720) (lf 64325524299813) (lf 64325524299813)) (lf 7852630117) (lf 79168327057424)) (node (node (lf 1677910035) (lf 1062926485121433612) (lf 1677910035) (lf 1677910035)) (node (lf 35738221912093) (lf 16375513192) (lf 35738221912093) (lf 35738221912093)) (lf 14093861976347205419070) (lf 900815587817930776)) (node (node (lf 6510092321) (lf 93461709930532) (lf 6510092321) (lf 6510092321)) (lf 936859236700815496) (lf 3227973) (lf 95668786282536))) (node (node (node (lf 11208417415) (lf 95663954591790) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 9002839863767970807850) (lf 33538124849165) (lf 33538124849165)) (lf 120410617757850) (lf 13086654508)) (node (node (lf 44531361898505) (lf 12348547128) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 7674692312553558081592) (lf 35737953558581) (lf 35737953558581)) (lf 66527500509225) (lf 756683910557270032)) (node (node (lf 10537361555) (lf 1098955282677366796) (lf 10537361555) (lf 10537361555)) (lf 11806208975238779568160) (lf 3457297) (lf 13825064984)) (node (node (lf 30239724216359) (lf 134148203610148) (lf 30239724216359) (lf 30239724216359)) (lf 114912858300559) (lf 3277139) (lf 954855485616947240))) (node (node (node (lf 110512261111941) (lf 13422362676) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189365777) (lf 11945787440) (lf 26941189365777) (lf 26941189365777)) (lf 794719) (lf 10939760692)) (node (node (lf 720655664502898824) (lf 801715503818473480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 107764756545596) (lf 66524279021593) (lf 66524279021593)) (lf 1941713) (lf 954842291477413904)) (node (node (lf 103914386186381) (lf 129751768203276) (lf 103914386186381) (lf 103914386186381)) (lf 11953940565910645915652) (lf 3309861) (lf 837755296490618908)) (node (node (lf 57727112241189) (lf 103361072824356) (lf 57727112241189) (lf 57727112241189)) (lf 114912791167120) (lf 3178861) (lf 11677319212))))) (node (node (node (node (node (lf 286725) (lf 4295393324) (lf 286725) (lf 286725)) (node (lf 57728185999399) (lf 1062957271447273508) (lf 57728185999399) (lf 57728185999399)) (lf 133605092925651) (lf 3252619)) (node (node (lf 900812293645844612) (lf 14227767348) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941055115281) (lf 909828284765110320) (lf 26941055115281) (lf 26941055115281)) (lf 12986944728738600452128) (lf 102265520652346)) (node (node (lf 1204243) (lf 9127198728) (lf 1204243) (lf 1204243)) (node (lf 1515688) (lf 7674755365147364638780) (lf 1515688) (lf 1515688)) (lf 16443662515) (lf 113259361976336)) (node (node (lf 103914654638221) (lf 828743699055018004) (lf 103914654638221) (lf 103914654638221)) (lf 1630279) (lf 3326247) (lf 85770228891676))) (node (node (node (lf 1597587) (lf 109955995140140) (lf 1597587) (lf 1597587)) (node (lf 12349415560) (lf 828753594659766310) (lf 12349415560) (lf 12349415560)) (lf 121510330785941) (lf 10939924496)) (node (node (lf 9887652990688889487364) (lf 13422362688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834773) (lf 936856480001851440) (lf 33538661834773) (lf 33538661834773)) (lf 1892547) (lf 113260637192270)) (node (node (lf 29138736029701) (lf 9127657480) (lf 29138736029701) (lf 29138736029701)) (node (lf 35738222026781) (lf 1098986069003403332) (lf 35738222026781) (lf 35738222026781)) (lf 1693419988264583224) (lf 100059182366744)) (node (node (lf 1237135) (lf 846758100785922068) (lf 1237135) (lf 1237135)) (lf 57729259986953) (lf 3359035) (lf 92362466754600))) (node (node (node (lf 13221666949) (lf 113257751363628) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 828755793683021866) (lf 33538124898341) (lf 33538124898341)) (lf 14430126230) (lf 89620667007004)) (node (node (lf 9731956875) (lf 13422755912) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 15838576688) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 6420223621556246741008)) (node (node (lf 14429642899) (lf 8707628891700623392780) (lf 14429642899) (lf 14429642899)) (lf 68723570810909) (lf 3285391) (lf 426008)) (node (node (lf 352291) (lf 93465468026916) (lf 352291) (lf 352291)) (lf 12175328519691862294538) (lf 3457353) (lf 92363272126504))) (node (node (node (lf 13745036271621) (lf 113261375242286) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 7674728333653995716650) (lf 1433647) (lf 1433647)) (lf 68725718605909) (lf 117660831105068)) (node (node (lf 82208726765350394861289480) (lf 8117197971152999383048) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 66524816023607) (lf 108863999754296) (lf 66524816023607) (lf 66524816023607)) (lf 7315742763) (lf 9664036880)) (node (node (lf 14698111123) (lf 103363488743436) (lf 14698111123) (lf 14698111123)) (lf 581699) (lf 3424537) (lf 756690503600504860)) (node (node (lf 127005338443943) (lf 882806686598234148) (lf 127005338443943) (lf 127005338443943)) (lf 114363102445710) (lf 3440993) (lf 109962437656616)))) (node (node (node (node (lf 1138821) (lf 8321925164) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 1062958370958917668) (lf 57727649128485) (lf 57727649128485)) (lf 8929206032956583854226) (lf 3506553)) (node (node (lf 5033271307) (lf 900819985864589366) (lf 5033271307) (lf 5033271307)) (node (lf 11215841098488869093392) (lf 1062950674377408560) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 942183) (lf 1597504)) (node (node (lf 5570256915) (lf 1098953083654111240) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 129754989428796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727597867061) (lf 85764859985944)) (node (node (lf 121508719730837) (lf 801722100888240148) (lf 121508719730837) (lf 121508719730837)) (lf 118211393167559) (lf 3457325) (lf 837755300919853084))) (node (node (node (lf 2483101701) (lf 6442975276) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 91266444820518) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 121510330671253) (lf 13086654488)) (node (node (lf 86321394720907) (lf 109959484866624) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 1098986069003108400) (lf 64324987412501) (lf 64324987412501)) (lf 1990851) (lf 10939727968)) (node (node (lf 117108525670547) (lf 76969035464716) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860085) (lf 120959567364166) (lf 68723570860085) (lf 68723570860085)) (lf 68727329366109) (lf 113254932512792)) (node (node (lf 4362346525) (lf 115458653700116) (lf 4362346525) (lf 4362346525)) (lf 57729796874249) (lf 3440961) (lf 11274649640))) (node (node (node (lf 4765048839) (lf 8322285612) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 11408900138) (lf 59927477723179) (lf 59927477723179)) (lf 51133398278219) (lf 89620667662364)) (node (node (lf 11745222795) (lf 119860995244116) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 101167015591986) (lf 101717107957911) (lf 101717107957911)) (lf 134156258156740) (lf 7379454313390888255504)) (node (node (lf 963870385950048390) (lf 882782497342357516) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548444) (lf 3383707) (lf 100063611633688)) (node (node (lf 1466531) (lf 103358119936036) (lf 1466531) (lf 1466531)) (lf 1053955576127045770) (lf 3457359) (lf 7379517376979811090472))) (node (node (node (lf 79791760605864921497911300) (lf 12482723892) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 11409358890) (lf 96218744414351) (lf 96218744414351)) (lf 68725987057693) (lf 10939760684)) (node (node (lf 79724190736521) (lf 828737101985251336) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542169) (lf 120958627840056) (lf 35737953542169) (lf 35737953542169)) (lf 15772246187) (lf 79173159059472)) (node (node (lf 1286173) (lf 107761535320076) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 3490077) (lf 819740897712635932)) (node (node (lf 6715398561535624495238) (lf 1062950674377408548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 53331750412305) (lf 3539297) (lf 113260972589096)))) (node (node (node (node (lf 1138823) (lf 100062001020972) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 14764703780) (lf 31339370061833) (lf 31339370061833)) (lf 64327135158341) (lf 3391869)) (node (node (lf 10403029131) (lf 100063880151094) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 909830483788398640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 106994141370981130044981282) (lf 10939531328)) (node (node (lf 14161191059) (lf 7674692286165279014920) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 108864805060676) (lf 846779546229620890) (lf 846779546229620890)) (lf 16443654356) (lf 783718697226534936)) (node (node (lf 8117414157133615939732) (lf 9932505108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8486466154191170060422) (lf 3326257) (lf 85770228989980))) (node (node (node (lf 2483200005) (lf 109957605818412) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064422562) (lf 101166210285606) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1098999269653364884) (lf 117658683621400)) (node (node (lf 79174300680324) (lf 119854821228608) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864357) (lf 1062958370958917680) (lf 64325255864357) (lf 64325255864357)) (lf 7852597349) (lf 13087244408)) (node (node (lf 116558232961156) (lf 891789696731217932) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738221977645) (lf 1098992666073170000) (lf 35738221977645) (lf 35738221977645)) (lf 14020088513050138345532) (lf 8321859608)) (node (node (lf 6509830169) (lf 846767993437601828) (lf 6509830169) (lf 6509830169)) (lf 114912455614601) (lf 3547567) (lf 92367298592808))) (node (node (node (lf 13355786375) (lf 900815587818078254) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 6789203553321033809962) (lf 33538393350157) (lf 33538393350157)) (lf 990912328639266970) (lf 92369916264488)) (node (node (lf 13892968591) (lf 14630748250) (lf 13892968591) (lf 13892968591)) (node (lf 101167352037526) (lf 9002857882564526833714) (lf 101167352037526) (lf 101167352037526)) (lf 6912794663) (lf 7895963147455695224848)) (node (node (lf 10330428900450345598984) (lf 990868890009862156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 516143) (lf 3178765) (lf 6442975256)) (node (node (lf 88255274414891845003001860) (lf 393252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100949364644900102929465358) (lf 3293521) (lf 900812289283194920))) (node (node (node (lf 110512261111943) (lf 524340) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745411214) (lf 882803388063301680) (lf 11745411214) (lf 11745411214)) (lf 14832844956) (lf 119859854393396)) (node (node (lf 114908697043081) (lf 74773770305544) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 1098979471933636664) (lf 35737953443865) (lf 35737953443865)) (lf 13429788191944845590572) (lf 9664102416)) (node (node (lf 85837127663781805736280076) (lf 114358605185036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11953940565910847266882) (lf 3195173) (lf 85768349777948)) (node (node (lf 1384489) (lf 936852081955274788) (lf 1384489) (lf 1384489)) (lf 14027448521) (lf 3211625) (lf 819750793317302316)))) (node (node (node (node (lf 1204363) (lf 900822184887795756) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 1098999263142838308) (lf 101716168335497) (lf 101716168335497)) (lf 51132995510293) (lf 10939531331)) (node (node (lf 13624270987) (lf 102262903406650) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 103361072824368) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1876163) (lf 13825761358)) (node (node (lf 14161240211) (lf 108860778528776) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 115461874925636) (lf 102816283967642) (lf 102816283967642)) (lf 8121147495) (lf 92367030124568)) (node (node (lf 1319067) (lf 101165002326036) (lf 1319067) (lf 1319067)) (lf 57729259987013) (lf 3359031) (lf 119857237147676))) (node (node (node (lf 10000343173) (lf 14362001452) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 9002857875967457067046) (lf 26941055131685) (lf 26941055131685)) (lf 1761367) (lf 10939727896)) (node (node (lf 1171471) (lf 113263120072776) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 114356189265968) (lf 64325524299797) (lf 64325524299797)) (lf 7315693637) (lf 79169132363792)) (node (node (lf 3691192343) (lf 91268860657676) (lf 3691192343) (lf 3691192343)) (lf 68723839311917) (lf 3187075) (lf 95665565057048)) (node (node (lf 10805813393) (lf 828755793682972708) (lf 10805813393) (lf 10805813393)) (lf 110514207752328) (lf 3293509) (lf 7822203205952626606120))) (node (node (node (lf 13355901063) (lf 95665565204526) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 7674692304856976687146) (lf 59927477723173) (lf 59927477723173)) (lf 1810525) (lf 107214597963820)) (node (node (lf 26939175837705) (lf 12348809272) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813337) (lf 103366441533496) (lf 31339772813337) (lf 31339772813337)) (lf 13282128667113555558440) (lf 783705503087034384)) (node (node (lf 10537361547) (lf 6936804511016068513804) (lf 10537361547) (lf 10537361547)) (lf 11806208975238779502624) (lf 3490065) (lf 786456)) (node (node (lf 88859811084653856798556166) (lf 11945787428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912858267791) (lf 3359063) (lf 981877083783823400))) (node (node (node (lf 110512261177481) (lf 963880277192015924) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622121) (lf 1098976173398310960) (lf 35737416622121) (lf 35737416622121)) (lf 778327) (lf 13087244340)) (node (node (lf 936828446616682632) (lf 828737101985349640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416630952) (lf 882808888037507132) (lf 12416630952) (lf 12416630952)) (lf 1933520) (lf 79171280175120)) (node (node (lf 121506572230797) (lf 134149814779916) (lf 121506572230797) (lf 121506572230797)) (lf 125908377215173) (lf 3326245) (lf 85766202359836)) (node (node (lf 31339370061863) (lf 1062952873400696868) (lf 31339370061863) (lf 31339370061863)) (lf 1728595) (lf 3244397) (lf 95663954444332))))))
set_option maxRecDepth 524288 in
private def p16350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160248055146e015c57384d3003207542468a5b13d6093c2738003038a023c57a84b5094212740fe82bd03a615d429f85810b1216640f0822f000a0b1c18482a3159d12360ea8055146e07140478af5096a27ac0fe803b057a2b942658af3091a097c0e941d58bee07544f54b8380a601440068b7f17030c540d44b7f830e03d40594b7d848a2a2a0eac055146e071400c808f15ea12d4250849d03fa07540eb82bd055a2b7c56782a10622296c11f8a8a96f707140478af5096a128424d84cb13d62bcc0fe81d503ae092c12f82ad16fe296a2fbc9eb0092015c57385750a7e160402a8a37038a134c0fe81df0bee296c1348a8a8bef015c573857d0a9216fc1b384b5091a2bcc2658ae5073e0de2246c49b0942015c57384d300aa28dc2ba853f0b0201240e281fd03be099c11e81e1058e17c41b3805300a2023c25a849f091a0e6c1d18aeb0bee125c2728ae907a205b40d480fb04420222298c2bd0a62144a2fbc01915ea128424e8503053e2b3a246c5770a8217dc02b8ae70843134c26f408f896a27ac5be842116f615dc0478541091a17dc5ba84de96f727ac2668ae5007612d45bd89eb09922bcc5a9c255151510865be89eb099a2b9401d83650386132457984b50942127c24d849907360ea41cf83ad08422bac5738911133e015c1ca83d307b62ba4272808f16a6296c5ba81d503ae097c1558b7f84762b7c1888ace96a71394049824b16a52df64f584cd15ca00ec1b284b516fa0de409cc39b02712df64f584c915e62db42668ae5007612d42df85490afa2dee1598b75841e2a2a047c57d0a9216fc4f584cd15ca00ec1b284b5011e267c210837896c70f4c1ed8ae709a601341c64421899a2b9457884a1093e12641cd83a9073e0eb45758ae71222015c1ca803f07be00a408880fb0105023e2be85490b7e15d429f85c913d61334572803b06ca2bc425a849f09321084574837907360ea41cf83ad15d62b9c4888057072a0f4c1e2808f12c200f45b14421899a2b9424f849b16ea10841e84b7593d61334572803b06ca12d41be44218832107c2ee43138626108420d85dd95de114457643138bba181408685130a5e2bba169caf1038612d4250849f093a12645af82b303b2267c0fb821503fa0af40238115122228dc150829f15be015416981f1062600a406781a9030604ca5b9c14d05a92dbe18882a096cb09244f5413982722dd4574413995e22d9409c85b90a7e17241b28499011a008c00b839f15ce0e541e983c509d2296c04c896113d62dbc1298a8a96df13a452d809912c216f42a28559096a02345b780a696cb00d4018896112222d945b9413986ca12d424c808d0046005c09c8af509922bcc57889eb09ca0e7c5b68ae7072a0f4c5a941858b9214fc2fe84f482730d9425a837d08262d8420e8417133e2bbc5768b7b0046127400f840f02d6103424c8017001e0e5422280d10352061409c4b7596ea2dee573839f15e12de65768b7788a2103a5bac4990046005c1ca83db16e72bac1d48af096e3172430985b896df16fc2a4857d13d6036c00b800f056607dc042891101be2a2a0b9c3db0729008624e8021003e133457a89eb0066076415682a1159d044e2658af313d62db425a8499011a0da40898aeb02e62d4e27a8b5307892db6125826114b602644b041738046005c1e983d5072a2b9a089c4cb15e627ac0468023001e05cc4cf8b6d12c209841c084cb15e613941b484cd15ea12d4217842b15de2bb4297844f02262d4c1e34b6d93d605cc4cf84cb15e613941b481c315e212d40468023001e02645b28a5b12220e04125802f042a10bc21581d515de2bb42ba844f0a7e17241e3417389962bcc2668af5096a070c01b817312c2026452d824b16be15e42a285ff16d7139427a417389962bcc272808d001e0db4130817307012da600b800f01052d9e01a81c70492131c0ea4b65802e003c5b1c0f7010504d61b28b61133e007c007837706f2107401a8aef12c2063409a4b61898600e4211837c96bf131416081d896bb053422345718362067424285710c3a178a086c44d08a22bb41b58501021a100a096c12d0ac315ec300856082e7130401981c302e62bd416081d90aaf15e4214c5450bfe13d20b9c369085210b45768aef089e05cc1e380ab0b92184c2ab4b59808a0e0a045c5690bda183a044c08b001a02222c3c1110265044e27284f68223044c08881a88a9709145ac430b8a96161a003c53f0b850006003800109aa077a002c007000a0aa41854b5b8b86184c2fa443186da10c22e5c6130b1117162e285ca96b3001c00184e704592d5e269838c96ab15042fb430b8616140c14b459b8a8e166a2e2c5410b892d4e2e486130bf9160e2c181de8863133421883848b170db41d983828b07160c30a858a96a3184c2c0455d8bd20526301855c828f051c0a58028828b05240a2802881db030414180ec8a3701840f9435f86a20d7a28bc07300f200a216fc51b093a145a16ec2dd05be0bd4170874a85bf0b7444a82df0eb10b7617882dd05de1d3a4a3c25504a608fc4a34b4f9436275c12d8938923f0e7c1d6891e96930b3418042b383860752158cb4905660ac44ee4b4d82c20c6a5a5c9cf055a29d25a4c9cd057a2a425a3c2ef05e219025a2c05900ba06a25a1c04507092d06127825904be26f259fc1bd06b9) (ReplayFast.packedGroup 6 0x840028911075a029c2dc853f0b860dd424f849b09320f3c5b183c3118210cc21e83ff08a6101409188c301ba0124026848c81bb0dd4002808f15ea008448883ad014e16e429f85c316c60f0c1e985bb0a82154424f849916ae2b9c06e8397028201840388209146d03760028911093e126446f8ae708820e5c1f085df00be01842a781a9146e158c0d5820902a601c2036c08f15ea02ac010800512220eb405385bb0a8215442dc853f0bb6170c1ba849f0936237446f8113089a11440868aed0a02100c20080090286043c1e78b6315d60f0c22f88c108e61e6446281b1090a15c42f380dd0a9a01b42b381528227008424f849b07a1041e07083f28157108c20e8417133e2bbc576811703a5029e25a849f09360dec20e84170bba0f42010c0051222023c57a84b500422b941d68135000a244404d8961005a028c52d8b65096a16fc2a4857d13d6023610a82b280430014488809b12c200b40518a5b16ca071c046801f002e023c57a84b5093e126426589eb15e6085427382b30aea15e429f85450be215642ff802115d6029c57780ab15da0dac280849709a62b9c1d981728157127c24e842516ed029e29784f6804300b407080a6800b023c57a8005020e140c56780ab15ca132c4f58af316da044c574809b12c200cc16985750a7e16240104113800a02ac57284cb15e627ac5b6808f15ea041c2808aed09261244046801f096a127c24e811306fe103c2268185078d02ae0478af5020e124c00284b501562bbc20e813906ee16e42df853f0a9216242be81d912c2026452d81d5049e063a055c08f15ea041c2808aed09261244002801f096a127c24e81df15d2028c04d81d308a2296c4b0841116ca00d421f822f15d60ea4055837715e610a42de422f811e2bd42808aed08a2124c24784b5093e126c1e583d307b62b9c1cf837b0716001c2dc41df800a07644b0809914b6023c57a81070a022bb42498491011a007c25a849f093a04e409a85b90b7e14fc2a485c90afa0f1c226840f084e267c01c818f831e27aa0eac08f15ea041c2818acf092a1244002808d003e2bcc5be84a1093a07520ecc375011e02ac26741d5845e0c2415041d3893e1274209841716f1041e0838af309962b944f5824f000a023c57a84b5027204d42df85490afa02ac4b0809914b6063e545820f047e0aca055c4b5011e2bd400284cb15ca04e409a85bf0a9215f42de85450ab227ac0e1824f003e128424e80ab15d2063c52d8b750566075c12e82ad15be2dbc567418f8b7e15242be85b90a7e16244f581c309962b940468017094212645b3824909d207dc0fe822d146e099c0f840ab8386023400f800f0146296c12480ab16be05bc099899e820f041c4f5413586ca0ddc2098134820f13c4002808f096a070c5b684cf020e0da42728113076a2b9c26984f5092e17f430985f082271394089410789e2023c267800516da2bd425a8ae90136258401980210b1214fc2ba82d303b20ab45674021800a2ba404d89610146296c27384f1011e133c5b681c3011a12d411783090aae0082002c08f15ea12d4250849f093600144f581c30b06152c57284cb00822bcc0148107133e00dc0ea818f146e13545bd85750af614fc2a385f103a60da42728496831f023c57a80050942127c4f5854b15ca010401481d516ea063a0e9c1d315d10756280850315da0484567418f93d6041c4cf8037011e2bd40028583038612d40eb85750a7e17c42c4857b0a8e128424f854b15ca010401484cb15e612640c78a5b09ce092c0ea8ae906d2024c24b822d09a6099c57381f5076a0e5c1c0840916b9075625a849f0936074e18983d0831f27ac083899f006e023c57a80050b06070c25a81d70aee15042c9854b15ca01040c7808f15ea00144f585830a962b942658af312c20984405418f89962bcc5a984a1093602dc11c8a8b01b6099c1474107800a128424f808f15ea27ac2c1854b15ca0104014810709962bcc0e184b509360454567850308f2074c2ba85770a7e15042cc8593052e0c240ea853114b608f40c78a3704de17dc088896101ea060405a418f8936023c57a800513d6160c250849f0a962b940208029022a2b3c08381c30a0612d42658af308f2074c2ba853f0b320a5c184853114b608f4133811715da063c2c0841309aa077c02782a28bef099c0208a8b051e036c071808307722baa298c9eb0386023c57a80050942127c2c1854b15ca01040148115159e140c08384b509962bcc23c81d30aea14fc08b8aed031e17c4209836b09ce125c26982a395ce0ed41c041d58942126c12582a283a7070c0ec896103a6097c0ea8ade88f32dd44f541d9838600cc13081d8831f0dac2ba857b0a7e151c2ed86050806144c298844d0a5e2b7c577842f031e11e22c1c4a1093e0b04156899f159e00fc08a80288a9727ac01d83650386023c57a84b50a9600fc4cf82c116c216fc2a4857d16ea075a2a5c9eb0076070c002808f15ea12d4250849f0052152c2df85490afa2dd40eb82c1055a267c08a8ace8a970d945b0837d133e105c08b8aec891b0e5c57342a38476296a0eacb7f0316044407780b2800b07541278af3000a2b7c250849b13d600cc4b082a314b62e0c11d42a383aa27ac02a8a3703fa093c57981c500ae2b9c2698049151609a42c1854a849f132c4f5803b15c9)) (q (ReplayFast.packedGroup 6 0x94c4be444b829a112a165c52b0595182e0db81568c0f04fc2c8411f823e046c0d445a9877216a22c8c1b70b21181600680170175180e0da833b05de0d72300c161035117fe0b0831c8bfb035c1f345f7876a088a2f9c0990be313b411c45ed837a0d7a2f5c22b064a099428085b106bd178e2838518880b101422345378a5614da2f0c2ad121d177e01f80828a37146c2f4455588d606dc2aa45dd829a11222aac4170aaa14d22edc27703ca07ac18145d7883609da2eac37306e2115a169c13505a617222e9c0190265174615082d48b9f25e41298a128b97069c16b45c981ae09d229ec53d0b81171e03181db044916062c083508b87011421345bf807e153c01445b9962226942118afc8b6f155420b45b5834a040a2d4c0410701157e0de855e8b4f16241bd415f83d60a6c014415d82ba057c28b41c78162071a2d2c15d02be00a22d0c1650351167e0ae812f032d1106206844102b1167606b82768b3313ec1eb426b89f609aa2cbcb550aed165627a85ac8a07140c2f44593837601a42c8c40d0882055a2c7c0450701162629f85c08b070d742c0c55902ad0f6606283d888b7117422d840508f515fe14180c106be159c07545738192040a2abc05502e50b2e2ab82ca8ae3058c22d456f89b20e5a2b6c16d08b515ae1af85698b66041c20645678a8a16ca2b1c0cb04e9157e1af810d0595156e04d80ba8ab3150c2d9426d89f609b22abc5370aab13d42f245538b66041c24845518926178a2a7c05100a606a2243c46f082d0f2e1fd84fe878b048428482a0871713d429c429780620a5a131c25f04c50b761ab82dc86c30f2c1c541d986ca0762082c4e902090d5601b8b5e814f070c0534295807a2dfa0e4c1c905290d461a8836084d70d5c13540ed837203b2165c47d090d07861aa82ca838b07140f0426d86ae09b21b4c36907890c361a9830c83af070c0eb429983920a621c6c351167d0d761a8835c86b70d441ad437986ca0de21bbc36506ed0df61b2837c86cf0d9c1c643d789020f5a2a6c5b70b69152e2db85a4833b17b40ce45498bda15ba2a3c5ed0ba115162f6855e8a8717b42b445418b52165a29fc5a90afd14f62d4855a8a6316a42aa452f8bc2175a28dc6030b9d140e30185c68a03180c2c744f78c1a167227ac6190c2d124e30e849289cf18742d344e58c3a167a267c6010c09056e303815a897b181c2ea44978c0e165224ac6150ba5124e30d853c88ff17cc24b419d8ae606720adc56b02b5002e2a1800a885f011c2178384861f0d4c187444388fe110a1ecc48107b10f1e1b483c6890711f4241442786da109a248c1bd082d0dfe0e5837e891b0db45a141d389b2074a0f8c50903e1044e1b8811282870dc40a1448986da2d6211ac1cd046908e60e68238846f073411b438386da0e0a1c0c36d07010e161b68384879b0dc41e641f3839607ca0fac1cb03e908ee0e6823a853f073c14f41ef839607ba1cbc36f072d0a860e782a087330dbc1cc439586de0e521c9c36f07250f3e1b883ce87a30dc41e8441d86de1072169c1cd05a510c6023843088f3040c02c817288a700f4040444d82a611062f3843f8c1a159a219c60d0b4110a60b08192884f132c1c2441d80c213641cc441b81a6033c014437b86ca0dea20bc47d09091046208841b082e26aa208c9af08462c7a207c0cb04ed103623e84888807179c200c60d0c150f2e1e583ff87fe1c6c173871887ff0bec17687cc87970bf417582f90e950e8602a803f01010e2e1c583a105ee0b943e943a18fc60ba444a438b8e9e1c7c171875886ff01540f9426384b2098c497437586e610321b5c5f9062717842a942dd818209b2169c4ef014608ea164c50f0a690a8e1518b23074e2c5a151c3ad07422cc214bc3ad09720dea147c2dd051e0a5c43582fb10d90a5e17282ed10f10a3e16e87490e820b9c3a1424f8bc216fa11ec4c90a2904e626c8138845b172c2ba4105812608b207fc105034603fa117c22f098a1304594422f940e12f450441f1824210420efc355059103761a880dc83b300c41bc41d586de016c06b839883a70b3409c41c7828e00a40ae81a8831f18742c841858bca02f630c856c817302e400780bc82e7072c0f8414381360f3a09cc1cb0a3504d606b83e48227026c1e8410f86de09dc1f28061073104362d981078bda17aa06ec1bd06c102ae02181110051029e25d81d6811f01bc024c5770c2a1542002c00515e100860218132800b001448889eb042a012425a808f09962bcc5a982b30af215142ff802116d62ba2047c005122227ac10a81c30092023c57a84b50942127457280a703ae0b0415e82ad133e2b7c567811505420c4452d8b6712c2010c0c58132814f00144888ae5075a01240108ae906d212d42be85490b7e0de2024c02f13d50086010808f15ea127c24d804906ca0dac5728aed09962bcc1e8845115de14bc352404980420014488808f15ea12d424f849b00922b9426589eb15e608541e780ab12c2011408385750a7e170c06e80a715d5041e0e182b303ae097c16080bb15be062c4cf40dd800a24441d7849f093600841e783d30aee15042e983f301b602da055c3d3042a098415985750aee14fc2a085c30ba6029c57583af020d029e5b183db074e2b9a024c021093e126c02483d080db177c30e8562809301b40478af50156) (ReplayFast.packedGroup 6 0x25c450a406d80da055a4e1c46f06822dd24c0c971047e29ac1cf8a6692eb2cb458e49719416280249ec3070bdd152e0db854a8547088c0f18301044d0196151806491eb23d450083ad14290df601d837c925b01341b584208a53148c176852882ab06d4092833916a605521c5c38b0b59249e2ee882c923f053416b474f8076075a165c98112e20e7c4ba40e987e203a20ccc1b30595056601d815881d306ec206855d01d105663a7836482ab05640cc815482eb066c0ba491d8eb6229c17d88c691f3059428b4481851e0012138c03d090200f45b3827083ff08640ff89ba824f01740f940c38186049a2c1c1b50b0523ae5088b33143102ce04b80b291d3026c05b46138082020a272c4e50c260e7c503825b1269182607b860c89cb24dc12d8a0e892700f45bf4481819e02da1ebc16d063d0d4e0308172833b23a410188f682b7286c12289c4821304245bd8245138e0e9c4e141279392090c49e410991f2091447540c384b609144964091836a1392032c927123e2472005c50f018612040d985270c1e18242a18547033a0d4c249815302ae0f5c08480910a560494093806502b6002a5c5c1b70a4604fc20685e703bf10fc219840103be054c15785269713143c2934b8781c624e25c2c00f002e021a4dcca19040626e25b7c1bd16dd2e0e0da8b6f87d62dba510c1b70819281e5108a0f073e281a059c17d016502d602180b496ff025c0be80ba96f728845bd88f889cb186c272835c96fb0b9c39345038a0610325bdc3a7141d2de60da8b6e96ef06f45b74b75892204341c64b6f8ad20e321b5c36b00dd02d60c580b502652db641880ad900e0bd439440a98a4614a2001c0ad000602a2571c33b0f4d282628782f115c52096504881d903a0cec1918824903b2074197883296d7032c0df810296cf026405b4b65863a17fc0b480ba9413203c504880496a303dc499c03d016d17d60df819286f3015c1ca400189aa0ea426f85f50bf22d44127800106f121ce43983788c33186412c825712791866499825b13fd17ae3f283490ecd03f60df80fc821f07540874441836e11022edc27b0bd5034e06985da82bf073c0af42cb88c60b2a309c6190c2505de0d881768aff06e42bf459387e2164a5b1c4bb16c50d962638b64811b00bc046429786ca0a5a1aac1c306a91f4e06687d296cb00ec1bc4b37833e06940804b3387462832490c92104f609fc32849218caa09e433148cb86961fc61a78161063d076625c81d88fdf17bc105821911ed11463f783ef0fe10f4622883d08e3309dc11a41df8a46077a383c099012a09d21c9c05f0725016e02d81a887db1c1c38483ed11951c1e1f883eb0e0d087610b821d0e31239649088e501c203944aa48e591ca038c48349219576248406f8976819306fc06481a894170e7c1d48a0a965b2cb41cf839d166d2cb659983a9165918e60da81528c6f18dc31c84b28f0b0c8c19387848f070c8c19387828a0f026411d422d8a0e1452096c037025a075a082c4bb09bd029e0e18355045a0412024c21509760ad4053800900912d6625d820f16b2165c0eb4b63842a075a5b0c21f06fd12a6254849d09f1169e01d85a6889f026411c4415882a113a5afc4cb09112d6625d820f09bd2d5e177815316a715641ae4033806612ec129820f05652d3e1ea836683b30eb40ec408d897602325a1c4bb05652cfe276823a8aa706f42a983508a7b14f41bc4b29807e087c58fc055010d109e023842686cf013c26b8366889b05040db844d082d237624c88dc885f132c2174afd877221aa2cac2d9060109ae062826a8a6b165429a41f186e607c257ac2c103ad2bce02b83928adf072c110448580c215ba201c47d08d6143424284030a4d113e22788ce88eb13b427c43cf89d60f3a22ec47508f6058c22e491389a60e9c4894aef859a07ca574c2cd053d2b7e00f80ba93df27bc2934acf803e02da509c4eb09f12826194880693df153430849af802e02da05ac01f01691ce617382fb0e71244e026891292c7134c4b1497d80de0dac26f49638746137a489c3d506cd17162e2836891df223c17688ac91bf0bb417d8810912b22542fc48dd894613e2461c7a505061eaa108c4eb028501c6026807082a314944454049806e05441088048918300ec0eb857d112b093c1bc4879895214522d3c5a703ad21ce43985ba8aef134c1d3857710e72d5426f486d89b201840fa40a7806e0ad40a880a6822713ac08944cd802e02d2246c057072d0f1e04984e9078d10b6266842d091921ae020838290330fe4081478790620b9440c477f864e21ca3bec01f026d15863bf877d06521e1a095c0990469029e0958561014d045e08b81368fa70fe41f3475986760d721a9c3530a5a124a272c4e50b550dde01d83770e9f1624159474b839a072c1394749899a12222ccc0c50b31110e290814108850126038804903ad1d0606380c90051159e2b383508e3f06ec1f8840c82ef11bc0bb471984222762352c4c706f517be2f786a513da083454646a5843608544e645ef91fe244c10788ee8a97103430d854b0bdd02ae04c81cd0155187617686068c370bb40f0c13f0a46078230cc61904c2096c4ec461992b2095449d46178c2e252c12a89308c2f098412d89cc8c2b258c12989ee8c2728845658253130118365a7860d04c209544aa460d958e))) (q (q (ReplayFast.packedGroup 6 0x16f626c83948a231f7446044bd907620242878838871f005c06781f304ed0bbe2868510851b132c1c1403384a600cc1078579092e0a32136c4bd0b790316062826c85bb13ec0ee82dc84270e3c2fe40dd85f603720aac2ef02a9081e4838ac5075a2aa20fdc85903f6084c10389b294171d2c014841b00aa09da0fcc1f9041628e21afc1b906bd24162b380ea8847108c554488590ea2024413833b107521d64828875067e2212482c337068a22ba42cca8d10b227321c0c047070114d619d85350c0515a60de85688e270c1c16a43358e260cd244cc95904922942117c4f1045d0f6627d83d88f9f00bc5b1435389b20d4a0fdca2f03f62762175c7cf11320bac17c888e9133226417188ac90b307f4513471d8e3a241442c88b4920b0be417e875290b30bdc3b0480394d6216440148c193ae2b140fe8a2c8ab3055c2ac835a8fe7131c46047eb953e273c0fe8a28833b067448247cf8fae1fac17387ce8f531eac3da82e70f510ffe1ff87f294131eac38a82fb0f6923ee4b389f9049229820cec20111f60672261c4c314451c7638e8b190fe527be527824b158d108e5648423132d242e485821311d926e60088ade86d32dc41b4485989ca09ec42c49ab9566241c1d38ac4920b241c481cac5041228b246fca51153e091c4ec44bf897e241455f83ad154d12fe25f83a9075e240a25fc90b07562aaa0ebc1d7123624541d4891683af075c1d783ad15f5075e57f83ab1615023e017808f03ad08be25f822e8f172acc554839f158906c60d8878a864f0c9c3c888270662226a40fc81f11be2aac1ce8ab4903f2a9c558839f157d06c65a08a53048e276a0d7c1af03611e2e5248aa10496273a2e3c5c70e510c9e3c5833d064e207a3c5c773064a1e2a47cc5c716fa1cd20d8c1b1137118ee0de81b50c7505662638158882b2b0c5548ab9082a2b0246fc3a307522a922b4c56901b915ae5458ac50a4a2b2223bc1bd0ad50cbe2028476845b132411641c58106088a005c2f50a420504005404f809e0712196c32d065e1e5a461c2f510ed22ee11382d10445225e28788c285c321ec1708896914b06ec206479388c61e4a361c00509651af635e86c30e020bd435f46c385de0bc436146bd91161bd417d86bc913b0fb43824881807a020a053c269014d1d7e17a80bc899b0034266475b8eb61d7a438cae715e20e7c572479581ee13fa3c7caeb15ca0e74573416982d223e2281c2d5043e0b621d8c50307611e3601d80371355165610f8594866b1e5444e833511751c462048446836306f40d881b70e211e16442888308c6220234dc3010add19ce5978b3b074e249231ac635168e222c17d862e8c6b19cc34d82f50c690c8e191833906761e3a0d0c1a111bd1c4e3c288a50f1a0d1c43841af836a06bc0de871293731d5c0d6879493030cec504495f812e02540d4445188a21b42433c17901751a5639e827b0ea116d60cf85b489cb22cc45883eb114d0f5e0e681cf0d2a0f5c34341858342219a0bbc46f030a05da165c4e504a60b2a122c2451381185e129895e8c2b185c30a41df85da06dc0ef83370b5e0e320efc13f0a46077a4bac45f0875146e1f58389081a146c1ec48c3941625d22a4c8c30dcd054e0928339035a0d742d785b3087e15240a9497180fe089a3b7c9c30edd02f609280bc91bf069c0814867834e0402430c2fb0c061e1e28789ee8cdb218441844078e7620a20bac407088d02f623781ad082e179c2f2843f017a054e0ba81528ccf0d1c3b8465f86e60dbc333844b0cbd171e46f87868a97152c2e3861c8cd719ac33684b28fdf00f404347dd9372083c0fc8a428aab155459e475d880e2d7210bc7ef042e17ba13cc75d04f209ec3ee48618dda0a0c400452790ce1baa200c0d903510b2628784830bce179420084f50a4e14ec16446df8dbe1b9a42fc2ef1115216e04e8238900726044b8823f14d91f1640187c504f609e43f247c590c20a143e2480390061edc13f88328f7f2cd458d839f1655056e533815a8ebb216c14287be8a231444445475b8eb60fac3ae485d801a005c0df80ba8f831f0413c885e8f83217414287c0861b14b41864b27867e0bec1ae485990b20a143de4533880213d4299486990d209ec459473b85f62de2299c50f0a651c5e38b828504f21cea38bc71704f61c6a42fc27b0fc11f0e3e1828504f2217a3e1c7c304f61f8a58ec28504f2216258cc2f505f61f1a538c27b0fb129ae535828504f2215a535c7bb04f61f5a084c10914cf08fc12a8a7091f7083c0fc88fa8717180c19d850f0715251e41a8947108102b605682fb05e21c9250ac33b16dd283e1a0877694172cb459383a3163126ee13f87fc928f0fac41e44798aae11e22aac20f1439080610d8201041a26ea061c9470185100e0db84030a1a14ec2aa46f38df609ec3794a07851209f442c48c390520a0c3fe4867905e0a0c3ff47b9862208da378c86907de219a36fc3ef10791b1e3dc86c70dbe0a1413c86f08dbf1b9413f86de8d8f1ee436286c704f61b323dcc60f050e0a2c14087f88c1f230c144827d0f7116de0a682d88a7306b423785b70a7102a609f843f0802055c10d80a88acb078c1104185830a105a2a1c50f0aca150c27a860f0a6714cc29d85269287281c498823f1285281e1298243137d280609f8582938f094412b893892e3) (ReplayFast.packedGroup 6 0x10e41c582b512da05444b4410b800208dc09c83d10216000411b81390b7a00cc26c816b0006021c1e8821909fa18543d7421996e61d2c1f282d306220a7427f83710432094430b42198f561edc3da89810f4d07260aa877a82e321444e1877881af0a1c14286fa8007000406b85bd0006018c1c3837709fe0fa4229828b0541035e0018001046e167420783fd09fd021e139816b04e9000e46e8001046e0f441bc859d0b9204e4276814d170a08ec0e480010066035c10789f91272035c10c820f000208dc1bc85c909da2e1411d825706f200cc2ce813900ae022404380db11822cdc015803f00820c6c166822d13d2261c4f384c30005035e00083790066015c16380d713fa095c044808703fe06fc01f898b02e21dd206bc25301ad0b1e0008033127625a412880d7800208dc1bc859d0272172427683d1170a08ec0a680d703930c4438940d78416083c11b800106f21724276859d02720f443a58b8504760c2406b81c916e608b457b82bd101507261bc859d02720f44085c1d311f1035e1e883790b3a04e40a682c701ae0dbc5708b2903a6269c56a82ab021607242cd857b06aa2c541d0844688e30d041964323865a0c8c3bf42a18e161c1437d81bd05410a2e14581bb114e0a8445a44538e120a2c459444388e21e82202c8c101110f46242859d15e50ec60008088854f0a9c15e8788854f0a9c4c682a913090a9e15382bf13c50cbe197847a874314141c5c4c90a1909b613683f286ef0fe427f42a189ba0ec20ffc0cd07f204020fcc1f903fe080a11bc237163a26ec414403380ae1fba000c0010066103c28882378f7a29c43d74177827e0bb43054001876e0ed4019851102ee1b4400082670c1d00061cd8000806b0a243f04001846e1bf425d803501c625bc000893e806b08dc4bb8b1b097200d444a889084f3195431082830ca506664af840082ef114c520803301de09dc2f980f5007a14441db83b500ae0dbc3e2819905421f0c38b827906ee0b6c0bb827b13861d920bbc0330a221d9c2f5817686ef00cc28883b7076a2c6451789ed15c909e61b780af095a237401481c70a12044408f8399060a0d844cf83e507a209e2150c7a50ca228245218a2f0a120c120ccc7c10f6505de0db8a41014a00cc28884f100c6121c29c81770ebe179c285819b087e182c51b85250f4e08fc5374175898e0dda087c5cb04ed00ce02b82a1010200f41d08a410daa13641a981cb09e20edc1da836f00660e2c1e88135021e26742228175080a110c144828703321f1a221c3070d7a276c361419985120a1c3f2834503310e2e183838b0d8a2824374438b8fb60c1c1a9826709b213c41e88135021e26742228175047a10f422f8443051626b435d838b0ddd110e394883105ea110a3edc8070dc20a2c3d34033876e015c1508081007a0e8401945a184de168459f41998fb61f7c38d87e50fc20fbc0cc47618f5e0a243ec46fd970e284236ac05705422622286c4b309da09d21e8c4eb07a2132427c403386a6099c18382df0daa143411b86e9015a149451b8289006625fa374c96101c62baa36ac761111626b44958555025221222aac28705121f8a286c6d50d8a1ba4377850d0aa91b564e386d50dfe1afc38186cd0dfa256c20146d5850a1b5436c86b90dba0bec20149ad8e021b6c14286ec925726b4071892a85430dbc02b83b7039601ec03f813906a6032c15085098b4a06fc0d48101015e0512150ca5100fe01ec1db805702720d4c0e5836f0ac6296c5b98b5d0a12048401482310541296e2b184d906de107408782d30146156c0af8b37069e0c6a529c4ed0ac5294603f830692cf27e4129896694871ecc3d5876313861eda520c3b709fd21e624d887888a7015c2294a398b6e04845ae43c981a20f2251bca190a4a287211bc23716690276276809c945f28dc1348a5a93db2bac5788a3709720002101c1f9136a080c4f64a2389f213fa4edc4ed128625ee3d7882905161b9a0fcc20f03f10b9e36682e70d95224659a889114811f463f082e70fa1000e0b88002846f038c4bd409d967e08dc04e827687930f241f245a7898e169a4adc21904162862221c96115e200cc4f5406d828201b4221479d819a1e7230cc4ed0a0d098e190826304a21862131c26313b609744ad49a994fe0aac4cd499d944610724c4c00f010124a604f83dd07991e263c482ab05762b5a3c4c9a9054a26722b0c1e304ed10e6494899304a62622196c56106460cb43c443d1887a0f4421c48f9829a2dcc16c81e3060d1d1e0df819685af0c1c16b42af855e2772347c68f0d1a00a22e3c5c710be1d822e3c2f105f61d1a256c4ad094213e229ec8f90b8d000e1d48002898712e426140038a7a000a4cfcae515da10644cf436987aa0da21cbc499072d288e5ae8138923f17741a9891e92e70bc419d850f058522fe2d281929123135426f479d87f20f923aac79511011b060da81b90d8116b63ce88d308de23421b4c36906c914ce178835d0b5e14cc2d6416b86a6035c2de416782d6059a2ecc03d0bb11d363aa82fb05ce1d323aac75505da22421b8c371099222fa0b3c1670051241e43580fe917f13ac25945d9813600a2298c09501360f92037c06f0a62176244ec89d118a0fbc45f48c187f2032c13b85bd80c216f242cc011159d20265a281f48fbb25bc4b9839f12f5)) (q (ReplayFast.packedGroup 6 0x7040b781cf004a006c25081cb039a004c04081c5048a013c310862b0cb2001c17a83071399013e0278205060e01a20e2c13302a6099c13c406982a6073c0e5820100d209a44da8a3b055a28ca099c69b0266002c0b78321039e072c2db81c507ee13fc11184f100c6140c117813b034e0f9c1c3826b0d32160c31f426b84d61a4c036863284d705bc19085830a66190a099c2db0add01a60e781cd14ae26fc1568a5c809f073c0e5804e80cf04fc16e400787a62b240338069055a0b042628a45144a263c09981370316104c4a480e1049229ec15981750aea29dc00383670b1629e2122c1cf01d908060e78a91139a0ab453941c18962128428a419b837603aa076c8ed0bc223f2027ca2513660ab4518400b8c4e002c34f83ef0d4500b64cd898f055a260a005c19b02de0c84005862908ee1892005c00b0d3a1acc0b7832108ed002e0a98283001611f40168691048a1a0427d8280805b05bc19081530bda157c2d985ab08c615142a3818f01da1a7c0a981cb0b320f6413580c5078e17341858201009d002e0b7832102a6072c34b86a70afe0d7c2d985ab0a8a151c0c780ed07b2031401682010396073c34185b70d520e240a984fb0c3e0d5c0e0804f0b0a1abc1898071001619e2141c16f0642054c14186970d4e0d7c2d985ab0a8a063c07682c300c6195c0e58222850705bc19084770d19066e0a9819b05061a32140c15306ae073c0e585b70d261a6429085511149066e0cd8622838b006c0e58013038909e6140827904fe1892140c15304ce0a0413c405f881604bc21a405b80be016a0cac3170329028e05184ef0471035606a802886e729ac14480cb0d9d0dae02680e506d6258a1b8c4cb1425025e04b886686df138c24584e085e30bc43c38758802b0054286436d802a14221b1c01507150d6600a85d686ab00542ec4167802a059a1a3c015117d0c8e00a8a0a838f00540e34317802a16920b4c01502d1057600a815c861f00543a040ab802a02aa0afc01502bd0c2600a85be828b00540a24147802a051a175c0150a2d00a600a802885d3005425942af855e272a173c1cb0a210b760da855885a70c141b0813c854f0c8415342c787da2272162c3fb11810b0e14082dc819b059406642a1837a1b0214cc92102a509f600a826702a6106a054c2e9015102f61a380bc84af0bec2c142018402240a0d6c1ad090d0246172809084970bd45c541c39282091c497419b82a609ec13e862482df054c0cd81c3045605bc0e684ad0496298a0e1c1c30336054c0e6868704f612b40d8424b839a066c0b781530456270412a84f1036105be125819b039e073419f834902de07e4325424b8336073c0e6869d04960c9419e868903f2193a125c19b02a612c40e784a1039a19f40e18689045629644e082ad0a2a2992122c52b0a5a0f5a0cdc1cf039a1a34337824503360d0418b81610c8d091625884a10cb614541228153039607341254245848a054c0e781cb039a2d2c15689c104d226da125caa3147e09a4532424582a6073c0e581cd14b229d41348a34845f18ec34b81b70c65066e0cd86628387073c0e6831883370ca4330416f8cc61a74199868682a71d2c3384139848a27fa085cb1313f60ab4569401d803a1c7a066c29b063d021e0668818804f131c25c89d8803b15740764015803a1a8400e84af004e127c00a85190271007633280870cfe1adc32282f5021612bc24f851506da0dcc00e81b5066e0d745ab85b30246041c21d845f09221ad209ec943058d021e00e863504ae04f4445862f036a2c9c2d981070cf6124423189c30cee021c324413d803a095c31a82a1093e12bc28a813d0c82180c2d9810702a6193404386b10d5a118c2484153804e0db400a837302de054c0998974827b04f40cd8b890c2215341c6863c833712bc24f84ab094e0dbc1b985210a4618dc2258630827b143c1b1836d06e6180c0da88610b5e16ac299853b0a3a147c291843f09ee139c279822f0a6a117c21d81230c720b14161819b027a070c125847f061e166c14c4257895e127c25584a70cba18b4335825710c10b1e52389cd0492252a150c01d06760cfc32e429d89f6146a145c2f91385021e239808684af1484291865e82170dbc1b98141027e042a11bc20d13ad056e0ad89ef13ad08660ad81b0841b08344a28253149d083611f824912a907ee263874e83f3058418b41938f7e0e741d48b3082d711c41914139826e04e20a8c20d1231013e26b804e82730db41b9810f88222c944d884191671042e342844b0d55008e0fc81fa803b009c00e8023002a1a3a043c1630ba9021615e89de8007163c1c081948003000411b80030762103c2de803303fe06fc0428a0914850216000823707620f44043840f027223042de803303fe06fc00182d3010a0c1c5b98311021617ac12b83591261042e38e89e481d3271c4fc40858006000411b805700c6042c2ce8277081e02fc0d281a3010a00f401f815105b6043c17587a904a6064c3e880e905cd05460b587ab0f5a1edc3d881510f6505ae128825302d600d601a86d88327155436d416b82d60a2407487d682d71b4c3678b6f0d9905465b789c30642064c3b1410b8216000c5048001046e0f4409c816b010e1d2c5c285bd006613641b7825104a609540a8840505a5054616d8b7302be0c4414e803f12d6) (ReplayFast.packedGroup 6 0x27c20bbc233001209041a7834b04622374125831104660dbc2788233006a05dc47c87d905121b2436b81c51359092e1338153019606fc20781a9168a07cc0a280b1050105de004832106c2077c366871b0fc61f1c3e68543049603940bb41df85121b2435c89ad03be1b2a1b9c009064200d422887d905121ae439d89ac86df1f9414486dc85230a4449a42438ea222b445588af080622a2119c23304e6078c0f3824316c209d402c856306de2204147813c86df08cc1218275019e158c03e80b70419090e113823304e6078c180423380120d2c18882a3046609dc1b78220846708cc1b982a303ce078c0f28b6111020a3c1214291926e0e7c49d42338546032c207856103ce2d841198795052108ce065800905460d2c1198561081e079c5b0837c86e70a8c03f807d06e62d9c306437386e608840f184ed06fb120427c4373854600241a58311043e09dc1b7c1a70b290b8617088bc86d70e4426d435787de22c210dc893043622e21a6c3bf07860fdc20e41e1911e22b40f08750866b132c23a4313836e1afa176c04f16e90ba61fd83c285cb0c540be834c85230a3c30a42538fba094c50c8a03073e283204ec09d04e509c627682e8848727ac1298960841b083449c8243138909664f8823f14b9094613381530476051c5c04241862a028459f421b85da1d5a105c27b0e722154172873e826b0e3413d8134832f051c1c9415182de05a418e4031806212e4496413591de1d42074c96501c6037c48b40ab940e1bca04bc1a9028a2022026c1f3062e05140d44009826a025c1ab80e901561674207827107fa02ac04b835716be0024074822302a2103c026827682db06940d18196815713f41ab80e901561c1c499856301ea053a055c09706ae2d7c004815102da23c44f989f713fa00c407284b904360dac4fa85bd07a602aa0b6c009012e0d5c5af887502a323d40a888f3075e28120a8c3a9075623da09cc139079a1e4209cc33f067a1e6a04bc09706ae03a40a881d9027205b41fd83d682db03a41ab809702a20114383816c83b30114383804902d9075e0c4817f035105460a8813482730024120813882db02dc5b580ba82a313f40a8408f81f2023a0a8c097078504d6004837d13f1025e1ab800901d200f404b8259026a09cc2078b66826b04d42b180f51436053e383803d064618642d0816502320c6a09ac707126504b61d3892c822717ac19e833f0ed102ae13681d8812f00244fc408f808602ac04b8b44801309541288009161d013602683730fad013614282870df101265af83fb0749002627e838b06ae186407484ed0012103c13b81a5034e0c6c27c8b67093a00f4111885905ae0a7a004c0e907160d5c04c861909da094413783d109f212742658151029e075c004891b15fe2c2c07280490422044c1e9816d06260c6a024c91b005e2c2c5848135009a2c12004c4ed09f2132c30c826f07a2053c0eb809902a2132425a826706de2bec48a8b01005e03941b58af904160f4c1e18705020606fc05d8043134216e41608049066a023c5ac857d0af615e4004848f0a5e133c24b812d07ea144c4e1829086df13b427c84cb0c3209bc1e8814f03ae02640a884c9093a12d4133803b076217f41de83d901b616d4081836f06350f665b382c70086245c581807113450ec601d84ed09f2132c30c826f07a2053c0eb809902a2132424e84b504ce04d4089816d06360f0c1d880db02060dbe0df80bb1372010c2dc85a706f617042dd8ae90a822d54113829106de26043f643b196ce010c2dc89a516220d9616085a686270d942dd84950626036c1f9813316922b72189c85915d2089c14bc7610da104d609a820b878616f20a7c09902de00f402a8b67017603d40e3836d169a053c300415183ee082c107815115c200f402a8aef169a02ea094c4d3078d01c601d84bb084217e42fd8313049e14fc038829702521f3a1d2c045016d03a61d8825901d20e9450d43d7808a2d9a120c24104b227221e8c4990946288a1e6c349115d0f1e25c8872878b2da42f840e9876209041d280e90be627121d8c3a513f103a607483a586ae0e2c2f9825504a22c3a1c5c25107150e861fd86c6873b0b34436404b809613544be435f914e09ec4314235807a0154227809909460d7c11a438d90ae1cf417d8864871708fc530438192be02da1bec25914350d9e30080ba86bf05bc01481f502ca0a6c18d4357938e259a15cc11500510abe1ab82ae856b0ad415c89dc829f04640a74357858226a219ac4c5006e2bd2101c203151505ae196833502d611bc43d430b93ae265c1558a7c83e30f142b681f085e3203c3b68807101a0a2c3d342dd81921812161c4ff05672d7c2658906821b1fc418c40dd9442043406e4283837e180200ac4cb00290a0627e818484f317e401d824f0d49022e294808b02ed09ae22c83cc815703e4055421d85b6087410b890a80df05e42c3404d874a0f54026806f07e509a602d8394848b233438583ef11b108be5ad8b4e840b00342e9420183f6131c2c4837c838b06f429082f0838317a40a4819a8267171c45a88c30ea5020604088d511b6119c4684081810211ac23088d68103234c23188ce80d3013c46d88d508d21e82027c04f0f46118c3cf404f88ca11bc46b401b801a26ba009c47910ba05ca005c42b084d001e33a81330016)))) (q (q (q (ReplayFast.packedGroup 6 0x1e72038c00912022a7c5af85bd15260fe43ce80870a620eb427581bf09f202ec2648043154616e41b289928063026c1118103006a05bc06d81f700120f2c27f8377036203c407c85bd0132023c0a880310912011424d80bb089e141c0f28601169a046401440318012019403889d911da274c01889d080e30024032825f155a24345658ab700e226620a8c9cf153e240454a84bb025b00bc09641298136089a084cac704be275a081c09b006a077c07f409b80f201cc03f803502de07dc00481e1020603bc27f8b5f0212087c20785f311be0544180836d0ab61e7404d82170252082c19342179532273c54983a900760f1a105c3a91496091c4e841d181de03d43e9879d091a082c2ad4109820601fc0f084ff16be03bc07a807900e600d40b780090442053c0a8810906da156c3ce85bd103e0c9c54c89cf1526292454b81d1152904262b1810909fd053e0a78234838f00244e68247148d04a600489d5048e2932081c1e100f201cc03f803502de002408181c309da071c094821f081e028c42d879d06da2a6c0ce8138841b0cdc1a183450f2d067600482c311ba0de440f4129806a07840e181c700fe00240ce822103c6028c3ce8128838f0c040e341c3801223ec0e1825d049a26f20e1c009038507ce004895504ba275a0f3cac507522aa20e3c035038d078601a80f703bf13f408141c7851e06760048a81129609744e641038012098c4e7894d04c22a8201ac1c7020600d42b18227044606742da81a109fe0b7446e81f5059a232a0cec4fd0339071e03c810316fe01fc07b84ff16be03bc07a80730012077c46e84ad069e02bc0c581c705d6123408f87d308b209ac21a841483bf06441a741d1812613a41b4419d806a056a094c2c3025105de1b6834e825316f440f891c820700d4061c009046d026e26884d509a60e5451540358642002411480c309e2026c05285f304ca103c0f1858d0a0210cc2d880350252103c16d81d903b6032c190800909fa040c25f81ab06b60f0c0f041298136030c2f9840f044e00d62f981e70196026427681cd03ee002403f807901ea03dc01a8b5f04a2123440f8ab3158a275c3c681291551026e06181d10186026c276821f081e1ee427e81850b2900e601c898282a708bc210409b844e054c0658177013604020bbc4fd0185054e03980c3044213b43dc84fd030a0b54084c8dd03e9030e08480c3026b032c2b083008213030c27f860d02561e5407c80f1062a03f40d440c38c1a1e5411340b3914e15a446240ab86220b6204dc1bf069d025e03a8572811305141814049892616d201ac0ef02220baa004c049015600240448049012e1e5404b8049001203dc00087d30012012404b80ab16be00d42f980011005025e02480ab00122e1401a8097018608e424d800114d621ac0bb4097801201240558035170a025a004c09b0012012409a80ab007a02cc5b48109110104d6306809b0156012401a83c50419026e024819d01de03d403c800916fe06a409d834f015601240ce80f70f2a00d42f98b5f0012026c0f9815303be03bc07a807900e6018c19080af0322062c1b682eb026a047c2c184350485026e03980ef01ea12b446e848d06f2026c3ce41f391d6064c11f8a68833b1834004819d0502085c27e8b3709e2012401a820d014613b43dc879d03e5085e27e8035041a028c3ce80ab00922bcc01a82b304a60d7a0cec4fd006a06fc0ce8100841702bc25681c683e7140c0248063015600d40048321065e116c0f9820b0b9e1d6c272827b05da085a105c04f10d107ce0d7820b03e60b8410d846f0f25085e500885283e70024190820b05c2086c20b85e509ea14dc3a688b682a7054c13d868a83bf02ac01a869482130a542a7409b807a026c1aa8147023e111a055c109006a02aa084c109079507164af80ba82130424024807f00f600d4004829907421f0c38b81c5030a0d3c1a581bf0c02031c18785f1019a0b4a0e2c035009203bc07a806300120c8446e801316fe008c0d4813b04ae1f62084ca51009300d4055810900921832084c035038a06fc02480af016200240be84ff01ae07cc1fd8087053229ac0ef8197021107ce11380fd91760c02024c035038a012407e819d818e025e2f8820c809307140df8087001202bc058817d012e06741fd804901ae077e01a829914d6065c032419d838a06fc004817d03420b740818097016200d42f9829907a20c3c0b9819d006a00241a587c5063e03343e182ff045a0ffc12c850f0f91025e00481c502fa02c401a85f3015e06fc11181cb168a00a40ef80f111ba025a0efc03500120f4440480cd0695074627e80fe838b0d3c00441098212113c022849b0705035e07c80f1035100d601a856301ad0136058804c82ef0b2c12d8255052100d60bb80350c19035e11980d7052d00d6004817705ca026427f823316a200d40e280b9030e07442ce819d06e50746119826f03520b4410b8296838b08cc27f8b5104ce054c065840f07f60b1407c81a905a2051410b804500ca1f9a01ac23302ee0c1400482e5038a085c01a81df0fb107161198361060a13fc1f480090642103c1fd82c501f22d140f982170932122403287d716ee1fa2010c9b9004105de004824109da08cc1a5834f046213e446e84c9049605dc14282870dea1c0c0e886f50d7e0bcc18387010a1e) (ReplayFast.packedGroup 6 0x13fc01181f700f614442ab856314a6028403581450c3207dc2ab856309fe008c03d8a530142051427c849d030a13fc59f801f060e1742035c07b00ea04f2026c09b009900d61588a81056a264a018c34f05060d2a011c0310056008c0fb87291022209c418882f006a13740454023806207dc015872910220c1441880231066076c04b861b0ee2168c08381ad105d00c601580f9010e02441f483f907f606bc0358031081a2ddc2f380b301ea02a440a409183ee0c14043802b01f201ac04880c903ee035c20740c984fe07dc06440d78bde0f441bf40c98f8a2004145876a812300ac0fb830501f22a2a035c087005602ec048403181f2032441a80d70ad201ac0184087805607dc18280f90232040c1f4808715e2083c4f5410383ee06fc08c8033005603e44a3808704fe044c0658b6b02061e54080411983ee0c1401580f90406025e1fd81bf012e07bc1e5810391ba040a089c7ff0fee1c8c3fd806b0c0d040e0df85630196103c1c781270c022cfa043c0f90e5a15a441a81b5102e01ac09f8580806707fc3e98033010d03e617b82e30e4d02460158733109a205c04881db03ba103c3ff40f58ef20d0442840d7817602cc17b8568816302c439940c98e661cac39783eb0ad102ee507884e81671cdc1a0870e816306f439887230e560a7439740af86760ce43bd409b904e0bdc395408f9062211c5b7884c81130bc44454071900e203c4e1876c80db1cac41d8837017a1dca033c06710620bdc39a406785f20bf4394404d904e2ddc41b404b96ea20c4403883310560fac16440358e5201ac3d5403180ce205a017c72d105220fc42181b500d900ae0af802b02de035c018803500962d7c01785f30132032c2078071011203e404788dd00ca04e40b58b45009901c6207815f0056035c00480db139e240454f8103042a01c2017c15f01ae012c5af8035005600c400480db0ac6081c00488df10ea00ba044c15f01ae012c5af80350012077a017c119005d012e01a815f005605bc06b803100120e6c1fd85b5009613b42f985070196103c5b581d906360ef426c81d309520d8c044812d022502264e78a93150202cc551404b806a0fec0d085b50736057c015816f01ae00c400480db0ac6237c18e802f013606fc05780b101922374043802907820e641e184cb0e220e12017c9cf1202040c25d802f06a6012c5144035817603d40af80d701122d7c07b803d0056002446e8b65006a067440f805703a103d60af80d7017602245af802b0012237c2b180f7007a00c454c8a93075205dc0048a490fd61eec1158b650fa902ee0af80f50056035c2f9814f081d02260af80f70ac605dc05d815f007a00ac0448b650135022605d807502be03bc07a803d005605bc01880af023a0c5c0d4808906c2071a0afc1f30175051618d823102bd02ee01580ba823b02bc0588145005206a408e82d882a70a7c465412d843a17ba015c153005604b40b283fb01ae00c407f81a103b20b5c0bbc0d70062004e46e801282cb04b406b84fd056504b601582e9025a00ac018821d127904b60158031001204b425f87e6825b00c4190800907d2081c096415380620c14018836102a3002454541298f7e064c58b83a3164502ce15b888b016604a4177816481670bf417c8742809325744ee824914a900ae01580f7009203bc07a803d01ae00c400480b3073601d40a883b50fa6084425688dd066a158c00981a902ee065c1b080231512289c54689cd150e2a1425d815282a300ac0598075073603dc077803d01ae00c400484ad11ba05dc1b0837f060a289c54689cd03622a0a059c0f7009203d401881ec8057035c01881fd030a12b446e802b00ea01ec0f580b305ae04f60a88556816700c41b08305000900ae0fe82c301ae23742568185166e00c400480db170a07ac25a84c9027a056c16b802b007e155c211824b016616f41e98aa91576079c136837a81670b0c01880090fa6207c05984e5118e1f9c46288c905161e6209ec0d7006204f20f5c8dd09f211d4529855703d507f627e80d6827b0d841bf840f0be20c0c09e41ed8a9e1fba0f5c2d705a50786004894f13a2092452540d781ae13fa0d8c03b09aa07f41e34197869e02bc058808882d704e40b0803480970824025415b963e056a0b2c2b70b4d024e274809307aa17145a7415b970a051416b4151819605da096c7d708ee1fa2059c71d016504a63e5872105ea1fd208cca9f12020eb454940f1918e143c46440d782b6183430480310012036c0478129060e035a04dc09b0659035e0478099039a03c407c80310012036c08c821d01ae0544096811301620514300412d81320734018812b0e3207b40f5804d0225035e04c81cd06960c5406b814501620d3a094c2ff023208741ff4119939a2a3c47f8a85151a17bc260812c811f02640e680f101f20fec1fc82c5011e08e400684a30729040e4e78a9f120208540a840a1814208ec11c81650645026e19e83490662227a047c0990256065c1b34035806a22bc199889a806b0cfc19288a08063040c04d8035001204a41118031023206c41fd85b503c207642e185f3063a0f041ce886d011e10743ae8b5d047a10940058ac3054e1d1c0b541e183620fec04d83c283630464018809b020600245af81b103bf12fc43a41b189fa00c208cc0350177002454d408f86e2)) (q (ReplayFast.packedGroup 6 0x4e00f8409002504ee4eb8aa904f2039a074c307024213f410f804106d601f41dd830101d2028209cc0090cd904d64eb87f31551047608e811880830c1c09084fd0776087c031839b026a00240204135870e0b6c0174131817206241c0412d83c61672093c1bb062503e642c80f880eb264c03a89ce824313f41e1411d959229f415689d682332aa42d389d68227201c2a9880c820b1324254851481f3010c09b40e7958a28b426a810481c706e42b380e681bf037c07180f8817b02f408b801282232224443846b1119040e081881c821f073c15c410b839a09c2084c001000d01be0cf806e820f1fe42b487fe82070cdc1958345113d0406098812f0051038e07280e311cd03fe15489ca81f7223443b832910dd032606483e481f32424070895681eb2aac0ba89d881d3013451c80e880ff01fc02f40f3843e017a06ac057110102a606a886c814f02a405340ef8382120a06fcabd12f2037c49140e983aa09da06ecaa902ea275a06cc9dd02b22aba06bcb4505a2100206ac5c90b7a09ca068c1e3044503361118306819709f413a40c981a20352063c05907cd02f6007877c8177058c22b40238216008c50f82a515b5021605d80bd0552021205ecad9054a287205dcb1115a20ab44fc40b3831205fc5a280b1831205fc0cc4005800a110c46d40af87be09a2056c05b035209a40688028815303a407180e511c5029e4a68a9901c22402050c0090a91026e112802a812f1b942b486ea81271b7c420409187ba0362047c001017100ae047802b0bde1ebc047c71d02a1022e48f81ef06a6052c2244035806a21dc3c08341111902260c3817d0351021e088813680f3265c56482c113ad01b603689cd13220b04548407585760aac53a406d856a260c15b899a805b01b4016407186ea043a035c8430e5a20a406e884080cf2a6c56482bf132d017e18380010e3a2a2c02ac00912f500563a58014806b083401a404f88e6017a026c74b06b1012e03e807700fe001c0144041958a275c55481b1145900fe37d8357116500ce5598a4f15762ae40498a2c806300240848a9a8057019c504401d87e20072011c2bd05522782009c147088d00162d6846b08da1e8a000c013081e000401580050a7a078c50440058026103c000802b000a078c3d740058062004c0118001005600cc1f482c5000a1eb4395804b106d00165788ae7000a21c41d38afd122100ce009802309fe294c027403180260f2c52984f900460012009c023000200ac00982270f5d004e015801307d20fe41fd80330b7a00fc038804100021e5407d80f30f5e0134018403f8046000401587af007e089a025c8390a96204a01fc02b0002004c1f487af0066072c031803f0095010600983fb00660fe4011802b00aa089c020405591ba16f402a855703ea01ac038804d809a20bc41387f9105606dc14e8926809b06d417d85dd009901c639485dd016101ae07980f701f60fa401840138056004c0358b6d05f6217a035c02b015a1cd2009c02315d6004c27f80230056251c3ce84eb009f001427c4013804625c427f8033009e004c07f404f89fe00cc46e8556809b20e4400884d108e0a74425403180622102025c0710e5100fe03183e90a7a03cc07d872d036a00fc0ae81a902761644420404189e2000401587ab0e2a1edc3da81b500f61e9a019c02304420102011c02300660fa416d802b06020b34420804b064201345a68824809b00d40354033806604d4011803309fe13c410f80ff0b6a00ac2f98b49063e0132019c00100561ecc3db802b0002013c3d687ab0e2a0b6c4e18763037e00cc3d88ae31705013e0118307043e0f2c07f84f116920c040f185f311960c64015804d8e5a0134406882f036a013a026c843105206dc026880b0a662112036c123055d013640e880f06522012025cb771051008e011802b0002088c3d74035815e199c4194023804606ac07d81bf09fe13c403182db005601ac027804b009a00d2027c82f109a01ec427404d82e201ec0e4404b8e521cdc4e1870e8047008c1f483f907f603dc079806305b6000401587af009a01d40188669105e2034427815506761ddc12b815d027606a2018c04d00f201cc0318591088204ec09181a9006205bc1a3816902ce01ac036881d009e012a03dc33b0a6501d641c88311116214419d808e809b1cac39787290e4a1cdc50a873280470c0416d830700e601e403f804d09fe23741ca82c3095208f401589470e5a008c4268837101a225c4274023895a018c207802b08821644091813b02820b6403a81a5018e03bc18785f1079e0334090834b0896008c2fa882d0f06208a03ac10106da0712026c04d03fd00fe01f813f102e20443b7881a807f055c21f85af007e01c640888310c3a20ba01fc591007e0d72035c0711019013627f807f00f201cc46e81d0808300ac00087ae807f02ec41740239532297c5838a3d13ee2c3405389a2800307dc000802b00ce24f2000c0010a220fec1fc85bd004600ac421883509ba1774598883d071220fa000c4ff11ba000201ac833017a1dc2000c02b00ce07dc27f802300d62e1402685110aae2c7c2b180cb14a6010401f803d0476040459b831b037e0b341168089006a01b4000878e809b008c01582e700d607dc0ad8041064201d43e989470252013203ac0011576079c41a406b85ce) (ReplayFast.packedGroup 6 0xbc00b805f03ee202c00d801d001e0e54094803e803b00cc003802c803707dc01f80790002177c1118065024e07d41688395073a00941ef80b2801b000400d800c80330104254800100be0064061885900362ba44408222803300cc46e802f0082017c00c80c3000200740a2822300ca12fc05480ae803b07e40394019808221f200bc01d0032010427e8016803b038402f40198066017c000801906020a8c2b081e30772068c0d380cf013a09cc01a83a5015610a200cc0d300be000430982a2802f00bc026400f80be038400780630026030c00e400f8026017c006822311ba07d4166800e802713b4051885b07c9003e465810d038603ec053800e801b004c00c8017001a017c254822315d201840f285f100760f3c27e828d095208f40008129005e2aec023807f10fa0174076403b80be004c11181e503d2237427e80c68027015c02f803b002e006410f80510136041425482770be200340fb85dd002613f40618129005e037201dc09b00be015c0298019001a07dc254829f047a13f40948449005e004c08e402d80ce00b4036800110b202e40c384a9053e0b3c1c0803d0075010e05b83c2808300040204013882604dc0384007830205e40098b45031605bc03780430202045c043810f060e087c0008007031a048c16d830105460b7c0488b5d01ae021405d83f707be0444339812080df0c1c0098181043e03f44af4013819a0004003806f00260fa40c58141019a2d44003405580fa025c08380c101d605242f485b1114a0d444174007860e01540c5816f02f20604003807b000e0c040c088bb12bd001e000818b0302063402a859f02de05e4003407b813e0402003c30916d2001c27f407381f62a6a02ac00101f1011e0178acd001212f201fc4bd01b100960458b4a804701cc02a4011804a0042004c0090279004e0208012803b00740074005800a16b200ac4fd002a0414017856b00f6036c55d88d9048a0fc404488c6802b01ec265801510d61224472401585b601ec06d802f157613c40448093008e029402283a50206006c04a84a911ba0054378803f018206e41a880e30bb616ac031818f0782008c017822303b60e7406288cb0632228a011c1730045011e03d80db005e2aec04480930996011a044c07b01b6132c27c837107920f8c1d283b511c901fe4a988e112b225444ae813b096e10845ad8912808f12a402380c280f7000427886f70e1a1c24044870b037a01ea034c02f1589011e46e810a806b10bc0034033806a0d3c07b40238a221142007c0010dcd002e3a5800f0e0e0652003c05f00020104265837108ea0e6c0198001000e01042658371001611540798069086211d405a804700fe17dc06f80c9022a0d3c011812481930324065814e81e7000400380410996002c2138475008e0dc409780c901e601fc07f82a3029d03fe2fb804081e70e6c019c3c101e600bc01940b58002010402380b5020602e42ff80fb01ef00bc54d40bd826603da05bc02b077d02a60548484816705ec0c181a880bb0ebc02e409b801a0a32045c2bd01fd022600086fa80ab133402980888057023c1d9802b01160fdc1db83e90002010405e800100360c1c1518301007607dc111814d016601540b08b4d030e066202ac12b069603ec10c80550e5a04e4203852680570edc015408b87ee0edc0008043027e026c05b841d012a026413a8227011504fe00083b307d20104010818b027e050604c821900d504fe0218001016d04b6000885881cb1bb407286e2824b000437b408980a2022207bc02f151501360268aba80772d2406640399642056450b4037806e00e44e84037807600dc4ca40918122027e5a2822281230a8c45d81a9013e0242024c009009101ae017806a8107005c007808281cf134c51540e58d761b94377852310c21b82057c17d015d035607b83b701a903460dc8904814312940a94075805e081a02ac9a5153a01d45498141139d013600082c6805f00bc18080a100aa078c13b81a705b20a4c1398229034600bc004872d105206d4405884305b6211419d87590b5e16ac27b84e712e60c34091812510421dd4068829b062210a401e804c805f002402a80a1005e159440a402f8012210c396882905f600043738055014204fc420854b0b260fa407380e5106a17240968213070e00ba02ac00100a9028600080a0829f21b45ae841c825b17f405183e280ff01fc1da804081cf0004049406f81ee0ee4009c06f0bbd0046008801280fb039c03e410380022d9a070c12d0601007641488350ffa00744204071882601c2041c00101050176070870480b3133402c805d03ad03ee08180fa82970f841dd40a9829a02a2046c4bb042a15dc046406f840a0144006806f0302153a057c187015e02220a3c3bf07b60f0a075c0eb033601f20a2c01b110100ae113802a80e701cc02f4141883e0802063c86d018e07d209dc92f11c208544ac4127955e243c1d68acc82431d144418785089a21fa08cc42313ae265c56482c1023103a61cb838281cf0a84093407d854201f40d986fe817b0d34066407d8542049c3ab404180820c1c090807d043e07dc1cd800701d2050405e813b01ce13242f1830a8277108c09d40e793ae2aa4073859703f5009e01389d109762aaa09dc39b027505061838121073607dc10f80e9082604ea09ec89913b1))) (q (q (ReplayFast.packedGroup 4 0xc216845f05b6004c03380270432044a00ec02f003a010c007401d840e005a007c00f00320fa4035401189aa039a002c0050ae20202007c0130c19002e1f480a501a1001e003802080130fdc00c4003805e00241cd8003011e001c02f81f700160b7c08c400b8006002402f81f7003200ac1cd808f0322001c005800f086900260018009002e081c0118754801f0c042ee81f1001d002e0478007032210f421a8187003a051c005811f0022052a00ec879028500460278929023d002e01180248007000c00583b90031002e183808f030e011401988bb0052088c0478187020604b40be8b450322001c00580a103e9000e00b808f0322001c022817d030e0e6c00184890e9210dc24c80111356008c00e401180b603a422280110059000600080e4808f000449940418002015201fc00111d100ee0008130806b0004058403380020e02016c109015900a600083a4804f00041eb402582120d5200ec0011101006e0848028802f005c1f48019802613fa00bc02f118a229c4428476802b009c07a84df0bf217ec127853f06f62d0c4e84013801202f2007c30b0269003600080588013005c00484750996010401784fd00260132004c01509fa003400c84a9047a00bc0208abb003a07840048049075203c2006c0330952237411e8041001a) (ReplayFast.packedGroup 3 0xb6c05283e9002600540eb8035017e09bc0f18219005e0004077800b105d005607e8011801e000c003801907d2004c01e801100ee00fc00a845d003a046c0a0801a803b003c01e803b002b003c0018019007a004401f839b000e16a400981f7000a00c401c4011801e020c0234007801e004400380bc802300740178413003e0044007801901aa020c00b80290f150046007801900d207dc009839b00560ee40258037013202f410f80030022086400a401f803e0074023800e80432cbc492808d142d007601780bd001e023c010801d001e000c0b68019001e000c16d80a507d2004c013821904ea0102010c01d001e)) (q (ReplayFast.packedGroup 1 0x1c2c78017002201d2000c00f011e0064007802b0022004c001800700d200040218045007e00c400280208003003c0088223001a117c00180190012) (ReplayFast.packedGroup 0 0x17a0c1c05e8001001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16350 : (runProg 6 (evenMask 217) (s16350,get4 s16350 0) p16350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120 h128
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have good : Claims4 f s16350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5325 u86 86) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R Z7250 u82 82),Z976,Z976⟩,Z2104,Z3823⟩,⟨⟨(R Z188 u76 76),(R Z5546 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1188,(R Z7501 u88 88),Z1188,Z1188⟩,(R u63 (R u15 Z2421 15) 63),(R Z4426 u96 96)⟩,⟨⟨(R Z403 u88 88),(R Z6795 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z7696,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,(R u49 Z2920 49),(R (R Z4857 u96 96) u124 124)⟩,⟨⟨Z708,(R Z7034 u116 116),Z708,Z708⟩,(R Z1760 u102 102),Z3498,(R (R (R Z5106 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z7290 u82 82) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2155,Z3982⟩,⟨⟨(R u65 Z237 65),(R Z5671 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z7520 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2529 113),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R u65 Z452 65),(R (R Z6864 u44 44) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R (R Z7759 u44 44) u108 108),Z1500,Z1500⟩,(R u63 Z3024 63),(R (R Z4936 u76 76) u126 126)⟩,⟨⟨(R u79 Z743 79),Z7118,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1822,Z3575,(R (R (R Z5161 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z7378 u44 44) u108 108),Z1078,Z1078⟩,(R Z2211 u44 44),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u15 Z308 15),(R (R Z5754 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R (R (R Z7552 u44 44) u88 88) u108 108),Z1308,Z1308⟩,(R u49 Z2548 49),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u15 Z519 15),(R Z6932 u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1516,Z3320,(R (R Z4966 u76 76) u90 90)⟩,⟨⟨Z811,(R Z7191 u82 82),Z811,Z811⟩,(R (R Z1869 u108 108) u116 116),Z3641,(R Z5218 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5463 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z7439 u44 44) u108 108),Z1095,Z1095⟩,Z2349,(R Z4266 u86 86)⟩,⟨⟨Z366,(R Z6717 u88 88),Z366,Z366⟩,⟨Z1398,(R Z7640 u116 116),Z1398,Z1398⟩,(R Z2672 u56 56),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨(R u79 Z647 79),(R (R Z6977 u44 44) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1631 u64 64),Z3417,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124)⟩,⟨⟨Z941,(R Z7223 u82 82),Z941,Z941⟩,Z2016,Z3756,(R (R Z5264 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5330 u86 86) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z7256 u82 82),Z980,Z980⟩,Z2113,Z3858⟩,⟨⟨(R Z192 u76 76),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1196,(R Z7505 u88 88),Z1196,Z1196⟩,(R (R Z2479 u44 44) u64 64),(R Z4510 u126 126)⟩,⟨⟨(R u1 Z411 1),(R Z6802 u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R Z7709 u116 116),Z1447,Z1447⟩,(R u113 Z2958 113),(R (R (R Z4872 u38 38) u102 102) u112 112)⟩,⟨⟨Z712,(R Z7042 u82 82),Z712,Z712⟩,Z1770,Z3517,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z7309 u88 88),Z1023,Z1023⟩,Z2170,(R Z4034 u112 112)⟩,⟨⟨(R Z271 u38 38),(R Z5710 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1295,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1295,Z1295⟩,(R u113 Z2534 113),(R Z4678 u112 112)⟩,⟨⟨Z475,Z6890,Z475,Z475⟩,⟨Z1504,Z7768,Z1504,Z1504⟩,(R (R Z3096 u44 44) u64 64),(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z7127,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z1830,Z3613,(R Z5195 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5401 u86 86) u124 124),Z88,Z88⟩,⟨Z1082,(R Z7400 u88 88),Z1082,Z1082⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4136 u90 90)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5760 u38 38) u102 102) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1364,Z1364⟩,(R u113 Z2572 113),(R Z4770 u90 90)⟩,⟨⟨(R u79 Z555 79),(R Z6946 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1520,Z3326,(R (R (R Z4977 u76 76) u90 90) u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7200 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z1913,Z3661,(R (R (R Z5226 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5477 u38 38) u102 102) u112 112),Z159,Z159⟩,⟨Z1130,(R (R Z7448 u44 44) u108 108),Z1130,Z1130⟩,Z2358,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨Z375,(R Z6748 u82 82),Z375,Z375⟩,⟨Z1402,(R (R Z7662 u44 44) u108 108),Z1402,Z1402⟩,(R u49 Z2719 49),(R Z4792 u86 86)⟩,⟨⟨(R u79 Z658 79),(R Z6989 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u49 (R u1 Z1678 1) 49),Z3437,(R Z5072 u126 126)⟩,⟨⟨Z951,(R Z7231 u82 82),Z951,Z951⟩,Z2030,Z3761,(R Z5273 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5341 u86 86) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R (R (R Z7273 u44 44) u82 82) u108 108),Z984,Z984⟩,Z2135,Z3864⟩,⟨⟨(R u1 Z212 1),(R Z5603 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1207 u56 56),(R Z7511 u88 88),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u49 Z2518 49),(R Z4522 u96 96)⟩,⟨⟨(R u65 Z434 65),(R (R Z6824 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R (R Z7726 u44 44) u108 108),Z1478,Z1478⟩,Z2984,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z717,(R Z7083 u88 88),Z717,Z717⟩,Z1799,Z3536,(R Z5138 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z7319 u88 88),Z1063,Z1063⟩,Z2182,(R Z4072 u76 76)⟩,⟨⟨Z284,(R (R (R Z5717 u38 38) u96 96) u102 102),Z284,Z284⟩,⟨Z1299,(R Z7532 u88 88),Z1299,Z1299⟩,(R u113 Z2538 113),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z503,(R Z6905 u82 82),Z503,Z503⟩,⟨Z1508,(R (R (R Z7788 u44 44) u108 108) u116 116),Z1508,Z1508⟩,Z3195,(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R u15 Z762 15),(R (R Z7166 u44 44) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z1843 u44 44),Z3617,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5417 u86 86) u124 124) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1087,(R (R Z7408 u88 88) u116 116),Z1087,Z1087⟩,Z2326,(R Z4190 u86 86)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5798 u38 38) u102 102) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z7583 u44 44) u108 108),Z1375,Z1375⟩,Z2594,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z579,(R Z6950 u88 88),Z579,Z579⟩,(R u63 (R u15 Z1563 15) 63),Z3352,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z875,(R (R Z7205 u82 82) u88 88),Z875,Z875⟩,(R Z1922 u102 102),Z3686,(R Z5243 u112 112)⟩⟩,⟨⟨⟨Z165,(R (R Z5528 u90 90) u112 112),Z165,Z165⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z7481 u44 44) u108 108),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2367,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z383,(R Z6753 u82 82),Z383,Z383⟩,⟨Z1407,(R (R (R Z7679 u44 44) u108 108) u116 116),Z1407,Z1407⟩,Z2753,(R Z4802 u96 96)⟩,⟨⟨Z688,Z6999,Z688,Z688⟩,(R u113 (R u65 Z1704 65) 113),Z3460,(R (R Z5077 u86 86) u96 96)⟩,⟨⟨Z966,(R Z7237 u82 82),Z966,Z966⟩,Z2048,Z3765,(R (R (R Z5281 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5350 u86 86) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z988,Z988⟩,Z2145,Z3875⟩,⟨⟨(R u65 Z226 65),(R Z5615 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,(R Z7515 u88 88),Z1261,Z1261⟩,(R u113 Z2525 113),(R (R Z4546 u96 96) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z6834 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7740,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z3015 u90 90) u124 124),(R Z4924 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z7093 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z1817,Z3553,(R (R Z5148 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5380 u86 86) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R Z7340 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2186 u108 108),(R Z4100 u76 76)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5748 u96 96) u112 112) u124 124),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1304,(R (R (R Z7541 u44 44) u88 88) u108 108),Z1304,Z1304⟩,(R u49 Z2544 49),(R Z4734 u76 76)⟩,⟨⟨(R Z510 u90 90),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1512,(R (R Z7836 u44 44) u108 108),Z1512,Z1512⟩,(R Z3203 u64 64),(R Z4953 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,Z1857,Z3632,(R Z5211 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,Z7412,Z1091,Z1091⟩,(R (R Z2344 u111 111) u125 125),(R Z4246 u124 124)⟩,⟨⟨Z349,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z349,Z349⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z7626 u44 44) u108 108),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u113 Z2636 113),(R Z4780 u112 112)⟩,⟨⟨(R Z591 u44 44),(R (R Z6956 u88 88) u116 116),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1617,Z3375,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨Z889,(R (R (R Z7212 u82 82) u88 88) u116 116),Z889,Z889⟩,Z2002,Z3696,(R (R (R Z5259 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5540 u90 90) u96 96) u124 124),Z179,Z179⟩,⟨Z1183,(R Z7492 u88 88),Z1183,Z1183⟩,(R (R Z2399 u102 102) u126 126),(R (R Z4406 u90 90) u112 112)⟩,⟨⟨Z394,(R Z6762 u82 82),Z394,Z394⟩,⟨Z1412,Z7688,Z1412,Z1412⟩,(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z4849 u96 96)⟩,⟨⟨Z702,Z7018,Z702,Z702⟩,(R Z1735 u38 38),Z3491,(R (R Z5086 u86 86) u124 124)⟩,⟨⟨Z971,(R (R (R Z7243 u44 44) u82 82) u108 108),Z971,Z971⟩,(R u120 Z2066 120),Z3799,(R (R Z5316 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5326 u86 86) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,(R (R (R Z7252 u44 44) u82 82) u108 108),Z977,Z977⟩,Z2108,Z3830⟩,⟨⟨(R Z189 u76 76),(R (R Z5547 u90 90) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1190,(R Z7502 u88 88),Z1190,Z1190⟩,(R (R Z2475 u44 44) u64 64),(R Z4454 u112 112)⟩,⟨⟨(R Z404 u88 88),(R Z6796 u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z7698,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u49 Z2921 49),(R (R Z4858 u96 96) u126 126)⟩,⟨⟨Z709,(R (R Z7039 u82 82) u88 88),Z709,Z709⟩,(R Z1761 u102 102),Z3500,(R Z5109 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5357 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z7291 u82 82) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2156,(R Z3986 u86 86)⟩,⟨⟨(R u65 Z239 65),(R (R Z5672 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z7521 u88 88),Z1287,Z1287⟩,(R u113 Z2530 113),(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨Z459,Z6865,Z459,Z459⟩,⟨Z1501,(R (R (R Z7760 u44 44) u108 108) u116 116),Z1501,Z1501⟩,(R u63 Z3025 63),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R u79 Z744 79),Z7121,(R u79 Z744 79),(R u79 Z744 79)⟩,Z1824,Z3578,(R (R (R Z5164 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z7389 u44 44) u108 108) u116 116),Z1079,Z1079⟩,(R Z2214 u44 44),(R (R Z4118 u76 76) u126 126)⟩,⟨⟨(R u15 Z309 15),(R (R Z5755 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1311,(R (R (R Z7557 u44 44) u88 88) u108 108),Z1311,Z1311⟩,(R u49 Z2549 49),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u15 Z525 15),Z6934,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1517,Z3321,(R (R (R Z4968 u76 76) u90 90) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7193 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z1870 u108 108) u116 116),Z3642,(R Z5220 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5464 u38 38) u102 102),Z141,Z141⟩,⟨Z1096,Z7442,Z1096,Z1096⟩,Z2351,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨Z369,Z6720,Z369,Z369⟩,⟨Z1399,Z7642,Z1399,Z1399⟩,(R Z2673 u56 56),(R Z4786 u86 86)⟩,⟨⟨(R u79 Z648 79),Z6980,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1659,Z3432,(R Z5057 u86 86)⟩,⟨⟨Z948,(R Z7226 u82 82),Z948,Z948⟩,(R (R Z2024 u111 111) u119 119),Z3758,(R (R Z5266 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,(R Z7258 u82 82),Z981,Z981⟩,Z2116,Z3860⟩,⟨⟨(R Z193 u76 76),(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1199,(R (R (R Z7507 u44 44) u88 88) u108 108),Z1199,Z1199⟩,(R u49 Z2509 49),(R Z4514 u96 96)⟩,⟨⟨(R u1 Z414 1),(R (R Z6803 u88 88) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z7715 u116 116),Z1452,Z1452⟩,Z2965,(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨Z714,(R (R Z7050 u82 82) u116 116),Z714,Z714⟩,Z1786,Z3519,Z5128⟩⟩,⟨⟨⟨Z35,(R (R Z5365 u86 86) u96 96),Z35,Z35⟩,⟨Z1025,(R Z7311 u88 88),Z1025,Z1025⟩,Z2171,(R Z4054 u76 76)⟩,⟨⟨(R Z272 u38 38),(R (R Z5713 u96 96) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1296,(R (R Z7528 u88 88) u116 116),Z1296,Z1296⟩,(R u113 Z2535 113),(R Z4692 u126 126)⟩,⟨⟨Z483,(R (R Z6896 u44 44) u108 108),Z483,Z483⟩,⟨Z1505,(R (R Z7777 u44 44) u108 108),Z1505,Z1505⟩,(R u63 Z3127 63),(R (R Z4942 u76 76) u86 86)⟩,⟨⟨Z758,(R (R Z7132 u44 44) u108 108),Z758,Z758⟩,Z1831,Z3614,(R (R Z5197 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5406 u86 86) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,(R Z7401 u88 88),Z1083,Z1083⟩,(R (R Z2241 u111 111) u123 123),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z7564 u88 88) u116 116),Z1366,Z1366⟩,(R u113 Z2573 113),Z4771⟩,⟨⟨(R u79 Z556 79),(R Z6947 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),Z3328,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7202 u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z1918 u102 102),Z3663,(R (R Z5234 u90 90) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5510 u90 90) u96 96),Z161,Z161⟩,⟨Z1153,Z7454,Z1153,Z1153⟩,Z2360,(R (R Z4306 u86 86) u124 124)⟩,⟨⟨Z377,(R Z6749 u82 82),Z377,Z377⟩,⟨Z1403,(R (R Z7668 u44 44) u108 108),Z1403,Z1403⟩,(R u113 Z2732 113),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u79 Z659 79),Z6990,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u49 (R u1 Z1679 1) 49),Z3445,(R Z5073 u86 86)⟩,⟨⟨Z960,(R (R (R Z7233 u44 44) u82 82) u108 108),Z960,Z960⟩,Z2035,Z3762,(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5342 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z7274 u82 82),Z985,Z985⟩,Z2136,Z3866⟩,⟨⟨(R u1 Z213 1),(R (R Z5604 u96 96) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z7512 u88 88),Z1235,Z1235⟩,(R u49 Z2521 49),(R Z4530 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z6826 u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z7729,Z1479,Z1479⟩,Z2990,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z718,(R Z7084 u88 88),Z718,Z718⟩,Z1813,Z3546,(R Z5143 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5372 u86 86) u96 96) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z7320,Z1064,Z1064⟩,(R Z2183 u108 108),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1301,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1301,Z1301⟩,(R u113 Z2540 113),(R (R Z4718 u112 112) u126 126)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6906 u82 82),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1509,(R Z7795 u116 116),Z1509,Z1509⟩,(R Z3199 u64 64),(R (R (R Z4948 u76 76) u86 86) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z7174 u82 82) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,Z1845,Z3618,(R (R Z5204 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5439 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1088,(R Z7409 u88 88),Z1088,Z1088⟩,Z2339,Z4194⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z7584,Z1381,Z1381⟩,(R u49 Z2597 49),Z4776⟩,⟨⟨(R Z588 u44 44),(R Z6951 u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u63 (R u15 Z1569 15) 63),Z3357,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102)⟩,⟨⟨Z886,(R (R Z7206 u82 82) u88 88),Z886,Z886⟩,Z1977,Z3690,(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z173,(R (R Z5531 u90 90) u126 126),Z173,Z173⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z7489 u88 88),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,Z2381,(R (R Z4380 u90 90) u96 96)⟩,⟨⟨Z386,(R Z6754 u82 82),Z386,Z386⟩,⟨Z1408,(R (R Z7680 u44 44) u108 108),Z1408,Z1408⟩,Z2762,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z689,(R (R Z7004 u44 44) u108 108),Z689,Z689⟩,(R u113 (R u65 Z1705 65) 113),Z3465,(R Z5078 u86 86)⟩,⟨⟨Z967,(R Z7238 u82 82),Z967,Z967⟩,(R (R Z2053 u38 38) u56 56),Z3771,(R (R (R Z5283 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5351 u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R (R Z7285 u44 44) u82 82) u108 108),Z989,Z989⟩,Z2146,Z3880⟩,⟨⟨(R u65 Z227 65),(R Z5653 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R (R (R Z7517 u44 44) u88 88) u108 108),Z1273,Z1273⟩,(R u113 Z2526 113),(R (R Z4548 u96 96) u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z6836 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z7749 u44 44) u108 108),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R Z4926 u76 76) u96 96)⟩,⟨⟨(R u15 Z731 15),(R Z7094 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z1818,Z3559,(R Z5156 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5381 u86 86) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z7342,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2187,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5749 u96 96) u112 112) u126 126),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,(R (R (R Z7547 u44 44) u88 88) u108 108),Z1305,Z1305⟩,(R u49 Z2545 49),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z512,(R (R Z6914 u82 82) u116 116),Z512,Z512⟩,⟨Z1513,(R (R (R Z7843 u44 44) u108 108) u116 116),Z1513,Z1513⟩,(R u63 Z3237 63),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨(R u15 Z767 15),(R (R Z7185 u82 82) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z1865 u108 108) u116 116),Z3633,Z5212⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5457 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1092,(R (R Z7429 u44 44) u108 108),Z1092,Z1092⟩,(R (R Z2345 u111 111) u125 125),(R (R Z4258 u86 86) u90 90)⟩,⟨⟨Z353,(R (R (R (R Z5813 u38 38) u102 102) u112 112) u126 126),Z353,Z353⟩,⟨Z1394,Z7629,Z1394,Z1394⟩,(R (R (R Z2645 u116 116) u119 119) u123 123),(R Z4782 u124 124)⟩,⟨⟨Z643,(R Z6957 u88 88),Z643,Z643⟩,Z1627,Z3380,(R (R (R Z5012 u38 38) u76 76) u102 102)⟩,⟨⟨Z917,(R (R Z7213 u82 82) u88 88),Z917,Z917⟩,Z2004,Z3697,(R Z5260 u96 96)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5541 u90 90) u96 96) u126 126),Z180,Z180⟩,⟨Z1184,(R Z7494 u88 88),Z1184,Z1184⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z4408 u90 90) u112 112)⟩,⟨⟨Z397,(R Z6776 u116 116),Z397,Z397⟩,⟨Z1413,Z7690,Z1413,Z1413⟩,(R u63 Z2826 63),(R (R (R Z4850 u38 38) u96 96) u102 102)⟩,⟨⟨Z703,(R (R (R Z7028 u44 44) u108 108) u116 116),Z703,Z703⟩,Z1736,Z3493,(R (R Z5087 u86 86) u126 126)⟩,⟨⟨Z972,(R Z7244 u82 82),Z972,Z972⟩,(R u120 Z2075 120),Z3800,(R Z5317 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5328 u86 86) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R (R Z7254 u82 82) u116 116),Z978,Z978⟩,Z2110,Z3847⟩,⟨⟨Z190,(R (R Z5550 u90 90) u126 126),Z190,Z190⟩,⟨Z1193,(R Z7503 u88 88),Z1193,Z1193⟩,(R (R Z2477 u44 44) u64 64),(R Z4468 u126 126)⟩,⟨⟨(R Z405 u88 88),(R Z6799 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z7702 u116 116),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,(R u113 Z2946 113),(R (R Z4859 u38 38) u102 102)⟩,⟨⟨Z710,(R Z7040 u82 82),Z710,Z710⟩,(R Z1763 u102 102),Z3505,(R (R Z5111 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5362 u86 86) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z7307 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2167,(R Z4006 u96 96)⟩,⟨⟨Z247,(R (R Z5704 u112 112) u126 126),Z247,Z247⟩,⟨Z1293,(R Z7522 u88 88),Z1293,Z1293⟩,(R u113 Z2531 113),(R (R (R Z4619 u38 38) u102 102) u126 126)⟩,⟨⟨Z471,(R (R Z6874 u44 44) u108 108),Z471,Z471⟩,⟨Z1502,(R (R Z7762 u44 44) u108 108),Z1502,Z1502⟩,Z3086,(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨(R u79 Z748 79),(R (R Z7123 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1825,Z3579,(R Z5193 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5389 u38 38) u86 86) u102 102) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1080,(R Z7398 u88 88),Z1080,Z1080⟩,Z2230,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5757 u38 38) u102 102) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1314,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z1314,Z1314⟩,(R u49 Z2550 49),(R Z4768 u86 86)⟩,⟨⟨(R u79 Z550 79),(R (R Z6941 u44 44) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1518,Z3322,(R (R Z4969 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z1894 u38 38),Z3644,(R Z5221 u126 126)⟩⟩,⟨⟨⟨Z146,(R Z5471 u124 124),Z146,Z146⟩,⟨Z1100,Z7443,Z1100,Z1100⟩,Z2352,(R (R (R Z4280 u38 38) u86 86) u102 102)⟩,⟨⟨Z372,(R (R Z6726 u44 44) u108 108),Z372,Z372⟩,⟨Z1400,(R (R Z7647 u44 44) u108 108),Z1400,Z1400⟩,(R u49 Z2706 49),(R (R Z4788 u86 86) u96 96)⟩,⟨⟨(R u79 Z656 79),Z6985,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u49 (R u1 Z1669 1) 49),Z3433,Z5058⟩,⟨⟨Z949,(R Z7227 u82 82),Z949,Z949⟩,(R (R Z2027 u111 111) u119 119),Z3759,(R (R Z5267 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R (R (R Z7260 u44 44) u82 82) u108 108),Z982,Z982⟩,Z2133,Z3861⟩,⟨⟨Z194,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z194,Z194⟩,⟨(R Z1204 u56 56),(R (R Z7509 u88 88) u116 116),(R Z1204 u56 56),(R Z1204 u56 56)⟩,(R u49 Z2514 49),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨(R u1 Z415 1),(R Z6804 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,Z7717,Z1469,Z1469⟩,Z2977,(R (R (R Z4875 u38 38) u102 102) u126 126)⟩,⟨⟨Z715,(R Z7052 u82 82),Z715,Z715⟩,Z1788,Z3530,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5367 u86 86) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1046,Z1046⟩,Z2179,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R Z273 u38 38),(R (R Z5715 u96 96) u124 124),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1297,(R Z7529 u88 88),Z1297,Z1297⟩,(R u113 Z2536 113),(R Z4704 u124 124)⟩,⟨⟨Z484,(R Z6902 u82 82),Z484,Z484⟩,⟨Z1506,Z7781,Z1506,Z1506⟩,(R u63 Z3128 63),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102)⟩,⟨⟨(R u15 Z759 15),(R (R Z7153 u44 44) u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,Z1834,Z3615,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1084,(R Z7404 u88 88),Z1084,Z1084⟩,Z2295,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R Z7565 u88 88) u116 116),Z1369,Z1369⟩,(R u113 Z2575 113),(R Z4773 u96 96)⟩,⟨⟨(R u79 Z557 79),(R Z6948 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R (R Z1550 u86 86) u96 96) u126 126),Z3333,(R Z4986 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7203 u82 82) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z1919 u102 102),Z3670,(R Z5236 u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z5519 u90 90) u124 124),Z163,Z163⟩,⟨Z1154,(R Z7471 u116 116),Z1154,Z1154⟩,Z2361,(R (R Z4308 u86 86) u124 124)⟩,⟨⟨Z378,(R (R Z6750 u82 82) u88 88),Z378,Z378⟩,⟨Z1404,(R (R Z7673 u44 44) u108 108),Z1404,Z1404⟩,(R u113 Z2733 113),(R (R Z4797 u86 86) u124 124)⟩,⟨⟨(R u79 Z660 79),Z6991,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u113 (R u65 Z1695 65) 113),Z3452,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z961,(R (R Z7235 u82 82) u116 116),Z961,Z961⟩,Z2037,Z3763,(R Z5276 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R Z7275 u82 82) u116 116),Z986,Z986⟩,Z2141,Z3868⟩,⟨⟨(R u65 Z221 65),(R (R Z5606 u96 96) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,(R Z7513 u88 88),Z1256,Z1256⟩,(R u49 Z2522 49),(R Z4534 u96 96)⟩,⟨⟨(R u65 Z440 65),Z6829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,(R Z7731 u116 116),Z1481,Z1481⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨Z719,(R Z7085 u88 88),Z719,Z719⟩,Z1814,Z3547,(R (R Z5144 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),Z7321,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2184 u108 108),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1302,(R (R Z7536 u88 88) u116 116),Z1302,Z1302⟩,Z2541,(R (R Z4720 u112 112) u126 126)⟩,⟨⟨(R Z507 u76 76),(R Z6907 u82 82),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1510,(R (R (R Z7824 u44 44) u108 108) u116 116),Z1510,Z1510⟩,(R Z3200 u64 64),(R (R (R Z4950 u76 76) u86 86) u124 124)⟩,⟨⟨(R u15 Z764 15),(R Z7176 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,Z1848,Z3619,(R (R Z5206 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5441 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1089,(R Z7410 u88 88),Z1089,Z1089⟩,(R (R Z2342 u111 111) u125 125),(R Z4210 u96 96)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z7585 u116 116),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u49 Z2598 49),Z4777⟩,⟨⟨(R Z589 u44 44),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u63 (R u15 Z1572 15) 63),Z3359,(R (R Z5007 u76 76) u96 96)⟩,⟨⟨Z887,(R (R Z7208 u82 82) u88 88),Z887,Z887⟩,Z1978,Z3691,Z5248⟩⟩,⟨⟨⟨Z174,(R (R Z5532 u90 90) u96 96),Z174,Z174⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z7490 u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z4386 u38 38) u90 90) u102 102)⟩,⟨⟨Z390,(R Z6757 u82 82),Z390,Z390⟩,⟨Z1410,(R (R Z7681 u44 44) u108 108),Z1410,Z1410⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4815 u90 90) u96 96)⟩,⟨⟨Z694,Z7007,Z694,Z694⟩,Z1712,Z3488,(R (R (R Z5079 u38 38) u86 86) u102 102)⟩,⟨⟨Z969,(R Z7239 u82 82),Z969,Z969⟩,(R Z2055 u56 56),Z3793,(R (R Z5312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5352 u86 86) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R (R (R Z7286 u44 44) u82 82) u108 108),Z990,Z990⟩,Z2153,Z3881⟩,⟨⟨(R u65 Z232 65),(R (R Z5659 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R Z7518 u88 88),Z1274,Z1274⟩,(R u113 Z2527 113),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z6843 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1497 u95 95) u125 125),Z7753,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u63 Z3019 63),(R (R (R Z4928 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z741 15),Z7106,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1819,Z3566,(R (R Z5158 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,Z7346,Z1075,Z1075⟩,(R Z2188 u108 108),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5752 u96 96) u124 124) u126 126),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1306,(R Z7548 u88 88),Z1306,Z1306⟩,(R u49 Z2546 49),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u15 Z513 15),(R Z6915 u82 82),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1514,(R (R (R Z7847 u44 44) u108 108) u116 116),Z1514,Z1514⟩,(R (R u63 Z3247 63) u64 64),(R Z4956 u76 76)⟩,⟨⟨(R u15 Z768 15),(R (R Z7188 u82 82) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z1867 u116 116),Z3635,(R (R Z5213 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5460 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,Z7433,Z1093,Z1093⟩,(R (R Z2347 u111 111) u125 125),(R (R Z4260 u86 86) u90 90)⟩,⟨⟨Z360,(R (R Z6473 u44 44) u108 108),Z360,Z360⟩,⟨Z1395,Z7636,Z1395,Z1395⟩,Z2667,(R Z4783 u126 126)⟩,⟨⟨(R u79 Z645 79),(R Z6958 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1629 u64 64),Z3395,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩,⟨⟨Z922,(R (R Z7214 u82 82) u88 88),Z922,Z922⟩,Z2007,Z3703,(R Z5261 u96 96)⟩⟩,⟨⟨⟨Z183,(R (R (R Z5542 u38 38) u90 90) u102 102),Z183,Z183⟩,⟨Z1185,(R (R (R Z7496 u44 44) u88 88) u108 108),Z1185,Z1185⟩,(R u63 (R u15 Z2411 15) 63),(R (R Z4418 u90 90) u126 126)⟩,⟨⟨(R Z400 u88 88),(R Z6793 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1414,(R (R Z7692 u44 44) u108 108),Z1414,Z1414⟩,(R u128 (R u120 Z2899 120) 128),(R Z4852 u96 96)⟩,⟨⟨Z705,(R (R Z7029 u44 44) u108 108),Z705,Z705⟩,(R Z1737 u38 38),Z3495,(R Z5103 u90 90)⟩,⟨⟨Z974,(R (R Z7245 u82 82) u116 116),Z974,Z974⟩,(R (R Z2078 u102 102) u112 112),Z3810,(R (R (R Z5318 u38 38) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z979,(R Z7255 u82 82),Z979,Z979⟩,Z2112,Z3854⟩,⟨⟨(R Z191 u76 76),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1194,(R Z7504 u88 88),Z1194,Z1194⟩,(R Z2478 u64 64),(R Z4470 u96 96)⟩,⟨⟨Z406,(R (R (R Z6801 u44 44) u88 88) u108 108),Z406,Z406⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z7705,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,(R u113 Z2947 113),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨Z711,(R Z7041 u82 82),Z711,Z711⟩,Z1765,Z3506,(R (R Z5114 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5363 u86 86) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z7308 u88 88),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2169,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5708 u38 38) u96 96) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1294,(R Z7524 u88 88),Z1294,Z1294⟩,(R u113 Z2532 113),(R Z4634 u112 112)⟩,⟨⟨Z473,(R (R (R Z6875 u44 44) u108 108) u116 116),Z473,Z473⟩,⟨Z1503,(R Z7767 u116 116),Z1503,Z1503⟩,(R (R Z3094 u44 44) u64 64),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z7125 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1828,Z3589,(R (R Z5194 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5395 u86 86) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1081,(R Z7399 u88 88),Z1081,Z1081⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4126 u86 86)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5759 u38 38) u102 102) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R (R Z7559 u44 44) u88 88) u108 108),Z1341,Z1341⟩,(R u49 Z2551 49),Z4769⟩,⟨⟨(R u79 Z551 79),Z6944,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1519,Z3324,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7199 u82 82) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z1896 u38 38),Z3656,(R (R Z5224 u90 90) u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z5473 u38 38) u102 102),Z152,Z152⟩,⟨Z1129,Z7446,Z1129,Z1129⟩,Z2354,(R Z4292 u86 86)⟩,⟨⟨Z374,Z6727,Z374,Z374⟩,⟨Z1401,(R (R Z7655 u44 44) u108 108),Z1401,Z1401⟩,(R u49 Z2707 49),(R (R (R Z4790 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z657 79),(R (R Z6987 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u49 (R u1 Z1675 1) 49),Z3434,(R Z5062 u96 96)⟩,⟨⟨Z950,(R Z7228 u82 82),Z950,Z950⟩,(R (R Z2028 u111 111) u119 119),Z3760,(R (R Z5268 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R Z7263 u82 82),Z983,Z983⟩,Z2134,Z3863⟩,⟨⟨(R u1 Z201 1),(R Z5598 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1205 u56 56),(R Z7510 u88 88),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u49 Z2515 49),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨(R u1 Z424 1),(R Z6805 u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R (R Z7725 u44 44) u108 108),Z1471,Z1471⟩,Z2978,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z716,(R Z7082 u88 88),Z716,Z716⟩,Z1796,Z3531,(R Z5137 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,(R (R Z7317 u88 88) u116 116),Z1048,Z1048⟩,Z2180,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z275,(R (R Z5716 u96 96) u126 126),Z275,Z275⟩,⟨Z1298,(R Z7530 u88 88),Z1298,Z1298⟩,(R u113 Z2537 113),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨Z492,(R (R Z6903 u82 82) u88 88),Z492,Z492⟩,⟨Z1507,(R (R Z7787 u44 44) u108 108),Z1507,Z1507⟩,Z3194,(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R u15 Z761 15),(R (R Z7158 u44 44) u108 108),(R u15 Z761 15),(R u15 Z761 15)⟩,Z1837,Z3616,(R (R (R Z5199 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1085,Z1085⟩,Z2300,(R Z4186 u126 126)⟩,⟨⟨(R u79 Z340 79),(R (R Z5797 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z7573 u44 44) u108 108),Z1370,Z1370⟩,(R (R Z2593 u82 82) u116 116),Z4774⟩,⟨⟨(R Z562 u76 76),(R Z6949 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z3341,(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7204 u82 82) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z1920 u102 102),Z3684,Z5237⟩⟩,⟨⟨⟨Z164,(R (R (R Z5523 u38 38) u90 90) u102 102),Z164,Z164⟩,⟨Z1167,(R (R (R Z7480 u44 44) u108 108) u116 116),Z1167,Z1167⟩,Z2364,(R (R Z4310 u86 86) u126 126)⟩,⟨⟨Z380,(R Z6752 u82 82),Z380,Z380⟩,⟨Z1406,(R (R Z7678 u44 44) u108 108),Z1406,Z1406⟩,(R u113 Z2745 113),(R (R Z4798 u86 86) u126 126)⟩,⟨⟨Z671,(R (R Z6996 u44 44) u108 108),Z671,Z671⟩,(R u113 (R u65 Z1701 65) 113),Z3456,(R Z5075 u86 86)⟩,⟨⟨Z964,(R Z7236 u82 82),Z964,Z964⟩,Z2039,Z3764,(R (R Z5277 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5348 u86 86) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z987,(R (R (R Z7283 u44 44) u82 82) u108 108),Z987,Z987⟩,Z2144,Z3874⟩,⟨⟨(R u65 Z225 65),(R (R Z5607 u96 96) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R Z7514 u88 88),Z1260,Z1260⟩,(R u49 Z2524 49),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R u65 Z441 65),Z6832,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u95 95),(R (R Z7736 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z4922 u76 76)⟩,⟨⟨Z720,(R (R (R Z7090 u44 44) u88 88) u108 108),Z720,Z720⟩,Z1815,Z3551,(R (R Z5147 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5378 u86 86) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),(R (R Z7338 u44 44) u108 108),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2185 u108 108),(R Z4098 u76 76)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5745 u96 96) u124 124),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1303,(R Z7537 u88 88),Z1303,Z1303⟩,(R u49 Z2543 49),(R (R Z4732 u124 124) u126 126)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6908 u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1511,(R Z7831 u116 116),Z1511,Z1511⟩,(R Z3201 u64 64),(R (R (R Z4951 u76 76) u86 86) u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z7177 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z1851,Z3620,(R (R Z5207 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5454 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1090,Z7411,Z1090,Z1090⟩,(R Z2343 u111 111),(R Z4238 u112 112)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7587,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u49 Z2610 49),Z4778⟩,⟨⟨(R Z590 u44 44),(R Z6955 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u63 (R u15 Z1573 15) 63),Z3372,(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨⟨Z888,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z888,Z888⟩,Z2001,Z3694,(R Z5258 u96 96)⟩⟩,⟨⟨⟨Z177,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z177,Z177⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z7491 u88 88),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z4404 u90 90)⟩,⟨⟨Z392,(R (R Z6761 u82 82) u116 116),Z392,Z392⟩,⟨Z1411,(R Z7686 u116 116),Z1411,Z1411⟩,(R Z2778 u38 38),(R (R (R Z4817 u38 38) u90 90) u102 102)⟩,⟨⟨Z695,(R (R Z7017 u44 44) u108 108),Z695,Z695⟩,(R Z1733 u38 38),Z3489,(R (R Z5084 u86 86) u112 112)⟩,⟨⟨Z970,(R Z7241 u82 82),Z970,Z970⟩,(R u120 Z2062 120),Z3794,(R Z5314 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5353 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z7289 u82 82),Z1004,Z1004⟩,Z2154,(R Z3959 u112 112)⟩,⟨⟨(R u65 Z233 65),(R (R Z5662 u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R (R Z7519 u88 88) u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2528 113),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨(R u65 Z450 65),(R (R Z6851 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z7754 u44 44) u108 108),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u63 Z3023 63),(R (R Z4935 u76 76) u124 124)⟩,⟨⟨(R u79 Z742 79),(R (R Z7113 u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,Z1821,Z3572,(R (R Z5160 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z7352,Z1077,Z1077⟩,Z2189,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨Z300,(R (R Z5753 u38 38) u102 102),Z300,Z300⟩,⟨Z1307,(R (R Z7549 u88 88) u116 116),Z1307,Z1307⟩,(R u49 Z2547 49),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u15 Z518 15),(R (R Z6927 u44 44) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1515,Z3318,(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R u79 Z786 79),(R Z7190 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z1868 u108 108) u116 116),Z3639,Z5215⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5462 u96 96) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,Z7437,Z1094,Z1094⟩,Z2348,(R Z4264 u86 86)⟩,⟨⟨Z365,(R (R Z6475 u44 44) u108 108),Z365,Z365⟩,⟨Z1397,(R (R Z7638 u44 44) u108 108),Z1397,Z1397⟩,(R Z2670 u56 56),(R Z4784 u86 86)⟩,⟨⟨(R u79 Z646 79),Z6971,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1630 u64 64),Z3397,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112)⟩,⟨⟨Z940,(R (R (R Z7222 u44 44) u82 82) u108 108),Z940,Z940⟩,Z2010,Z3716,(R Z5263 u96 96)⟩⟩,⟨⟨⟨Z186,(R Z5545 u90 90),Z186,Z186⟩,⟨Z1187,(R Z7500 u88 88),Z1187,Z1187⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z4420 u90 90) u126 126)⟩,⟨⟨(R Z402 u88 88),(R Z6794 u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z7694 u116 116),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,(R u120 (R (R (R Z2908 u88 88) u116 116) u119 119) 120),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨Z706,(R (R Z7030 u44 44) u108 108),Z706,Z706⟩,Z1752,Z3496,(R (R Z5104 u90 90) u96 96)⟩,⟨⟨Z975,(R Z7246 u82 82),Z975,Z975⟩,Z2083,Z3813,(R (R Z5323 u86 86) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16350 ok16350)
