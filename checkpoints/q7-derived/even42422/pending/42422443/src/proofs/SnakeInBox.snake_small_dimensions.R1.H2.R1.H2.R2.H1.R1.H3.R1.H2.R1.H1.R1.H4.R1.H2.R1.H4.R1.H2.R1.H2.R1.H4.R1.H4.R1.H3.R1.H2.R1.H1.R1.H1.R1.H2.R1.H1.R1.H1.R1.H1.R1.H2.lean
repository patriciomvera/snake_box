import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 1062963868517335120) (lf 57349)) (node (lf 819750800968704134) (lf 9298167937122211463254) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717255) (lf 1004413780731969604) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599349) (lf 9002812830075578630164) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 891789698409218060) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112149942421) (lf 630578717038575624) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599029) (lf 134148203610148) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161191059) (lf 1523770) (lf 14161191059) (lf 14161191059)) (node (lf 991289) (lf 122608163455012) (lf 991289) (lf 991289)) (node (lf 12987084341976450596896) (lf 7453367386077380771848) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3473693) (lf 828755796904312874) (lf 3473693) (lf 3473693))) (node (node (lf 12684861595) (lf 7600923351756606799930) (lf 12684861595) (lf 12684861595)) (node (lf 1581121) (lf 122609505796144) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 9002839847275296391180) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 7453367409167124955186) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 1179664) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 122604673597448) (lf 31339370061861) (lf 31339370061861)) (node (lf 7584096337) (lf 945864779774967878) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982748884) (lf 8707709960891962720276) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85771370446980) (lf 105564391079976) (lf 85771370446980) (lf 85771370446980)) (node (lf 4094107699) (lf 860278798225293332) (lf 4094107699) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 7453151213295266594824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974943) (lf 1062950674377408548) (lf 974943) (lf 974943))) (node (node (lf 116558702747794) (lf 1736788) (lf 116558702747794) (lf 116558702747794)) (node (lf 67624059232299) (lf 6980100132) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 882806686598234160) (lf 3227943) (lf 3227943))) (node (node (lf 778263) (lf 8043744292016778559552) (lf 778263) (lf 778263)) (node (lf 15302557893) (lf 882803389875388466) (lf 15302557893) (lf 15302557893)) (node (lf 7584210991) (lf 9002920912068589207564) (lf 7584210991) (lf 7584210991)) (node (lf 3293529) (lf 882806689014251576) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2617319431) (lf 8855301925681393827856) (lf 2617319431) (lf 2617319431)) (node (lf 12349415560) (lf 936823495659749384) (lf 12349415560) (lf 12349415560)) (node (lf 50033618231379) (lf 122609103339594) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 9002920916466635718676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (node (lf 4093943829) (lf 1004410478975811604) (lf 4093943829) (lf 4093943829)) (node (lf 14698569883) (lf 1062924286098178056) (lf 14698569883) (lf 14698569883)) (node (lf 8658067553) (lf 1098987168514752548) (lf 8658067553) (lf 8658067553))) (node (node (lf 172041) (lf 136353669906516) (lf 172041) (lf 172041)) (node (lf 9224227824150620029082) (lf 1004411579695415334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 801717702841630732) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 936856480001851440) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627507527822) (lf 119861129461846) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126458200121478) (lf 882810542673657912) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722695729) (lf 81370840072212) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309923) (lf 8707773033276978577468) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 105012755988492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954113170) (lf 122609640210514) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599003) (lf 91266444738596) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697043081) (lf 100067235512366) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418967) (lf 1062972117538930708) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499271380) (lf 909801896485978120) (lf 138553499271380) (lf 138553499271380)) (node (lf 3293449) (lf 91266444820518) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 8265006131814288850990) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 1098983323848310826) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196222757368004648) (lf 882782497342357516) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 115455700910128) (lf 3195205) (lf 3195205))) (node (node (lf 15100813457) (lf 8855401038958056620110) (lf 15100813457) (lf 15100813457)) (node (lf 7315480645) (lf 1004410481660166204) (lf 7315480645) (lf 7315480645)) (node (lf 7986896979) (lf 882786895388868628) (lf 7986896979) (lf 7986896979)) (node (lf 3277173) (lf 9002956971651933814852) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 8855139796094808195088) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 122604673818632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297862) (lf 945863680263340100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 7453313349478921994260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 945832893937762316) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443416725) (lf 630578721601978376) (lf 16443416725) (lf 16443416725)) (node (lf 16980598973) (lf 891810587452260388) (lf 16980598973) (lf 16980598973))) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 108864469516324) (lf 106115288719529) (lf 106115288719529)) (node (lf 942181) (lf 9002893888271801679880) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 8707755008982864412714) (lf 3408159) (lf 3408159))) (node (node (lf 12684894365) (lf 117660227125306) (lf 12684894365) (lf 12684894365)) (node (lf 96718788228421268288241696) (lf 12818645040) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533805) (lf 9002857861673805905932) (lf 8389533805) (lf 8389533805)) (node (lf 3211601) (lf 9002893911361545863218) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 74773166424072) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716473473078771728) (lf 122608834904134) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130803) (lf 7748515297854340235284) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 119858042454056) (lf 5301739535) (lf 5301739535)) (node (lf 4094058533) (lf 105013292957716) (lf 4094058533) (lf 4094058533)) (node (lf 794711) (lf 9002677715489687502856) (lf 794711) (lf 794711)) (node (lf 2056431) (lf 936852081955274788) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 1966192) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 129757338239012) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 6936642381429482881036) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 101162049536048) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 117661569302606) (lf 1319063) (lf 1319063)) (node (lf 125358554259588) (lf 909824987639660594) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175194319) (lf 9002956940865608237068) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 8707773031077955321912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 119856431841296) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318601226) (lf 105012488110088) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12470404365078758055954) (lf 1098989367538212938) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 136905775554745) (lf 8707809040083765051412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143082815497) (lf 9150449844055423057960) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950965997588) (lf 909808494965243924) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 138003407790235) (lf 6789149491433807593480) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034753) (lf 1098989367538040868) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1004418176765280294) (lf 4362575931) (lf 4362575931)) (node (lf 7986798663) (lf 909804095509135372) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 936857579513495600) (lf 3522871) (lf 3522871))) (node (node (lf 4362346525) (lf 138552827412566) (lf 4362346525) (lf 4362346525)) (node (lf 7181393995) (lf 1004417078461595704) (lf 7181393995) (lf 7181393995)) (node (lf 111225898279995991999184976) (lf 6789149498030877360148) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3228009) (lf 9002947960054632546364) (lf 3228009) (lf 3228009)))) (node (node (node (lf 756683911430455428) (lf 105563585773596) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 765688908842614796) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933397) (lf 1098993765584724050) (lf 5704933397) (lf 5704933397)) (node (lf 16846250203) (lf 828755793682972708) (lf 16846250203) (lf 16846250203))) (node (node (lf 7674566190327676371080) (lf 116559910174766) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 105014500835364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553096568988) (lf 1062924286098276360) (lf 138553096568988) (lf 138553096568988)) (node (lf 3375377) (lf 801732000116785190) (lf 3375377) (lf 3375377))) (node (node (lf 33537050976269) (lf 119858445107246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 105015708942384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 76972793659404) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 134148204068912) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 9150666037728258162766) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383245) (lf 945860937725395004) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 945837291111579668) (lf 16846332147) (lf 16846332147)) (node (lf 3187075) (lf 909835983359918150) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 7084306408210998558736) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 860264503768612872) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 122608700686404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028053) (lf 8707691946493453205524) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946296333) (lf 8855364982673246896156) (lf 1946296333) (lf 1946296333)) (node (lf 63225878470707) (lf 122604942589964) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 6124985639985762959368) (lf 5839151175) (lf 5839151175)) (node (lf 16980484285) (lf 97863514603556) (lf 16980484285) (lf 16980484285))) (node (node (lf 237589) (lf 116561118134336) (lf 237589) (lf 237589)) (node (lf 105565532897448) (lf 111057050353700) (lf 105565532897448) (lf 105565532897448)) (node (lf 1594336947366314084) (lf 9002920909869565952008) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3522847) (lf 828760191729549360) (lf 3522847) (lf 3522847))) (node (node (lf 12684861581) (lf 113262583201856) (lf 12684861581) (lf 12684861581)) (node (lf 869299194305118368) (lf 129757338239024) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135039063399416036) (lf 7748515293456293724172) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195219) (lf 9002956961756329164850) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9463472261) (lf 7084333429808762830864) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 860290892048072712) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353681) (lf 1098987173548294214) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880279) (lf 7453376399873705295892) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 138549740404776) (lf 11745239183) (lf 11745239183)) (node (lf 7852154917) (lf 860285395295158292) (lf 7852154917) (lf 7852154917)) (node (lf 991317) (lf 801715503818375176) (lf 991317) (lf 991317)) (node (lf 2023647) (lf 909834881834975268) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 117661569302606) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 122606686961702) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 891816085010481200) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 136353267253326) (lf 1269911) (lf 1269911)) (node (lf 1468220762757849094) (lf 105015306682418) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911055) (lf 81367081975828) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 1062950674377801784) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124075) (lf 1062924286098661384) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410953392339) (lf 114362027933776) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712122552) (lf 9003074038853966594068) (lf 16712122552) (lf 16712122552))) (node (node (lf 44533509398541) (lf 119858042454056) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 1004417076045676564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101288605) (lf 765686710423339016) (lf 15101288605) (lf 15101288605)) (node (lf 3162371) (lf 1098993765584617508) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 131956428636256) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 1098969576328912934) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 1098955282677268492) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 936859778536783920) (lf 3375425) (lf 3375425))) (node (node (lf 794657) (lf 138553095848026) (lf 794657) (lf 794657)) (node (lf 128657491869899) (lf 101162049855544) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507124990160) (lf 8707610881700160389140) (lf 132507124990160) (lf 132507124990160)) (node (lf 3244397) (lf 7674755369545411149892) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 801717705861644300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 129757338239080) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 103358119936036) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155217544) (lf 138550143057966) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543159) (lf 122606955348004) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 801715507442368520) (lf 778331) (lf 778331)) (node (lf 3391763) (lf 882796793409601574) (lf 3391763) (lf 3391763))) (node (node (lf 10478020867438799962124) (lf 8855446057362144362542) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 532543) (lf 122608700391472) (lf 532543) (lf 532543)) (node (lf 16040960235) (lf 7231925394598193938444) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 8707691962986127622194) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912192706764806) (lf 9150548947436481200212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535523139655) (lf 1098983325056270396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 6936777493816350752788) (lf 16577880243) (lf 16577880243)) (node (lf 3416479) (lf 1062958370959196230) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 80273610948740) (lf 95667175669776) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727649128487) (lf 666607518017028104) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 1098986074036666436) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863588) (lf 7453331363877431509012) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 8855419025868775440412) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 1099000914021089292) (lf 133053390700723) (lf 133053390700723)) (node (lf 1108007568553951430) (lf 6789068426640514777096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 882806686598234148) (lf 1056863) (lf 1056863))) (node (node (lf 117108525670547) (lf 131954281152576) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120780456) (lf 115461539381284) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 1062924286098735112) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 936846584397054000) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 123158187999296) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 860288695843356722) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 891789699013197836) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342675) (lf 846777891995222072) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 102264245534736) (lf 13221601413) (lf 13221601413)) (node (lf 12349415590) (lf 1004410478170505224) (lf 12349415590) (lf 12349415590)) (node (lf 1080987069898670224) (lf 945866978798223434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577650871) (lf 7674755343157132083220) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 7084369471799921393704) (lf 11745222791) (lf 11745222791)) (node (lf 7852236857) (lf 860290892853379092) (lf 7852236857) (lf 7852236857)) (node (lf 12765696389844703002650) (lf 891787497707962376) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1827007) (lf 1098986069003108388) (lf 1827007) (lf 1827007))) (node (node (lf 14429905047) (lf 136353267253326) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 1004403883113906214) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 103361072824368) (lf 3211569) (lf 3211569))) (node (node (lf 1237135) (lf 123159530176596) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1098976173398417458) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 882786895388770324) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 8707746011679214305340) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 9150566924451595370512) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1099000913752653832) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 1062972121565462608) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389615675) (lf 846767993437601828) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 138549740404776) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 105013293416468) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386005) (lf 828737101985349640) (lf 16980386005) (lf 16980386005)) (node (lf 3293443) (lf 828753594659766310) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 882810541734133802) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642281) (lf 9002776796880513089548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 945870276460675120) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 136355548954736) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 1098983324787834936) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175169744) (lf 9002776801278559600660) (lf 16175169744) (lf 16175169744)) (node (lf 3482023) (lf 936856481612562500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622097) (lf 1004406080392364044) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916741) (lf 1099008064269221996) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025499227553852) (lf 114354578391076) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 82814444134824463330082835) (lf 123157516910646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543145) (lf 122607492284452) (lf 4362543145) (lf 4362543145)) (node (lf 1827035) (lf 9002839845076273135624) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 1062940778773151782) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 116560447045686) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 111063492804656) (lf 1581247) (lf 1581247)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 7674692309255023198258) (lf 3244363) (lf 3244363))) (node (node (lf 100616656707719) (lf 8265123247394833252438) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 891820484734795844) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 7674647256766074994708) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 945866979402203210) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 7084252365015470014480) (lf 1098992666073170000) (lf 155653)) (node (lf 1035927981531660455) (lf 9150666042126304673878) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813078204559) (lf 936856481008582724) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 6936804515414115024916) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476787339) (lf 116558702215196) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 1004411577950584844) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319253) (lf 630578717843881992) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 828760191729549348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 107764957872164) (lf 4362543145) (lf 4362543145)) (node (lf 15101206689) (lf 7748515291257270468616) (lf 15101206689) (lf 15101206689)) (node (lf 3490077) (lf 8707691958588081111082) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 8043645209526441345082) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010417) (lf 115461539381296) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 7674728338052042227762) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630585349) (lf 113259361976336) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 1004393985495842824) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223377) (lf 1004418178912763974) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 9002857866071852417044) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798148) (lf 1376296) (lf 85771571798148) (lf 85771571798148)) (node (lf 3825623077) (lf 747678908379611156) (lf 3825623077) (lf 3825623077)) (node (lf 8120885333) (lf 7748299118475156291592) (lf 8120885333) (lf 8120885333)) (node (lf 909407) (lf 1098979471933243428) (lf 909407) (lf 909407))) (node (node (lf 116558232961156) (lf 1753174) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 14966128676) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 666609713886167052) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 891813885987192880) (lf 3309863) (lf 3309863))) (node (node (lf 778255) (lf 8265105220901695832128) (lf 778255) (lf 778255)) (node (lf 14228693124) (lf 1004410480989077554) (lf 14228693124) (lf 14228693124)) (node (lf 7449731119) (lf 936825695286984716) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 8707746009480191049784) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 113259361976336) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 945860934235734024) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1062960569982378058) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121131065) (lf 936830093333495828) (lf 8121131065) (lf 8121131065))) (node (node (lf 9346855575561) (lf 7822284270745919422504) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236837) (lf 891817739512496148) (lf 7852236837) (lf 7852236837)) (node (lf 16846119115) (lf 1098953083654012936) (lf 16846119115) (lf 16846119115)) (node (lf 8658067521) (lf 936859778536783908) (lf 8658067521) (lf 8658067521))) (node (node (lf 466965) (lf 138552693194836) (lf 466965) (lf 466965)) (node (lf 9224227824150619963546) (lf 1004413778718703654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 828739301008506892) (lf 7986815079) (lf 7986815079)) (node (lf 3408183) (lf 107759119401008) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 882806688410271800) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129722499121) (lf 1062930883167944724) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342691) (lf 9002920938456868274236) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 76972189581324) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1062964968028889170) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 1062940778772611108) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817677) (lf 102266258800686) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968320663) (lf 1098983322371915796) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159933780124) (lf 936823494652854280) (lf 123159933780124) (lf 123159933780124)) (node (lf 3326217) (lf 1062940778772693030) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 8855301942174068244526) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 1098971775352168490) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044840) (lf 891789696731316236) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260741) (lf 1062964968028782640) (lf 3260741) (lf 3260741))) (node (node (lf 15101075617) (lf 9150548944137946316878) (lf 15101075617) (lf 15101075617)) (node (lf 5033730061) (lf 1004411581171810364) (lf 5033730061) (lf 5033730061)) (node (lf 8255332435) (lf 891794094777827348) (lf 8255332435) (lf 8255332435)) (node (lf 3252619) (lf 1062957271447568452) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1161938600137375748) (lf 9150287701274697891856) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1384489) (lf 105013293342740) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 1004418178778546244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320661) (lf 7674674278363839266836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624500363) (lf 136349911810076) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 1004418175020449804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470204565) (lf 8707493781512778776584) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549869) (lf 909824986230177828) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 108858027065380) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 8707754990291166740488) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 909820590197129258) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 119859250413626) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288176160) (lf 6980100144) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13429788193594314408036) (lf 7305793435686459179020) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 9002902918560800620594) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 131951059927056) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 122604673695752) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353743) (lf 1062958376529264710) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 123156577386536) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 81370236190740) (lf 4094058517) (lf 4094058517)) (node (lf 991319) (lf 747672307484622856) (lf 991319) (lf 991319)) (node (lf 2056415) (lf 103361072824356) (lf 2056415) (lf 2056415))) (node (node (lf 450583) (lf 2031736) (lf 450583) (lf 450583)) (node (lf 103916399648923) (lf 134153237332004) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 1062950674377408560) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 119860592590926) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 936846585403932722) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 1062926485121990668) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 936849884542795832) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 74773770788872) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469814947858) (lf 1099000918181838922) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16712122612) (lf 9002956945263654748180) (lf 16712122612) (lf 16712122612))) (node (node (lf 26939175837705) (lf 113260972589096) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 1004413777510744084) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 747672311913824264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 114356189265956) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 123159932829786) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 91266445205542) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 936825693676011532) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 945864778902454320) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 123159932829786) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694858) (lf 945857083193573432) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111225898279995991998988336) (lf 6936723450620822208532) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260777) (lf 1062952873401057340) (lf 3260777) (lf 3260777)))) (node (node (node (lf 92368171745412) (lf 1277980) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 105012756086796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1099000918718709842) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 1062942977795899428) (lf 16846250171) (lf 16846250171))) (node (node (lf 936828446616682632) (lf 123156980039726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 122606686879780) (lf 1515577) (lf 1515577)) (node (lf 138553499222172) (lf 1098953083654111240) (lf 138553499222172) (lf 138553499222172)) (node (lf 3408145) (lf 9002812839971183280166) (lf 3408145) (lf 3408145))) (node (node (lf 85835946946058649289785356) (lf 123156980039726) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 122608163455024) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742763) (lf 1062926485121531916) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1099008059235991600) (lf 3211591) (lf 3211591))) (node (node (lf 56627600613383) (lf 8043744303011894837332) (lf 56627600613383) (lf 56627600613383)) (node (lf 7315529741) (lf 1004418178241675324) (lf 7315529741) (lf 7315529741)) (node (lf 16443662547) (lf 81370840170516) (lf 16443662547) (lf 16443662547)) (node (lf 3219847) (lf 8707773038774536716358) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 92368640737296) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 630578720997998600) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 1062957277017636932) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 9002839851673342902292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9887580933094851559428) (lf 8265096193911231774748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 1062926485121916940) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 6272559592575707807752) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054703804) (lf 1062947375842476068) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5704491029) (lf 117660629778496) (lf 5704491029) (lf 5704491029)) (node (lf 1116998273120780456) (lf 122609103093796) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 936823496263729160) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 846774590507466800) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304824) (lf 134153237332016) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135039063399416036) (lf 882782499758440460) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227987) (lf 1062947375842918450) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10000343173) (lf 8855220860888101011472) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 1004406080123928584) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429430990) (lf 1098987168514957382) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880247) (lf 891794097059708948) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 7084333443002902364200) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 801722103908155412) (lf 7852154901) (lf 7852154901)) (node (lf 991329) (lf 828737101985251336) (lf 991329) (lf 991329)) (node (lf 2023615) (lf 936856480001851428) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 119860592590926) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 860285396503117862) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564517) (lf 7748299120674179547148) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 909830483788398640) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 138552290541646) (lf 1269903) (lf 1269903)) (node (lf 1468229558850871302) (lf 1062954527366152242) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911023) (lf 801722100888141844) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 7453367414664683094076) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 9150512881256066826256) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 1062972116733624328) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605092925651) (lf 114356189388880) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712106168) (lf 765703198936973348) (lf 16712106168) (lf 16712106168))) (node (node (lf 44533509398537) (lf 123156577386536) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 945860935041040404) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980336853) (lf 8707628889501600137224) (lf 16980336853) (lf 16980336853)) (node (lf 3187075) (lf 129749620686884) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 136354475212896) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1099000915765919782) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 7231871351402665394188) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 111057654333488) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 131956428636256) (lf 4362346513) (lf 4362346513)) (node (lf 119860593516682) (lf 1062954527768805432) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175186156) (lf 9002758786880050085908) (lf 16175186156) (lf 16175186156)) (node (lf 3285391) (lf 909834883848290372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885787659) (lf 138548935098396) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622121) (lf 1004400582834143244) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704818709) (lf 134153237332072) (lf 5704818709) (lf 5704818709)) (node (lf 68727329366077) (lf 107756703318052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 12818186276) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 9002812823478508863496) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 909818391173873702) (lf 3375385) (lf 3375385))) (node (node (lf 10478020865789331144716) (lf 105565330604086) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516155) (lf 108864469516336) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 801717706465624076) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 9002839868166017318962) (lf 3342663) (lf 3342663))) (node (node (lf 100617059377319) (lf 8265123246295321624660) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1098981670956818492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (node (lf 3506557) (lf 1098987168515031110) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1004384089891045384) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 1098986069003329604) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863572) (lf 7674692292762348781588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 702640716170477700) (lf 95668786282536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 105013292859412) (lf 133053122240658) (lf 133053122240658)) (node (lf 999917328870719638) (lf 6936642379230459625480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 909828284765110308) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 136352327729216) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261800) (lf 115455096930340) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990887) (lf 1098953083654569992) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 97863514603568) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 131954281152576) (lf 221207) (lf 221207)) (node (lf 5704818693) (lf 860290894866645042) (lf 5704818693) (lf 5704818693)) (node (lf 138554573168868) (lf 7674755338759085572108) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178841) (lf 9002857885863061717048) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 7600923328666862616592) (lf 13221666949) (lf 13221666949)) (node (lf 11342758024) (lf 891817738707189768) (lf 11342758024) (lf 11342758024)) (node (lf 1080987069898670224) (lf 1004418179181199434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 7748542319452104507412) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 100066832859176) (lf 13892706439) (lf 13892706439)) (node (lf 3825508373) (lf 1004406080929234964) (lf 3825508373) (lf 3825508373)) (node (lf 12765696389844702937114) (lf 909801896485879816) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1126035162746568894) (lf 909835981346619428) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 963870385950048390) (lf 119860995244116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 860290894061338662) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 747674506507878412) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 1062952873400696880) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 131955623329876) (lf 1564823) (lf 1564823)) (node (lf 126458200178887) (lf 1098983324385181746) (lf 126458200178887) (lf 126458200178887)) (node (lf 62129856946281) (lf 891794094777729044) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195235) (lf 9002893916859104002108) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 9150593946049359642640) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 860268902083624972) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380739747986) (lf 1098992666073096272) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8255135803) (lf 882796790993436708) (lf 8255135803) (lf 8255135803))) (node (node (lf 114908697059469) (lf 8855392010868080934952) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 81370840555540) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101239453) (lf 846751500763267080) (lf 15101239453) (lf 15101239453)) (node (lf 3326211) (lf 846767993437683750) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 138555109113976) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 882798991828877354) (lf 8389107741) (lf 8389107741)) (node (lf 13282196226605860044900) (lf 801717702841729036) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 114356189265968) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 138555109113976) (lf 12953329821) (lf 12953329821)) (node (lf 5436432453) (lf 1099000916973879352) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 801722100888240148) (lf 1990771) (lf 1990771)) (node (lf 3506545) (lf 8707800059272789360708) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 8855274910680699322396) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 882810539720867852) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416787) (lf 1099008059235991647) (lf 16443416787) (lf 16443416787)) (node (lf 14020088513050675347516) (lf 115454224236580) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 105015708942372) (lf 532537) (lf 532537)) (node (lf 1827031) (lf 7231970428395444469768) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 846770192460939306) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 111057050353712) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 7453313345080875483148) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 846774593460338738) (lf 3342667) (lf 3342667))) (node (node (lf 127005875314855) (lf 9150566962934502342742) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 1004411581708681284) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 7748434233061047418900) (lf 2007157) (lf 2007157)) (node (lf 3408255) (lf 1062960569982451786) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 7600761199080276983824) (lf 9003074071839315427408) (lf 90119)) (node (lf 1035923583082487942) (lf 9150593986731289870426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405532717199) (lf 1004417079266902084) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566549) (lf 7231952420594004721684) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 909804096918732812) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443416773) (lf 7231754255613330292744) (lf 16443416773) (lf 16443416773)) (node (lf 16980599021) (lf 846774590507466788) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 107758515421220) (lf 8120705081) (lf 8120705081)) (node (lf 123709957996704) (lf 882780300735184904) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522845) (lf 882798992432857130) (lf 3522845) (lf 3522845))) (node (node (lf 10805813397) (lf 8855301948771138011194) (lf 10805813397) (lf 10805813397)) (node (lf 96716463925156082222497824) (lf 115455096930352) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930667) (lf 7453331359479384997900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 882803390479368242) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 860280996443275272) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965201) (lf 108864469794886) (lf 7583965201) (lf 7583965201)) (node (lf 7986896951) (lf 7453367392674450538516) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 113260972589096) (lf 1171471) (lf 1171471)) (node (lf 3825623061) (lf 1004393986301149204) (lf 3825623061) (lf 3825623061)) (node (lf 712789) (lf 666607518621007880) (lf 712789) (lf 712789)) (node (lf 115457138689183988937637950) (lf 882808885621522468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 954848892909928580) (lf 1785946) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 129755190755364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852597349) (lf 6567707499954620760076) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 909828284765110320) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 8855446067257749012544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15302434948) (lf 891817741525762098) (lf 15302434948) (lf 15302434948)) (node (lf 16175194347) (lf 8707800028486463782924) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 9002893914660080746552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 116557896908816) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966160039946) (lf 945830694914506760) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 63228026183699) (lf 1062972121162809418) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121032761) (lf 8707800032884510294036) (lf 8121032761) (lf 8121032761))) (node (node (lf 26939175854093) (lf 8265006128515753967656) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236821) (lf 891794096455729172) (lf 7852236821) (lf 7852236821)) (node (lf 14698504347) (lf 747672308155727880) (lf 14698504347) (lf 14698504347)) (node (lf 8658034801) (lf 111057654333476) (lf 8658034801) (lf 8658034801))) (node (node (lf 466953) (lf 119861129461846) (lf 466953) (lf 466953)) (node (lf 9224227823600260169882) (lf 1004417077253636134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 846753699786424332) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1062957271447273520) (lf 3424567) (lf 3424567))) (node (node (lf 270365) (lf 131955757547606) (lf 270365) (lf 270365)) (node (lf 6107553867) (lf 1004410481391730744) (lf 6107553867) (lf 6107553867)) (node (lf 70926084153393) (lf 1098959680723779604) (lf 70926084153393) (lf 70926084153393)) (node (lf 3178857) (lf 936852083566051388) (lf 3178857) (lf 3178857)))) (node (node (node (lf 756683911430455428) (lf 95667980976156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 122604942032908) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 1062972121699680338) (lf 5704933445) (lf 5704933445)) (node (lf 16846315739) (lf 1098969576328445988) (lf 16846315739) (lf 16846315739))) (node (node (lf 114909770817673) (lf 105564793733166) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 1098959680724262932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266031145116) (lf 945830694041813000) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3178765) (lf 1098969576328527910) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 113261375242286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565801365660) (lf 105015306240048) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282196226605860028456) (lf 909804095509233676) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293509) (lf 1098993765584617520) (lf 3293509) (lf 3293509))) (node (node (lf 1315106069458231300) (lf 9298122896727891165262) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315480589) (lf 909830485197799484) (lf 7315480589) (lf 7315480589)) (node (lf 7718199347) (lf 909808493555744788) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 1098986069003403332) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 12818571300) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 107764958167108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 7748461254658811691028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 105012756545548) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9002641686692668473352) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664527037) (lf 936846584397053988) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7748434236364146507923) (lf 1572928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 122608834625572) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 909801898499457032) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 936842187961401386) (lf 3473695) (lf 3473695))) (node (node (lf 10537312397) (lf 136351925076026) (lf 10537312397) (lf 10537312397)) (node (lf 96718788228421268019740704) (lf 129755190755376) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104396091627) (lf 7453367388276404027404) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293521) (lf 9002920932959310135346) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 136349106503696) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 860285394489851912) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085573265) (lf 1062958370959122502) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130775) (lf 8707745989688981749780) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 131952670539816) (lf 9731956875) (lf 9731956875)) (node (lf 7852236851) (lf 122605479002132) (lf 7852236851) (lf 7852236851)) (node (lf 8120967253) (lf 765686706262540296) (lf 8120967253) (lf 8120967253)) (node (lf 2056383) (lf 1062952873400696868) (lf 2056383) (lf 2056383))) (node (node (lf 5838659603) (lf 2064508) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393267) (lf 134148203995172) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 1098979471933243440) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 123159127523406) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 945860937054306354) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943823) (lf 1098955282677825548) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 8707800052675719594040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 122604674154504) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668838203410) (lf 945870277333106768) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 136905708437688) (lf 1062930883168501780) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 44531361882121) (lf 116559507521576) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 936853735786283028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101288661) (lf 8707610875103090622472) (lf 15101288661) (lf 15101288661)) (node (lf 8657969217) (lf 1062963868517138468) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107144219) (lf 131956025983066) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1062972118746890278) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 76972793561100) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1062958370958917680) (lf 3391803) (lf 3391803))) (node (node (lf 270353) (lf 131956025983066) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 1004418177973239864) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991730552880) (lf 7453232284685629177876) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309929) (lf 1098981670956892220) (lf 3309929) (lf 3309929)))) (node (node (node (lf 92368641532038) (lf 116558702215196) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 122604942131212) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 129755190755432) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 97859890708516) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155233932) (lf 131953073193006) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 466999) (lf 105014769303588) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 7453286321284087955464) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 828753597881057318) (lf 3457297) (lf 3457297))) (node (node (lf 10477894764999764770828) (lf 136351119769646) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551150198940) (lf 107764957872176) (lf 138551150198940) (lf 138551150198940)) (node (lf 8255266859) (lf 1098955282677366796) (lf 8255266859) (lf 8255266859)) (node (lf 3227975) (lf 6936804531906789441586) (lf 3227975) (lf 3227975))) (node (node (lf 56628003266567) (lf 8265105231896812109908) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315431437) (lf 105015977771068) (lf 7315431437) (lf 7315431437)) (node (lf 16443662515) (lf 1062930883168043028) (lf 16443662515) (lf 16443662515)) (node (lf 3375485) (lf 936857581124190278) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 8264898028930557345808) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 1004379691844468744) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 1062957271447494724) (lf 6510223439) (lf 6510223439)) (node (lf 139104664461525) (lf 7231970434992514236436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86321394720907) (lf 8855392004271011168284) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 1098983321835044876) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 666607514862911496) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056891) (lf 1098976173398310948) (lf 1056891) (lf 1056891))) (node (node (lf 696341) (lf 119859653066816) (lf 696341) (lf 696341)) (node (lf 136352328261814) (lf 114355585286180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 882803388063301680) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 117660629778496) (lf 270363) (lf 270363)) (node (lf 106115624304800) (lf 134148203995184) (lf 106115624304800) (lf 106115624304800)) (node (lf 131957302051044) (lf 8707745985290935238668) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277139) (lf 1098976173398753330) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 882810539452432392) (lf 101716168335497) (lf 101716168335497)) (node (lf 123159329751184) (lf 1099000917913403462) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781975) (lf 8707754996888236507156) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 8264925063722461151272) (lf 11745222795) (lf 11745222795)) (node (lf 4094107685) (lf 1004400583371014164) (lf 4094107685) (lf 4094107685)) (node (lf 1549304248956272724) (lf 846751500763168776) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1958111) (lf 107759119400996) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 123159127523406) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1004400584578973734) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 666609717644263436) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 936852081955274800) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 117661971955796) (lf 1564827) (lf 1564827)) (node (lf 1468229559387742214) (lf 1062947375842844722) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040714415) (lf 828743699055018004) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 7748515319844572790844) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 9150539902853831098384) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099466) (lf 1098983321566609416) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605361377491) (lf 122609505992784) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 91262686642212) (lf 2056315) (lf 2056315))) (node (node (lf 82209907356971112272592904) (lf 131952670539816) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 945837291984273428) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586269) (lf 9002776794681489833992) (lf 14698586269) (lf 14698586269)) (node (lf 3219847) (lf 134148204068900) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 138553498501216) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 122606955397162) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 747674510937079820) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1062960569982206000) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 136354475212896) (lf 6509830161) (lf 6509830161)) (node (lf 128656686538890) (lf 1062950674377728056) (lf 128656686538890) (lf 128656686538890)) (node (lf 132507124990160) (lf 6567806583544469602324) (lf 132507124990160) (lf 132507124990160)) (node (lf 3441009) (lf 8707773037675025088580) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5033271307) (lf 8855220867485170778140) (lf 5033271307) (lf 5033271307)) (node (lf 26941189333009) (lf 860290892316508172) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852433429) (lf 134148204068959) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672658419772) (lf 108856349163556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 1490998) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 14965669924) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 7674674271766769500168) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 936839988938145830) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799912972) (lf 7822284278442500816950) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516151) (lf 108858027065392) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 9002812825677532119052) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 7231970451485188653106) (lf 3162443) (lf 3162443))) (node (node (lf 96218610196615) (lf 8855446078252865290324) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 1099000917242314812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7305712375291212873748) (lf 16846315699) (lf 16846315699)) (node (lf 3539325) (lf 936859780147445834) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 872488965) (lf 102264245534736) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 105012487553032) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 1099000917779185732) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117027414004498644) (lf 7748479269057321205780) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79174300680324) (lf 100066832859176) (lf 79174300680324) (lf 79174300680324)) (node (lf 133053390676114) (lf 81370236092436) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553951382) (lf 7231790284410349322248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 936849882931986468) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 138551351017536) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 122609640030244) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 9003074032256896827400) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1062947375842476080) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 136352327729216) (lf 221199) (lf 221199)) (node (lf 1459221260487139332) (lf 1004406082942500914) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1957999) (lf 909804097522712588) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 7453367412465659838520) (lf 3211609) (lf 3211609)))) (node (node (node (lf 882786900221427845) (lf 7896071233846752313360) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101166412513416) (lf 1004411577682149384) (lf 101166412513416) (lf 101166412513416)) (node (lf 131956429430928) (lf 111063493050442) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147497) (lf 909808495569223700) (lf 8121147497) (lf 8121147497))) (node (node (lf 13892968591) (lf 7822239234749645635624) (lf 13892968591) (lf 13892968591)) (node (lf 7852204069) (lf 882810540257738772) (lf 7852204069) (lf 7852204069)) (node (lf 14698569931) (lf 936823494652755976) (lf 14698569931) (lf 14698569931)) (node (lf 8658067577) (lf 108858631045156) (lf 8658067577) (lf 8658067577))) (node (node (lf 188425) (lf 123159530176596) (lf 188425) (lf 188425)) (node (lf 7010609527555859234970) (lf 882796792805621798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134156258156740) (lf 765688905285795852) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326257) (lf 1098981670956531760) (lf 3326257) (lf 3326257))) (node (node (lf 1564815) (lf 136353669906516) (lf 1564815) (lf 1564815)) (node (lf 117661570228358) (lf 1099000916571226162) (lf 117661570228358) (lf 117661570228358)) (node (lf 70926084186217) (lf 909808493555646484) (lf 70926084186217) (lf 70926084186217)) (node (lf 3228003) (lf 8707755018878469062716) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2751602697) (lf 9150666003643397701648) (lf 2751602697) (lf 2751602697)) (node (lf 91277957943850287122169870) (lf 666609717040283660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771796639890) (lf 115461539561554) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980599027) (lf 909818389160312868) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697059465) (lf 8855446054063609479208) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 122605479460884) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980385949) (lf 882780298319101960) (lf 16980385949) (lf 16980385949)) (node (lf 3350935) (lf 882796790993518630) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 105564793733166) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 909820589593149482) (lf 106115557187741) (lf 106115557187741)) (node (lf 108807751488355205487820840) (lf 828739301008605196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 1062963868517138480) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 7896161339924160348238) (lf 15100813469) (lf 15100813469)) (node (lf 7315529803) (lf 882810542942093372) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 828743699055116308) (lf 7852679251) (lf 7852679251)) (node (lf 3539313) (lf 9002947964452679057476) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 7822284264148849655836) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 882782499154460684) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916693) (lf 1099008066416705644) (lf 14295916693) (lf 14295916693)) (node (lf 14020102025498824900668) (lf 6979715108) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 105015977410596) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 8707709954294892953608) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 1098971775351783466) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 136351656640566) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 122609103093808) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 828739304229896204) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 9002857882564526833714) (lf 3359055) (lf 3359055))) (node (node (lf 100617059360903) (lf 8855446079352376918102) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 909834889686761540) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131123) (lf 801722104512135188) (lf 8121131123) (lf 8121131123)) (node (lf 3441023) (lf 1098989367538286666) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155655) (lf 7822122127965194256400) (lf 155655) (lf 155655)) (node (lf 1035927981128999046) (lf 9150666047623862812768) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532684431) (lf 945863686705791044) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389332) (lf 7305739396888977145876) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132681310224) (lf 936825694683004940) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295802005) (lf 7453115184498247565320) (lf 14295802005) (lf 14295802005)) (node (lf 139105067180221) (lf 882803388063301668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 122608700391460) (lf 8120639529) (lf 8120639529)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 891806191687614506) (lf 3359007) (lf 3359007))) (node (node (lf 10805813389) (lf 116560715481146) (lf 10805813389) (lf 10805813389)) (node (lf 96718788228421268288241712) (lf 122609640030256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584194667) (lf 8707709956493916209164) (lf 7584194667) (lf 7584194667)) (node (lf 3178833) (lf 8707746006181656166450) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 119856431841296) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 105012487651336) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192721) (lf 108858631249990) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 116559507521576) (lf 3154255887) (lf 3154255887)) (node (lf 7852204083) (lf 1004396185324437524) (lf 7852204083) (lf 7852204083)) (node (lf 8120967255) (lf 8707529810309797806088) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 909830483788398628) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 1835104) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 129749620613156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 6789068428839538032652) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 936849882931986480) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 116562057658446) (lf 1319067) (lf 1319067)) (node (lf 125358554259588) (lf 1004411580500721714) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175194343) (lf 9002947933666353479692) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 909828286778523704) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965346314) (lf 1004418174752014344) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470512453668972429395) (lf 1098989372571549770) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 113643749955258445950943288) (lf 9002947938064399990804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26939175854089) (lf 8855301938875533361192) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852040213) (lf 1004411578487455764) (lf 7852040213) (lf 7852040213)) (node (lf 138003407855819) (lf 6567788562548890320904) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 1062960569982205988) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450144256008) (lf 123159664394326) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1548349) (lf 945847187588923430) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 882782497342259212) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 1098986069003108400) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 136353804124246) (lf 2214830097) (lf 2214830097)) (node (lf 7181295691) (lf 1004411580903374904) (lf 7181295691) (lf 7181295691)) (node (lf 62129454063665) (lf 747678905225494548) (lf 62129454063665) (lf 62129454063665)) (node (lf 3211625) (lf 8707800054874742849596) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79174032212100) (lf 102265050841116) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 1004393985764278284) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433491) (lf 1098993770618060882) (lf 7852433491) (lf 7852433491)) (node (lf 16846315707) (lf 801734195516096548) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 1425454) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1099000914557960212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499271324) (lf 74773770403848) (lf 138553499271324) (lf 138553499271324)) (node (lf 3293453) (lf 7231925408891845099558) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 117659421818926) (lf 1286173) (lf 1286173)) (node (lf 138551351550138) (lf 122607492284464) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925227) (lf 936825693676109836) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 129749620686896) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 9150593980134220103758) (lf 1368103) (lf 1368103)) (node (lf 7315529797) (lf 936852082962071612) (lf 7315529797) (lf 7315529797)) (node (lf 16577896691) (lf 936830091722620948) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 9003074065242245660740) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 6420223621556246741008) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 105015977697340) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 107759119622212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028069) (lf 828743702276407316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 7896134290838605381660) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 76972794044428) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 666607514057605128) (lf 1761367) (lf 1761367)) (node (lf 16980549821) (lf 945853783786012708) (lf 16980549821) (lf 16980549821))) (node (node (lf 1220629) (lf 113262583201856) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 111063492804644) (lf 136902151184553) (lf 136902151184553)) (node (lf 942187) (lf 8707773004689676255240) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 8707800044979138199594) (lf 3490079) (lf 3490079))) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (node (lf 106115557171361) (lf 129749620613168) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091621) (lf 7674728317161321299980) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162451) (lf 9002947954557074407474) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 1004400582565707784) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178595473) (lf 1062972120894373958) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130743) (lf 9002893894868871446548) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 136350717116456) (lf 9731956871) (lf 9731956871)) (node (lf 3422855189) (lf 801722101760671764) (lf 3422855189) (lf 3422855189)) (node (lf 794709) (lf 74770012209160) (lf 794709) (lf 794709)) (node (lf 2023663) (lf 1098981670956531748) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 116562057658446) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 134155384815652) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 7453151215494289850380) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 882808885621522480) (lf 3326251) (lf 3326251))) (node (node (lf 1826977) (lf 131955220676686) (lf 1826977) (lf 1826977)) (node (lf 1468229559387799623) (lf 1004418177570586674) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943791) (lf 9003074034455920082956) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 9002956965054864048184) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (node (lf 102266259726474) (lf 1062954524547579912) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668972421138) (lf 1004418179583852624) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 136905708437688) (lf 1098959680724336660) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 26940249612301) (lf 117659019165736) (lf 26940249612301) (lf 26940249612301)) (node (lf 93696104730989123407855638) (lf 936830092729516052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386011) (lf 9002758780282980319240) (lf 16980386011) (lf 16980386011)) (node (lf 8657838145) (lf 1098992666072973348) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959644179) (lf 136354072559706) (lf 3959644179) (lf 3959644179)) (node (lf 4094124061) (lf 1098983323579875366) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 1062926485121433612) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1098987168514752560) (lf 3350935) (lf 3350935))) (node (node (lf 532513) (lf 136354072559706) (lf 532513) (lf 532513)) (node (lf 120410416439435) (lf 105015709335608) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107217) (lf 747678908983590932) (lf 132507192107217) (lf 132507192107217)) (node (lf 3342697) (lf 9003074060844199149628) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92368641532036) (lf 131951865233436) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 860285394758287372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 129749620686943) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 101158828245028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936836693155233928) (lf 136351119769646) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639543) (lf 93464864047140) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 7748434226463977652232) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 8707709970787567370278) (lf 3490065) (lf 3490065))) (node (node (lf 10478020867438799962132) (lf 8855364992568851546158) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 138551351550108) (lf 107758515421232) (lf 138551351550108) (lf 138551351550108)) (node (lf 7181262891) (lf 6936777489418304241676) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 828760194950823986) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794660253702) (lf 8855401042256591503444) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695823) (lf 1062952873400983612) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1098959680723877908) (lf 16577880275) (lf 16577880275)) (node (lf 3391869) (lf 8707800060372300988486) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 8855193839290336739344) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 860268901815189512) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1062972120760156228) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618513108) (lf 7305757411287486660628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86321394720901) (lf 8265105201110486532124) (lf 86321394720901) (lf 86321394720901)) (node (lf 102266796662930) (lf 1098955282677751820) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804116066455) (lf 6567707497755597504520) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 846777889042399268) (lf 1056879) (lf 1056879))) (node (node (lf 5704491029) (lf 123158187999296) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475176) (lf 122609505796132) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 9002956938666584981512) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 909824986230177840) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 119859653066816) (lf 270351) (lf 270351)) (node (lf 106115624272032) (lf 134155384815664) (lf 106115624272032) (lf 106115624272032)) (node (lf 138554573168874) (lf 9002893890470824935436) (lf 138554573168874) (lf 138554573168874)) (node (lf 3293523) (lf 9003074055346641010738) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000375941) (lf 7084387473004291375120) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513416) (lf 882780300131205128) (lf 101166412513416) (lf 101166412513416)) (node (lf 131955422773392) (lf 936859779543466058) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 9002902902068126203924) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 8855220874082240544808) (lf 13892706443) (lf 13892706443)) (node (lf 4094107669) (lf 828743701672427540) (lf 4094107669) (lf 4094107669)) (node (lf 1794139) (lf 882780298319003656) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 1062957271447273508) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 131955220676686) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 860288695038050342) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 945859281344233520) (lf 3178801) (lf 3178801))) (node (node (lf 1826971) (lf 119860995244116) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511622) (lf 1062972119552196658) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8855513644349823500462) (lf 846758097832935444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 882808888037507132) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355901063) (lf 8265105194513416765456) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 1098953083654496264) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 1062963868517261392) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 828753594659684388) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429036952849072140) (lf 136350717116456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 1004418175557320724) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980336797) (lf 801715503818473480) (lf 16980336797) (lf 16980336797)) (node (lf 3285391) (lf 1099008059235991588) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 136355548954736) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 860288695306485802) (lf 8389140541) (lf 8389140541)) (node (lf 1108016365720617126) (lf 9002758782482003574796) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473729) (lf 1098989367538040880) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 138553498501216) (lf 6510092321) (lf 6510092321)) (node (lf 128657491845258) (lf 1062972119954849848) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175186128) (lf 6936741465019331723284) (lf 16175186128) (lf 16175186128)) (node (lf 3457393) (lf 9002920942854914785348) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (node (lf 62125695688745) (lf 846753702135431180) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 134155384815720) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619388) (lf 111055640854564) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570453523) (lf 116560447045686) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 105015306240036) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 828737105206640648) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8707800042780114944038) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 9150449851752004452406) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 122608834625584) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 6936804511016068513804) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 7453331380370105925682) (lf 3195211) (lf 3195211))) (node (node (lf 127005338443943) (lf 9150593983432754987092) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 891820491177246788) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 7453286327881157722132) (lf 16309182643) (lf 16309182643)) (node (lf 3359103) (lf 8707800062571324244042) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 74773166325768) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 1004413780866187334) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135041812513980628) (lf 846758100785922068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85771571798154) (lf 102265856147496) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089973376620322962) (lf 122605478903828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1108007568553853078) (lf 7305577260705321746440) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 101162049536036) (lf 1007711) (lf 1007711))) (node (node (lf 954848892909928580) (lf 1687630) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 12818645028) (lf 33539064487979) (lf 33539064487979)) (node (lf 133056612319460) (lf 666609713080860684) (lf 133056612319460) (lf 133056612319460)) (node (lf 3162407) (lf 1098976173398310960) (lf 3162407) (lf 3162407))) (node (node (lf 778267) (lf 7896134310629814681664) (lf 778267) (lf 778267)) (node (lf 125908377182341) (lf 882810542271004722) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211023) (lf 8707773006888699510796) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 7748515317645549535288) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 8043645186436697161744) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 909832137216704520) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 111057654505546) (lf 1728595) (lf 1728595)) (node (lf 8121131113) (lf 8707773011286746021908) (lf 8121131113) (lf 8121131113))) (node (node (lf 7600842263877932630150) (lf 9150404808059149271080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 882786897200971796) (lf 7852204053) (lf 7852204053)) (node (lf 16846119123) (lf 74773770305544) (lf 16846119123) (lf 16846119123)) (node (lf 8658067569) (lf 1062958370958917668) (lf 8658067569) (lf 8658067569))) (node (node (lf 270357) (lf 131955623329876) (lf 270357) (lf 270357)) (node (lf 9224227824150620029098) (lf 1004410480183771174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 76969035464716) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 909834881834975280) (lf 3391797) (lf 3391797))) (node (node (lf 1826959) (lf 138552693194836) (lf 1826959) (lf 1826959)) (node (lf 126457663250566) (lf 860290895269298232) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129722695761) (lf 936830091722522644) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260771) (lf 909830485801779260) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061023700435124228) (lf 9298275985030361579536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91277957943850287122137102) (lf 1004384090159480844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970819895442) (lf 115455701016658) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16980599019) (lf 936839987327189028) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 9150666016837537234984) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 1062930883168428052) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980287645) (lf 891787497708060680) (lf 16980287645) (lf 16980287645)) (node (lf 3211529) (lf 936839987327270950) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 7600923345159537033262) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 105014769811498) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282160193960349040680) (lf 846753699786522636) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 1098992666072973360) (lf 3178821) (lf 3178821))) (node (node (lf 12953329809) (lf 8265105228598277226574) (lf 12953329809) (lf 12953329809)) (node (lf 5436432397) (lf 882808887433527356) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 846758097833033748) (lf 7852679219) (lf 7852679219)) (node (lf 3178869) (lf 8707809066472044118084) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11476770955) (lf 8855301932278463594524) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 1004410478438940684) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319301) (lf 5460866824533992112136) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245805) (lf 129749620228132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 103360468844580) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 9002857859474782650376) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 9002812842170206535722) (lf 3440925) (lf 3440925))) (node (node (lf 10537361549) (lf 8265105215404137693238) (lf 10537361549) (lf 10537361549)) (node (lf 1564847) (lf 114355585286192) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 8707691942095406694412) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 7305793456577180106802) (lf 3408207) (lf 3408207))) (node (node (lf 127005875364007) (lf 9150593984532266614870) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 909834883244310596) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 8707664924895688933396) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539327) (lf 9003074068540780544074) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p31987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8a3bec7f90ef91d2e3fc874a8e831fe43a047c38fa61f823cfc7d30f3d1e2e3f1878a8ef31f8c3bc473b8fc61cea3cec7eb0f391e263f587888e731fac39c47118fd21c42368c7e90da11e3e3f4878e8d4b1ffc35247c18ff61a923dfc7fd0d491ef63fb86a48a231efc28847bb8f7a14423dcc7bb0a211c463dc85108e1f1f0c288470d8f8214420d2c70f03491c2e38681a48e0f1c440d246f18e16069236dc707034903e637880f880171b6c00546d98db2002a368c6d100150c9e1b98326897313c425c43f589ea0fd287ac37b21e9436e1bd90daa15b075485650bd8ade42f288bc1df216542762fb909ca0af013c82b508586e64212090c37f024140ee1bd903a84db0dfc136441189fa1042205c4fd0815102627e8408881f13f420742e786fa0b9a174c37d05d10d161bd8344867f0dec19f433d86f60cf2250c4fb0941127e27d849e893b13ec24e42e586fa0b92812c37b2049126627d8498893713ec24d439386f20e4a1c8c3790721132e27c84caa163076c858504989f64122829c37d20a540b601d902ca22b16ac2eb47e781de014410246f78fce1bda137c201040e153c137511382020492888c26b017202c403247098e120692887c02d0739443628d86188e8b1f9c3a2510b80a20702884c5ab0ba5441e0ed8394a20b154c32651038a720ea2880c58d0b1e147a87fc6bb04d2070287ec0590aaa0f0a87dc0b9016a0062714c46708ea11c471450f9a1f20c0c17888baa1f325cc17a88c0a1ef0dfc058812082c3058405681c08e0b1d7438250f58cc60cfa1d3c035074d43ce2d385a50a3d1f963f387e491730c1c18282f7117143c6026803300c943be1f083ed1b413f8671784691fc143ae2fb90eaa1db3d1c6f7846d1ec943ae085845c92ef017442748c98b02147a1a0c37b06811cbe3a7872e917f232418182f1117d232646482f512ed43a6080845ea1cf437c87150e5802a0192871c04d040d438627c84fb08b1437e2a9854f0d754376080845ca1b7198c1a050d98f9a1b863d486e0a1af14440f886dd0f850d0e1bd8342a1ab0dec3318342a1a716040458254a1a31af4300867684e30dfc13850cf8a4e1582866c26d219716cc2d7851ea19301cc12350c7924612ac49550c5895612a44ea50c38a4e0e72860cddd0282336285fc6a70ca142f603c82468ecb1ea43b250bb8a6e1a3430c50b98a32146c33750278aaa409a85bc11702dd103627b842d0166103285ac1e3072942ce05880eca1630d8c1ca50af8d860e22856c4ef0d96109c28050ab83be0e52854c7270e25429e7fb86baa14b13f427d83c28147078405150a380f20912078c58912a903ae07881ab01d5428613b82811061141627b81e30a0903a605980e8a13f147c3048590a13b042c23042cf86ea0b3a36fc6df0ec1426e04083d2a13313ec2cd801902a6070284bc7510e631fe43985095835a06f407450938f5a1bf63f886fc9fef197c32ec65d0a3d3f6e0ef80a3816203ba04fc09f001e028a7e8c08107a9366e7ae83e11ea10e5e1bc830b072d363e6cd8fdb1b1e3f426cdcd9b07c60f846d24d9b9fee0fb46cd509186f20e5a847c14d0975363e1f283e11b1d40d627e80bd2069423604083d6a11313bc0eb90890a02422e3ac87b38f6a1eca844c1d70719421e01b90390031421632d8151064d420e2d286baa10313e41bd866d0d7541fe01d83a4a0fb078c1cb507b8bee042c14d5079816241de0ef80e6a0eb179c28f862b0c3941ce2a58047076941c6108906f83ca41b602f87150dbf1fac36f506b806e0472834c0e10135419e07f803720cb062c08e50638cc61aea830c1910141417e11581e4a0bb1b4c3af505b8d22165a82cc22503c9415e28983bea0ab063c27447d18fc61f4204cc0df01314136018904ca0a718e409c82e4a0a316e421b504f8026003c033504d81c2019a825c18d023d412631c81390939411e01c83a48bab16a42ea4127835606a413886af05cd04862d5827080df049c008812080db01bc006806ca08b13dc282504385b2410602a8206a07f40e408e503d8b02022c1ea503b8cd60cfa81cc0fd01f6070281bc539074940d62da840ca0670dfc137477589fa16d4208472589fa103236ec6dd0e491dc63d487708ed31fa43ba46d38da61da23cac54703dd1c9e3f487268daf1b5c3ca47c78a8a0eca36ac6d50f8d40c62b0850d0c0d1dae36a876aa05f18fc6b6502d8a76122c1d3426b86fe09aa38fc7e90e3d1cae3f1872aa057151c2b050298f621bb63ec86ec8b3704cc09b80188b2f166c28a8596826304d40988018872b0de41ca502780b2081a812c35d03b60e521c5c3710715408e07f829a8c43018403180188c37188428b861aa0430c0417d82ed12ed407e2e385c31f613ea607f8fa38bda0a6a7cecfa31f520fb47ce4fa387ca0f8c7d14fb387da3eca80dc2d30629406680d901f203135be6b78d450562362280fd01f1d5e0a8c7be501ba0360ae415082b51d29407e15382bd1d09407673882b11e25406680c901ba0360ab41618e82a0373a8c1548f72a0333a5c7b682b11f35405e80b85c30b7e3ce280bcf3b0b8e3f2a80ad0112027274c211884ca023108420b89aca01f014402a81c0a01b00e41d4500b806e0492804d009201600740108d1ea0174024647802718fd402600f802500563202803c1d70711) (ReplayFast.packedGroup 6 0x1a2c30f52118d220da2907c07f049d483631d8314a417151402183b4a413151486752078bca03dc22552058066480e2418101024548061bd837d0532469c2f68aa1058e2d3a189d1f7062547fe01a83a4a3fb1a341b351fb8bd643a28fcc37d06f20c428fbc6b30c9547d63088368a3e70df41bf91f1809a08028f7c7410ea1451e8a381e488af146c1df84570941459e2fa9166a3db02440e38170a3d714ec82351e983c210c482251e78aee16428f2c1b1099545ae055916aa3c71abc2e951e1815a02bc00c46ef8dde0e32313c627025e0b428efc1df23bb0c3c84851dba04a45228ecc353120d475e7568cfd04463cea8eac74d0f81474e7b38d1904463b4a8e8c2271cf9473e29a839ca11f423c33e51cda39a473c74f82231e51473e118822b1cdd473666c8cf7044a32ca843c07f210d472e0788950a3930bdc095862305a127b625584b113d9471e86289c2a38b12a446751c382721282899c6572265042628c8254820b042408281c0a38316244ad51bf806a01aa8dec451093146ee2088432a37312bc4de514f801a004c050507d839e0d5c36182fb071127a61be830920f921763618657229d216e1bd81570381109e0ab8342883b109c503885d083a27a2213c85b084e107c4f3485b90b6106c42951b78b6a02f420751b580fe46ce2bb8252a343105421188428de3108420a89e886e7055c86d416b8e621d441c640c788a21272062c14b06e6071c063816b018a032c37886f7028d031e37f86fb0dee1b6c0638146a24714dc30c50ad808207c245fd12313b222fc48d509f886e42162da91a0917f22fc2c4835d216a1afc4a990ad213e1eb432b87d30cfa18144a084d5129d22fe84288bea36315fc12a48bf8b12109433888bf0b2e254c26d861b23622502842c58906f21afc8d9907d12121d2432c83090cf223f43f6828f0e964214268894ea36724244a98659213d46c63028f6aa247246c891882ca35f072c2109156a247255c35f86712246027c2cb88710b1202440e381111a6e01bc0ba8703099a1fcc4a791ad8cae19e2891c871235a162404881c70d7e254c856909f22461ebc3d6869b03361d1437e87d302ea19f447e82bf05660b3a8d6c8710ce216240489199013e165c3a48d6aa35700cc03347818f021ec28d4c28f2109469e07f8296a34b04e424f51a384fa23ba3a4c283115d1a9616787490d4944ce3609132a34302f4138519fa06a434c857519d8f5614023c2c01502391c1e3838784a33705740e05199861242428cbc11702e946563828170917f1b04856909f0f621a7445f51938e0a19da25cc14d0971464636a87b8a31f114482450af817a42ba8c6c6d50ec1462e0458252a31300e4881516986f645a28c3c033206200628c2c03321fd460e0d980eea30300d41d1517f8aa20f028bec0ff0245366e6cd8f40a2f7145428e861ca1db43b41f9438b871605c48bcc7030eb145de8a3839ca2eb06ac822415582a605543105099812e42628b9c15302aa00623bfc7a50efd45c61f18f44a2df18c435d516d878a45ae2d183f2a2d3199c1a091678be21aea8b2c5a304b9458e2b091618daa1c528afc04f00cd19ae3358342a2bb18e4840515b813e357a8acc14b069605c2876d0ed01ad455e3608500a2ab1aa41a151538aee09428a8c53b0751453e1c58679229b1f4c3a9509f8d96427c856514b80720e8a8a4c26b04e216bc12a51478e3a1d9a8a2c65b078a12ea3fac14d0fe9450e33684caa28307cc810513f8a2e0a6a89dc279014e44ea89ec037013544ee1c586ef01ad44e61ea8d8ea24f168413d91270fba172a894c5890d7e053432b83c50cf244a425d51378f461bea3fac6fd0e111c1638287f48ddb05c437680d6a26b01341025133a13e1402898c539074144be0ee9044a25b15541e0512b8cae12ea894c74f0fe5448e0e59122a24f0724366838a8ddf1bbc3ac5125816240ca891d0ad212605c2845d08b0a0117363eb85cca2430204050511f87ce358288ec171212614023eec75b0fb9446e0f090448df31be43ac51198b32442287fd03100d143b63be86e8a19b16ac81950af8b6a40ca851c5a304bd1c0671490ec8ddb1bb438050a18dae1d8a759c3e31d65427e33c908f8fa61eb2844c21f1cf9420e1bc907ca0e31cbc387505983b64242818c04900960702803c01300c93f8605a826a917f1f5c2e548b98b5609b23ffc10b0bee0a723fec37f21fd1fee29b909e8ff3149481847f786fe43323f8c02120e11fbe7148fe08fd70dc4844416189f205823f4c0232185197e32f90828fc722e445f47e1850642823ecc371215d1ed62b790a28f5313c48474127835a049a3d3c52920b10e361b8838c84bb0ddc12e450189de1402168c37505a1097e1bb825e859b0dd4166432586e60c92130c37704c11d761b8900687130dc41c4438786e20e1a1c2c371070912ee27884ba87e713d41f947078eba1c1a3adc75d0eb51d263ae8748834b1ed40d247038f6a1c0a3c1c7b50f051d3e3da87a68ddf1ed437746f98f6a1be2005c74f00151cf63a7873c8e3b1d3c38e46e38e9e1b8a36cc7a90db11e863d487a08f1b1ea43c646e78f521b9a3cbc7a90f2d1f5e3ec87d68f031f643c047338fb21cca07cc7f101f11f4e3f887ee8f4b1fc43d2474d8fe21d3239fc7f10e7d1ef63fc87bc8db71fe436d47a38ff2)) (q (ReplayFast.packedGroup 6 0x1642561c5b90abd28d62ba8fd0945b14dc34586168c8312f422c431386261902512c5911423147430c431386f60de4524831316062e7c57682a9183247f45ee431394920c4c57b8a1116560ab457e8691169d28461898a4915ee289457d837b06f228b454d82ab142128b629b868b145928c62f5810109061172516d23b161228d450e804300462c7c2a28b0f15861d7c24186d3163212441da4a2586f60de415382a1165628468fe8afc86270dec1bc831314220aa415782a3144a28b429b868b06ce28c2587cac308c60e72561c37d06fe187c28d8209149f003400a8122946300bc5df8a35146249341ce846308ca187c2f58be8946b08d48f94a2d86f60de45f88ae3031e4842512c20b23e6082c1be8379158608941158a269423292491d8bbb146a2ec4508820b045647cc5164a11805e079438d87150eca1b541ce920908c618ec90a4313805e292491d85fb05620af45cc8ba517620c4c1058b650f4e1c6c38a87650daa0e74301920886270df41bc83128c8328445248aed0c82317458f4641949248ec5278b09164a2bdc2ef8641144a2872527ca4924760df41bf82b1005e2e945278bb295db2c0c52ac2b1173d28962a283e1161e492c576856b249e1c32320c5fb0d6e1acc8f982350ba62bcc57d864d0b8219044ec4a119422289491d837d06fe28d451d8a4915ee2ecc0178a4f949e080410581e50416151438a86d50abe17045b24a4f805e0134516822b21d929261bd837d06fe290e14c82970a3628fe00a8208946b0dec1be8a3494770dec1be8c1915d22e7a51acba515d230c2512c37b06fa31cc5748bb094230a345088c0d144a292491d8c2500862c7c0178c6d06fa0dfc5c4822303ca1c4c38d86d30dc2017c06080cb07c22a3461e8081146a0824006809c946b146429f8fd107de0eca512cc6d06fa0dfc0dd81b5009a082428c83e707da0f846288a8d187a00c404080e1211a006404d84bd031a0432508ca5516e6284451a91f3046a0a8c5e04a119422293c8f9823505462f4a508c3e1147e492c508856b144a47cc11a82a316ad28461f08a3f1476176c2f28a10947f00bc5fb8a3f23e6082c5bc4a1186fa0dfc508820b0402080c8f980130a32290c5c1c4bd07ad2846017837d06fe2e0c52181e50e361d941ce83ed08c649445084b83805e2fdc1be837f009a082428c81e50e2a1b542af85c117060fb49148a6a94770f840178bf70f721c3c3b5871d1476082c0f24a3ba4760df41bf8201040647cc01f80130a3228ec51f83d507de1f1a5fbd23b06fa0dfc29f85450412013451d4b7394aa48ec1be837f160628745848b2b164a47cc026854504162bcc10485c10a36157c3e28b7307c22c3a5b9d24b15da15ac929871094ab48ec1bd837d06fe2954105822b0402080c5818b0916562c9401f80130a32146c29f825715da15ac1f08b0f07aa0fbc3e3876b24a61ee252ad23b248229545fb8b09185600bc91d81e50e361c543b286d5073a49542e08b72a4ab12c42b24a5594aa2c0c59283e1161e15149258aed0ad6493c38685db24a7179458c837d06fe0fb4530847b24a312f4040845f07ae005428c8208a49f008c2a280430ee21d941da84a5073929562a2804300422952926c021228d43b61f383ed07c207942a280430e261c6c38a86d30dc21b543e3805f0abe073405485c10b7643b2925c37b06fe49262c0808b04ad2de60f2871516f21b54922c5c10abd490660c8c31165600bc2a2804314ab079438987150da61b541da8a1789561582148caa1142e148429d853906fe0df42898203041201341bd85150026145c00a829f001a0e8c1bd837f04ae082c91d829114aa293c51d8a49144a28b42b585450c7e177c8c8d1910ac10a4691d86b30376127c1059245052249042a2863f165631e45c980210b821e9c923d1610abd490658f8c7318bb0ac45d842918d66192c1bd837d138e26344be849105223174240814115b10a461bd837f04ae15142b087c524822eec63c8b61052215ac3885241a48211e458c524186fa0de40a282b1248149165848ba5056230c2921c0110751490618a8b98a47f14641ea5095801a0e9250bcaa1212a285c1d2523d896627e2906c37b06fa2ba2828c6d70edd28162548a04979f079438a86d5241a1582566c6512041069627a80ab03492b0e1888bce942f48ec1bd837d06fe0034008801b007600d410082090416146c29f829f142e2b0c58482af1749285e91e8ad9159a285c54d852900860794389871b0e2a1b4c37086d50766017c2af83ef0182414291ec37b06fa0a7c0a08a1d055e28b28d0c7130da61f1a84ac413037a1adc91d840f035a0e9401a8039212a41148d089ad0832212a91dc37d06fe48e62aa805904112f665ec86450c8631ca5eccbcf0c7e2f6291bc519246b004c10452338aea4232918c067245f004c04d522d87ee40f2915c545075d48a625e908ca44f013c1e052258b82162a911c5eb0c2d48861bd837d243f042c2fb829ea43b15d42c8521b8ce21642907c37b06fe483a90cc37b06fe454a900c31f121547d60c58364969f0dec1bc836695d317b414c4aa195422ba259dc489166f06340374b33802e048a550d20116660abc15482b115422cec5a78b37031e0dec1bc91f500dd2cde9008b3305462cdc1be83790629485e0c6900aa42b1a2c30d52138bd6) (ReplayFast.packedGroup 6 0x3342338dc51c8208ac1ea81e507de1c4c3698e9b1c6e0fdc6e8c3eb1c8d34b6270815909d5348627084eb18ff056426540cd9ca2370c71f85dd0456417c1eb83d50e261c6c25b83ef0da61e3c3708e9b1c6a0f041fb848f1c8a113c066800700bd1c3e1f284671ca1161e1588dfe8793119c69c43c78a2e1454290851300360044007800d087e412c3878c7f078e34dc68f8d390bba0f2438987270da61e3c1618d290b0e34bc2b487110a8a34b41e082b11a4a374469090bd20920c7414f4dd18a2e00441949049053d161e1eb83d5096e0fbc2238e9b091e0f0469643c9845614840f243c78a2e145429085130b0e39446e185dd04560f2471a83c71a7b1c4c0f243c78a8a1b4c3888e9b078e0fbc1ea8e3e879308ac2ee83c1091e0ac46ff81e507921c4c71f878f1a7a0f5a1e4c22b0bba0794389878f088e0f2438885471ba20af414d82d31c2136f6194829c8b0f145c28a85210a260fac83885871b8a36fc7188dbb187a0f946de4e318bba0f946de83d707aa12dc1f78e9b0ede1b5c24884468b0f0fac11581e50e261b4c2c38e4707ca39041ea83f707de3a6c71b45878456079438a86d50e26177489f83e50b0e10fc71883c122ef412414d513f8bba08ac0f2871b0dc21c4c3c786d307ae0f5425b83ef089a111c003848f07821f1c02f80cb1bc541c628a852120e21c4c82f83eb1b7e36cc1f28dbd07ae0f541fb84b707de36ec57b854500861e443b583b2a0e31454289878f20e237146d985dd01ee2bdc22584b7091e0f5c1e08dbd1b7601d402186d0a0e31e3c28a90711c022bdc1f284b707ae3902838c5210456079438a86d507d617741588df920e237d42c3c5450e22161c2af5071987a0f946fb4d3d896e111a63fcca7191e32a463f85dd1a793aee14e831d065248c46494d3d8a2e148415882c3057a325c64d8c9905360a74169831d0652324464985470ad641c4918470f8a2e1454008800f001a03d48bb85dd0e1e0b1c6608c81058a32d469e87990e5e0acc658829d1cd30c741949231195934f622684b707ae0f9465d470f8a2e148469e870f058e177407a8e5305660fac28a8e8d1cd21e443b583e51d160f541fb83ef1d123a6e2a28043076539a622684b707ae0f947454e5385663a4a387c513058e1c3c1058233043e394c750923b1cc5394e2ee80f50a2e145428982c5227e0a7410f82331cd2394c39687970896113424784b707820f5c75d4e539ca60b4c8e64e6980860f9473483d707aa12dc1f7844d20a21f1a734ce9b05a63972387c5130a420b1c2ee80f50a2e145416282bf05360a7473487730f321f3c225844d091e12dc1e083d71d76151402183b30abe0f1438785871d8d3aee75f83e51d7539a618e82cb0e5e1b748568e5305a63a8474b9231065239a2729c31d1cc648c472c83291ca548c62b590c89a7b48c42ee8d3ca4770b4c10350d78cc61a4a856c547215934f616382c5057e0a6c14e8d4f1a8a350c16582d3065234ec69e8547043e01042b590d6a46f1b74387523185660b1c6a05177a2ee050464652218a8a1582909c42d077d45de8bb81411a3945de28b8521003600440a08cc3055e0b046798cff24220a74667831d0652084c8bb8cd4a4230aec14d82d319f1473e8e783aea3fb1f1c8e7d0510891470e169829aa1db16244dd504b8a2e144c008800d2096393c6e090ed091e0f042488e32a1db43b44da51778ad6079485490c8a1db10fc82482b1053637f2825c1411a360b1c65f4c798282343262ec46908ce393a628c08901160d0a623c639238530f628a851307ee0efc618c01307a91c8639d8720985700dc0928c25802e0282606d177173714d401781e4957308340f24ab1897a43a2537c02f239d296e55c8a6104ae2ac452d8257055e29ba1c5c1c907152ac66068b9b15620b1c5dd4c0d97360ac41578ae297d30dec1bc91fc95ef03dc57b4b9b86f60de40c8868f06d12bde2f2844c9573298412b8af717360abc55c4b2b8d162c6629b861e95ef298412b8af695fb15d42cc4af785820aa45584a9b8a6e484a530c25715ee2fa45308a9b05562bf2530c257160629845f48afd15ee0df41bc82ad16562c64606828f069212244ba4c0d96062bf41568b2b163212241bd8902963300dc2318465163204048254bf78d920e325f4c25715ee29841bd837917d247d454d4be986f60de41598b2b0d1e0d9a12bc25714c20dec1be91a7053217b45f4837b06f206441b24be996562a6c1628afc94771c7c0f74257851a095c29a853314752f4e009809c978300c49184bbf80222ece00b809a96c3004400b809c95a71a442cc4257952a095c56c920d058e31ca54ac37b06fa469a12bc37b06fa469c5d9922104ae2b4c232802f073a1d9c38e87a71551095e5d9802f0522151c910837b06fa0dfc1638297053203cc00b85db0a3a17b412b8a9516c2319c2368bbf0f4e2e4a5dfc7130f1e1c44226856b0ade12dc63c9233188d2ece146837b06fa469c51d8ba5858e2af25ccc5450086157c02f841f07652de62a285bf0abd2dce2e3855e96af15142af4b4f8bd61172592c48b02452c3e28e82568dbf008c1ce86df00bd2c262b7907121792a8628c859886270dec1be837f04a248dc127429185220c4c55085290a4e2c0a550cc0d0a6a2c7a189c29106262a8257dc5190b212bb629b86170a3a))) (q (q (ReplayFast.packedGroup 6 0x30a46088cd518820f6c62a84fd09ee0f8c6de8a90985313dc27e8c2918aa31c4548918924a649645268dbd81c210d2638cdbd18820f946389189a3aa14e456e91ff028229326dec4f909fa34441e8851523fe49645264c2998522a441ef83eb1b7930a627d86b109f213f484d8c4107ba31c48c4847924b2192c91e8c61149a0f149278c290922323c92dc4b313c549662439256a14b13ec27c847908b6438400a851b2149495e0a08adc9b7b36f4620523d89ee13ec35884f90c9648f4502ca0513f548f627b84fb09f212ac91e5255809e4292929c6ab09ee13e427084e303221a4a927c4fb09fa1cb2922c513154132b627b84f91959486e34584f709f2122427051d58a7241fa8d4c4f7035e06dc27c84e30e5e064a8b2c481192d453627d84f909fa0f4c1e88017225b1474230504b89ee13e42704ebb89f213f4045858107b1139634784e49cd317b414e4dbd95a631c2688c4f909fa0f4c1e8800f0a2a0ea233ad14d0ce92c8e1638b2299f302ac8b24c8f89f613e427b89f909fa277c84d8c8e99ab13e427e909b15a62a4465dc3ed18e117362e6838c8eaf196c8ea91a88b9b17343ab4c8f878a3102545d14d0ced29b631d84f709f612cc8e3470d9522149c3868a6d1516323c1ce87670e3a07945324cb984b607ba545c46308ca325c5454a6d94da2a42386ca5f0e1a2a641638a648e1b297c5488473197218ec0168527073a1d8436a8a6d0e1932e652f8cb914f242ec2f68a73055e299265cca5f05822992656c68b09c1325e27d84f9192d329e2f590e0993f064c2714c978202116a536ca65044a29b2649c691031e1392541ca8321fa299a647c02f14c92b4e27c84fd0f2f15d41e8472f89ee13e434884e08e5b013c1de470d8a4e13ec27e9209150643f48158a668db319b40b183428d4b141c1ce455d9a4637941f18de0880b0164896436988fe0e9a0f5c2312489002e0f580350076323c66a924b00160afc65982c5196a33fc07a8a1d1442177423180cd0022003c2ae8cbb07aa0f5c25b84c509aa130c269844d0f321cbc1b48e690b3233021b4c29706d20b5c16a838f0382101435d455d806a00ec64782c5196a033456983e5198107ae66a82c703d5092602381ee83d7335401a803b19fe335401a803b03d60af464c41eb807600d400586a519aa14cc2ee924b08c6033400d8011001a07ac0f287130e321c54393878f0f861b54225848f0922327c1e0851b0a7e09246528ca70c7e157430385b9243507ae10586d9247607aa36cc51b05360b4c0f5c1eb19211a9601a803b003603d43528713192a1e9c65246a5801e00ec01a800b01ea03dc64b8cd524960044393878f0586326c3528ca71d76146c36c83d707ca328236cc5dd08c600d401d800d096e111c24783c1249d1a9607a803b006a335400582c319361a440668598875b18fc2ae424985863aec64d41ed8c461a92005ccd5006a00ec00d80110ace147400580f701ea325c64781ed0e261c9c161829d19360c7419490c9192507b6299851d057a0a6c64c82d3192207940f5c20d1929002e9258cd519f214742b385dd08c600d401d801b002200340058c8f194214cc03a81ed0e2633fc16182bd053a0a6c64d8c99063a0ca41698c93192243240f28b090e5a07ac36c41ed8a32159c3c787110da2112c24783ad24a5002e9258cd505660b1c01a8d1119f214642b385dd003600446608cbb196215dc03a8cad19721e643cb872f001636f438681ed057e32ca0f6c51d0ace0a7414d831d05a609240f68caa9b7b149465f4cb988c600d40068cb90895344668882c50a3a00d400882c7195a32c46de8cb49a2301cc00d852b0a3a159c2ee8463006a004400682c71962344492c474d8e9a0c9a67cc00d0022006c01d803508c633e265cc48f092232e2688c5190ace1cb439587970db21eec225848f075a32e267cccf919ff33fc15882b3191d33fe64b82c7196133e62c085750a3a14642ee829d05360c7467c8c8f198232b407a82bf00e648c4659872d05a61e5c36c8cab0896011c2478cb9878232e267cc5810aea159c1638533057a329c6498c9924620b4c3958c910f76151c6524cd5806a00ec00d8011001a32a4661904b006a00ec65480f51986492c23192551a3a0b0467f8cf91a22004400787270f1e0abc6798cd507ae12dc22685db24ad335628e8581053a335418e9230a4ab00d467c8d11198600ec65480f52496118c0668011001e15d41eb84b724aa1c9c3c7844d15ee143c2ed8cf3058233fc9268cd524b3432418e829ca4ab00d4661803b1952006c008800d20971c4c92c4cf9806a0f9468e8075198600ec65480f5019a006c008800d055e0b0415d8cf319fe33e49268cd50ade346c294904b0e261c9c864831d053a0a5c2ed82d324aa333a92cd04b1a35495e14e831d065248c466a52558ade1c9c368871103da1ed2929c3c1193d494622580070769493e2488c9ea49b1a44908524b819a0e82920c63f096948462bb8598a27f15dc2ca50718c6a147a825c52903ca0abc15d820b042633cc67c8ccf05a6484428d82069c6b15d41ea4e318c0e16242ad4dff8c7e156a62ec51904092de62c083d68e1f148c5bc83c7a2c20792066c039006a00ec00d800f001a14ec29c839f078e11a406643c984623a02066cc5d019a119c65440cd8a2a148428983c90e1e) (ReplayFast.packedGroup 6 0x13f45e390fd16712d9e0498a5f149a151c2a28ac113f62d9c1588b3496cf293427d84fd21fa15141588ba6950713ec27e8a8295c308d487140938e1a024c568c0ff159700dc0c6811c9587147428b8598958313ec27e8c70955b096c3da4aa780fe094a52fd21b0e19024e3868071012528ae07f818b201527c6112822b14551aae01b86ab036e03fc620801900fe41941a1472f8906325a386c071149a297c54f8ad115c21cbc38647a785a60a62397c5290e5e2b0401789f10ece1c743d38aac93e30e742318cac8e5f14dc823470d95ce1c3427c807114be2b4457092331596293454f8529247a2d9c560802f0e5e145428b8aa7073a1d7c4f88710954f118c23590e115ad1cbe54f802f15ce1c342948aa7073a118c39782c315752a9e27c9233159614a491e875f0ec21c4436a856f15862a9a5b3c07114be2b445708b558a72411a569c529044a2dca561c529247a15dc62a8ac30b2927c62b78aa700fe095415882c313e22ad2568ca9f16ce2b4c573870d149a48f429487b90daa01c452f8b6b15a22d545268a9f0a5248f427b84fd087218fc2dc855a96d72d9c91e8ae70e1a1ee436a85bf1bfd2b4e0388a5f15a6145429d8ac116d60f845654b6b89f213f404083d896cf15a42b58acb1d762a9a5aad23d01c2286c0f58aac95a701c452f8ad3208e2b02569c4f909fa0f8484d8aca93e30ca455d470d89f613e42ee85df15ae427455a46e78d6a13dc27e85d308650eb631f860681271c348ea8a7e80e30eb4569807101262a7a372c4710739161623d8ca68127024c03883ad0dce0fb458344458b0a156a0d7d18d219d024e5948071875a29340d7844500e22b843728093229a3192372c4fb09fa151c2a291a88127024c29484f909fa27c42b383d0812701cc013852909f213f4372871303ca417c105821314a62d3401990f10182024c0b383d31647005c08e49f18e4e1c4486485e50bba0c745db8c4118f901c603889f115591fc602087f093e30eb403884f909fa0f4428a83ed20fe2dc2373c4871a2111161d68ebb00e22d520d7cad3075901c61d68ad3075a1ad427b84fd0ba601c457083eb08662b42038c6b50ba6293403884870d6a174c27b84fd086606ba20ed1c5115506be35a85d3011e06fc27b81af09fa03b480a8c5907da3012038d2690e2e1f4438d86e7004e14a427b84f909fa0f4c27184e107a201c40b386710ace024c06080d10872489462c43ad949a11149308529004e10744f8926916ce0eb46228b6b0d56412c3498c7716452dae27b84f924bd0eb6526852924d21c5436a82250b820f9460f9259075a312a5b3c71b0eca118c243839d18020f9460b49f1888a498420e8b7d07ca2e4220ec41d13e22e045b582c3172e0aa44f18b66970313dc27c8c9293e310740138a4d0a5249a438d876513e2425490d83e31876312c235839c883b47540138a4d0a521ac423184890c9610742dc8b81044a49a438d87150eca1b541ce8c9f075a30725c0cb7d07c62dc220ed1d5004e14a404781bf09ee06bc27e9265073a1d9c38e9269172e18fc93680e7083a10e45c0526d80660b0c1588b6b16ce063c935c0ff023949a601387a6a4cb009c2948b71193e3074112863f22c7458c0f249f1a12a475460586b12436192c60e846713e1498693092651651499e34884e6a4cb111493183e31625498e8ea8b06a4c30f94589525f831e138a92ed24f16194966272848907da31dc60052578a8e010410f81eea0bf14a482f52518a5207928d4cc2f21fa2d32272c18f09ee13e424484e4a14b15dc12a509588fa325a638c5470a8a2a9657590fd1619278e2f6848916551116565844524ae023c52686b1140a2b9c1f28ae12352192c31f847913c6124456b4a0589ee13e42428c7118ed11165658a4d158e28149288ac1088a2b8429c84fb09fa42541de444589fa13ec87e8aa5249e286c020821f003a429456b8075247a148c2b484450e26079454f44458da21114388525187c62b2a502c08f035e06dc9288193140a495e1f18ac0940b281439783e515c1281652684f709f61ac427c8a04a4a3293427b84fb0d6213e41f18ac109c628162428ae70c9618fc502523d89f613f42a38545154a43f4563518989ee13ec6dec9d50952271a60fc4fb09fa151c2a28b4321fa307a383c70707e53356287850b24a132ee293822b0ac1327e27d84fd0a8e1514647cb3f21fa2fea630c033046a30d6026806a93f713ec27e8b5321fa30d24f1c4fb09f213f44fd83c513c531561128aac988317b4608c0ff05392c8e1f18c1695230b4c7d44a4d991e30445268a9107c629345488c41191e30445698cba95bb13e427e909a949b323c6088c61164613dc27c84fd09122b740a08a4d213631041ed8dbd18a9323e6308b2309162b740a08a4d13ef14ec8ff49f193da13dc27d89f1095227da4f6c4f709f612cc4f64c77a3d613dc0d781b709f240b464f4c61964631846088c77205a2b7263bcb2318c2304429d8141074e2932638c68f09c131865918ca718c2119463843b3808e152c1d94c7189ee13ec614c9b5095226e2591c4f709f231dc6148c1119aa31041f18a9118e2138c0c68b2315b931c66388a4d24ae30a46088c71149a008c2318cd518820f8c5488c770a6213dc27c847d031a318427385dd0ce20e743b187c30c0e12ac2598c8e98e3)) (q (ReplayFast.packedGroup 6 0xddc0d24c1d896646e2602c0ab22d905460a89144958311ec54d4135826a2b02600c02120bd2f8e10f90ac86d314ec1b44bdb8396455a3aec6cf0eb92f5e24191fa979b069c0d980ec97930d9c5e3c36f02ae0d125e2c03922412e1e8e68221045e32fa5bec0730ad609125bbc47307392dae298839c96a740e40924b4d8c7246925a4c623059d2d1603f807b20652d0e280878107e92d063658589211e46ba59fc0170022038c0c3809a8bf31abc35485f921e52cd602b83bc88af0054099845687b315e41ec4b318a9a0efa575c6b70d5e13ec09b849f15bb014c0e04ac183f20b9a552c22d04664742536c9d7095e26fa533c1d9015e070252fc2851219291e52382af058e3e3a523ce47056237e251eca3d05620abc71b4a3d9bea0b1c7c54a27944e3e541638dfc944f0ac41578e4e94470a44108820d144d28268b3829c93ff13f405981c093e318ec8e349ef89de13cc4ff487d8222045443e49c78b02022c26b83d68fd716b428f47bd8d521c92397c6cf0fd51bc604484c507ad1b9e03f82548d7313e48cd46ab914e017441245e1829a156e0e58170837f07248ac4093858e0acc57c4045940a0114386872f14be06fc049870c874f124490340938a4e024c35584f709f629b41d38c610ab61f343b285e1005e0e742f1c4af094a270a2f0ca21163a11943f4455b8a4e28ac904855b147a17044f88af4874f1ac432886e70d6a13dc27d84fd0ba20e9c32289c713aa1bc42488c4e874f1ad42e884fb179a2f5c5e484910b7e2712022c6ab0bc201340df83a70126149c016839d0ec21b5427d84f9008a17ac230801114da01ac1059208827f01340334045837e0e9c0498527005a0e743b086d5008a12ac2488a23241101160df83a7012613dc27d89c30a4e00b41ce87610daa04fc3af86d314560ebc1da804509f613e4259855b0b3e106c36585010f561df435c83f28bc3161404981bf074e149c016839d0ec21b543af878f0da613dc27d8141148e124407a89c303a228ac27684b3028212a42ad8a4714120ebc225859f08361b2c2f085e30f7a46720dfc9ef037e28e60a08a38837f27bc0df8b0693df024c3868a5f0e5e302c2488489182e1ad427b84fb16e2174c2e089fd095e27ba529c5ed0c3128f6594822b14a5288e58e8225170d1aae04986ab167e299c51e81411445299e27d84f909fa01c43868a6722ca2b745a48b43092226a435cc3c513811aae0498a2b0d62149c5528ac100e21c3453386ab1692325c241864b0d724622355c49108ca0e743af86d30f1e33541da8711007e17742f28b530d562cd2560caa50a4e0e9c1ce87610daa024c51584f709f613f4536855b0b722b044d489c3083610cc5a24ac189ee1ac424890c5169216143254aa5805e2baa541c001073928f601a83a714792966308864a947b024c27d86b113f6192c35c89bd138e11e42488b4893f714ec24283a88d7318fc5a941bf8d7206fc16382c105760abc4fd8b5317ea2f6c5de804d046a0b4c91d851b16d527ee15782bb058227dc59f8be1178a2e8c11a85ed0d6a06fc02682d304020a641949032874f0e9c46dc8db08e611d460e48db88d20e9c2318ca708e6302a1d3c3a708c6145c870918111b50e9e23183a708c613ec27c88db2486116a46dc141148e11bc5028a5889171dc438d4093812613ec27e8aa48127122c4fd8b31158228f45158a8311b60ac4163809316f92a0e010852903d62d343e748db89f613f48d4448b96622b0451e8021178e1c3454188db09162d043f48767169b1c7482f4b3189f613f45bb90fd1661236e35a8bc7158228f41158a8314be174c27d84fd11b643f461785c11375236e35a85d304762d342e088da978f2b040a08a3c976f42a485e4b6782821c325a0c4fb09fa323a541c70d08c601c454184f709f22e0259cc53b20192b069278ac117c62d045b38b0d16720b043864b3985520ad45be8a9116712b065b38ac116e713943864ac1a49e2d04586804d1582146c35c81bf055e0aec5be8b3905a608d45b5c299065209ba5b3d24f161a27ec1638b411582146c38682b1057a2df459c82d320452b0692a8b0d15822df45db8b3924aa2d045b582bd056a2dca592c03100fe41a2560d25515822ce41518b0c9583495458682af168231843864a2b8a7e151c2a28b25147a49545a08ac10e1a28ac5be8b6718c22ce2515c53f0a8e15145928a3d24aa2b043868bb716723004515848913f52ede92a8bc69583151c2a28b25147a14fc5a08ac116d70abc15d8b7d176e2ce2592cb2504562b02592c5450a8e14fc5b585470a8a2c945be84fb09fa43f456082af05620aa45b9c70d13f613945f14b6785462b02592c1410a8a151c28380710e1a2d9c5418ac101fe00dc0108c0513f62c9438d81e4964b2dcc3b287e9164a327a602cac10042151c2a2807115061c345b985fb180a1fa464f848724a53016283914696fb13ec27e8b7c945715142a380710e1a2a0c56082a3056a2e9c5158be298030af45604bc796822ede11a804d24752e46308836e96d72dac5a04b81831a138a5b9c5450a8e118c5c889fb194e2e045b98465193d2e462a2854708ce11d45b990950e192e0623185450a8e329c5b9846900e247ac5414b7d974e43f459a4b7389f613f45a490fd18452dae27d84fd077528f627d84fd147a43f45114b3989f6) (q (ReplayFast.packedGroup 6 0x28293dc32f229117167698cc10b8a08c493c927b0b6a449a93dc23b03ce330476983470a2a148428985b703e607d45988ebf0086243447a83150a8a0bac31d85610f8a073c3698389076a1d543a28626a4f33b4c66082311145297e52f8820a4eb405421d927524ef17047655275a02a10ec76652738b6a47ea936c8a305062082179c92b121a09ec179926d11cd49c602186dea4cb499448d526f92560c1448651efa39247bc1c4526d83e623d2932c27b11dd498675085c11d3d497e45182811219466e36983b48147078428a85130146466a92cc32f010e4522929c32f04a9490e841923da312255a912cdad0196346a90dc8f305022272900c6b70d6a0a6c14c832b020607028fdc82123b309f447351d1831e01ba8e3c4b311d5471603f826a8e931d2441651b9a37209ec140889aa373228413b88e4a353151c2af51a58e4e1ed2438c6b70d6a062c81f467390e216d4339513ba27646760dc80e6a33703bc8c6c0b30b6d46262598950a1b3436402f516d84f6239a8b2c1df2121456648d8281115d22fe25988aa90e3468c416467387020d1c41688fd127222fc09584f506c60d7c43886731211455e6d280cb1a2922fe4ad88bf1059453649686011255451e4a191458c0225025d9c18b17660472893c8e704f62432887d10f04fa09ec40f510f91ca0a1440c50c58322027a755c285105d327e082846098a31abc32546738222031217ec2fd0ce64314755912718a22464883886f06b6256430a893f00de045c6e04c519d5614ec75a835712b2327c628835510de271c887486d822a21b2893d0c50a763ad428a912707da353289dc5150a261adc73280e713fe02c42db51278b863b2c847910f87c23b12878c0cb1041439e81e83e51d8943163548693215b24a42c4892c9fc322c47f0828121562472831d063103e0a044065065896620a2831c283050a228282fc95b096625527ffc58911613f864588283105d3356058826a8ce70bf4769439b8f621f5c2e442fd87363f842e083930a2a246417e853b05f63a5c74c86730472327c628826504a6022c03f8cd48ce70e4c48c82fb1d2e22b410c8e57192e314464f438384f223b217ec5c10726246435486af0d2619344ac895705fa0e0c3398ea285fb180417e8f9a9fc30e6c1c986af1d5a3a841c186510c8a246a485cfe106ae0d244854fe191fe0d4448e439b90ce0e6a735cd8507c2360a6ffc0b103b203ba6c3ccd51d620f946a34cd587da0f846a44c518d520d0c21381a710de0e541aa891890cf1704494481d87c6361a1cdc39b0a2a3f8429d8eb7103a219c11d8c8f1d9a31447638e6b00623352647c5c712512ab603f809c90cf145c28a85130d52323c169829b002a056c10482650685207629d8eb71d5a082c28a8c9f0b8e3b3440e8e63047637fc76388670c2a2ab4735c3e31a9d2ab65568b370ebe370c2398c2290cf3ab41f18d4f21c21b9c00b8e6b1cd2219c749481d8a763adc75685170a2a207473587a71d26219c30a82ab1b862cdc6a783e31d8e0fe41ea83d1001e005c26b811c90cf0c7c900835706b623fc8838866993f327c4834fe187363ab429e8ed71fc208ec8c084871ffd4036432827b10d13f8676b8ead0a2e14547f08c8f05a6408c7ffc2c51b853f8675682ad058a3a4c6088dc29ccb069c0d980e69cb33f9c7ff83e31b5d335628b85150d521ad4400807f04a6028404e826702ae038c66a4dff8a2a144c1fc90d30b6e3f841ea4cd58682216c16a8cb782060a6a400c343084e057c050439b87361704456821904621454289880119aa14ec6ff83e707ba0fac72d8cb71d6241946a34dff8a76145464f8907201a37fa64fc34f0692327c4374dff9cb6397c1f08c511cb9335635486b50d26256463286731cca330c63bcc77191d200628a85131cb232d489a85b5100214ec75283ed07c235147e88ea690031abc757864b0c7e255a1cdc8010736171c66a48019d5a1aa4400439b9d9a3ab428a86a920c61a4c30a853b114e3adc1cd8dff1cc6417c44f90ad18a23b1c1f18d4f00fe431466090e181c200c404e4c518d520fe462883d4a18b010403f825304b216d492b88a5207a1c8c76386e1078a017c45480c1217b135c04f50ad9cc639ac1a1825b036609ac44d505f869e0d2482f4dff9d5a145c28a86a9192e39ac6ff8c59113e0c7c7495063a0c63ab2854c1d90325423e1fc8fd0a0cb44d42da8fd0a0c722c41ab835b20bf22848838860a0af18fc2b2504b809e0efa66acead0d5222b4400c2190462398c4008cd50c1e1a4a806c5170a2a1aa464b8dff991e0d0c169810705352ab628a87270e3e2ab4735807f04a609642da879520ae011c75f4d1187fa415a64bc5150a26325a66ac5150a2633040269135247609946478e931cd60c7c48385591211200628a85131982013489a923b04ca323c7498e6b18ca200418f828111fd32b60ec80e6994f09fc48c4c6592b2241c632834d193f441c48c4c9784ca0814649c01304a5323e354833f06820994043825298ef0b4c622481d84ca0942400c395220e319414181df100220741a9882e98e309dc4944c6590de47644ac4c598a2e144c169923b002a0a7a62ac6a90bad1c3e013870e83d7148c0f54c4f8d9a449a625c1d3227531168f990e6987711c45b54c2f804e0792611c527221d307e1bd9062834b) (ReplayFast.packedGroup 6 0x1f543a286271226166c0bf81c08d370b240ca822107ea1a6c3d6891912a209cc0eb86cf11da16d449b84ad895a0d1c37f44ad8d521a4c30a860f127e12b44ab47ad811e0a048dc89170b6a1b2c487841b0f620d1c95285e190d2072c28087ad0dfa05cc2f0891509a6045c48847b18d521a4c30a860f122212b48ac469b85920654106822107ea1a6c48c895112b209cc0eb86cf11da16d449b86f5068e0e243ac87b3254a1d6e437841517b51bd613988ed0b6a24dc36781d712b21bd443783590dff0e243ac87b3082a140237ac27311da16d449b80b10d9e075c35a81d9012a025c0a988fb082a14043d787b70e8a1d6c313875d129231942cd885a8d37083411282210502245c48e819710d216748dc85b5121e106c36581fd97b61ec43eb81fc87571aa435a8c76832f46e42da890f08361b2c058859d0d5e076404a809702a6486c2c485c90faa1f6c3a287b30f06189c2808913032e166c1d5419587ea06548b2925f1159191e8209148832b023c1fa82c90a2a144c8cb838103be0e549548861154e22ac0ca88b106be1b9c32380c10a42144c12c8cd5050e424c39c927d0e2a006c0f24195870222b406085150a42144c0ca81e50e2e1cec14382590c8f1dc42db419583be0e541a382eb00561bd4457864702e705cc0ca81748c8f180435f86ff0e061f943f990d10cfa1a6c32346f58056008435f82eb061622740e2812b028e1bd437e87d3254d2a9e1fa808f232e0b2445692a910c2077c1ca83470d96072c553835f113e156e0a5855b0dfa1eb42108500954f023c43081df072a0d1c1c088ad0182145c28a85210a260db445892ad0b6e2a9c05992af115e18045a052af9162072c3658395068e1aa41859201068a04440a4815902e6418c45487030b861fcc8d652ad839609642da8287114a1ce420d871520c64aae01581e4a553077c0c88394a32f0bac456808f07ea22848dc86cd0b6a22949548347254a0dbc43081c907121d643d98703255622ac26c9196a557106c28052a9915a228436691b905d6023c1fa82c90d524a9443081c906aa0e243ac87530e061f4c9538fe10d2618548cbd197114d4a9e2c4867d058e05d2952c0b103b2025404b8153062149b60f08413208907f62c485c882a71adc35a813110b607048a4815303fa00621fad26d12510eae1d583f4a547136c950c4b1127d4a7e1578cf0a53b34d42e08d3687570eac24f50938d521ad435790430ff9418e5ed909302e9191e2e0864690332064456882b04ea23b2653d063115a329c41550b3877e02e41354a07a51e01642da8b309407281c2548a029d8342cc760497b93360bc44bd529b82b6188280fc19106dd085611782151cc13eb680f8fad0b823eaa8c6c5150a26445c760d18d01d936ee7608dbb05663a2294cc08101393b1e3ff82e89d6f00d40334d4f9d6e353c1f18ec6a4f702c41c78c3524f54a5e4e284a913a54a5625489c4a527058c1a25291807249f246fc4b311bd4a3e02c8204a51b32ac10c8cbea38b02d48e2528b99fe330a8f7c6c9039e47ba92cc1b324b209aa0acc16302b20db2942c32b053949fe942927e92db25ac259896c85fb16d417e5289885a028a942c5c70b86393293fce450b82390a93ac1e1086549863578650a45f003c009806a9d9b003491742c992520b2476650e785f62282766cecd2106459493992749d9b498475fc2fb121936f65a689f19b7a12cc4f84e9384fa419240ccecd04ee0a0c40c4bb389b201ba438c03717651dc621685048e43162443945c58966249a17ecb310776004c05c8aeb22920cbc13542c985fa171450b887104160c3c16482350e4217047308d111d7a1454289892b0966249c39f882101c210b46a685b721ce335239fc54b008e09f40f784ab0e471c8c3b890728e43285c17e85c510e20b246888235061e082c1c08ed31d7e398c2a280470a2a144c49584b3124e49e4060842d0b6e09640f78721050d0b261878a170a261abc11d92810592170465f892b0962050425589211b82248c23e84988593285c11d81e7061e0c241c782eb068e145c47a892b23921d0c39f92792276036c9008e93051e24041af835d125a21ac3008111059149e68fd85b5086d21c617e85c524f221c293dc06b0d6e1ad4009903124f6335293cd2790b82285c28b926d1146037407082771a9a239c2da927f12560fb475a853b1daa1804301892d12421364219527f871e1adc35486b50616311447a920119aa3a44147890106ba0cbc4359031022201ac0198dc0a4f33b4c35486b51146156410c892b1cc60c2c622487185fa171450b926d071e44ec06d92790b8232fc28988a304ee085c4738e610b6a21c4495927f0a7600e476a84330746180426c892c90e30e3c35b86b50616081c006805510e207046e0817d24ef04444354ecd901a09f444d4a17942e170c93b4a179da6171c76645c585fa297c2e2925f046a285c7698e610b863b2c07092851a994a1e26d836ea50b170c7658d111d7a152c023820b0d5e243413d81ef0e461dc483984ab12560fb4325853b1d69285e17e85c524be08d429085c10b8e398c7668d111d7e011c2a3820b121a09ec3ca87230e3e1dc43e28a1720e517162e2925f0476243413d88e703e649fc29d92838d5e192c18a527fa4fe14f2940c3fd00b20efa93fc5890d1e24b293ec07d02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec0d581df121a09ec3d988e68f6b354c1248d8a8f6716d41a945fd922e028e13d88ea80bf07bc0a982c901d6028c02f89270836247c2da80b311ce03bc13d85fc8f63152c1db47ad82c6056c22f47598592054c02f81ee8e57191c493405f8a2a144c02f825904f616dc94486f48e5303d422546f5921a1b8649391df0c8f12cc49545fd83be243202fc23b0182082c32388e70a2a423c289928103ce148413285fd0b82017c6688d0d0f6a1c9c38981e5003600bc0158d05194a121c1d1405f80420794389871b0e4e1b8402f80431e0e1ed47f445fd8a2a423c29087590dea342c68c8d0f0ade15143da87290e4e1cac36a87130f7607940178d070a7615842fe8d1c8eb300840f287130e361c9c370805f00863c243da8fea8c8f0304473823b0416145429085b503ea099459886470eb11a6e34d81e48eb3400468a8fef0e7f0084600804320d91c863e2871f049119ce12d8ef6883f04e417341ef8592054c390892914be082c28a8521083e413c33985c103de30bc38987270e3e1cfc21b85b507f20f941298f0b16fa096c7798235210610f239fc5c10b86413c28a873f0b6a094c7868b7d04b63bd41f6804d1d6e3f6239fc5150a2616dc82582591fda2df4786826504923bd20f7c5c10b86145c6d181ef07f2367439f853b006a36b40338015009a08e4184829b056235ca39fc3e11b2507be6888d990416145429085130d6e1ad42db843b04b242d484181e3046a355492c80470a9640c40f780670e3e006c69e467394be107c28987591b56082c41091fb01a216d4800904b08763fc485a908303c60bac11a8309061e19cc39f8ef88eb31d6493487130e3e171c20f904f041620848fd827d0b6a1ec401a8067007e01343ca87ac8f63171c21b851522711d662e387b0883f297c1c0820b0a4208ec20f85c30b821d6438987170e4e1cec3d991fb04b209941438b7d019633423d9d2791b45107e3d99273083d1ece93c915710411ec693c8da48f5b10dc77b477194761c4a3adc01500cd1d660f28c2f00423222390c6cb0bc11bfe74991c68deb334c1328ccc8db3472447a46cb813e0644883441f923e107c410469ba34a1c4a323c5c11a263c3401081e50e261c9c3da8fd11fe9189e81480d48493152c12445e194be24a22adc1a92089054e16483f502a60dac49488a304ee156c2da88e68ab7228c106822503be4634219851503be44ec1ca91650a2616dc93d918d006a00cc00680dd0bc20c2c29e868f0c36136c1b6862719aa0ca42ad46278a2648ec3138d351c560fb4726462782220abc3908f928bc30e5428b86a90d6a3114900855b9b9e0abc77444ad917e22ba1d5c10725090e6e39c871503c90dae92f892886c707241ac87d886a7039c93a80ea837f184c3254197820a117a0cad1b9115905c60a691952359054e1fa82c90a2a144c0ca8225041a088c0a981710ee216dc95481df072a459428a8513032e0d7c3738352832f4aa40ef839522ca144c1b6819706c6003401b836b247606fa1b5ccd519220ca41578cc686c7028493e807f212633520b8c92902a60fd40ef8395068e0b240ca8223044a023c13b817106c60d7c1b5886511d6238c36581cb0ab50dae28a81df072a0d7c373836322ca144c1a9c19719aa424c62c927d006e06fa0feccff19520abc67941bfa53e32920b8c19504ee054c1648223041a08941fa859d255205c443288f111d61afc2c491af08420e6a0b8c1df072a45942898171032f077c1ca91650062028493e807f212644420b8c5150b6a3f4428986a909d6139c0ac84cb212611f423d8c91058e333a0a9c2c9032a08841fa817102a607848e680e12089054e164819504420fd40a9891912a209cc0eb86cf11da16d449b84ad123209cc47685b5126e083411089590dea0d1c3ae87590f6606443ad4153841a0894110808f050246e448b85b50d96243c20d81bf068e065c2f080b10a261adc35a81d9012a025c0be83610382054c3234197923a065c1b741bf850246e42da890f08361b2c1068225044216743d8891d032e07f4434417185920654111820d07ea145435486b50d360d4c48c827311da16d449b8171254a21bc1b78fd10d1e133c26c894d127e2cdc1e281171c82373465082b1188a0b4c6fb417186a6246434d82c9032a089435481710d26185426e893f166e21bc08b83551c3d05c61fa8353032a246413988ed01621a6c0f082c9041a088404786b70d521ad44ac836b10de07241ac87d90eaa1d643a28703037e05c4483819b02920d040e0828d05aa0b3447d436b86a6065448c827311da0fd4058869b03c21adc35a8095012e136c0bf893f0382166c252894886a71a6c1648195044608341fa8515050246e42da890f24da0d4c952886906d63f4426784d9122a244459b83c5022e32840708e3886d721a41a391b90b6a243c0f08513123a0dac2c49129122a058c8498ef701c233321a9c195050246e42da890f0d360b2411285150d520d4c7f086931fa2185426784dd12222cdc48a8869022e0f1471e435387ea0b240ca82250d360a0493681e104460834110862710d20a048dc85b5121e145437f835311fe0eac070908f0b1233346878c97078a1b6448a43ab8a2a028c1d58ef48dff446c070858923ad189e35f91b90b6a243c05886b70d6a167404a809702a6486c2c484170b92) (ReplayFast.packedGroup 6 0x325e62c805f1242129464b8922903b3f0440e8fb8994339242328e2c992f16cc2da86af21962e1c2f5864a99230d6c4344c8d83c6477262cca6d18b2301460ec4db09b216d460e44a3924624ac2518920983b24b4486886b06b2307262cca6d0b6a42d41a38c0509b6136460ec4cd05fb247c17e886a980b24ac5edc4b1124129b64938a6d0b5e16cc2da805f0d5e12bc28f892117ab114c5c3c49d093204dc1df4b4386922402584c92714db12a44914127861246640f98126947b0034009893582fe0282484c03100d50fd68248310859316ac49482c924bd0bf6496912912490b261fa916500be1abc17e90cb12320c5c495890905912466305864a9213412422990ca85fb0fd40ef839500be16bc2d986af12420bf428f84b11256192c25285eb0932248a482c8ab095e229a477c68f0c350fd62d583f48e931d244ab48bf970e08b48e647af905a09e447747ab91ce09e4410475da3d2245a370c0bf038107b60eb83550eb907463019146837f12bc4cc405f80be07b40e8858f0bb210c420981bf0b5216ac47386e112191e0624f88bf09311b860e78927123e1b3c257892109a6140437089248eff020c12946e18f0230120e8c1d1125906fe0f6805f23d206fa2a4c9db0c0626fa0dfc05f0d5e06fc2a481bf00be1eac2c785d8837f1abc37081bf0dc207b402f8413192242ac2d487ab06be134c3238935120a252c0a8877f18091eae0e8905e8e8b132c0d884a08dc31abc3708bd50deb30744dc84b113a91b860e88a6c8db719dc382816e8c4b003400981d9014115262ec82d18a6e192a166c6050cf9074602f81ed23d2017c16685d90a6e1abc325805f03da24642d481d112aa1b842a441d1859a017c2d481d112aa0b442ec85ab0a261d5c89a8c5883a3017c2d581ed22ca24642d485210b3a25540e842cd83da0b3420989270d961bd22a4c91b0d96254a168c8ab0d962282166c05f0b560b34168432391d609cc48b42d19212228a166c05f03da104c48c85a90b5614842ce81d122c907a6112820d19950746175892711ce247c49588a309de1b040e8837701560c2c2808b4311ea1ebc3d5812b03d21d14398877d0db60b44166826107e60c8c2a48625161125564938415123d2426486827311cd1d5e3ab89089233017c0f691e90b892426765820d1de91f9e89a87e68eaf089410c8e5e8dd308c410b82231cc107b641081ed00be16ac13c88e683db07b448646cb8d9e073c845907c8c470ca412841ed83da2082192c62309e21d5a180c09110d507b6648805f17b616a40f6841301a603442ec85371232108c192805f082617642c785390a6e16a43658300864b106449c430188260c04192850514790c966468d971b0208d46ab83db04b6368481e8d5883db32441bb805f17b607343749107204a42c40ed8347212247741758309064a24ac0ed909105d642c481285a90b3a23f40f6895491fb12c426d892083db1af449a890511f213d432c828f025607b2192c4b31212256c47e8659051e1b0409585010f5e1eac3a2874b059a096c19246e997b60734648805f0b52247c43581110dd202444939083216a0c3c1a3892b096205d449086fb099a1df4602892498ef1abc64b46e982222d042598ca118ee0734053805f0b5224e40488cc701aa1ba43be8c05129e134c60e4cc7827a051402f858f09de1aa460e86150d260d1c1af80c512113286357895b192f0c3c3284c9180be16ac4734c778c1e24625a0c1cd022202445a04c6582720ba262cc5cf0fad2f6e02f88a3104216ac13a88e697ab183c3254b4186b6418a44ac111022a2252553d05b2169297e0fe80cb1a3e34e41588d2490db0444436475786ea1d5a513c30b0c991efe51387bf14be3b52523ca471d9e36fc1598e8c83fb07f494542fd940e0bf252fc2b3058e3a4251ec60112a928ee451827711cd2466357830f0c9920a6414827d11d5243e65f82b119e123fe187872a91f74a844ec489d89ba165a02fc89d00be14dc35785970c9623b649584b109b2248245fc13308bd227602f85370d5e192c39547d78fae08c41128cbc8fcb04ac5a447d79d96088c68947d58d9e1d76845875c8f7f289c6e047bb947a36ea39cc23b03e61ce23dac74505a11ce618a82408e6f44cc49246f9a21e20ac1c1c383123106560ca91b9123209cc47646d9a24e24a22b6d1c523b60282190d0d916ad0bce81c813a850f0cd40e041ef885a446a02fc05f1251054e08381c080bf017c0f7815305e60a1c13d88e7046a33540e782eb00b61abc190830d11ea04ac32586130c1e2484496811520fa1be40a343218b6a144c82583810d5e24ac18a8321059312ac491428782a607bc37a81ef121a077c179815300be08d403180c104160b2428a85210a261adc35a8286864308d4623813905d2042c3ff824b0c410a1e19080e101ba344421685b704b20a1c39b87390e3e1c540f2802f0056009c3da929d230240e426d811c8643077c82242f38d5e19440f7916502a6017c10582c90b3a08e40f382f3121a24ac7d681cf06e209ec36680e111ce1eec13281f30b8223d436c8bd51afe3c0c31187410e8a49a43a887bf0e260e242b683210e4e43223ddc5150a423ec46be8c2f0e261c9c5be83e51e023e9c132918a8f6f10b482247b3a07a1d667ce8d7f1af20f846bd405f925207bc02f84130eb2)) (q (ReplayFast.packedGroup 6 0xd5c3618a8b20f93ba62be83d09dc315cc2c94ec782722d348248e931d8d3b7e353864a9db3405c79a4cf98d4e1a0432547db99f245ac39ac7830e6901160228a4c8d7f00d461a45c984463a9a190c0430b82148c118832089770f142cf86bf0b12195c2e487db0e9e1e0c25d88b5833a0fca0e8c27703a1172e45a85ca96ef3d0c6b483e31ea5007e00f8b768dd3173c3744caf831a32ba401c1cd1005115e31884569877008c61d4ea78a5e30ba20fc639083d3a4e2aa928e9cc315e4847437386c20dca383c4f50e0d363e0188d8e841f3b841078e7c940f153c5034d9f87fa2cc26cac2131db1363e26e80a09b1b3cac79083ed1ab9340e6c78d0307ce0fac1ee8d8c9a97190c3228f689a9303842ec4d19802200540354d179d2611c42398dee9a1315e41e84d039a060f7c1f48fd49a0736541ed8d9e92e31d5c4b84cf7809e2cc23f7c7ef1c5211cc2328e4a999b14e48ff4ccb809a340a664c46f1b2133066a583db1a9126966648d4492e339e47ad82131dbd25be139896e81d3078421680e892c302c407348c58a9e080a45ac96104e60a044b841e983d226922e5c8b511890e362e5838c860b228418288ae9957474c674822b1cfd234e4698ef91da6084468c48d391a633041098ccc91a708ac65547dd9196234c20d88d48b971f742e54cc99d4a0f8c75346e98a7231620f4c6e903d24a32659c5311da9278625489e09957398c10f8ed284673814709846b1c19089e2998f6a8437086c1138cbf195608746594227844e08a41078cca844f332467b421b9a1208cc10d82271cc134266848e57043e3a7a684c22b04223bb2681c54f040933261098cc89947328c23b846d1f5d328e7d2846f1f3d32766818c9d194611ac6544d039a0611dc2368d169a0734242378d029d273d1c23a8de0995f00dc23e9112934b3a4c67389a5195d3a4e74990891ca93a4e11582111dc133166738229195d30960088c24934b08ac1098cc492c3269413b8960916b237413d88b4894f235c46984a7119d26be20a89ae95d70eec5988e391d2613045754a6d84ca29b2749cb311c72005422f4d8b8bee362a72fc3dd07ce3cfa729c90d1c9b21ac1a58900931705340a5898a88b7041422d4e398d5e15345c38d109b9b40444e9438d8d9a0e322e5c6cd0b951ede87a87b721b536ee085848c9693038488d47e5818e139a193c57907f20f420cdcb4903360c9a3a6c1d50122447217bc04703e10316088812b05ee0a3c0a580c50fca1a7c3a687428e0b0d6c3824175822205d26d2c24105b208ea6d0c2c11c8d200e0e781c51005344e7018f6d055e3a5a313c6b70d6a344c885820883db1b3c0f645018c4e14026cccbbf20d5362e085845e8f63011c3d8495d8062019a1c1c383050a09f44ae47458d521abc3a24d818d162bb26bfc5370b21054e35b86b50206054a6bdc0dd223535e60af929a9ae70784059842d01d935667c782a91d9d355e7548f7905623f22501ca03096612ac4fe4d539f8e17047e24d2585a608ea4c2c3e31c5921fe7298dc2881702cc205487b90f626141a7887e9a3b15140f54d15804241ba689c0550cb534462a683ba9a1706a48ce4cff8a2633fa682c65b04751ebe0d487ae8393127c4f840a39332028c4e9417586aa07248bc81749337266c210899899ff14542db487b86aa0d2443d465b8d6e1aa435a865a99e315e41ea4cd1816610ca03ec07d00f60702663c10706560a5a63bc053077d24d603e893494db15ec129495f8162065248cc0870381196e86f82088bfb069c8c142c9835217f20e8c41b12bd017e32d81d10b4e169402f86af0592246428f42c983a2334467882c90cb629b463b87aa94db331c53681d119e347a44934cc799a207442d385a90b4a017c35784a9198e248a668c4af124129b61648a6d11cd2f6e2a6928094db208413a88a2839307241aa83888f571eac48648fd8d16166232dc92b0e5623f432d47c18a3614742db465b8e5629b45ed81d123d20744164805f0f56169c2d486af21e612ac5ea891283a30744494415189ea054432d87c0927724bc1e2893a983b24444748279104929b63958bdb09b22f6c39590b5068e074453685a70b52017c35784ab12462f548794a6d90de25640e28111099a2534382c14d0cae05bc38290d0947706a424e47b782be094a3d7c1b901dd17f60dc80ec864b1ebc48d40c5869e031217ec1a70729074616491270592074453691df1475074653685b90592074428d851d0b6e07bc16482fd0bfa0b2466882fd925629b40ef82c903a2146c2dc851d0b6e1edc2e241d18592449c495872b11fa1cac0e884d900be16e4536872b03a231640ef839506be1b141a38c1d0b3a1874436806f19e2133c30188f712060c9449d41d18e5629b40ef8395068e017c30c81d1208a133421682fc83a3017c2dc8cd310da01bc0e88cf19ca217047274cd38ae2164a60eccd3183a136c6784cd18966499260ec05f0b72334c6788c590592307426c900d24ca0dbc30c8cd10c020d6c2c48fce99e30b2460e9265096617f2669c2c9183a49942588c968f831e943e04c1d94da0b2460e8a3a99a3247413d88f090cb09ec4324ccf804241b46004c9791d209ec4884c598ae2165260ec30922c929b616491fa8fd716c43f542c9859216ac49442c9859229b462c8c97191a3072663cbd50a3d) (ReplayFast.packedGroup 6 0x3fc41f58b8e823f026429c8c6f023e0fac547411f9642217c08f818d058e2b6a08fc09900722c8429c8c6f0a2a217c27a84f109e613bc5c585c30dca026c06084290f0e1e3c1638adb07ba30fc243922918be177422780f3023d1b9604083dd187d026628a885f09ea13bc04c8fed182a0fac1ee8a7d17fe48a46048fe90f221e243728ae508513fb66078b051fda29f45b78ff189ea13bc2e3926901a2091a7f6cb05181e148427a84ef1fda2f7c34890c50b2e03042dc84290f1a1f345b7822520ad3fb61618b04941b49a45b746e581823fb404f460389163bd204cc3e90c063fc442f852114c61b942359029201a006c011802d0f221dac77a83db0a2a13b45068a1f153a2c2c588804f031a02047e8801901f60262372c60314c6145458d922907b62c42301cff110be14f41f483db0a4200bc81485150c06165c3729089013e0634163906ea113148401790290a2e2a2454284bd20c62e161638a5c8dcb16e4290802f09ea13bc06084290f121d84372460387b600bc29084f509de1a4484480c1170a171c11284290f121e343b087cd073a180c2b24b8596f6422c290802f205214549148b84a113148401790290a2e42245428c39013e2d8426b84df08bd422628a908921170b0c53b5089a17a4232837cac924522b52836c14115b53fc67f8885ea0c711f48744ab188fa2ac2814c46b2051403e850839c9fe311c429083e907b63fc48079029873a4284806500f8a2a2a3c61f922918bd403627884f30bba111a7f8c02f16413fbe06f89fe813300c484684030102131404c81c09fdb06340c88abf058a2f7a7f4c5dd09e213cc7f44feb810200627f4c467088d3f1e03f801895cb170c5b7485f90be2b9427884f31f8e306c01683e907ce0f6c54b8c7b189215d49148c6901ea11b422486d70ec60e7429a8b2c9f8f217c5728fc71fc3050452b4fd58f1e1e6a7e3d1ff006a31d427785150a7231ec1f583dd0b7e2a5c6248081211a460426a84cd013635244e94fc18f3e1dba03dc07b01021c9277ac4f509e648aa6f9c463074536e627884f301ea11225bcc10100312ae6027806a94bf010c1d8485f90be306c4bec4871de91e2e3c587c890bf0fa41ed8a971892053e01b814e848f10a43c58716829f063489040778e4e01dc123814f0da1216629a8ab890ab1c4c60048538ee61f5638e8c008e6b02ac39a41d783ae1f52413c6090c1e1faa405c37d0c5e1aea3fac08b16f11a6e02c87f48be7403c104416fa106209c34d85f3061e297c2a4816e8d2f36e416382b11be5152626d854882df297c2d590830be60c3c18491090bae10ac7d384310826160c413869b216a0d1c04f816f0a921334405897d111626c44ed89cf06ea04ac0e3809101520f140a681710d2e1c1a405c601111a26cc4e88091078a18fc6ce416f9f62202c42f8853038a04443028855099a216432b83c5029a1ea489b816e9f6318044284a5fa21222ee34890b48be7442485a86910be51fd62aa83be8be7420c413869b0be60c2c8a645f3a21216ac2eb924508563e9c84190b50862209c0f184f706f217cc7d8812104da49640529211214a3e9429c835d06521aec04f908303c613dc1bc8a5f230a07a418b810f216a0d1c31691d1099a22ec4678863102623441ba812b09e602440b981c50fe9297e03681e900da218c409811114be15727d8c207208602e40e09033065e42927d7c635093d3e9619891b09b7336e41598e869f3b16ac0908f9d04d93bf612a857f0d753b468b382989d932d3425145498a9218148a245f3802602d410381208bdf17cc2f786ba904f0de427b85ab0bd242d484191090d1a14dc85d86490d76208e2b985988d371a6c85a85ab04b216e41c091090bae10ac2188fa7218a3b244118dad044a14a44138d97005e0e6a413c53923aa47fc804839a9047096434d91090b56175c2158431216a3e9c76490c50b720e047d28ffd1da23f94898853923fe13349128827078a208a768c3811f4a009c29a8efd0736346c105806c9d9342d48628ec91aa23b441f190371d713e9e71a903d016a40ca768c00f1c6a3b247688fa71f5b11e48984ed19da23e9c8ea800b028237127d3c3e31d713e9693482250e2e1cec1444f9d816a095277ec02104460e6e1cd82888d371a6c8844aa1899a0f4a34dd0b5210616ac12c84f706f2175c21584311f4a09b48198051036606e405a8e351f4e1a6c3468efd0bd218646468aa1040d17a62f485e70d753bf60f184f706160b6c30c85e90ff91a6e7d38f691eae3bf47ce8e810a5247fc5aa907f19d64024115869a9f4b16ac2eb8431085642d481e8fa51f4f14dc29c8f571f3b3d1c1f18f9c9f4b493485a4f9da18a35b27c9c66306893de608c811b21f53db605590a29e1b18ac314851e9e17440431486090c993b1e31c8ec69e1318b43254d95885635062d485d69a3f023c0c948c79a3e0acc6a048b78c12192a459c62d093d203e2898517170e1e0422f8015077d087640788b7102e09e4463420f9b2a083c114821d1ca920462a886ba901f2044142827b101d2046459827d1021344620282710b6a3442783c01921f601341384eed841a088477647358b4645ac39a825e8ddf1bbc06b4f038bd61162780c82512220a1449f4ef7921a0d5c4964c778a3631da57dc51315f536567948d951cdd3bd601d83a29517))) (q (q (ReplayFast.packedGroup 6 0x18b421286bb0b4a2242203d04503ba14142fd84cf099a185c4cb89dd133e2794204888e87230e442038c148b8700c47f544a189de13d408f89ac8807147430f4401810a0f521c8c3eb07ce29f213cc1df0721047e000841304f2170c08f85eb0bce10043e887bd09391006000811f0bd6170c27684130e0610044e7411f8002128429b867904f2047c27789b909121354201873d82222222250c4130b8619e427687eb136a2ae4332851f079a1c940de84a10d7519e613c87d08ba311444dc45c38d4209e62e180c109e2104c8228505225e06ac2e884cd04f11746209912f0a0a170c08f84f1110626dc4c984cf137e109433c45c389e2104c2e184cd223621222e1c11f0826446c422411f8962047a0b3c1630f1643ac0b3440380022b7c1f583e714ba0e2e8f58abe86b7058c0b3c66d0681047e1c5840313de13c427784f313f200040b38897023e135c500411f89e6100c277838b000227bc0b38897023e0d1c1ab91071345047e33884f3080613bc1c5800113de04540b3889708c6047c30f835b0b52334c4fe85890ba1047e00084f309de104c29b811f13fa170c2e8cadf031e2fba2e1c5c30b7e2e2a1adc4ed0bd2282c0c78a0e82cf13cc27785d113460de4089816708c617ec34f819f03321a64037873d06b6280239ec4f309de13c44fc84ed0cc2209c40586bb12fe19241768ab68ba3044c0b384f309de13c44fc84630d3e13b40cf81990d3217445008661104e01bc17d8a0b156e192435d417585f605d22e8c5fb06b70d6c39e44038716100c20984d1000217ec34f819f03321a642798505099e265444289c908130d6439e440392d20e2e20184f109de272c4fa838a880f0fa45494403871606f42768001080e17a42098403094210242e88ab889431a9c24989d0880706f40dc84ed08261aec25083b908061bdc33244a18942131c2044407871606e43578407093d205640a842511b91cf68c990b68717000427884ef08260e2c39e86af10be17ac24e81a9208a272a42fc6af08c61e0420086f70fd51cf61c5800109da104c392840f0e060ee400084630fe61cf42c184f108261f4488d85d513991fce29d83a08e7b00040d18463182a11cc2328adf21d2318a0d1c53703450e2e00084ed08260e2c392840f079a0ee42e8851f0e0717a42f585e7037612722e8c463000213bc209853b0a6e1744381873d181e16fc4e984bd132e23ea39ec0010a7614dc1f38703982a119425e8c628717104c1c58703097a1bda381c00108260e2c2f587ea8def000429b853b08ab30e462183db18290e2e35789cf093a10043de40018dee28342099045035a06ac0d4838b0e7a000427689b50e061abc3f5845509391c0e33286bb0e4a18c44ef46798d3e067c34c835923da1c0c3f986790b0617544dd46f7941a0e2c26684f5134e217c1c58a0d099e13d437b8f090e7930e61ee83e717fd2e1637b89a6936b146c1dc8ab88f0f43b44df473d89ea13cc4d48a0d0716133427989b5141a104c82281ab07161334267800110be0e845c287250b5a16a42c8873d0f0e2ffa5c7c4cd13b92e162388467097a3022591c00f1645283627a84ef141a26b25bdc4550c622e1a506c38b000213b42098a0d0d4211543f58ab909260ee4332851f079a1c940de86ba95731fac204840f079a06e47d7851e941b13cc2778a0d13851ef60d881b90f7a132a506c38b0826273c50686af0d5210048f2849c941b104c4e783b9071600043328413139e283424b84ed03761aea51dc1411425283620989cf07720e2c000849d0d4e18c44e8872513bf0f3428f49d18366100c26549cf893612640dc86af081d265e822862d147525a627884f313810e2e4e787d113ea104c28284f1223644bc13cc4d9139a13d4278819f0d3226ac4cb89d1110e21242d4835901221c941c587f504f242bc4b449cf89e213cc4e08f0909e226dc25889ce939b277c4e649f5882645d24efc42510911f4627884ef13951f268ff80ea8f4306e4250478d8366132a3c5c16322851e1e1ee8c148e7b11ac1f483db08ee2a145648caf18711bde4d885ff1365199633286690a3d1bce2d487248dcb02cc20746a380760ea2350c4f309de270a302c1eb16dd0a2614484b48b170b1c5824429941a2c121c4ca5d059f0b1c53142899faa4032130cad5048f0b1c58d41a38aea147a03cc4f509e201e42b783ca834318c483841478a32165204cd269171d000604c853908261764000411f89ea13cc27785d513bd000642f85210a2a026408f86e5170a14e400085bf07ba2dec8468147099a452a0a3c4ef13a500062df84130bb210a412382250d461a840cc81a103461a6431f85650f8a1f343e787c90e3e1e8438e873d0fa21e2416381e500020af416182b10c0a051c2c586f30dee142c2b587310e821d54167838903e2098414444298b7e00e427a84ef0c7e1e2c50f878708520f740608b1101024234914809b09aa2c6c268846713e91e1e3c3878d0da61f3477a85651616082c55c478b89ea13bc069823108521e2c2b2424789ea13bc069824718012e1637285390a422c9c5c785c7044a18fc5c285650f3e1f2a5c2c78908ce11d46318ae5995e2b7a3c4c4f309de4902372c5390dca2c9c1f58a628dcb1b943c483a300762e123c4c4630f121e3c806847915111e2623184f309de1e6c92046e58a72) (ReplayFast.packedGroup 6 0x35f25dccd4307d23a725d2cb8f1cae086474f4b9f80be175a5c7c2251dd92dee5a280a096f33a7c31f8ea296db1abc2eb4b03a14a09440418270957b18b43284ab99ebe11c47a04aaf816209c2470d24b0745214e316849c8977105c25d47418e82192a3dcc5770dcd1d06413860f214d1b462048f088d7b017c2e9463d9146017441046078c7231922decf1f055e37ba2ddc8e11d71144625e8d8a82bb0c0441040c388f62ae2005c00b07da3c540ae8ee7018614449348e868a23030c10c85c10a8e148c923415d8186148c1f283ed00163e041f58f831e2a17047438f1524d208940ae44c383820394036444587ae032462e415d819a3dfc096c545248d007600e874081f315f426183d6819b0fdc34d40c98fea42bc1e940c387da002c7c24085810a0fec1e9407789a201ba039c4c31dd1002e4be800b1bfa144400583e500e603344be8523090a11e470081511bf501ce1f2800b02ba14444be8db300e611146fd40738a22010c00e800b15662abc21f84bd0fea36cc6ea80730ad61cfc42a88530da203240618077241604b407c8708888b214c38141518922151431f84670bba054400383b50ede1b4c3b587c30f8a1ee422286068a23002c1f583e502ba144407a897d1bf114464be8df482bb25f46fb40f5987a0fdc1d2800d001e48fc1df400b87ca0fac005800f01ea043c1d2853b157a1eec61e8a4681eb057407a41518bba151429584910c7e112c3c8878f0daa1f7c71840f582a214ac58184790016118c1f28e8f1d1603d42ee84910116112c73386d70ad614442a28e9082bb0b1c0a8cb0308f21214005846307ca3e345dc8f91011603d424881411dfe33cc8ff8f950a42151474a815d0d7a3a9c5ab85610e2616f42dd863d0e4e1b4c3c79231075e054422446bd844a3c7a0aec54507d60f943e287cf0e4e1b4c38e8b7d20e60ebc934873480170504581815d0a2a11e424291ff19de002c1d2415d9606057435e91ff028211e467746bd960612140ae83a50282002a0aecb0308c60fac1f2853b073e057400c803f0d7a3e347c78f9516f20f5c1ea8c3d1f2212dc1f78f8b01ea12448fe46bd87ca1af41638b6d1d1d1af629d810f07d60f9421f82c71d163a341eb83d5187a12dc1f786bc82bb2c0c29d851308c60f9423c815d157b3a2c1638f8c82bb0054079810f07ae0f5425b815d07de04cc1e086bd058e3e447ca8f8b0a8a12448e746bd9d223a2474786bd0a8a124455e879096f32e0c7c64b6d97063a2a5acc01107452c0e0a083e501992af63b583ae957317ac53dc4bd08bd03361d0918107461454676800f019a2e0c6774a5585620b0c1638df0943b287415782c11ef9287671182a91c0112e60f982708883110434e84b884f70bc413d838c88071454201473f84561cfa507c48511dd28362a3919094170dec1bc91f493f312f45eb49f589f645ba4f7d167053d164628b859093cb14dc2ca49df970612324eec1390c72414c17481f3063527460198b78842f0a4450e821715e51d36211874c939f1a6c5a649cd85663a024dfc04d04dd246634386ba8dbf149c36f43518a26146c30f419b86a2066a0cbc0bd0bde065a127c24f010624624dac30b134718bc3284233994608ca4bfc97f1b5e365c1f38da6932f3d1c6b683e91ebd264e4c98eb31d85264e1ef83e91d6125fe4bf83e907da40124bfcfe707d63f724b4c96907d20fb480049699fc60fac7ec48fb8d5e332c17348e98aea0f5a179c2f30381238634b8f89055e38ba46ec5271965223e23284711b511fb68e089568fa32d34749841e8d5b0c34328446fa2e6064a1a6d0f30ba50a3e1be837f051e23821a4c34918260dec1a690d3241e2ff41f28a7a869b0d245b6837b06fa0dfc5ac87d111c623841a691a70d590d361a68bdd06fa0dfc470837b11c62af423786ad851e2e7a237c37b06fa0dfc1bc921f241a301c60c836706ca11bc26f88e8869b0dfc1bd88e306f223943568347069a0c7c4788b9f241a1a4a1a4cb6d06f60dfc1bc87ed24321f44472834911c5217e68f82568fdb2f745818be918322e941bd837d234e29523e8c29104b62d623decd4912b91e2e81c87718066048a3a5cca108e611a47ef474181960c82381c49124151bde03f90e08d7b36cc74a8e8f089b03d423785dd089919e633c8e0108d637ea33cc47708da3e4232cc5392439179e21a816f086d05760ae810c89db14a41158c0122c24882177c77103c9066e177828f0cb21af4300819b0fda19da0cdc7410e96066a250ce93017a1a6a22ac62d09311026309860b0a3d101e1bf85b30d75047e87985d68003047c0008391890a1fca08fc11f09ea13c44d58407000214dc28a811f0dee3f441c8440788261284268811f00021a7c27a819f03321a6427984550a36101c44084130942133c282811f000217ec34f84f5033e066434c84ed08a2269c4d98409132113b620984a1099e141408f80010bf61a7c27a819f03321a64279899f13ca10245c744558826128426884cf0a0a047c000869f09ea067c0cc869909e61154276899f111e13344f289dd0bf61022276c11f16f5115625084cf0cca147c266841309e61a640cc819f09ea1a7c000811f0942101c82281ad0a0a17ec2768617097a179c22a85710d7618b44ee899f081227922f3c4a103ba07840d6811f09ea13b4279888f100a)) (q (ReplayFast.packedGroup 6 0xac473c4d5b9a7e356c1588d6c9dfb3cb473782b11e213be62c4838c9de71a3c1b74ef188a2126a776cdef1bb60ac46d84c2998a2175a2f1c5e318512b7602b8adc9dcf022c2c082529da73abc1598e849d8702ec00c41ed884207b2759d14f01cd1eb634785eb0f5a436a758ce93206a1a6a6a8c499169a18c414d433b867605923a7c59f0e9d2046357864c8e4711f486e410180760404240812285ef1c8c17b4565a4161b4c3e284b12411158e2b285070ac515362a68810918f231c6a849cd939a39b20dbc1b5036d2ede0188bb69a9f00cc6a74445868e111242cc02f10b12f563148bd4944718c45ea42179446085a46ec53511b922de31488b6959f01fc7d2400180022b3a5bfc00116fd300e0008c02948300045204c538002314a5d5c00117552c560008b14950f00045434c578002315a61bc001186d31360008c4c98b7000462d4aeb8a9a2baa062c34f018905d60e78174999f08ac6674bd58a362f525a0c4231681189e2a786268f6b0bc48f747558f6a1d526b8cf87001635c2392c0b30e493ab63168a5897cf00045f345cd9f260d9219ec1cf0606173217ec2fd06791a5634a846508d2381234ace0d08e63e7a33ec62f062119ee33e86950cf53a462da8cf09d1f0634040913c9d1712148814e898b9e17a2743c5470a52084c2b04e678a6a149c73e45018c56155a034c03500d10b4680e8f3c84e70b442cc41cb8396108c0488500843b09cc10e46cd9aca3cfc1f68f548b9b1b342e64e599cb243bc7eb83e51b2d22d60dc84108f0716a42e944b9816212e23a7c7830e9e105c1e288b52255398e26d809a9c633f542254d91816610426c3c3e31f8519de4478d9108ce365a32bc6570d8619da0dbc1b70d75353e24481229943055c19e4bb7832241a25c7c4f309e2113a598cbb703c91ab631786ac94ab41741ce42f78a960bda107c215041d287652a8a1c942f0b6c1034a0783b647724eec35f05fa436a3bac0bd0ee9130e185839289430c2c31782e503520e5a191c5130a360d32063c04f249e0c8c1bf80c70d2e12844ee86bb0afe130c8428f9d077e307c289911893bb1544650904b204e4212261c697094215fc26147419b0e353a13fc82104fe2432261c69709421d041bf924f0985128645c84a12065130e2509027027248bc12a8c550676130a3f2ce1f055e3dea3a0c405210a1cb2263ce211d5a0b1c7e740c7818e228a222c44505862872222c4451b8a0ab46d9444585560b1474a4287a10a2cc413840c786460dfc927804f171e1a6c2aa9027194201b44848d731cc6031c3a0923d249e0c8c1bf869b0aaa409c6508741080a04e424e806d245e42bc50384a1088a0dfc1438e3113b90a1e14387fe888b013c0358035121201b40728a17044a25a2063cb8f080a409c09c8ca1093a1a6c036804f121234649178323140e12841bf924f0fca1c9422280c7098d1f9634d8d73080a04e4650924f01ca1f94202813910b61a6c857837f1df9398e7318596898f1aec26389189cc70c8c5c790271942281c1bf924f1cbb1a1435d47e58fca13aa72dc5371be1395e0ef83969c6336ac8554b8f86460dfc927804f210a2cc413881b3035602c487f8031006a1f844b18437171d0c8e191806c971f0fa44b849198bde117a0acc159066642e2191c32309fe2e3c48c84ac9beb0c5c8b24919809e01ac01a89091d261f844b1891907da306248ccb8f1d26085402f8919063532862a88639244d2466027890906f224642a88ca1244d24660ef924f123238c46fa8513209602cc076842f0b2d38c69278df69beb166448cc91921550c8e027806b006a24247498df512c60c8c1df85130a36249c7188c7111cd0c8e74987e1016635cc72b80ed03be0c8a72bc3f707c620ca6fac04f121237d46b988aa9beb22ac02783bf0aa2146c289872d171e017c68c8e93249e38c46fa8379216a420c35d83170c0e0cb414e4e318862047a636cc6d07da2a326fccbef1a052e3e5c788a299ef15fc1294ba58aa218b49134b8f9d2637e467b8832842b2e3c10a8ba499ef33dc02783f7077e14646fdd22f07a937e67498cf701c21f846aa83e312c5355602791be9a771a1c92247e19a7608343f04d3b9aaa089469d4cf7a49e013c67b819506f2077c4848395179a0b244ff83c30e5a0efc598864b10a6144c28d86bb0d0611ec30f4cf78bae1a5e2d48cf68b771a5c2dd4df78ae215cc35d4df59bea0652370c07d0dc1303629a8c0c9beb329c02f8aae9be3432c28f8577206537562ba89df0a6e068c3068598850f0b741434daf8ae215dc8924d7da10a33c46be4a118a2a28426d5cfa50d75369e08590489afb40f41364d538266214a6a4c5eb08bd350e304860f0a3d30360178c0c9a3f07840764cef99de38542388e2299df11cc23a8fba99db421481e4cb3a02e354a651c62d194318e418b4c6588e611c47284c5d8afe0d021e1c5510c5a0f0a61cc25b0ad61e54002824492d325a46d589691872368a609c3e7182530e64b483e71b251dc608087709833306410c82251cc53066769820d1df1304e1ee8fd2980f13ac27384bd09192ff624491d0960715dc581496392c6396c10c8eb492c708941068ef0906720cc112820d1de520ce76282191cb91f8610c8d4c84e71f84419827504e62102419c83304fe258a5f7c0b3015a0f525eecfab07d2) (q (ReplayFast.packedGroup 6 0x3aee581826c9d5f15dc28f4e89802e04ea72fc69106dd0cbe19783648127024c4cc49738d0e14b2176c2ed12e5125e02b84969b5718848f0808c8c8736ac32286431f99397635b85d29af335e41a1465d8cba16626fbcf0d0c9936ae7cd863f1f31366e5178a2b0b31353e81e8d02998b20442e94a178aa6285a64fc0151e0d31f60c3817f038131ae8578438988b13fc25a4c1f8f8a3a1a60bc13b038123f629b88fc981714dc5d1859897f73e6c1638e0297eb03fc5944ba38b1e28e433f8ba2961b30ec31f8b0d0ec12cbe5978fc88d633c3435847f98c7e11c43fc8c3a97d7413c8704be1858e36225e3c1df01d92ab60188aac857f0afc7574bbd98aa0d0a5dbd2610bad2ebe3868208813b01f404e4ba38e1a147a5cec6510ca614dc78649cd8a6e16622dec5bd1399201e08a8111100d19ce3398f5c972f0aec15f8e80837b06b40de80ec970f040c09d45bd858e16f20b2c32b02c92e0629785331ca12dce2cd849a96e33f0425a4b678f3e12d25a9c62d170d2cbe1638e1a965327b414d4b1d8cc2059258bc2c1058637ba589c15f02b60062586c6d50ac5125e24b917e88ff11fc3f94b07942a453a580cd611e820f7c79f4af98bb21f265aa85390f912bd66cd8e5f1eaa0f6c7a24af1978e0cfa573c1d910b5287650e8ed31b6d1e361e686690f1a104256ec24b02be45548194ad194a6088c1128d1a9597124c25f84c10a5a01146cf4ac787ee43f255dc05500a2070255ac10b0bee470a552c47b1e052a7e292902a95330cd40e04a7f844a228a539c489242d299e24e81330245299601985b494430de416d82d91442289e04381c083b718bc513415783b6055c1ae819294a73a047b4822b19d529360e091730b6901160228adc8a9b01142a64a39808a3a22519c0451da11b8602286e0945f01146fb4919808a2462515c0451cb928860228daa85e70114179424f808a093a4f7c04513dd101e02284068f1701143c5445b808a116a504c045141101f6022807c8bdf01142f745e9808a17a22f9c0450be5202e022880a943701145a94a15808a299a502c045183d27b6022916690b7011442d49d7808a421a082c0450209236e02291868ffb01148b447cd808a40c2396c0450ff9197e022865e8e1b011486f46bb808a3112358c045214d16d6022903e8b0b011481c452d808a1aea0e0c045038113f61758aa5117e331227dc0450bde327a27cc04502ee40fa272c04515ba0efa146c35903ad05462928150812712a44ca407184220792022c0450d62192c589404580e21614347828d09ca28140498a4d008a28ac58e8b0708da00b4293839d0ebe1d8436986d51d762c344eb92550a2613ea049c09315f2139627e84f900e21a3c2728093090a14ec30f85ed16ce28ba27ec4f9051a13f451c44f9808a293410984f90b0a13f42968a7f181616d4289853724aa305c5fd8ea709163aea2dac4fd012614b45d184f914fe01c45268045042614a4515868f14a618ec2b087cf0e3a49a45b8452d80e2293402282130a5228ac34784e50b0a024c50784850a76493c31d861f0ac217b43e28baf158e1b4c75d44fd873201145268213051a236c60644f98f9a01c2146cb7300e3024c2da89ed051a13e4160870d00e212246a780ff00de063453944f98b6a0114526828d042613e45f58f8708d228146068be089f7294c31d8c6a851b16d44f6804509f22c7452684fb090a2c1c293828d005a11a41ce875f0da63aec92e44fb8b6a27b40498af90bda0a3427c80451656281458e846909f613f43968b1d161a2ca45838ebb0a5a00b452a49ed8b6a024c4f68a33144228bc1608a1b091203fc90b8071142927b62da89ed051a043c5b349ed94ca29342da8045043e28ac29489ed0ac21f563ea87ce94cb16d42448b668b6b16d45978a6517e929e62328c0c94cb0b040498bbd15ce01c45688a988b6b16d40498b9d16020b1c55d80ff00e22b2c53c45b581260b0c1628af9153e03fc0388acb14c913e621f8585212a2ad227bc01704a9024e04982ad05560aa4597828d89ee13e4386807109122e0453240938b6a0abc087828d012616140228b1d08d23e0c92e89d7828228823e6c68f09ee13e40c884e68b6b0a344eb85b50e191e161118c0c8d6b00343c245b58b6a0ac40c787cd09ca1ad23e6c4f709f2499a35acb970d62192c52686b509ee13ec63e85d30b82280a2dac071212a2c7453285e509ca1ac43258037165e29342da818f0d6a13dc27d8af50f9a288408e8017176e2c5c2eb85c714051f361188a2b0c7e15843e287cd0e221d945788c3b24c62ca24ebcf8713ae2c027c3cabb091213dc27c8071170229e27c1c4911d7641449034f8185fe439a56bc0330239275e56b8bf505522ef24e4c9c913ad2e9e28c9134958f2b1c1578ba698d731ac2b04ebb892241ca589c4f709f627c256bc2b105862e7255ac4f909f6024c84e8ab515ad2bc62b4856b16263aec57849c989522722635c21904262bd255acc6b058e2c72049c09315ce2a7c1588ab48127024c5de82af165d3dfe28e85170b292f4e0068bd290ff1b4c38145b58a4a14a459741978b6a13f41bf81968b0f21fc16385869efb003c80346258fce189410241758d8602440ba4f7b9d262d3278cc4a924b535466a8813309351fe63b187610f861b543fc4f158c0e0c52788cf191ebe) (ReplayFast.packedGroup 6 0x3d041f68f5c926b0fac1f48f44917b33d41118e9c9157004c102488d97723a62445cf2507be357243cc60713e121de82489f090e7041c0e047e7971a0fb453547d99e420fa46ae46c3866606da33ac7e71115115e14b84570531169636186750fb10c8e19185d30b4a41ba3f3c879111a066c43b470d8e1a321c1f08c8a8e1b0fb41f18d0e8da3041448c411f823e3dea32fc58f22023fdc4fa41cb8396197c36882388cbf397432f41cb8bae072c2ec411fa3d2047a32fd1e30646331432f8d428da3079c148858f0b1a2e8c6fb411f885e047a0e5c5a71e15047e7bd81cb0b56047c2e98daf17391b2e879852c8397072c7bd4431a48a080a0e5c11f039641c2139c0e501ba07020e5c1cb04e610c40f38291023e491436581f90c5e421c80046cb8412013412041cb823e072c2ec4431823e08e4139c6d1023e459413988a111621c3421886cb11551c362eb805f05f63c9a368c4130bb2104c08f81cb96da175c32685a51399047e08f8f7a8377079c148908a82d7072c296411f823e06ec0f3829102d6478c2e983230cbe41ba0b5c16b023e06ec0f382910b9e163c2c690bc885f429c7568b0883773dec0b584310da205ac218811f085e1a6c92281ba8c4f075c493416b82d6047c0ef87e7046a3f5c88a85fd0c4e175a0b5c11f03ce0a4417590c9046a03ac2fe87af18aa44542eb870d160e017c2d48209061a239c486891f1256073c7b686c902d51f9e0ef811f222a079c14887e718aa1c3242ec4d71295075e4868ef703ad16f608785bc8da30c8c2e985a50da10fc64398c9112390d5e3168b08859b08ec451411f823e08ec864411f87e2077c0f080e5023e175c18a85a912aa22f208fcf7b0bb20c2c18682cd116e047a166c2730bae017c45085d90b0622c4139907d0ea61f4c3618357039e217416688a9114e47a48c7841c87e30fc47bd415382a60a5a1f8c3f1086224d42d285a70da3429c3688b08926b0fc4218842f0ba624d42c7858d214e3c3452c49358ba6491482581bba14e2c24459862d0da206ec51748bd924e243425486cb124624b475690a687e33dec2ec90f72192018c6a091df0bae017c45e91b5146a24345aa89351cbe2ef45a183f0917b18ec076805f0b4a09cc2dc8af917de22f45bb8b010ac645845cd50c984e6228a85ecf0d200a19fc29650bb865a0a6284bc08907a537d6006893515752f5655d820495cf025404b801884e709cc7bd434d86ca0be626f84dd214d09ce1a6862f06fa09cc32f82f90ba6169c83742f9869a09cc31782f90b9e202c33f864a8ebb025c8b942f9841609cc2eb911505f22be402f85a9199648bc4b88e3512aa363c82b4273869a395c85e8413086209cc35e875c84e709cc1a6482386de2b9c1b3475da12e2432312cb4d161109ce317837d04e50be62eb85a900be169c1a691151cae082c07581e903ce189448690a305f10d361a6875d041637d23aec34d2176246c259875c869b42ec8f490bd085e429c584890d17aa42ac8b28f090c2643cc411834ca17b17645b685d70c9616942d385371a86166285dd1e90e5647a41058381062242de55e8b08a14f24842578926a1470d54435509d916e184452c86a70c5644043495097a12e1cbc493487386ae0d544395097860624327bdd1e90e550e1e36483868b9b17341b742f9921a239c48f82f9039e3db484b8384860f0c1c181891a9a8f079c1018cc185221c325f4cf7b0c0d0fc67978f3507b63cca098c3f11e6502360d8808d0261264e00b8089182d0cfe87587ee82b70d0c0ad8b29067d230e1be81310032070408382e8917b264c6608d46904714dc5f488228cfb19f432542f191860bc445e482390463b4260bc7cd182d09ce517827289fb13f48e646178bd2185a2abc6350aad33064c98cc0a1330dec0e050958b0a04142464fb387ba3672312cdff0c4939ae7d98e6aa12731442e9508f802608027d9c3e51f653ba63368ee8939f273c303508b83f618ca844cddf058e3cf2319c58d0b1e3fdc31948238d0e208a843ca2f181541ce316813aa0e3478c328506f9a86314272fc1911cbd047e2c7811ea0d3079c14882091a762eba82bcb0107d20f6c6b25051a3c232b281fc4930919089e2978226a073050c0a28c94a063021c92946e786520a6428e86e6a05736f418a5029892614b280bc7bb0b7649c40fe5007945e16526d3cda720a54016786864a8b2728bc2c95001a20a193431782089fe3025484c466d8cda4a4a51cc5371472187a512c53714493fb603e80a0868b056c0e0810306893fae2f491229d13004c74446318a9a0f0431891009fd317cc11d4fe3861248e411d470582221c127efc5ef08b93f5e18482409fab2aec1004fcf8e1a17ca7e6ca3f05353f06344852c86270c4c0d58fc09f87038c06d81c09f831dfc28c85f28c6718cc29642e58d4e0cb41724fab80a2081a64fc013193d0ace7518e83056636d2510c38f14413b4e3e6806a9d433a847698e109f3f30948354f9b8e1a081a6a8d07b1aa1327e0068c9e839727d4838419d833a072a7ccc51d04a93e1e19883669f0716ac1bf858f0d613dc66a188109b5311b423b8da89e7f041422e4d379a5634e42358d32930b261471f4d2f9a5634dc1f08d2e8c6f15341df46338c6e18cc28f4f038b6616bc2048c508afb15f42964ed3855e3dc2768c6490a59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1406032806d0a0215e60de87b3154114065c682fe88c3438c35d85130a3633e430f44238c26182c32486690afa1fac2048ed10a0247c4205c0f90ee90f3645991bd03721044181c57d07ad0876160821c85ff157462a82c71d810b2626c859119150a0687c8d8c843b0abc789420f93be123428e83cd08c106f64b786cc811739c46068f2e80cb1c14205820f006a019410e81bd002e022c6fb8c9e837b0a041078035043a2f340de8f5085031c14205820f00ca08742bc8d5507aa017c372421d841e1c140328c911efa00d472e4065843a01947ae820f1aaa3d6c7a48035081627ec7af81511eb211e45de83a8843b33341074215904e3142107c0650e0a083c10e821500da445c6a58df91a9e146489a89690eae22b444d85c10ce5087649a821580da083c5e380ad1a963732107c20f018e1c140ca806d06fe02c41648d1f0fc622cc78b420f9f020194793893506360c4431781d18e0a2782032c40b0e0a1fec1818035041e01940e89083222e2f1c6a58bef174e205a0e8c70508161fec1818035041e01944af870508161fec1818d55006a083c03281d1236e1b942e586af19961084328821511bd0746382840b0ff60c0c6aa8035041e01940de903d0fba266c0e88215050202c489289bf0d5e2d343288a0280cb3df4032804d042a35f421190830439083e18180350ff61c1410781bd179a19643ec8f811a960bfc3ee4659806a357473783eb1e5647547458af91bb9083e18180351aaa1fec20587051efa0194026820f0846420c7c0870f0cb2133c47447d983c23b4a181c7fb0e0a01b43ec83032106257a181c88d0fb2031c03682c90ff61c141818d4b236e1b942e588fb084225ea181c88d0e0a2054181488d8fb21fec382888d13ea171c11288d48fb301b43fd840b126a15d45f78bc71f021f6240bc20f0fb91f8e06387e3009a3c1a2bcc5790b02205a6e6ce35081520562058705102a445c5e380ad17de38d428c893512d244d42e38e9d1159205620587051efa38d449a89690b8e20ac20c89368ff7102c382806d037a2f341648dcd06361fec6aa91ff0a2a14ec40a8dfa9b9b14140ef89ff135f40444d78dcc8ff71c14205922f00da0c6c88d8f6d1ef646dc37281950af216c462887fb12693dee382831b062218bc06389e112693db681e8cf11c6a44940e889349eab18446bf4f359d1a187a78ccc51165216f2746c7c10bd115f62bc857c9a9702cc5e34c9f80be205e8928194902b3144372441b86fa106a380c4bd0e01108e40a84230842205a5cbcb971b620af46f74c61858e39d24e6c2c51d01222e02f8c9f03291cb615682c31d190f1e29483c6883731846a582e8882b100c6bf4407880e410c396440b8816446c036440b80da0b2420d8f191aaa22cc7aa840b222e26d48f8888a88173d54036841b037a102c382805f032a327c8928aaf1ea642fc2bf8edf062207fc6a1440b9e6a3d5403682c908363c646aa88b308161c140ca80b101da208c0ec841d07e232cc4e6841512a1222e445841c9eab3cd44b84f5390163e6a7a8c1df1da53cd66668f189e4b22dc86590bc9e3329ac063806d0592106c45987051e2e445c6384f17883a024c14092969a9700cc6a5926a9e1f42247384f0b9cee3c5c1588f569d63031c3f1488b8eae20cc1ef87e08837106c0638eb10fc712b46de83170429106e785806d14d63554205870508362d3418b888b22ca1f8a785c6bf14d536ee07f8dba9d6301b416481bd009a3ac4783c1c91b7a1a9c7cd4eed8afe15ec7684dafa3f23b426b3c68b144935961be862f145d16f62de8eec93cf331432549e18ca2192c188837d198925c64f089e712e235aa4f3c3eb07ba35924f0cd671ea20f947ae497187be3d52253c5191b5e44d220ac41513c1106e2538a0312e23c1c20d84170ab2279a783cd6907be3d4a76ec8b316112a866de8b4d1ae62a8425147b387ee48fc825430580be065418287b320653b0669f8e7307c639da6fccdf9178d19ce3398f0e9d3b30644b183ed0fc12c3e1ad87f492df25bc8b88d6a93bb0d6c4ee902509cd25be1f08b0e8cd333c41ea83d30cd23b420e8c5cb0fba266c0e8841512dd3a6607c852c961f0f946b0429f866a2c3c14f4e5fa15e434c3ba495f92be347a387cf2b1aba3c9c7948f230e1e39ba72ec05f1e0e2062181c99b06061f726fec7f506b649226fbd1e1178d25d691e828320c90bd66288aae85e30bc418182f512e9352e0ec88da998333047a1441b88363c62638c8e718e2228a687cd4b1e5218fc7964cf5a19609c2662c537200d330676e82131ce5051e289814684df47cc02691f1016209ba2c8c51d0b21324600890e4991712342668460867f118c19f47e58fca0b041548dfc990f37ac73e82af1e3531567a38f5707c635b21cdc529044a0e6a5eec649145e102256ecf251aba0f8c790427b839e09ea189c58d1f05098e13183128f5b11ec3d645f58bea42ea3c6c5ad0f1902d605a8adc977b12f423c851507ae005c28b845e9773079c6604b8d8aea277a13dc5a104f5074614081d09687047c7604353823e0d4a580cddd1cde2be61638f2c9117222c7934a6ba0ae2c047a883e31acd27d65ee8fa0860f0b041618e12860b0c1c1824705823e01b20e2c1c50e0904c679881311e69273679a8ea9044a3f1249ac9351ad6447c6b34935926a) (ReplayFast.packedGroup 6 0x3902468c48d20f60652396c72d1ab11406280829a919f0cfc0ca44158a9a147a205c415081523266288b290329105620a8ecf058a36fa461c3e307da3fea370c183013905fe0c3817f0dc122361018bb90cc6079c148820304023f545dc8013002a2c722bfc88d0bb113de2bf833709ee27ba265c665099522b669b8da91992365a446c7830869222e67d80cb1b0521ce7fb8692906700541e040838106289a413c3bb077a146461843c387861942176c2fb05d9205e1fd81c0811b06e40464815970e2a6211bc2370ff5116646b84ab119d08b62f78458844308841168cbc8ff713f445147e5894a248a3f1c4d9114d1f867ff88ac8fbb021484b83d300260bca3ecc8c90ffa434a3e8d03921811ece08f90c48d9b233425888d68d87236489488d08d772ee45ea42e78d360b9a339c06b0535125e24b84108cdf0f046888c928c4f047c21a42e7883e0eec59a855105cd189623884731c25184e55d8ae68c171d8c27dc63f16cd06960a481a488c3412481384990936154c82041378fa208047498203026e3eba153c2a71cd9114e5fd8e96888b01ac14e44238826189a195c5e906550bde24882f68837057c461441585863682205cb2f1d510cae3378ed0860b0b5419581c082bf005c0af81c0832b111450e418988e6119470e4181831206040e0406580da01941bf8379023e0654032837d06f20c1487c8b68860b47e4032c065121201b406f8a3d0f990b264089124841f144c8864103981a3782063c9cd1b6101ae081887280cb01ac1bc80c700ca01b49178d1901ca236c1648ad683ff1614091416585b22932035c165018e00cc107806a818f01940ff806d245e00d461a8ccd02ca031c21691ff0a2a0c1219dcaaf18e10c161ea88a3106630641f287e0818f07fc18291bf009605940638edc860b07fc01a8c351d620592107c705111507fe036820f03fe059438283050676420c20d8e570ce6118474e88a2879b1294467433b860a01b4032820f1a3248bc21681ff01ba0594063870500be0654557903306763e8c18890e3028e108a19dd03d032a017c5a684a3082a202c3a090bf1f4a0b4c53f87e4860b083c18290b521060de4036806503fe039406e8165018e1c1419d83171dbe192c35d86290c5a3cfc3f7905b1d3a229a19dce571d910c160ff826f04f3194c602426f8cfa0c6a107d0a703ff07fc107830500da13340328d19245e039426c84db01ba0594063870504f2184c305847b08aa09bc0ca837921060e5460b864900be1b0c1b6426f86fe09bc67a8c1706761aea13cc653091a314478491f909f507fe036830500ca18bc72b80dd02ca1c14328864b032a182c309837d19ea432c0ff87572065083e036820f22ca059438281950e0a0594036820f22ca102c1e68d191f4609e4211d0f90d9a219c75042798e0a0c14036840b0c26182c03280dd04f233d2205c305041e194a1e6c165018e1892107c305081601b472b837900ca03740b280c70e0a48bc68c8433079a083c309860b08461fac208420f98a2083c20843cd8c5a115478483cd08a6184c3f5440b9a3248bc0b280c706222d341be8705060a019403680dd00be102c0ca47579dda1022205c43308161044768820e860b1d5c032870500da03740b2872b085a420c26c859706091d5e18b8165018e2d34863470f914624ac2ac89288d9b383c74f82af1edd196625689750e9115e6697898507ca0fb4712441586fe14dc6b28f250829129e2949162883723bc85a42e9844a30320b2d22f02c909e62538f5482bf0ba40af8e6883a315f41e8416582ca346403681d108362b5c0c78278883707440b28d1915ae019403680e5006601ac7c08b6902f61f320e8c1651a322b5c032806d01ca00cc03581d106f21f34164c179072907460b28d1915ae01b4019806b00960c6c188862f02f6106a0b2c16523fe14ec28b8d1903a20a0614d85bc83a305948ff853b0d9905962bc81d100da05948b2828082cb15e416481d102ca01b4032831106f21964216866903791966382806502ca0744164857906220de43248433037a0fe474c457980da059472b81d10cb20df416481d102ca01940de870f0cd10bc65c1851d14f50b2636682c900da345c2bc916505e22c022bcc6cd1a3215e40b2470f81f20fe440546cd82ca0bfe317864a83a30744164816505fe01b2137c26f19a90bfe38284150d1a1b3485583110c12194431581a305fd1b366b289e48ce71924188837913cd07460b286531a3205940e8857986220de478c41d182ca18bc0368e5703a115766f18c611e9d0b262ae82c902ca01b403281bd01f215e48b286599f0236322bcd1f91b5e0fe4334455d859234642ae81bd091a277c25e912c8abb3c240b242c982ca0b2430986110e0a3d5490e8cd30ae636bc17fcec115ba0aec2ae42c99a32059403680650e0a194c5c691f905fe3c2416442ff98a203742198411174a279a0b2c165230201b4032816505fe485430d86f5085a133c1e981bc85ff019417f806d0c3e15e418b42ff82ca019403686f5085a38d417f416582ca27dc382806500da05946b3872b085a136450883d50379172e7d185ed0a03041c0819099053105960b283170c3d05960328501237e34646aa806d01ca0df43e685bd0c3e0c6c6de90b509b613340b245018a02172a30fcb971601172e246907b0b79)) (q (ReplayFast.packedGroup 6 0x2f1460348019002290c0ca4d5d9afa373240acd5d1922061c55d88149afb08ec6be84051e1208ec80d8d969afb21a411d902b061a3b7c6288d7d03ea0cbe892864b0c5a06441978c2502763f0a6bec30d01c6036c11d8d7d06de208c0be8dda959f1aa456791249afb038c6d780951bea047c104865b175e14646be83c89bb736947e7823a9b5f0d948a7836f0cc62eba434c869047639946ed81e112c236fc1868dae9bb721a411d8d0b1b9a3b742028853156a06526e6c23b1b7f406c0ca4dab8b820a2a6a5cfaf218d21a611d88692036352c0588cad06ca0ca462891249a9721a411d82d30bea39946a581e11f9d352e11d886920362c746858edc90d3352c6d58d4b163a21a26a5d0090476365c216869b0f771eec6a54d979a96365c3df85c10b0d36be76f8fce9b5736ac434c8690b7936ae78480b890d340243ddc0c1064307f43df87bb0e7e0c840a08dc290cb21944344da9925a23d40cd89009b433cdc79d8f311e72054479e452b8a56148c7b441f18a8e07c26ccc1d90565365e08f923c8fdb18fc3f64cb3935e102a523c9af148d32162fe8fe898bb1aa4349424f8efe31741274c4f99663b62437d0ad1e751c36435892911ce313c486454d8a9a0f02264c53d10e506de3868c848113104404484c9036d1e2e3c588cc90cb21944374c97a2da24a249fcc97127d362634081b68b0f161c7cb8ed7055e394244fc0590031218644f88608d4714ec3514d87925221ac48688e707e242b462744c989920f5a6bec66107ad021e04383351f321112339c06b0ce535be05c8b2e9abb0cd464848fb91f60aa41618cf29ab321ac1aa890c9a0f394c86d83f08ce719cc3e08b28898b131484b48c391860f947e94d0194b21a9c2448692903b39ac40e48639cca1732159c11f10c603aa117c61f0f7e08bc11282b2875b14941d6490f921e346a668c3791cca41e47ea486399a2039a14fc1c100d60a7a361c8cb11aa1b0c431441b86fa106a642cd071a020f946424d519cce39cc2948f42830f2d346a8409d813e061c04e4d578552376a6aac1f3210934de69b882c9a9f36ec5944d4ba03616f269bd1a312ad2e965b09216843b377c10e8e7096532e945944d2f9f4e15d491a83d48dc3027c01b86e0882b28bc20a4943a48a2f72481c179023909b68668fab04d9186629b8ac30c3123de47b89411286066c48146178a6e185a57ccaf9082122f67a084731bcd16de51785b68443088445e474d8d5e40ca0cec19d0e99347e0d890da9a3313b47944d119936387c1158db691d323a470a463386fa18ca5d1c58d17452c1e5838bd289f306d427c4c39843230e22e1cecd0b850a7e043829e9a0b047c2ca4ced891223ba2bdc35f21ad098e0d9826284cf15ec1334cdd80c636aa376c1c70dd913e60d384f899b72474755895899970ae4935901899930ae4811901891e323c4417827d12b132f61388ebb0366436a44fc34f113d046608d8119003111be0ee846e9963024441247b78aee1edc8a94c9f965e0d6c72f4c9d89ee14b260bcc171dc9324e2bb91530efe19cc3db410785360a6408390d488a733b4773426784ce1dfa156c2ad1cd90c1e0f9841e857f432c81942b9860e324c15c82bf1b6d0ae615c82b71b890c1e22983071d460b146da4c9385760ad415e8e228b4311f42d043df9c820f7c69c4c9180d60a5a645cc770531056e2b9837b2076056c63bc37d05ae28ba630c8890952221261ac04d00d123168138775118930c62fa8cc71f9d30661638e78982f371c1638e548ab711e42ad849a982340bc6b4456f8ade3cca3fbc69b206a29ea098c1310fed2fee79c863f1e7923768e1851b24751d6e008875a8a6714cc46e8eb90a4a3ad25e6d09519152f1e16b832d0a592e9e05b840e974b0dec14b4b97809e367a3c5c9bb0ab226f20c9c78b03252b4626b92328b872efc2e14667846a01921dec04f12b90d0e05890af06a509ae91c90af04d502e668880b9017a0ef217ec2fd0686199c14d426b84d61a6c28990b28793036c8dd426995a23b541e48cc282a7290c519826902a52e361bc83091fd12d9e73285f2966b404c212842110952cce1848d048b4317bc2d048ad993a032c4564b2fa15e1fd43ba49f59cca27d485446b183ee09943584b1d84760c3491c4b019ce63d0c1158cdc95f302ec1044add85a6290a56bc2ab043a39b2550d06b1533366407d80fd1f8529ee202904924711fde7388f3919b63cc46008043234109ae857869b0fee31dc1354a4d9a7e30346b04a2783e608ea50ec209061a0812501c23b061a17ca4fdc23b063527d608c811b20a126963eb8e791eb608ac671498595a2330c1188ed492d30b5416b8969036e0702462ce9304022314028841092df26946b7896f07c626141588f7693df0ee45a645b78b6e14b205bc0b71d852786028840e8aaf1fac2ab4295852a43d24efc40b18221cb22abc3b90aad205e3788816939b068424e49bf9f1a266e1f18d74930b361c6c4472d8e5a355a0c2c18502f607024bdc00f166516de5dc85b68b43418c25f90290b4125d62a382ee92df3a947ba82b11f7525a60e08339088914ce46e85330a523f924afc015247516862f790dc871b073c2d0838c92131a9c357816a91f7330c1568cb091d334a41f18e1891bf237c14c87c11465237e1a1815b03661f0433948db87c6) (ReplayFast.packedGroup 6 0x1b0a5b3c1e911452cce4fa8a3f062e01bc23e8b1da092431a521c03700660aca51fc9f506f200cc8ef8263142b122403749f583be063c1ca49e1823e42b24a8c90d023e325a475c4cd1809232603687fa8e9b412424e874d24712276019813e90e7041406148698f5629aa431c0b90ee9207691c89e10411205626787969003173c32f47dd895a27c423081e8812b0254673475d8c26173c5aa8b61013e134426d89190dcf1fbc49046df9e36335c1158e6c8db32cbc84783d68d1337ac1158c948d0f080c69d8d468ce70b6c1014613813e227421e46079a7e320c1158d688b6f104464f8dfc82db071c048816c8b0b2aec50b41b7815e3aca0bbc1b704561d0204ac1411bd501f603e860701d501f603e8263012a047c0bb858503b2258418681470ce51616131807d0d6a2c8c04a811f0b6e05dc1868f7f2046047c2cb8147061a399411d90db0412429440a417781b6038c55081770b0a184c11d45b7823e01f41318095061a03a42db814703b21a1a2dbc07d012a098c074830d1e121ad411d906912c20784584418b831a2a82074c18b1541025604a80eb01d2063403e40e9812a01f47cf80ea812b01f413191df061a16dc04a86890db2366426e8f0901d213440ec87dd1dbe192c0bd862920460d04485881c8db325f403e46898b6e063c03e427b92a223ac8e5827a812b16dc0ec807d006e036c27c80950b0a006455d823a8b6f098c8ef807d04162a842db806f08c6047c0608d0107e21a248568fcb1f7233f436f804100863bbc7de80cd10391a26243806e8b6f01f4131830d0b6e01bc55086b523be047c1b783650cc63c24269848718a2353c219854d1b221fd443145b7954201bc8ef81e101d23c2426c836f07e2121c26687dd1039098e30380eb0e56181c0f0811f04c6165c07481470d0a16da131cc050e56098c85a831504c6181c03e81e112c2104c08f89f5047607ec243853d10e6361a131c6071a16399403e8263142a1b6465642638476181c03e8b230dce1a24536826305b63f02131c31504c641da344c07d0c0e08ec37386b51cca1a2418482d30b991a2611d831520f22ccc34486b08dcf181c732836f03be41e47f18b8d1a16352a36cc0ad02311ac629682db175d1a1e4b086728c0f01f42bdc18d1f3d154e6948be11a8914ce222819481df0784059842d01dd131e5e684a286c3345c49040a18dea3c242f1407d80fa028407541318e562c24186907b10a5028603e80a1026213740ec811f047617f43d78dff13fe0d8408f8cb286c313741b08add148d04c608f80a103b201f411d8dff01de131c2a98c85247214645f7853323be1b6477b81308a6714cc18a4553898e21a411d44c78322028603e85530c0e0c342bd914f184a028411d84c70476047c0fb84c91efe0a6c0ca40a1984a17f401c80a100fe435414b81948c0f15ec11d90ab1b7d15ee2a9857b23be0d94331830d04762ee430386e7116e314414d9125147d181e2bd855323be0d9403e85fd1f2608ec1868daf0c0e093401c86b10d2214f2303d27d014201fc7c9457b8aa601f42bd85fd04761a1c5dc860706ca0c5480d8f9303e646d2303c5fd03be3f6c5c6457b847601f42fe85530af60c2416982db06ca1734331807f14da14b22bdc07d04760c540ef8fdb10023f8c3d780c11fda00e43ae45538aa642ac2a9860700fa08ec1698ab520363b7c62883f1023e165c2bd8c4f091a1fbc4dd480185a6077c7ed8c308c0f154c0ca457b807202845bd807f1001154e03e836f03be477c1848fdb0a0a321411d87af1fc6154c0e444219252108449342658282370203ec8c91a4a232403e811f047609947bf81471f99099603e857b215608ec4648607062a047c2cb8f7f020e09941ab8c9c919315ec0ca4815944e41e494191248c0f01f42bd8607102a047c0a381e1047619cc434c2d30329205608f8f7f03c2036c11d90b50db216f43dac2d30a0119ce5b3823a8c0f01f408f857b1efe07840588a270a0206522dbc961023e08ec73285b705b617ca2bdc07d0643047c82d408785aa021a0c3c6070272021e04381c080fb01f40ef8395030e08ec02c8555242601f40ef8fe312c202c418491dd159e1ed419086e7156a3244892848d0af6398469043218b7a017c4f886f5207e14b20c3c07d0612077c11d80c1030e402483c832118620e52190c3210b79061e03e81df23ba061c299d0b50e55061e03e830903be08ec06081870a6630c43ae45338a66411a0c3c07d061208ec0fa867301b6077c060875d198e01ac7e18187027519ce11d81f500fa0c2401c927d1f8619cc3ddc187170d19ce3dd867315cd1eee01c8b7b00be16f23dac039023e10cc3398fc7215d1d760fe85bd0b76008c190467383223092299c5130a7a4a442f943c9925623d43da890c865f054473d407d90d2038c06d823b041603041e4842d0d3601f4186832f012e136c1d185330ce607d4573810500d61fbc80b4673885a038c06d811f0ce606440ca432fa29e30943ae88c918a20cba3aed14f098f3b7c5d7407d879221a4071823b062a36940fc8fc300fa1d7411d901b085a1a6c050801b0f750f2643480e301b608ec08f8d7d1aba0c3476f86930792016458e80b91fe20fc485684c687933b7c628869301c6036c11d811f08660f245218097178a42bc40a8c9e978b3b7c77388009487))) (q (q (ReplayFast.packedGroup 6 0x158c867920905d2171c29f8f8b08c63e3c825842d0de9125e5dd805b092e090403e8820892f3a5478f8a7f1f29115e294822b025a3002218c529025a4aaa19fc62f0c990c1e19090c485eb0c1c0368e95046a3e5417a8f1f1dd61f3c38e885924d23e2419ccb551ae90c1e19c83071e3d0ce67c78f95023e323c78f430780ca08d477580e1199a3e2402f8aaf11ce26fc12d8ee71dfd0bd678f822505ea3bac11a88a285eb3c7c2a382f515a63e3a17acf1f0a8e079c11285290abe16e421b8821210a47620c1c6b50092003427c81830f990b960b5854c85bb1ffc6238456818f3c3c58b80c6817f019405f427591ce09d441040bf85a20c5c2cb805f0bae0b7417280bf0a3215dc13640bf817e4012172c2d1062e017c1bc85e912862c6216ec2d1086207a2168c59706f2047c02f830b00ca3fac0f482d30c7a243c112914d198507f600b891883e708e403241d58416019427e412b887a427439540cf8372125a050c1fd014202fc0c385e0814302840c380cf017e07540328235213d028629c81870142027c05f8537082607f437c905b087a21ac2cb84d903e6345c4888355025507ce35a91ab03e507f60c380bf154e10f20eac1870142027c05f81d50b2d07ce2c186f903aa0fc438641d58a7214dc338815d1ad2320c6b08d6d0c0e1fe2067c187017e14dc0ea80cf210607cc37c8bef0472227430f41f3830e02fc21b8537017e145c0f9905b199107ce06780bf0b2e075428981f3060e08f491384cf165d033e0c380ce83ab23240c3c0a1017e14dc28b905b0b2e1a140fe82dd01ca03740328395046a075419c82e50a6e075428b818705a20bd418a433981420b7407280dd0a6e07f405f859720b60e540ea806500c616d411a86850a72145c17282d1210a2abc2198c51098d0b461688c9285cb039406e806500c616d46bc853285bb07f405f905b0a6e42ac11742d1810e1eda117c1d500fa09ba0fec0bf20b6028429b8bef01ca0374032823903ce0a4453282b883ab0df48fb8314833b194c39540a1817e165c26f84dd0a6e0282067c43d017f02dc5f780bf0066047c032813f047102fe05b8bef00b614dc329858f023e104c2c180bf019e20b44ad82b9068e07f44a986c103aa44cc4a784d5033a21aa0fed083250d033e05f80b70b1e14dc067908309b60dbc1f88642819f14dc05b8539017e123423180cf20f608bc3df85bb0c8a30345bc40cf8a6e02dc5ec858f0b9e145c0fe9053019e0ae20fec537016e194c4f840bf816e14dc2c785cf0a72145c05f865305a207f44a042d18fde0cfc83d87ff22ba362a0fec2b917b2033e5f7811f026201b411c82df05ba14b4172836d20b20d9a05fc65312421efc2dd892b0c8a189205bc0b7023e173c28a80bf2356004c024804b009e293c35a84db0c4e10441eb8ef1161102fe05f8537019e06520d2cbd312b9033e05f85370a72163c08f84130b060d1c0d28463218a16f43df85bb05d2208449688c7019e057426d84d50e6e249a0d2c5370a72145c0d289210fde11747848c04834b047c3ad80b6817f02dc08f8517017e04c63ad829a8257209443580910aa502fe05b85cf023e1c1411a851706fa0b5c3ad852d053a0cdc45c82d50d5a02fc2818130817f047c3ad829d06fa0b5c2968339209e042c3e680bf08560ffc6de410b92d2140205bc0b7023e14e42e785370a2647e4095863d0216228c0f4904311f6243c0fe82250dc232d43ae8c80821747e428b816503d2042c14d8a0905fe2f1c18d88af216a1712085c80d01fe042c6dd8b61115a229a0b2c5170a26257c8e1412b823e02dc8fc85390b9e14dc28b851302563c2417f831102ca069485a816f068e080c0f482d120460cfc6a788cc834b0c440d28d4f0bc5069608f8d5b02ba233c8834165823e2d845e9829b02761b842de412b823e02dc8fc85cf0a6e0c6c0958b61013e441c8128871141216f2095c0b7023e0c6c29c85cf0a6e04ac85a816f02ca0d1c18b91f908b20b445e38ec682cb047c2c7853714a6181c2a4815c82570c5c21a84ad1b7a1f7458081e90c0e0fdc55a83e31e1502de08f858f0a6e08ec05b81650256069480d8ef705a1069609580b702ca08ec7eb81a485a30b44467c5bd1ab61d760c7815c834b14e42c785cf0a6e144c395892b125a10ac300875c8257144c08f81650476079c14888cf1fae1cac410892b11ea073421581e302de4724095891f0be6239c0d28746919f0c540f987aa8ebb34bc62a41658a6e3c245848539047614dc784830f05fe02dc0f382910b1e173c28b8513085634bc0b2836f09b6134411691d10dcd05960b290231dee25ba0b2c8d1119e248205bc11f218a047c04f823b03ce0a4429b80b709b62cdc3ae40b7823e10d45e9809f16c208ec2e789d7006e4a6405b81650821275e08f851704762d848e18537032905960f38291006e060c4eb816504d52fbe12087fa8c2f1a2c30b4be180be174c37c4bcd8b56334a5e2c80b20e52ece3f981bc8c4f136c219c62708652e361bf852d140a3fdc0fb8f9c96f70cb41b641cb861e072a2eac42b0ba92cce5678cd08b3f167c20b8ef8948701943fd49e58aea279251fc0db09f23f0a4ffc4dd176527d667b852c8d8700cc01b81df147e2ccc1858cd103d227d40378033006e342c0ef8395068e28fc1bc8e6513fe290c08f84d9099a) (ReplayFast.packedGroup 6 0x30040208e370e361c5c3b2873b09c22d5469c80cb05163eb412c8a7a89c315542e78e4f15c638bc3f48463019a1a6c2028e4107fe10ac32f83e31a7213ac0c88c7d09c2388c88380cf2102242a33cce4f191e37ba33bc3eb07d239446668e2e8ce7082c032466d87de40f46ec465d80624a62326c021043e494438a86d50a8e30342588cba854703d41f28e408083374c2948040800b0a8c002464387ee28d2314d0f11bdd0106010821103ca1c5436a80410fe2393c8d4897504fa37ba0fec575097a2e0c19381fc8c0f1d1463f84110d4e1e822fcc3e51fe910d69228ac30b323abc2ba826b215e2be214ac95d02572f04024804b18f901460f382911d9a014402a8c7c817304ac2c791ff047609041d2800f001a3eb434586910d0a13645dc91010172175c88a85f914da0a5432d40b983ce0a4408f85cf086a02e435845f98bae445456e85f88257134c303812b0b9e16a402f8d0914d504ae26c8691023e04ac2eb46259e1a27c2303c11f09be027a2e2d03b0cda41522ddcda91255085e5058caf12fa0d240478a61042e095c59d85bb0b8a00141548bf08b8b11ac60645bb92fa023c53082571676319c1588bac842f082c03282168ab70ac45b2455386fa1acc1bc8acc8a93137442e453380724a6227ccc510c9618ac31485d723c602dc75740fd81fa240a25bc07d0635125e03e824086330b6c50b839b0632453c83c437580d60a740858b1322a9042e4f6810a86e30dd41b888f2889f2c4c86a43c78fde12344de439b8d4e2ee4339438385ae2ca205cc37f0b1a163c2e78b8d121202e485790851ade218c72f81f702c61a443ec4373980a0bbc19c924506e61f94490437388562d4c5608f0886730bbc2818691072a047c2c7868b0b1a401426e809f09b20e8426786850856173c0ae83390a362ee449086771b16418c65e87ab1a2d0ce608f815d0f2e173c88083391ca60dec40084a2867329d46c18d850bde223c49d42ef85de0ce42c7868b0b1a401219cc2ef06e60ce423d8c2886730bbc1b99045035a44bc08f84e9097e0ce44d19261157a44547ef80150eb62ebc11b4339985214dc324833886e744bc82281ad034e141461492451586047c04f853711fa068c10690f31aca132c76884e902ba0fc45c882ed1aed0ce62f584bf0d950bd60c484691f690bbe86390450352069c8978505023e027c0ae82ef0b1e163426c84cf0d2227345cf8d8b1a0e357a177d0c7208a06b40d5924505de14e41d291310492156c106800d0de618da177d12f11d6141408f809f023e175c2d585a91a1221a20bfcbd302fe027a124c575074a44c42cc800f09a60f5a122c909093108362b9865c8233088c68a40d18a6e3b846698ed11449002e1c08fe304b20e6a002c00502323e22002c0d11dd63e542a38e95042600147c7802f001504660688eeb1f2a151c74a8213000a3e3c4be8e010056002e78f83c715a5001678f80d11dd63a5410682f51f2e14bc08c8f8d000a1c4c3e288591f1203d47ca8f8b0b822d5a002c1191f1a002c74a82f51f2e14bc0688eeb041a1c9c38f878f04923e2c07a922d07ee3e2477f802f0ad62df41228d75000a002484d82ef096e209c286848f089e12f47c8411980163a5417a8f9701a23bac10681191aea0f847c480391f2a0ce438987170e3e1cec3ca92571b5600fc67980c100cd0ce617a8f9707c23e2474a852f01a23bac10692ab12fa38020c1c0e10779046617a83e51f2d002e17a8f970232002c6ba411981a23bac12d8eff04b204647738f8c82330bd47cb8f950b820344775854704b63bfc74a852f041a0f847c4924700fe3a5417a8f970a5e0344775820d177630049558cf31c024604592818302310bd619c82f51f110ce60688eeb1d2a083442c87150daa3e542a390cf09620ba217ad1d5199a33cc0a08e0081a30dcc7ca8f1f01a217047cb85c71f1e125c19c8d75019633cc6668f891d2a0bd47b992690e2a1b542dc80c1044a10f4841838309f23e2c91689be89f34824653863b22810e0e7ca8f1f01a217047cb8497067235d40658cf305ea03042e38f8f0b7210f4841838286e73e5478f80d10b823e5c2e38f8f092e0ce46ba80cb19e60bd42dc80c1087a10dc84190af0df10ce678f8f9501a2171c7c785c11f2e125c142827d0b72030419c809f0b2e42c426e8c6b11c90ce63dc809f06e6165a068c49701823a5478f8f9509f23e5c19c8f890a663e3c0688d7505d20f6c7c68e8f0aea48a433c45339f2a3a542948f1f044a0ce47c48b9b0e2a1b545ab8f8b09f23e5c24b80c10a660bd42029053019a09ac7c68aad133514ce7ca8e951e3e089419c8f8917361c6c3b28497018233cc06587e91aea118c8628b3703290ce627c8f97092e3c7c6668cf301960ce227cc4f91d2a3e542998f8b08ae33cc01a8497018204fa299c4f9092e3a5478f8f95044a14a42aa80590782123c2998cf31802032c38987151aea1e3c36a914b08c6157c4be84790a1a38043948f908a6713e402c849701823ada27cc49701823a5478f8f95044a14a47c48b9b0e2a1b541f08b571f1a3e2c17483ed07ce35d47c783f71d1e426c263c4bd0fdd125e2638f97092e33cc02684f9001641346ba44f99f2a3c7c2638f8f0bb2323a263c49719e60bd46668f891d2a3c7c7ca822517361c5436a8f73092e33cc3298645109e)) (q (ReplayFast.packedGroup 6 0x17e41f0826500160f747ec80530022006c01b8e2b069214bc16382c1055e0aec7f28fb71f0a3e842f68e691f460eac19482d51e0a3f0c08c40538bf20f841ee800b1fb20d24132852f00ae3f940608e2b00560b0415782bb1f6e3e147d080530bda3c1408c80e301b611141828500823317b40c88bbf1cd2470c18e8629166103060c68a9914e5015e2fc83e10016099402b82c71c55015e2fc83e107ba002c7ec826506920b0c0748fb6801717e41ee91eb0016400c132914b090e0b1c721405380fe4182005c05323d625f402b800a81372a648054057a3d6015c0a08d1a80af47ac639803e80a7014c163826480a70994297812523d62b6408c914b08f200fc029904900ae0b0c8628e1e80af329456c80c1092e409c3f88dce80a73294823851315b200e48f5840507820eec6e7801300a6015c1088c7d0136125c077841c8233049408c8ca501c22b6414a411984ca049408c81910586387a08cc2650a5e04947198043013e030408c8dea824b00e409242658bf20f841328eb4836306c40d481b900d60b5486a829684cb17e41ee8ecb0bf20f946a68265197e2c7c01f42658bf20f946a6803904ca04962438217031a2a6409246799aa645da2fcc5f91b3a160c4618679090e40b48e88ffd0d663b1233cc5830bf236744618e3d1d8a19e47fc8479230231e233cc8e1090a19e22fcc6c1013e17e47fa818b1c7a06447df82c11d891b062fc8ff501c234340c581411c791ace1618fbe8cf30b1c7fe45f99826104c2fc867922951a7623c914a8cf30f7460991eb1ffa121c71e82c71d8917e62fc83eb1f6517e62fc8da28cef2a545fa418b842e062a339c52716ad0d161bd83448b0b1acc2c2466f842e1b821c1c6af0705033e35780ce8cdb0c3403240ed823e03b21ccc39915e90afe103851b0a260afc1004631940609020afc37d02bd15c6359863082b715c40ad462992c633020a9ca4902a5188e28e8c8a8bfb085c55045c3868e2b5a27bc6a909ed14fe85a89dc88a725443d543f38b5210ca0b6c0a9029a0f140b686fb0efa1e8c1f9869d0f510f7e0418252850f409404f4251862a289c18d40ed81da170c88d419d80fa0c42076c5fd0b860f7c2bb92190b2e06741288065046a114c14391b504a61dfc076801703b214fc18a8c5113ce1c941c18b23148d14fe2bb83df0b8617f42cb819d04a20a1c8da814708420194143877f01da07641298b23061a08d46de866f0a7e102a143c065046a01840588aaf050e314481542518aee42ac1af82510f72445a0cec3df033917f62e1859724320f7c2fe80eb0f5e125c5f791b50f722c1c7ed866306362d9c6288f528b87028489f454b80fe363a29fc6231e2913860588cf487bf14dc89f43b58a722bf2166c2cd0d8e1b244cc42cd93aa1b3c4ce425983d20b3200ec00b1c5e0074728825907da34e212cce4f1bde0074728800b1c5e2b8c6e282e907ce391c1f084630fde39040c3d229097a1474042845f167e041201fc0e10529007601f801d0cf2391c1518d3904b2061c02042a381c2184a00ec01d1c260514654401d9bde00746e28a7f1c9d00766f7800b1c5e371429a802f007e2b8c10581e50e261b4c38f801d00fa08d433c8dd31c8e038469c83e3028e39041458e37008e0ed2145c3f72095007601f801d1c8e184c0208d3884b3002c717803f0b2a15d446d40418b2e10f426e815c803b002c717803f07d20f6c2cb8d391c822b4404f400b801632a400e8d39008207ae0708bea825b00d48af40419c8e007469c8b551ca201041ee8e408083393c00e8d3916aa39440058ca9006a411c8c085151fa2423404085bf007e2b8c26a86f1099a170c4e98fef0b364a5200ec01d1c8e002c6548ccd07d6394200ec00b195237146668e51003a3a9c38a86d5054638dc7288e4f1b8a14a45ab85c11bdd007600586731951002e6f7801d1a7201040698e470182393c5aa8e510b8200e4118805b007e452c21b843d1b8a008422b8e3707fa2354120800b0df22d1473140419c9e007469c8b551ca21704118805b007e2b8c020849711a9010601f884c803b393c00e8e510a72032c047812d07be391c0f58e3722623eb46e284631c9649a466780410e26001c2aa869b080a29ec3c783ff091e37c42ed844a83d7032c0f5412d9c9e032c047812d01ea38dc0f5c73f1b8904b602d803f1c8e03ac2e3884c803b00740f58e36807f00fc0968d3883d70f9472080f51ba100fe6e2803f0516390201fc03f195237bc1118259170200840f287150daa394408f85b907ba391c7278457008207ac2b18e3700a214fc31d83bf08561caa145c28b1c5e096401f8ca90b72393c2ec845701ea38da145c2591ca20f9c72383e11c82398414543b58a960ecc65c866c8517174c12ccdef00be37142eb803f04b232a2096c03f1952047c314412b823e2f4a034cccd0bb100fe01f828b1c5d00fe7278dc50a52047c2dc8ccd23fe39440958d390cee0f947238e4101ea2ef471b8e4b092200fc034820b025a3a9a01fce4f0a8a3714294803f009a0ed46e986d304261f148d4412b823e2b8c0958ccd0f790a2e1cc84e11c6e1a5c02786c11a720fb41f48e510516391a360c04f023e2572270cdc51c5e393c2dc8def05cb00bc2948225025a4942145cae307c6390461e857507ee01cc17242599bde393c11285b908ae) (q (ReplayFast.packedGroup 6 0x1bee0d688728d6306b4358424f835a093a374c1ad0ead1b8e0d68c908dc306b45e34415835a1052368c1ad17a90a7e0d6829e8d9f06b464e4193835a064a2c9c1ad0b2516860d685a08d9706b446f4185835a0612363c1ad102d18c60d68630845b06b411644f7835a13da35dc1ad0d7511160d68444860706b4181406b835a01aa0c0c1ad03011b060d68eec8d7306b44f3457d835a15f20e8c1ad03a11ade0d68e8c8cd306b433446b3835a3d4a342c1ad198919ce0d686d08cbf06b432f4637835a25ca314c1ad17b909ce0d682728c4b06b451c416b835a05aa2fcc1ad217917ce0d68fea8bdf06b47f645e9835a3f0a2e3c1ad0c6d17060d68f9a8b6b06b4768455b835a3f522a9c1ad174514f60d68aca8a6706b4605452d835a2aea272c1ad1b3511760d68a6488b706b42724045835a011222bc1ad14650f7e0d68a2e87bb06b448c43c1835a28aa179c1ad05e50eee0d6845a875706b42f743a9835a17a21c1c1ad0be50dfe0d686b8820b06b40824161835a05821bec1ad0b690dee0d6852c838306b40e04379934e1064422435788ba0d2e0d687c10bdd09f6473882104fa24a21a4c10721e90cae79d8d5f07da3cba04dc1ad01350ca60508598863b037489742f1835a3cd20eac3730b2d03fe07f800b1ece0bc45bb81d5035a0894028820b142e184c2e780b71b350bc607f800b1ece333427e8225041640dc0068a17035a14e43748d9a81ff03fc7a182f112fa37aa178c0ff1e8608941058c351cfa0e441638a5281ff082c032831d1ece089410584fd05e237ac07f8f1b06523da40d6857518162792194c2b11cf903fe0d680ff05a6059481188dd0706146c00982031c6a3a445158434863b082c1f68d691d1e37ac03282f18282339a068c1ad01a104960928dea8547176480a4125824a007212dc47108e60072112c20b00ca07a210cc0ed013d068e07f8a72831306b4195861a807f387c01f8e210346386c0c483eb1a5106260d18e1b044a38640c48e15019e14ca0d1c03f1c42086401f8e2104b638640d183e51a51068e0d18d11193636dc0c48e1523d6007431f87d50ac5096e0d18c9b1b6e062470a80f508ae385a112c03f07ba38820d1c1891c2a00fc71091ff230214ec00e81a31c2e11e40a88e1c843317046ef41a383123854067812c831300fc710818907ce386a0c4cdb71bbe387c0c481a3193600fc71085c105ca385c2aa828b044906266e5803f1c42377c70f85470312385c6db885907c21c4c38a8e190e4e1c7c36a8c3915a6375c9168e1a831300fc71085c10432011c0c4867304b61f146eb86d30f8e0f841f7903d1c3108961f08e18834736dc6ef8223035a00fc7108a79181a0fb41f083e71c3a118c6948e19030e386a067cddf023e00fc71088671c3d032e02f85e1224a114a04ec32707f2133c219403f807e032c64d8ddf1efe051c70f809d1c360a8c0d18db6813b323c70f403f835a377c01f805f0b1a163c0658c9b199a047c342816b1b36175c04e88e90c4a365440a409d835a00c404e809f0cba033c26e8432807f00fc6db41898e4219ca01fc1ad0196326c6ef8e1f031216e42e38afb0b22386c01f81a39bbe08940658c9b199a23a40d182f10039062670f80cb193633346ef831d1bbe38541128b9b0e2a1b54174856319de062431d853724450c7670f8e1508c60ba2065cddf063a2d5469480cb00be208407691252156114a18ecddf1c2a0c743c28db6863b38542318cef15360622178c1ad1c2a3034474846308d607f470e42b7a41612ac91042a1807649aa14bc1ad07bd0a5615a82a1056e36ca148c69107250a3e658886a84af370c6d885c11b81085e0d6826713e906d62948c2e835b0de41bf8453035a2aa457981b5172648341578b64836b2bcc0d682c7155106b60d681b5172506b681681ac836b2bcc54a855a835b06d40d6855316d106b60da8291035a151c1a4852706fa0de4579802f04262f3a0dac37f06f2114a0d6c25717da0dec35b829103ce085c5818257035a06d41bf837917122d7c12d88e511c60c7c1a58bb110d62a5442f4217851e023c10b428f86920dfc1bc84530fcd095e12b808f06920dec1bc8c6d0d220d9a12bcb8905220dec1bf8257151a2ec49078b5f04b60a3c4714217842e296a13fc6811771099658790d2843f087c54f417782ee002a108c3570e5504ce13f88a2824b18fc0998de108e217ec28b85211b6214f40178a6f0ebe1d9c3b086d30dc61b5415e8e871bba371c0508de7042204941698c9504562e646f180c704d60ca43d342118bf616f2099cdb10266082c1158213192a1afc6e341338a7237b409988e1229637a46918bbd07ca3792099c53b003a14e46f685170a2611e46f4863f0266379c2ec85bf11aa2764329830d02a2378c2de867910660a6a099c53b003a11e46f485391bda04cc0a88de2826714ec290801d08f237a42ee863f0c3e031c2de8db10a7237b428b80f51bca15a40998dc70a8e1c4460f41338d3610148e187a707fe04cc194874c824b36c415e86671bb9048e1c8805300160fac108812512fa048a092c3eb00160b1c0924211a00603d47f941259d9603d475e41239c8603d4719405380a6353208ccbbd08f20ea4007801105e1015e07f803b0245002e2fc83e107ca002c6c9826500a7014c4be8d3480a70b1c1c88dac8017) (ReplayFast.packedGroup 6 0x126431a897d05122a7456282bd1d4e0ce455b820b20862a8a144c2c716160a2459044df988e30844be833915aa12645a38141028618d45228ae11795135e3b786d7201a06d4163897d15a9113650088970b1202444fe811f10ad10a60218b0503420eac5ff842918120b1c55f82b108fa14445d04429a01a1e443ce84290c7e303a214c4f309de12d21d5c3e50131068623180990086068423883ab12fa0f945ff8ab10a3a25ec5c143ab88e211d455f811907ca2b220d0c1a108e214ba0d0c46312fa11d40d0433989ea13cc3d842c587ca0fb45ff4223a41630820d0c8e115a9026601281a1182a010c1118099185a31bc144c4f309de18fc5b88ef484470094021847512fa2b7a04cc0250342305407a8c430086088c5288c6f164e0264389878f201a318c123c479230102660128098844700940d08c1500ea009402184f509e213cc27782230a4231bc593863f045612d43cd879f0ed21f2c1e5850b0ac1088e012814120fe2b7a0d0c025008600a40d08c6e836b2c4408c8b1a834311c40fe407996b601e45ff4025808606d412382230512028401282c50852139422681a114fa2afc19c846718120eac39186351d5e135a19cc33909af2d6c03c87770ed611de77a8c0e867303b42bb815d0b32137c26b41a1889a0a24050853107c611c423b807914d215dc89f85990672068223bc4f509e61ddc3b4876b0ebe2a0c1d8428985122a1a226cbf907c62a02162c0a10852088c0128247036a010c27a84f1089a16841628a7d181201d4233900d0f261de41e5856702d50b160508429008606d41238025044611342d084e50aa20f8c544888f201a0b143c986710ef22b0c03c8eaf14d1113655f83e314b910a62e78c58858b010c23881b50bba40343c787df075a2a3a111c223008606d4542824717fe00a423881fd187d00961238223036a010c2a482cf004a0b145ff847703fb13cc27781fc858b010c0da8223048e1134167854907c610a43bd807916b60b145ef80a1249905ae0b58b6e88531c741f184288a932a3c61f83e3181d11365438c3705130f8c60142478086091c14482c716410a2629c907f15b5091e02184f309de47548988463048e3eb456a863f0511091e1118fad0a72010c123844d09f70b1c588444d89e211343c98779058a0b1c03c8aff249a2bba124c001058e2c52111c1b5008615245438223180614e4124422398a613ec348822289f72b0c58a860316fe13ec38c92688c0711dc23580011562313227dc4f309de13ea2a4c6030aea010c0508595171618fc80285488c0715d4050816b80be13d427984ef0b2a1664301866102d624c421589468c0713d427884ef126610ac4a541a189e213cc27789cb1372270c0d091bc8a9313d427789b108562752297c4671811086682e8ef483fb182c5b541b5836a165c5aa821903fa1524615886d157d086610c852f008606d42cb84f509de1524238892f085a24f22a4c4d909e213bc269894a89af13c427784dd09ae27ca297c043060e088e5f382c3162908660da8597013e07f627884ef0a9106d62778927036a10ac08f804309ea13c4279809f126624c426b84db1e122e120dacb9f16fd010e27884ef008631ec0fe8a97036a086449384d1124906d65b18b2d18b6010c63d81fd152e2e545aa8c1b036a295c29a82230f2e2e6c61987130c861da403c8c4883fb07f4596421380e6171a0fec1fd189206d452b8213183614d430181b514ae316c0668b510c9a31d2109c04318f6475400e81b51fc107f60218c7b07c6306c8ea8539226200742318b2d1f5a31a46dc82c10f262fcc3bc924d0a5d06d63d08a97008631ec0da8c49199a0f8c60d41b5965a1bdc0218c7b18b6333460d80cd0c862d4463a8a97042606d438d876503fa29ba37bcb2d18ea30cc0218c7b18b6333460d8ef50eda1b4c3bc875f14de1e5462483e300f22a5c37b8b628f2b010c63d8ccd183607f6231804318f6316c23281fd18d1180e6198797172914be03c8b6280872cb40218c1b0a5e0fb454b452f8a5e2e522e4c4f509e6297a297cc5b0086306c1f08c490c0614bc111879718660fdc84d84bd14f231a2021c603004214bc0218a9718ea08ac69e8c5b18ea13d427884f30da61da43c78e9b186603d4624914b0ad20f2c2318009089211e463440438c0613d427987a31866010c3ca86030b922e523d1cc5b01ea0f94624460394ae1e8454b860307da306a301c7a1152e316c63a87a3189203d46198b950c0649a2245c54509ea13cc109804703ca122c1db47a38f420f9454b47a183d6316a3cbc02f09ea13cc111804303ca1e5624583b08efb449424b82028ebb2d8404f84d107b91d5e42d8444880f285c20346ef83a61bba0c4c40303111d361b3862303291d16856874a8e7f1894802473b8b1e16342fc47378222224a2b6c3950ada49f4394c52d0b8107fe0ff8033006e039a19ec55906791c9e0fd81f91fee1ac2390c05f20661be20d6c0831f4903060d680c0830f06b40c3419d835a06720d8c1ad03610dd60d6837483fb06b40fe41ff835a07fa38fc1ad14351c5e0d68992892f06b424b44b7835a12da0bfc1ad02fd020e0d680828c2f06b430b470d835a28fa122c1ad04891c160d6880080fb06b403e40e9835a03a2131c1ad04c515360d6854c810f06b4043410b835a042a182c1ad0609))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8a020c009242e00a6004802516722afa001c4f509e213cc23280290892111c001807e805313d427987910dae1dac3b183af0762141c5414027801200940d18baa80130104022818b0012009c01484f509e213cc23280770892111c03fc0070a1229541d84077804e01140c5804108ca002401484f509e61e4436b876b0ec61a941d74041808a062c012807f00ee043c281816b0082009c56a84730132317a022c07f00ee043c28183f7098a01cc022418b804a01fc03b810f0a0605ac0208009004e00a45628c2108e60684613416b897a021437d4077804e00241f18027001201dc1f68c4280ef043c0b58077099a13d44d3810f00ee133c03f842b0b2d01de03f80270012009427884f303160f8c1f68c430a6e1a2c0cc89eb00ee2bb431685928333002403f810f09b606620c5c009004e0f8c0b5c041004e11cc564410f89de249a03bc68b0c49010603f80410866030c0208077004a002401383e307da310c3458d2d09d6043c35085371582132c1dc8606821f13c427789cb008300942448077004e002401283e307da310c5fe8be500fe0094345807713c62ea429b810f001213cc020842b1afe479c6c085930b8a2d74316831f131103de33f907506f501de03f802501ee062c215816b13ca01da0b5c00907da009a03bc02513f201dc0b5418b89e613bc4e1807f01ee0fdc1fc802513f2122403b80270012115430b83ed02d503de012848913f2062c07b84f508aa24bc25889388317062c219807e831701fc26280730a06011602285c682d70024013802918c62ed4637808108ca428486140f789ea13cc4d4407780fe00947d480c3004a27e427a84f300ee41244d44077804a27e427884f309de0fdc62389c100ee270a061c489004901fe004802702d6009403f80010912485427980c3189a13c40c5802500fe00044f18bab01ee11243c8879d09de18ec25a418b88ca009a03fc009004e01fc0b5c3ed18ad01fe03f8c4d0187009c012800901860f8c61b40c38aea2e0c00b80c280ff0024013802908da36e436b87632186314a03ac3f7009e084a013c075001213d427884f309de009c4e089c3135210b4423809109a22212013c07f004e010c55f8075001213d40b585030332062c0f789a7022622020c5c4f509e2067c0488881110e062c441419f89ea13c442488451086062e234818b0a7a30220ccc4f509e2133444389ab085a0244424416b80fe009c0218abf09de1cf203fc02700862afc03a800909ea13c4277807f02d6272c4d684d51372062e0128469181217ac25e82c5182a14dc51687eb116a22ca0b5c4f109a2136c08a89b680ff13d4278807f0a06134426d89ab136e0ff41ff84690ce6302203fc02509ea13c427789cb135a13541fb83fd07720b1460a86f50a6e050c33285b5178501d60138c03000201d40a08a4080eb27dc0124027804a01d40138008808300942fd869f09ea13c40cf81990d3213bc4d589ad09a2133c44089b301221b6c421834706b242ac4c84027804a40b427a84f109de009c60a8925124e247c267842b2159009e01384f509de249c48f83f707fa10342158040804f0094013902d17f1009e012802700eb40b4601402780fe303c2a28ef50da61f1403a8c15004e181451b407580fe303c77a80250a6e01d40b58bfe80eb00943b6877909ea13c403a83cb0ace23f20b5c57502d5009e6078ef50ee61c742918b05004e122c6178b3d0452199c5e1407fa05a0092016cef50b92292a004c025005a2974004902d14f90026531802d14ba00945fe848903162a2403f84f509e213cc2778535005e0e743af87630ed21e3c3cf8af7088e112425a8a710a1e002431d8c410796186c0378663084e271c542418b836a062c540407f805a297403f8024836b00b452e8025036a01fe2318465151217ac5588a8507c201fa0dac1b50da61d7c5378a62836b3bd4547418b805a29740128a310bd62f5c2498ab1097e2a141f08a930a6e1052040c5e501ee2e3a016c18b14fa00b40408463004a11ec5448db90dae1d8c8618a8e8343149c8078db88317009429d91ff147502060128081072229f2040c473008629f40a08a1301022a0454780998432308a040ca7d150e2e5c0408a9307c22a1414583f70aa201cc1bd4081804a13bc34581d5137101fe5958a9280870e44012c025010201fc52e82cf008502060c580391be6062c01c83a3031611e403f808120da01fc02187890f361e3c8068260810302640f5804300fe28641638a1e80ff25f40c54079810201fc03c418b834206d41228abf03160262122c1b50b16010a0fecadf07c22b220dac1b5034202640c581fd0447008c0168a1883fb010c23881fd20da28640218471005a07f452541b5813207ac0d0c025008629f41c4802514c600940d08a8908fa010c16191d114ed06860178025008611ac0fe8a8e8133010c0128a87162a0b1c00082b105862eac8338be6804b0264021802518ae0fb460181a1090e09220d0cb15058e0b0c00091d117cd026604c83ed034210a41d58043087e25f408c81b5058e2b220d0c4290756010c0d0897d09f62b220d0c4290756068404c804301ea135c1448223099a10cc1e7824509e613bc26a84d308990916219878d044609141cf8b72844713cc8c088e118be088c522428989e213cc4a280f509be40343cc871d0936) (ReplayFast.packedGroup 6 0x174c112820b017e14645dc8555248a14cc0ed8661034502fe0be85a90ba6089410581a5061602fc1898202834b082c03288be82fb06c435e820b00ca05f48b29083034a07f20bec1b50416017c0be833b086d05f60da820b086e07fc1c7830b00be019466880db04260dec56782010ab605f40db42138d4e0e6c50b800d0ad907fe85a839503be10ea0dac20b00ca07fa0d8c20b00ca06c40da81ff8fae14144d741fda02a08820dacb9f0363082c032843303c642d41cb81b102de1a1c11241b1886642d421b80ed0b2e051c02f82250d1a1df20d2d165210610ea0d1c6d911890686340837a833f16bc2d988111ee214dc5e6419981da44920c5c2f9165618942c8418388a616f20afc06f03b207fa095c68f203d014622a85eb0f01000e08f81a50012000c88486ad023e057c11d80510cb5000e0af83f3023e2d8404f84db085613743d984d1119204ac6288d49000504ae08f809f09b623243d984dd08561d74001c12b08aa047c5d2914b16c22f4c004818322120c2c001418392423bdc17a803e82ff00e48a8865282d71b24377412b8256367c0afc0090ba50516353862d0a9904de09b821a82870124208408192d60204425413f881e06e424f413b899a2492087c4db1809042e81087588187362c3d6406b8d1e42ac03585130c1e185418a901b0636020c16b82d500c2018c061841b03c21bd2061c06301664784825829305ba128a035c06b03c21cac04cc611214d020e80d89fa80d71a3c08f85ed027601ac33f80ed021e1b2c63b8d0480d717b434780990b96111416a866303820cd40358d7900c901ae2f68099088a172c16a81c105f2058c3da82d702be01ac0418e6520d6030c08587eb07b200c4436861108f61274863410b8132172c16a81c105ae3622061c05f021502660d982f90d1e17b4061810721aa0b4c62080990c220c34436822510c200fa061c1b90bda04ec14b86c10d1e42ac0614087810e172a041c5ed010604ee27080b10f69020e34790ab0bda04ec09f8cb7062a0a7c0418649042d04fe09d82d501060b5c10b808682771a3c0d882f9027600e42f7413b85f21a3c2f6810705a60a84855813b0c2219b4186886d044a399406788a121aa393209dc5ed090a1872087c7eb0166042a061c315013317b430e847b1639020605386ee80ff101c35d40799e3a39fc1578dec80030004384407780021c2a038c68306f5011620982a2808708742e18d571b6100c66f08de507c237b2016c5bd05a6187a013cedd0e5500962c68b9c801300940048bb6804b0094013864907be14dc30490f30bf1009e01380248053119479b4009804a00242e785b50cfe009e29b864907be1662004c02700ca009411b85530b9e14dc08f8bd30b3215cc0044027823e2f4c012895d0b9e08ec12085330ae616d2012c11f1852173c04f8bd316c2192c05086531dbe0bfc27c900512ba2ca42c68025140e2bc45e2866f0e9900963598258801309043598236800704ec0bf40018002000c0138a4a8003000c000802508e6050450f82e91451000e004800316290026000802508e6000c0188c52800700240c18003000200942398b0b005a309a012c0030012009401491eb17f100a600480431806009c0c18a36804f0504000c009004a00041c58001004a009c8168c030bfa0022013c18d001100060138071004e000c004802500022b1401480e301b60414022807708c62d3c6a484c1092a17a203bc4f109e613bc4e185d11395011600480e109ea03bc48f4029804e13c42778029008a01dc4e584510de901de0228003158a000401384f509e202040018ac5000200241fb842b1592184c1f08ade808b13cc491402980ee01140148003158a000401284f509e213bc4d689cb07fa01e42da4029804a009c21f800909e213cc03f89c109a22efc0148b4e80ff000c5628001004e13d4278807f010326ac281853c80ff01dc0228003158a000401284f107fa16d44928079897e009a022c045143101de0018ac5077a0022022c145156d009e0138ad508ca2aac56d82e91539010653d8b45113d00c61748b7e805b0ba45ba402780122cec012400389e6000c0208031005a1b4c3af8027148a317c3f4856504562c6a013c009004a009c03c80450001009e03c807100ee00942f58b2b004e010203cc031008211cc0a08099149501de0188041044600b4369875f08c60e742938adb0282292a038c025008a0022018c009006201c456d8003195e317a018c071000600940188c4d240a0002018c07100060024012803116762b52018c0411dea1b4c3af8071004a00c4231848314de2a72018c0250bd60104038877100622cac1f08ae5001101c6020847301322c840208473013229bc3af81430da62f4419c8667169501060218025000630240048041146e050455f8045806e480a020c043181e3bd4004876d0ef201e48708c02806300240c38ac88053030c012847b15a9009e0048187195e07f2010c02100e1000e0018009004a00c423184690052011404080c1004d00c6001800900821e443b58339008a010c6018abf167a050451b803101c204fa022c7910ed6000c012902d08ed010600184f509e213cc6dc80810892111c00380f30a1a176c1db87730ede1b743cf802509e613bc25a804101862afc559853b15b647fc3228a19156e3e8c8e182cb17c6)) (q (ReplayFast.packedGroup 6 0x184408384210e59069634890aa833f065c03282390e56047c0a3859701da019403081a50c220b241044197823e051c076806500c2065c11c86f5034a08240cf9124834b18bc342833e832f1bd408f8f7f0b2e065c17c866d0347068c14c81a50c921a120d2c36500de06520d1c11f0b2e03b47bf86910691065e03281df23ba1bd20c3c80710fa0a1444a417d94220f420bcc6f9018d05d626c872a80a70fac0294171a3fe144c9134005857a00120b2c2f90b2d058e71884b482b3109420b8804821b16ac884803d01aa043407985190a2a14742bb8d651be209b40d591dd02a70dbc03783f1026721b401f410d8b56175c884813302a626d40ac80b7061e04320acc153026644242d5865321220ea40d58e5a82a703542d5811f007a0422099d1090b5600f492240d5a21216ac01e85d701aa42bc219862703a903ce01e85d7173a02dc39f40d58b56175c884803d0aee2e7405b8598819b2d34824853d1b162fa40cb89ce814b34c471383ed1c89022610586bf044901060448e0500820e4400e4041819a38440528e0b0112381470780d51a4e1a7402040d59c1e0224702839101a902260448e11019b03346ee80d384820172044c0d3193202246ee87851b69034e1f68d27014a07ac70540a581e6381405285390265029670780d31a4e03cc7028413014a3842099c0d31a4e03cc8238e0481a7034c64c80cd07d63842069c0f31c0a104c0698ddc81e703cc1f38e1081e70fa469383db1c1215d418388fd057101062fd8e11008207ac64c40419c1a00740998e071b6a215407a8e090ad2452c2318e0d0bba00e4291878f0e22151c6e48bdb080a123c22580f3008104ce43f87c51a3a3772066cddd199a381470780cd1c1604cc08f8c8e819b383c0a9811f0b72377402e8ccd1c0a36d411c82e5009a381c0668e0907c6257469341538b2e0be434882911ab2380a099c3e907b6349c32e8e0881ab035400e40d381a638447058e0f07d6349c052d1eb014a0072069ce0f1c16034c118805b0f92090440940d587ca0fb41f58e091c0a382c08c80f51c1a054470340a58bf6194c31f8e0b0b7e160c2ec89d88113022423180a51c0a0fb41f083e71a4e382470581870d2902963f9801c8113118c2fd808908ce383408c8e0907ca452c693408988c6381411983ed07c20f9c6938e09030e382a038c06f00390176099805d0112228a02ec05d0b7201c432c80650ff604cc855805f0266029403884ad00ba01c413b896c814b2abc89280b114420c5a038cc0509b601742dc813300e202948418065044a42d40f1805f036e0c641bd80d505b206b48928c7081ab42d40f18b33040101c6602807100ba029414185b90e9213647d8407180e20294032898480e3029409990b52106017c18b822505b601c430d847b08c2431a052c133216a22bc05288b101aa229c2ff861b022a474400e40d580ca0294458805d0b72054c07788a50e1e12ec06a4153814a22c402e88af0d8a04cc85a83470b7220340e684db10d613343f0830102e222a206ac4cd1151029645784b10fc50176451813300be022402e80a512ae03541af835d12b221ac0a981c5129a12ac8408ca31291054e099808900ba029492140d58266022402e80a512ae42d48c440a5814a04cc044805f210642d418b835f02a5017602e886b01aa04cc02f905901120c5c17c815385a2174a06ac13300ba21ac044895723124a8c4ab405d82a6017409980a502de09d2052c13301121caa02ec153105604cc044805d014a141491e40a590562064099805f014a40cc13890d3247a420c85a8a21118a24dc05480d4814b04cc052923d01ab241c0a590b5068e104c41581c70122035437586fd23d9054e08f8928826704cc08f836a821b174c136857708124012084c92d10d624340ba8820817f015408f815d22b501562cb886e807b1cec1914015841601940f4820b00ca1fec105801501120e3c02a835d021204340d980bf007a16f2086c20b002a0e3c3948edf17fa00f2084c5f5198e1ca201ec20b002a0e3c02a835f02b20d7403281090e5214b435483311666081c8198351065a06e423d8485021a43ec04f803c821319241af835d0666058c1bd8f0309d1015600a838f041602240a9810902ca16f410582f9002a0e3c02a81b31f5605e4394405582fa01540c0417d85f217041038179a17213541a841658416022400a838f02120be481381790e5214b42c2855b040e42e40b28351237a3de41794165841600541c78089021205e476f87288213054c1b6888d021216f435a806f142e2962084c64900e2182430790ca817f1ad459185c11f4a0afa00ac08904160e5488381ab002a089405f86b51646081c08482be817f031c5748042816b0b0c1564015872a069c1058225016a080c10085190026005412982fc816b082c1128395034e441c85a80b5017e081c00a82fd14da2ca41ad90db09cd02fe11283950356153c5dc903309ee14fa044c20b00ca05f411280bf00be068c462902709fa02241ca81a70356077c40c90af1cbe16043fe81a50a3e05942db41a5844a082c813805f0c561b3c2db4089a04e017c1c781a51cbe080c2ad839b0a3206cc04441a5918a0d7c0d290af02b3080c2ad81591a8d06962c0903106621ca20d1c05f0c5e076c18584a10986202c038905916f502fe0be85a90bae) (q (ReplayFast.packedGroup 6 0x12cc08881c5124e249435e8619099a01c2031c05d11fe1784030c05d00be12e4557806100c6019c333807d062a1a3c855406780c6018417c805f155e079c02e84b922ca35641e4406380c210bc03082f900ba017c55780b103c21364034892100c61c7c0334069955e07dc892824100fa1b046a1406180d2018403d872a80c301a4395805100d2018402e805f155e079c25c811f01de24ac494892d0792247c8e483f10e8e13443a7892480f700d4841406980d2017402f8aaf03ee4494028807b0dd201f203dc05101a501a6058815f124201748ef805f155e019c034886b02260fc40678ef3092d01a602e805f016232b404b806922a201f40bf406983b202c455781f5195a2b9c08289210332047c3a2406780ba477c3338ebf022a0102030c05f00ba12e447a4035806a477c022c30b002a228a01ac72b023e018485a803504161c3c02e8e7d03d2077c18b82d30dbe321c15886c301fa294c296807f0d0607a4105831705a6017430d8489190d00d601a90791cca42d40ef88a30612098c11d83830d1e083a01ad0b5023e141407080e9006a01743878094806b42d40c8886b04c623bc34784cd124a24ac0e2892c803327dc00c84872301006601a8061199a011485a80190bb217840634019a302011426c801900ce189c05f4067999a006435e8436808b006466680450866102a01ad181090e00d41d2853b0571006600c918123fe145401a805100ce04b4827804b01ba0f5c2668026803347fc00c83fd0a76017c787853b00be33340808da08033333408e80190b52314402f8c4f17f6276200cc06900f600d48ff85150272013c0b880190b3604b4059872501be0dfc84641398dca1d6c5d3411da3d601a68c091ff0a7601a4243803f023a10847e482c71d5104768ff853b2302121c15c80690a0a019411a8d73210a05e2085c05d00ad03ee01f8d1305760a9474240dd809e050a02bc0571bce042c07d8f5f13ee015c06e8e791e8222f408e8667044a303208ec0571bce042e0a08ce281f7015c60c8de680af042c78880fb090e015c07d410ba05a03ee08580fb1cf230347a0410b841601944d240fb82163d0455c84651eb203ec0858ab91e8211945608f588217042c7af84671eb204648ea8caf12e1042e23186a281f727e41cc40dd81ba379a072d0c30c7e06ba06ecf27057639e203bc0770e66097206cc68b0ca605d43458278813302346ac405180c2014485b809880c3018404cc0510e55023617c8ef680c30184032830f0cce023402f8aaf08a5023608f80510842041c7ae842f13c101863368065061e199c1758051082610cc842806103ae047c47c827b122d018606e80e505f2199c0288433210a19b4032830f020e018467c80990c96314434981450c5a0d946c88ee70e2e0d143104051820e01940f0808d00a203648c0806f01f6042c187866d1692446c06e88b719f2140408e868f0b6a017c021411d9ae601bc0d2903d098a17340ca410b81b2301207dc0d923020144083806502a6323407d80e10a0903ee30d84e900de21b400e8579098e451a06cc051011a0784083806500c6047c06c8c8d216a0c240cf84d9099a03ec0f7911b1446038406e850110d6042c5078a1107a204442bc410b90d61efc08885870fda007207dc0d900ca323486340d989b2014488d836f10d6078406e845d07e2044401f4051834e0be404681e100ca0184031831d09b6057c8c084d108de03644118051061a04e430d83bb0dcd01468c0815f1ae60234083811f062a03ec1a88649209601445528745124103ee046831502be199c03280611e1231445c38aaf0305036626882f9191a055c184861b11ee1fbc68b810500be0f72046c1e100ca0184031808d01f60554085811d08de064c26d917d0372036208ec08d032e420c7c3810b1ae640f403280fb020e018c08e8759037a136c02f8c0510160bb208ec4db0745042e0d380fba106065c1b783f100ca018c0f0808d01f649dc01f40fba4d60df408e80fb03660366058824e811b068c06c8d73032e420c03281e1020e01840318155225e0374139819306ce136c8c084d1035a33740468345217e042a0d6c075035a074417087ba835b0d9c7748bc88327136c0c940d981b2136c0d1c1972106047c1f8836f019602fa06cc0d901c2065c841810702be069c1b781a2834f038489741a3823e0fc401f8c4f1129065e032806305f2067c84184d9032e194c0d141978d1e019403182f9033e133c0d381970fea152c26c82f9020e06964368578834721b49378040832f01940318107034e0be40cf81f30346065c2f6860d10da06920d3c4d90745068e032806100c6113c17c819f0346069426c886c834b00fc14a8040834707846bd8444832f0184031844f033e132462e819503f6115a083c06500c6047c2cb82f9020e1a443458cca820f047c2cb81a500ca018c08f859705f2041c0cf8691032d067e0f08d7b06f9065e08f8f7f0b2e051c0838197062a068c0cf81948347019403080ed00c6113c0f0837505ae188c06e80d916860f020cfc197023e359a0cbc107023e165c17c8f7f00ca0c3c33684d90345041e08f859705f23dfc0cb819f020e0374072845d0e5619b430885010d220652083c11f0b2e03b47bf806500c2018c0838321089e10846b389de820f067c0cb811f0b2e03b47bf866d0d22) (ReplayFast.packedGroup 6 0x2408f84dd215a32aa04dc86b017e014405c8009023e32ac85684d901362484089868904ad02fe01b88a2817300dc02887fa80ab047c0a1403780a2090402a805100fa08ec06d807b0172114c18a808305b200dc021868f104502e6028805500f6094202ac05100fa036c0f0807b023e0c342e580c100aa0184095804280ab08ec22980b904fe407c77b8054817308ec50e8a3d0c6102de00480ce816b0c3c82f406d80120902035c0291241012e12d8fdd08ea389a023c06b00b901161c9830f008900ce2678780805b42bc104400d812616944e4400980122d5405a82f91586491401980090a7243cc106804b00da333411d800d0d61002600480b505f22b0c92280bf016e011c025806d006600b405c914d132d02e605a818d060e031a016cd5105f216e4105914d1e8e3da4740802f03ca1c5436a91a916ae3b947a7820905b20efc01683ff030902de019811f17a60032004c06d0066011c05a82f915864914025811f00120c3405f800d041208ec8d5875b0501011e05a82f9009601b40238032809702d417c8033009622e42bb83292229012e05b806d0066047c11a804b021a034a05bd0af0aee02d417c83290097445401940498aee3b9c3bf86f2808f019c1878452801b004c00680471c6a012481b8033173e29aa024c033008e02d4219862706e5011e0368033008e08ec0fa81f9016a0be492285a9086a02dc40e4047809e01b405c830d002608d4024804b05960c246de80b505f218645618033024246cc036820b1b2a07740338e3510b61d5c064890b008e15bc77d40b98092012c05a80b903ba136c8978111030206140c58194817300cc027804b016a0be49228ac3017e02e45b68c29039102e61948575017102fe8918629163102e62e780dd086502d601980bf0b1e163403680b90196173c07b80b5200a0c5409c84a2819701bc08f809f0bae16a402f805702ba0de408a8d22816b02d405fc06d019600cc18780670066047c05f85cf00da032c18785f3013e05748a68d6c819700cc08f8108817f00cc05f85d7173e16a40a940bf8066175c02f850507e20dbc05f406b861e0512019c0e90066032c2f0806b021d032e05a859680d700cc074843c806701b4085853701da00cc0748433215e00d42cb868518b201ac32483150e4e21e2019c06d020e01f4075803501da00cc068868d00d6032c7cf804281d7014407540ef8a3607ec07740479e623b6c7898f391e7a011c2a281f10bbe149491b40e98b2e136407485370b2e416c26e811b0a7202d403781471ab233ba0a3cf01018d046e0748537021503a62cb868b01d2042e036805100f903a62ca859709ba44fc82d809f216a042c21b80e91ca642bc37c815d1abd042e2ca85750b2e137404f84d9226229ac82d90b5227e45d439040b5917623fc03640a181721bd2036c05d0142042c26e80b5028e046c0ad913100da01bc6c08d1682b7028426c810a8237042c05084d9016a0174050810b09ba44c403786b90c920d82036c09f00da1aac3c5828f1911042e2cb80b581420bbc2e780b5114502860508147087a056c08540a182b601740508056816b019402e8225016a046a050c0a102ca046e08d831682cb0194050816d02b601740b280b585b60b4c1ef83290aa618dc05a826882db0894050c15b00ba0594050816d0b1a17e4256416d814216641ef8ca3083905962e7805682bf013c2a6415b92aa051c59a84131a81055e6858852828f055c032811f01d6051c0ad41578066047c0ab415b806a03b420982eb0b06335411288d500ba22841c6889a828f01947328d0b01da051c1a186d11d2607840134157828e453c032803502aa081450b86b904a1055611288a282a7255402b414580c602c20a1c0d90b2d03360668310827b006c8be402980523cba09cd049169a124c3198a0513de1ffc4e7411d806a459208dc0150621044642d86e2821f2cd402b40b5816a4072061c47b01850416315865081fb10640b640f9978a0dea079c6a70ae103be289855681d315dc0ad4037806e1c3206ac43d00ad034e2f3873881930d341b3403d806a0c52019c11f02c9001677e8005054e3a0200dc0c901be0324019805d0482006c12887aa803700cc02e824101a6046c23180c900be00ec01b801b0c760c3406a803d0bc1035602e823b03ce0904175886b07e20dbc06a8cb521e2351206ac05d041630344458cfb1f6e207c40d882f027a129c1b185430ea9034e06980e90192017401980d50e720c9206ac4b101a603a4064805d00661ce460e40d381a6017403780e9019200cc006823b01de03542f040ef80be1be45f08a1d0a3203ca074c0d300ba00cc01b8e6500c201f403781d905f20d44318861a81c3178406fc06108a5034e02e803304810326019805d01920902067d0830e55032602e8033001a0c3c18480c904761cac35e90b502de41a2064c05d06120c3c105805f007600dc00780cf00c642d433b905b23a233b423184cd019239643a08c0d056235c2067c05d061e1b0c06790b51a6e017c02e8033007600dc007800d20b6474467684d911e2180472c80f90d6208ea067c05d061e1b0c058cd370dfe48f204bcc651c5a11d47f3408b80de0be4201407f98a216b42d8840880e316ac2d385a9115633c200cc019011501a685f837a80cf019c087872a80cf21ac495892d229a)))) (q (q (ReplayFast.packedGroup 6 0x24c013828702ba208443580171a7e35a42d385a900aa104c10585b9038e012437680d702921bac22d86fd1ac610c40b940278126021485a834700aa27a401285d30b52104c8848013023e005c018867501220124376814b1316263c4c684cd0962009a049c08513d2004c81285ba810b047c012857e8107009408f857f05f2047c00b84d900de057404f886d1a45004e012811f002615fa03fc41300a901f6037813280270094191805500fa047c08481dd00fa01fc01285d509a2004c0018025002e2ecc012909280ff047c26d810880fb009408f91dd03c615fa03dcb3501a901de006843c80e700340274069802e39c2030c0171e7101662198055804a176201fc0250b2d00f61bb8076804b0094209803d00122db432880550b52365401f405580aa25540124055804a104c177403f827e27c2012c03f009e015408f8009004a10ac05088c880ab00fc2d4803d00b2104405d8775023e002402a8651020a18bc104823911910156004803f0b5200f402c8411035642443ba811f0b7217cc030805508a649bc7908f291e5a3364687897716190186004803f0176047c8d5806680b315d4194804e807f013c01f80090866420c08f83730c4e0422027c01700ad012605380a912c900f608f80091192002402782e70b52012420f8639007a06ec0304049880a01a201ec009009e0b9c6aa8049007a03bc82490531b4e17dc02c851f0aea1bcc0d9866b053901660048b6d026a047c29b824123560ae2027c03d023e01a42aa84050d3648e413585a9017a15dc32f83290de6002456182650262090201ec03d00da013c039811f00121a5c03d80690aaa101434d8059157a365482487f714f609ac1da919f049646ac6ea86f480f703cc31b4073801201cc01e807b080a08fa03dd2271a76057a039c03d0b9e01cc31b806080e718d438283290aee002431c826b047100f6032803c80d3002411c40598d3616a4249863700b20024328811f0482413c4e880090c32019e00b861e80c30f7c1944055999a01060048bee806f03ec14a804105820aac7414017802e037c08e8017802e00dc02e40178bc2005c02e4037802e114c2d580370ba600fe00480d8806f114c0868066804f261c0cd8978802f005c0138a07191a072c410892710d62d044964027802e02dc35e4017804e00dc00b8927216a0d7c1ae892b10d624b40e2813b1809005e01b8017120200fc43588211256031447a403f85f216ea01bc027191a249a00bc027024e0c248418016804f191c8ee81ab035200dc27f805f04fa09c434d8026806f017c13e803700c61cac1088068806f09f46aa88f5210a079c64690b512560d1c8e484b10e8624843e984d9215a24b48a6867a806320d442788390336214200bc82913a50036041803f00c200dc02a800d002e01fc039808500f60be403e84e30e0200c203dc07300fe005c49e4073807e01cc0308037023a0154006805100f6428c042848d09a6024c0ce809b037a0cac2de83270dc20d9204dc11d00a200fc0ce806101b6038c2de80c7060a1ffa049c06100a21f42042c07b1f3e018402a800d1b1a047401f8051045d01fe039806108261cba01fc07300c2104c041872f006e01fc17c861100de01cc00b807d21461a3c01f408385f601ca03fc0170e5501f608a873680f70be401b4073823a2432030c11d023e24a400b8061014600dc17c886500e612a448984b3095e246c756893e80e70bec0f64037823a037c08e8ebf00e60154795811f1252047400b8413006e472a039c2eb023a005c21140558012015201ec0090ff500de2c480358e5e2472019ce7f1ed60b1c6f6400d802e10cc01982eb006a00dc03991eb08fe1fcc03f85b50caa18442fd8017086602cc02882b3195a342c1f881c310a6005c01e800c80e700dc019803500a201f433e403d8126272463080170826047c2c4828d13a500de019803500a212dc01b847f002e21da01bc03d006701445f74017802e01441208033002e02fc03d842d00a2104c08f8f81006e04dc25184d908a601cc4ce89d9136202e44ed407388a612ac4d48967132a27142d1833c806f3e04229811f11aa230446586cd039e167c26c88d8806718ec03d80bf08a6005c01b842d00a20d4c05783c3006639bc66c8d191e4500ce03d8ebe802f10b403d80bf002e014403e8453006e0e440048033037a01cc8bd861b099e0f42039c4d9099a05f2019c42d00f602fc00b805100fa00cc2298037072200240f0830d0c9206f40e8857d07aa3a240b040338066014403d842d062a020c4e7403380a2005c03e80bf006e0784216811f0c9201cc1bd803308f638e422a403399fe1adc575803305e101ce03e811f0c9233e40ab847b097e203c17840178136078400b807b1e120fd423d80cc802f047c21680bf002e01cc1a5800900f6114c042847b04dd021601b8641037901ce23c8b5906ad005e03d8017072209ba00bc42d03c2026c05684cd0192004e03984c507a60c9c04281c10026005c07c40c980f602fc2298009006e06f2056c92103c200dc02880c9015a039a064c09b00f610b4064826f0cd20f34028807b006e02fc13781e10012032c0bb874a8197002403784dd02f60d44368817711a5032603d87f304dd02fe01b81e100a2258205cc1cf0b3d026e03d831a806f00dc02e811f1252014405c80bf0136) (ReplayFast.packedGroup 6 0xf9402b802f003e08ac60087130e321c5436987c30daa0adc019811901ea3d2c7a7863f0bba119c2b18589075900ce0a0897d1bc9007e01783e50722007c01982470232338200fc02f07d6015c1f28391003e00e4163803b19c203d466f403ba3fe25f4092403999d63d3c03a8f56803f0e44006800b02a225f400f40339eca3394018d1ff12fa0b1c092402f87d6015c1f28391001a002c0178e81065e39dc07a8e74805f046473b400b801640b44fb8094801735a473e805300ae02bc75387130f1e048c00581191ec23da416384671bd60e9c01d848722fa3c6a006c003007200341d184db01310096001802500b900ae0018005215a001a012c0e100c6281c05840238006011c0704021800a001a00fc61f018e007c7a38009000e0fb404d8d6c803f3da430f8009000e007c02b861f0012001c0638f69013635b40108e81044e009467580891d4e1c5436a92210045009630f8009000e031c7b4809b1ada008474084ed0aba03d41f28f568043343c00280c701360082011c0310ab900860018d6d003a3a040158f69000e14ac00f8057125201842ac83ef03ca1c4c36983e51eae03d47a78e9b076633ac3338c16803f000c2df89288027000c0064007802633a40118f45000e00c47a640078006008c7a28f6700423dac31f801f0a8a009423184811ec6177400384ff0019001e2488163096a001c8cd879a804b008c7a28013230233a2010c02300423d12011c0231ed639fc0098ce9003e0194902820b14f23d8a011ce7f005e004c674847100463b8c032820b1ece151c07240239cfe004c6748667057a3caa010d02d003d004e00f897d0025007e6f6801f028233a200fcded004201e43338ee300ca082c00f80311e9a00cc05183691f463d8c16582f6803f37b47a28473003d008679582bb1cfd007e032820b181a39fa009cf451cfe14d40098ded003e1d9c38e8e7f0a6a008c02d8cab03c9004e0128f6b0026053c0608af4802700947b58f451cfe14d40de801314de1d9c38e8bfd1e760aa401082b51e3a3b8c5488f2a804b3d1473f8c3b08e21d7c3b187610da61e7c36a857b1ad624d40de82c31e76063c01f8f63004a3d9a01fc47d01590096001863f009a1c0c7718f4d158e0fdc2478c4500a1004e23884651ed627e47b140038082004c02e803f000600940508ce919c20f94641403f802600fc03881548007000c020c01300c9000e02a804117de026c0018059216a004c18d403d8de21b1c20081c0806f00043f7804b045a133c03b400180021a3c30882f900f90006304860f000243cc86587eb0b3a1abc03382f9008a02a401b8355069e010c26784a5007a0214024808300d202341bb814d078a02ac061849d025201fc20b8706807b019c08b83550c1e182400087eb0d5e1a3c01e8073018601b44cf407380ce045c1aa860f0c1200043f586af0d1e03f401e89a1018601b624e86791a3d010e01b8355008a06fc033403785f2019c01b84af111100de17c80670c1e182400087eb21e60114308868f0d1601bc8658865008618ec2678d09006e21ec44c889110ea01cc44a80c3078a106471d8e3f0fb61cd4221800b0a4615ac506403785f218243078001219643cc43287eb016e00da021c20b0d5e1944112831105a6010a022c68f0089000634786810b6a0e4c17c90a3000100f61a7898301fa2602000c60f0d020dec786862d10161a2c34780670c12184417c8e530692090c2c0824d02ce02ec43588e506e2023c05488f312262454053812f029a000401e87a50881019e3088920809b18fc10f4041804a1e0a01fc0250ba5009e17c808b04aa3bec883890a800b009c0268009002e001201bc06100ad009e01f82f9006e1ad40138040806f0134004803f0d1a00da026c0c500da0a6c2f88fa3004a002405f90830c9e013411c822511ae0dac687404d818a01b40048fa317de0024026802700cd01b60048a43014601b2062c0091486002412080c5009a0b7c0048025004e005c342861e818b002420f89a303e608f410d8458817f00942108077009d02f626e809880f7040c6d8400d801a01ea023c00d008d02ee0068be08163003405840b9801a336a05bc00d02b102ce0068186815f003407f40ad801a0a3a054c00d1005028e006875a8143003431e409f801a3c0204dc00d21890266006809e81270034417408f801a207a046c00d106d021600688308107003441d4081801a211203fc00d108101ce006880880d3003441e4061801a10da028c00d0871012641f800d801a047c2108072801b003488d403180a204b2013c0512355004e0129109002624ac034811f0026009c1c0926f00c20d1c03f8031010a1d4c3e984b1009101a6018808101090126300865709a2136c4db403180aa104c0098027070249bc08f801702ba0124166872f006101260138381023e0574009926f004a17540244061804e01a4030407f802e0e1c1c281d3109d0186030808f0026009c08f88211256239c364807f189501a61c0809880c3009c1c08093011a009c08f882103a6004c1c0926f002e24ac5fb87510e62239c053820b0b7201840348529010630bc38a86d50abe46a42a0825e8127009c1c08d590106047c0ae4083802e357a024c017104224ac024816a810313744964031802e0202013c083121a021485a834703c600942e99109023e)) (q (ReplayFast.packedGroup 4 0x2f46814009804201bc43680090101003600b802a800f00340038019009d000e00180368043000c4dd401f800624a200dc003016500660018420802b000c0304009884a0292003c00d05f2002404c8225114608e411d802313ee001a006c00111d9002600484d9000601da004c00300ee00048bd809d03421bc43408bb9099e140c3fa83d1007a14b4171802c800f199c0018009126a104c00382eb044a24a42c48015001a21ac17c84db0fc203c405a8034802b000c0048007125216244968001180900360018009000e24a42c4800d08c601ec5268169012200643478092801b285400680250025003626d818d05f200244bd861b0c92006c00684d1060640b40de400d85f2186c00689b5061e0054482400d80060be4006800900361e1c003400d8bc6063c0068009031a006c08089f90379003617c861b0c92006c824849d1f5240b40d4800d121600a2006c01b001a328200dc18f00360be402f802509a2062200dc0030036480c17c861b0c92299c527917300ba281c09e85fb0682195405c809f15161294489400d85f2186c4bd8243031e009c0068fa9010e0cdc133880a801b063c121897b004e40b417c910706b62f5c77b806a801700841c8800d001634fc0068d6d003e00c4641401f828225f4691400b87220034005852307d6) (q (ReplayFast.packedGroup 2 0x38a400b83c7015a3042001c4cf09b20e8447083a30a2a145c007801107ae117c71d8d3307ca3922000c00900023c2400a821509b2248400b800909b2104c00580028013002400584d909ba01bc282801b000a49fc00f400989b213740028019013201bc004897f012e012c238847507d634aa00cc005000e) (ReplayFast.packedGroup 1 0xb8013001a27fc26c84dd10da002400280bd002a133c28184d909ba00040018579000e02741fd801d0ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31987 : (runProg 6 (evenMask 217) (s31987,get4 s31987 0) p31987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h110 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u26 := (R (R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4752 u22 22) u86 86),(R Z7830 u116 116),(R u1 Z3 1)⟩,⟨(R Z964 u81 81),Z5859,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2015,Z6540,Z2015,Z2015⟩,⟨(R u26 Z2978 26),Z7106,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5149 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z6067,Z1200,Z1200⟩,⟨Z2171,(R Z6714 u82 82),Z2171,Z2171⟩,⟨(R u110 Z3209 110),(R (R Z7214 u82 82) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u12 Z1410 12) 26),(R Z6192 u82 82),(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R Z2478 u46 46),Z6840,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3455,(R Z7431 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u110 Z707 110),Z5655,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1606,(R Z6376 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2745 113),Z6981,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,Z7589,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,(R Z5964 u82 82),Z981,Z981⟩,⟨(R u38 Z2044 38),Z6579,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3017 u90 90),Z7126,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5197 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1289 26),Z6106,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2241,Z6740,Z2241,Z2241⟩,⟨(R u63 Z3242 63),(R Z7236 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1456,(R (R Z6223 u82 82) u116 116),Z1456,Z1456⟩,⟨Z2541,Z6886,Z2541,Z2541⟩,⟨Z3501,(R Z7502 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z737 15),Z5738,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6411,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u63 Z2815 63),Z7015,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3730,(R Z7649 u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4856,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6003,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2084,(R Z6620 u116 116),Z2084,Z2084⟩,⟨Z3086,Z7151,Z3086,Z3086⟩⟩,⟨⟨Z353,(R (R Z5258 u36 36) u100 100),Z353,Z353⟩,⟨(R u26 Z1305 26),Z6132,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2328 110),(R Z6762 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3267 63),(R Z7264 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5401 u22 22) u86 86),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R u49 Z2595 49),(R Z6904 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R Z7524 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5774 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6454,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2872,(R (R Z7050 u82 82) u116 116),Z2872,Z2872⟩,⟨Z3773,Z7710,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z173,(R (R Z5057 u22 22) u86 86),Z173,Z173⟩,⟨Z1155,(R Z6034 u82 82),Z1155,Z1155⟩,⟨(R Z2135 u97 97),(R Z6664 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3153 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z392,(R (R Z5314 u22 22) u86 86),Z392,Z392⟩,⟨Z1383,Z6164,Z1383,Z1383⟩,⟨(R u110 (R Z2395 u102 102) 110),(R Z6798 u88 88),(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨Z3357,(R (R Z7317 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),Z5460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6346,Z1536,Z1536⟩,⟨(R Z2671 u36 36),(R Z6949 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3633,(R (R Z7554 u88 88) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z793 79),Z5825,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1930 38),Z6496,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2926 49),(R Z7085 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3847,Z7758,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u81 81),Z5874,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2024,Z6547,Z2024,Z2024⟩,⟨Z2992,Z7110,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5153 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1204 u22 22),Z6079,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u110 Z2181 110),(R Z6728 u116 116),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u110 Z3213 110),(R Z7218 u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5361 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,(R Z6198 u82 82),Z1425,Z1425⟩,⟨(R u49 Z2511 49),Z6847,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z7459,Z3462,Z3462⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5666 u36 36) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1629,(R (R Z6390 u88 88) u116 116),Z1629,Z1629⟩,⟨(R u38 Z2767 38),Z6991,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3690,Z7596,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4795 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z5975 u88 88),Z985,Z985⟩,⟨(R Z2055 u36 36),(R Z6592 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3045 127),Z7131,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5203 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),(R Z6114 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6747,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3254 127),(R Z7241 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),Z512,Z512⟩,⟨Z1478,(R Z6228 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2545 49),Z6890,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,(R (R Z7509 u88 88) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5762 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6419,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7026,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z7665,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4863 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1049 u17 17),(R Z6018 u116 116),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2105 u33 33),Z6627,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3101,Z7161,Z3101,Z3101⟩⟩,⟨⟨Z364,Z5266,Z364,Z364⟩,⟨(R u26 Z1314 26),Z6139,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2341,Z6767,Z2341,Z2341⟩,⟨(R u63 Z3271 63),(R Z7271 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R (R Z5405 u22 22) u86 86),Z618,Z618⟩,⟨(R u26 Z1501 26),Z6272,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2608 49),(R Z6909 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3579,(R Z7532 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5778 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1879 38),Z6468,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2880,Z7056,Z2880,Z2880⟩,⟨Z3795,Z7717,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5077 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,Z6043,Z1174,Z1174⟩,⟨(R u44 Z2140 44),Z6671,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3164 127),(R Z7190 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z401,(R (R Z5320 u22 22) u86 86),Z401,Z401⟩,⟨Z1393,(R Z6170 u82 82),Z1393,Z1393⟩,⟨(R u110 (R Z2399 u102 102) 110),(R Z6804 u88 88),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3392,(R Z7329 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z688,(R (R Z5468 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1549 u90 90),(R Z6354 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2706 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7565 u88 88) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z922,Z5835,Z922,Z922⟩,⟨(R u38 Z1937 38),Z6510,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),(R Z7089 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3866,(R Z7773 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z5954,Z973,Z973⟩,⟨Z2029,(R Z6560 u116 116),Z2029,Z2029⟩,⟨Z3003,Z7116,Z3003,Z3003⟩⟩,⟨⟨(R u38 Z262 38),Z5169,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1248,(R Z6092 u116 116),Z1248,Z1248⟩,⟨(R u44 Z2191 44),Z6732,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u110 Z3223 110),(R (R Z7224 u82 82) u116 116),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5366 u22 22) u86 86),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6203 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6862,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3467,(R Z7489 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z5709 u36 36) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1653 u88 88),(R Z6396 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2800 u102 102),Z6995,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3699,Z7622,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4802,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5986,Z989,Z989⟩,⟨Z2076,Z6598,Z2076,Z2076⟩,⟨(R u127 Z3056 127),Z7137,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5207 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1297 26),Z6118,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6751 u82 82),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3258 127),(R Z7249 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5391 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R Z6240 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2549 49),Z6894,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7513 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5766 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6438 u116 116),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z7039 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R Z7685 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4867 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6023,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2110,(R Z6642 u116 116),Z2110,Z2110⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7172,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z369,(R (R Z5272 u36 36) u100 100),Z369,Z369⟩,⟨Z1366,Z6144,Z1366,Z1366⟩,⟨(R u110 Z2378 110),(R Z6790 u116 116),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3317,(R Z7282 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5412 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),Z6291,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2634 113),(R Z6916 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7539 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5782 u36 36) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6483 u116 116),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2906 u116 116) u128 128),Z7066,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩,⟨Z3813,Z7741,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,(R (R Z5086 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1180 u88 88),Z6051,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2150 44),(R Z6704 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3177,(R (R Z7204 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5326 u22 22) u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1400 12),(R Z6176 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6815 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3403,(R Z7359 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R Z695 u46 46),Z5503,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2727 113),Z6961,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,Z7576,Z3649,Z3649⟩⟩,⟨⟨(R Z941 u17 17),Z5841,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1978,Z6530,Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7096,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3875,(R Z7794 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4784 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z977,Z5959,Z977,Z977⟩,⟨(R u38 Z2034 38),Z6566,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3013 u90 90),Z7120,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z294 u86 86),Z5184,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6100,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),Z6736,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7228 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z492,(R (R Z5370 u22 22) u86 86),Z492,Z492⟩,⟨(R Z1445 u76 76),(R Z6210 u82 82),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2530 113),(R Z6881 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7494 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5713 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7006 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3706,(R Z7640 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4839 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5992,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2080 u102 102),Z6607,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3063 127),Z7145,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z5236,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),Z6126,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2318 u46 46),(R Z6755 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3262 127),(R Z7256 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5395 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z6248,Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3546,(R (R Z7519 u88 88) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5770 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z6445,Z1808,Z1808⟩,⟨Z2859,(R Z7043 u82 82),Z2859,Z2859⟩,⟨Z3765,Z7695,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4896,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z6028,Z1129,Z1129⟩,⟨(R Z2130 u97 97),Z6648,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3128 63),(R Z7177 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z380,(R (R Z5276 u36 36) u100 100),Z380,Z380⟩,⟨Z1375,(R Z6158 u116 116),Z1375,Z1375⟩,⟨(R u110 Z2386 110),(R Z6794 u88 88),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3325,(R Z7308 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5416 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z6310,Z1516,Z1516⟩,⟨Z2665,Z6945,Z2665,Z2665⟩,⟨Z3618,(R Z7546 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5786 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),Z6490,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z7081,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩,⟨Z3830,(R Z7751 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5128 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1190,Z6060,Z1190,Z1190⟩,⟨(R u110 Z2167 110),Z6710,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3201 u46 46),(R (R Z7208 u82 82) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z429,(R (R Z5348 u22 22) u86 86),Z429,Z429⟩,⟨(R u26 Z1405 26),(R Z6184 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7395 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z703,(R (R Z5610 u36 36) u100 100),Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2738 113),Z6972,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨Z951,Z5853,Z951,Z951⟩,⟨Z2006,Z6535,Z2006,Z2006⟩,⟨Z2961,Z7100,Z2961,Z2961⟩,⟨Z3881,(R Z7805 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4757,(R Z7831 u116 116),(R u1 Z5 1)⟩,⟨(R Z965 u81 81),Z5860,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2016,Z6543,Z2016,Z2016⟩,⟨(R u26 Z2981 26),Z7107,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5150 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z6068,Z1201,Z1201⟩,⟨Z2172,(R Z6717 u88 88),Z2172,Z2172⟩,⟨Z3210,(R Z7215 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5356 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1411 12),(R Z6194 u82 82),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u110 Z2495 110),Z6842,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3456,Z7432,Z3456,Z3456⟩⟩,⟨⟨Z708,Z5658,Z708,Z708⟩,⟨Z1617,(R Z6378 u88 88),Z1617,Z1617⟩,⟨Z2753,Z6982,Z2753,Z2753⟩,⟨Z3686,Z7590,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4791 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5968,Z982,Z982⟩,⟨(R u38 Z2045 38),Z6580,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3025 63),Z7127,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1290 26),Z6107,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2245 44),Z6742,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3244 63),(R Z7237 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1464,(R (R Z6224 u82 82) u116 116),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z6887 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7503 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z739 15),Z5739,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6412,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R Z7019 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,Z7650,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4860 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z6006,Z1023,Z1023⟩,⟨Z2089,Z6623,Z2089,Z2089⟩,⟨(R u44 Z3087 44),(R Z7155 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z354,Z5261,Z354,Z354⟩,⟨(R u26 Z1306 26),Z6134,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u110 Z2329 110),(R Z6763 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3268 63),(R Z7265 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5402 u22 22) u86 86),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1497,Z6264,Z1497,Z1497⟩,⟨(R u49 Z2596 49),(R Z6905 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3574,(R (R Z7528 u88 88) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z5775 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1817 u97 97),Z6455,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2875,(R Z7051 u82 82),Z2875,Z2875⟩,⟨Z3774,Z7711,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z179,(R (R Z5063 u36 36) u100 100),Z179,Z179⟩,⟨Z1167,(R Z6035 u82 82),Z1167,Z1167⟩,⟨Z2136,Z6667,Z2136,Z2136⟩,⟨(R u127 Z3154 127),(R Z7186 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z394,(R (R Z5315 u22 22) u86 86),Z394,Z394⟩,⟨Z1387,Z6166,Z1387,Z1387⟩,⟨(R u110 (R Z2396 u102 102) 110),(R Z6799 u88 88),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3359,(R Z7318 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),Z5461,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z6347,Z1542,Z1542⟩,⟨(R Z2672 u36 36),(R Z6950 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3637,(R Z7555 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z794 79),Z5826,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1931 38),Z6500,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2929 49),(R Z7086 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3854,(R Z7766 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4766,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z970,Z5883,Z970,Z970⟩,⟨Z2025,Z6548,Z2025,Z2025⟩,⟨Z2994,Z7111,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5155 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),Z6080,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2182,Z6729,Z2182,Z2182⟩,⟨(R u110 Z3220 110),(R Z7219 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5362 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,(R Z6199 u82 82),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6854,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R Z7465 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z714,(R (R Z5667 u36 36) u100 100),Z714,Z714⟩,⟨Z1630,(R (R Z6391 u88 88) u116 116),Z1630,Z1630⟩,⟨(R Z2775 u22 22),Z6992,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3691,Z7604,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4796 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5976 u88 88),Z986,Z986⟩,⟨Z2064,Z6594,Z2064,Z2064⟩,⟨(R u127 Z3049 127),(R Z7134 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5204 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R Z6115 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6748 u82 82),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3255 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1479,(R Z6230 u82 82),Z1479,Z1479⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z7510 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5763 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6423,Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z7034 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R Z7670 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4864 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z6019 u116 116),Z1063,Z1063⟩,⟨(R Z2107 u33 33),Z6628,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7162,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z365,(R (R Z5269 u36 36) u100 100),Z365,Z365⟩,⟨Z1341,Z6140,Z1341,Z1341⟩,⟨Z2347,(R Z6776 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R (R Z7275 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5408 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z6283 u116 116),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z6910 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7533 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5779 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1897 u33 33),Z6471,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2883,Z7057,Z2883,Z2883⟩,⟨Z3797,(R Z7730 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z6046 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6672,Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R Z7200 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5323 u22 22) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,(R Z6172 u82 82),Z1394,Z1394⟩,⟨(R u110 (R Z2400 u102 102) 110),(R Z6805 u88 88),(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨Z3393,Z7331,Z3393,Z3393⟩⟩,⟨⟨Z692,(R (R Z5469 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1550 u86 86),(R Z6360 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2707 49),(R Z6957 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7566 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z927,Z5838,Z927,Z927⟩,⟨(R u38 Z1940 38),Z6512,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2946 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3868,Z7774,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4774 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z5955,Z974,Z974⟩,⟨Z2030,Z6562,Z2030,Z2030⟩,⟨Z3005,Z7117,Z3005,Z3005⟩⟩,⟨⟨(R Z268 u22 22),Z5174,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,Z6095,Z1273,Z1273⟩,⟨Z2229,Z6733,Z2229,Z2229⟩,⟨(R Z3225 u128 128),(R Z7225 u82 82),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5367 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1442 u90 90),(R Z6204 u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6866 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7490 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z718,(R (R Z5710 u36 36) u100 100),Z718,Z718⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6398 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2801 u86 86),(R Z6998 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3701,(R Z7630 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5988,Z990,Z990⟩,⟨(R (R Z2077 u100 100) u102 102),Z6599,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z3057 127),(R Z7142 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z5211,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1298 26),Z6119,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6752 u82 82),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3259 127),(R Z7250 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5392 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,Z6242,Z1483,Z1483⟩,⟨(R u49 Z2550 49),Z6895,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R Z7514 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5767 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6442,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2850 127),(R Z7040 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,Z7689,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6024,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2112,(R Z6643 u116 116),Z2112,Z2112⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7173 u82 82),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z372,(R (R Z5273 u36 36) u100 100),Z372,Z372⟩,⟨Z1369,Z6146,Z1369,Z1369⟩,⟨(R u110 Z2380 110),Z6791,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3318,(R (R Z7290 u82 82) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5413 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6292,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6922,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R (R Z7543 u88 88) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5783 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6486,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z7067,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩,⟨Z3823,(R Z7745 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5087 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,Z6052,Z1187,Z1187⟩,⟨(R u44 Z2151 44),(R Z6706 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3195,(R (R Z7205 u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z5341 u22 22) u86 86),Z406,Z406⟩,⟨Z1401,(R (R Z6178 u82 82) u88 88),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6817,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,(R Z7374 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5598 u36 36) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6968 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,Z7577,Z3651,Z3651⟩⟩,⟨⟨Z948,Z5843,Z948,Z948⟩,⟨Z2001,Z6531,Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3878,(R Z7795 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4786 u22 22) u86 86),Z35,Z35⟩,⟨Z978,Z5960,Z978,Z978⟩,⟨Z2038,Z6567,Z2038,Z2038⟩,⟨(R Z3014 u90 90),Z7121,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5193 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6102 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),Z6737,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7230 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z503,(R (R Z5371 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6211 u82 82),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6882 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7498 u88 88) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5714 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1730 38),Z6406,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7009,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3725,Z7642,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4851,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5994,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2081 u100 100),Z6608,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5237 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1302 26),Z6128,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2319 u46 46),(R Z6756 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7257 u82 82),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5398 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,Z6250,Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R Z6901 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,(R Z7520 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5771 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6446,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2860,(R Z7044 u82 82),Z2860,Z2860⟩,⟨Z3767,Z7696,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4899,Z141,Z141⟩,⟨Z1130,Z6030,Z1130,Z1130⟩,⟨(R Z2131 u97 97),Z6651,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3140 63),(R Z7178 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z383,Z5295,Z383,Z383⟩,⟨Z1376,(R Z6159 u116 116),Z1376,Z1376⟩,⟨(R u110 Z2387 110),(R Z6795 u88 88),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3327,(R Z7309 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5417 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),Z6311,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2668 u36 36),(R Z6946 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,(R (R Z7549 u88 88) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5788 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1925 38),Z6492,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,(R Z7082 u88 88),Z2912,Z2912⟩,⟨Z3831,Z7752,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5135,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z6062,Z1191,Z1191⟩,⟨(R u110 Z2168 110),Z6711,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3202 u46 46),(R (R Z7209 u82 82) u88 88),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5349 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1406 12) 26),(R Z6186 u82 82),(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6829,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7400 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z5614 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),Z6974,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7585 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z952,Z5855,Z952,Z952⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨Z2965,Z7101,Z2965,Z2965⟩,⟨Z3882,(R Z7815 u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4760,Z7832,(R u1 Z8 1)⟩,⟨(R Z966 u81 81),Z5864,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2019,Z6544,Z2019,Z2019⟩,⟨(R u26 Z2984 26),Z7108,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5151 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,Z6071,Z1202,Z1202⟩,⟨(R u110 Z2179 110),Z6721,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u110 Z3211 110),(R Z7216 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5359 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1413 12),(R Z6195 u82 82),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6845 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3458,(R Z7450 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u110 Z710 110),Z5660,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1627,(R Z6379 u88 88),Z1627,Z1627⟩,⟨Z2755,Z6984,Z2755,Z2755⟩,⟨Z3688,(R Z7594 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4792 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z5970,Z983,Z983⟩,⟨(R u38 Z2046 38),(R Z6590 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3031 63),Z7129,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R (R Z5200 u22 22) u86 86),Z300,Z300⟩,⟨(R u26 Z1291 26),Z6108,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6745 u116 116),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3247 63),(R Z7238 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1469,(R Z6226 u82 82),Z1469,Z1469⟩,⟨(R u49 Z2543 49),Z6888,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z7504 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),Z5747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6414,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z7020,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,Z7651,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4861 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6007,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2102,Z6624,Z2102,Z2102⟩,⟨(R u44 Z3091 44),Z7156,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z356,Z5264,Z356,Z356⟩,⟨(R u26 Z1307 26),Z6135,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 Z2330 110),(R Z6765 u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3269 63),(R (R Z7269 u82 82) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5403 u22 22) u86 86),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1499,Z6268,Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z6906 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7529 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5776 u36 36) u100 100),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1873 38),Z6456,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2877,(R Z7052 u82 82),Z2877,Z2877⟩,⟨Z3793,(R Z7715 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5073 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1168,(R Z6036 u82 82),Z1168,Z1168⟩,⟨(R u44 Z2138 44),Z6668,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3162 127),(R Z7187 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z397,(R (R Z5316 u22 22) u86 86),Z397,Z397⟩,⟨Z1390,Z6167,Z1390,Z1390⟩,⟨(R u110 Z2397 110),(R Z6800 u88 88),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3372,(R Z7319 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z669,(R (R Z5465 u36 36) u100 100),Z669,Z669⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6350 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2673 u36 36),(R Z6951 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3639,(R Z7556 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z5827,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u38 Z1934 38),Z6503,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2932 49),(R Z7087 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R Z7767 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4768 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5887 u82 82),Z971,Z971⟩,⟨Z2027,(R Z6558 u116 116),Z2027,Z2027⟩,⟨Z2997,Z7112,Z2997,Z2997⟩⟩,⟨⟨Z244,(R (R Z5156 u36 36) u100 100),Z244,Z244⟩,⟨Z1235,(R Z6090 u116 116),Z1235,Z1235⟩,⟨(R Z2186 u108 108),Z6730,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3221,(R Z7220 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z455,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),Z455,Z455⟩,⟨Z1429,(R Z6200 u82 82),Z1429,Z1429⟩,⟨(R u49 Z2515 49),(R Z6860 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7471 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z5670 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1631,(R Z6394 u88 88),Z1631,Z1631⟩,⟨Z2781,Z6993,Z2781,Z2781⟩,⟨Z3694,Z7611,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4797 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,Z5978,Z987,Z987⟩,⟨Z2065,Z6595,Z2065,Z2065⟩,⟨(R u127 Z3050 127),Z7135,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5205 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1295 26),(R Z6116 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2254 44),(R Z6749 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3256 127),(R Z7246 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1480,(R Z6231 u82 82),Z1480,Z1480⟩,⟨(R u49 Z2547 49),Z6892,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,(R Z7511 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5764 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,Z6426,Z1785,Z1785⟩,⟨(R u127 Z2846 127),(R Z7035 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,Z7671,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4865 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z6020 u116 116),Z1064,Z1064⟩,⟨(R Z2108 u33 33),Z6631,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7170 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z366,(R (R Z5270 u36 36) u100 100),Z366,Z366⟩,⟨Z1362,Z6142,Z1362,Z1362⟩,⟨(R u110 Z2375 110),Z6777,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3273 63),(R Z7276 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5409 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z6288,Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7537 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5780 u36 36) u100 100),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1911,Z6472,Z1911,Z1911⟩,⟨Z2884,Z7060,Z2884,Z2884⟩,⟨Z3799,(R Z7731 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5081 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z6048 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R Z6702 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5324 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 (R u12 Z1397 12) 26),(R Z6174 u82 82),(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3395,(R Z7340 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5471 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6362 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2718 49),(R Z6958 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩,⟨⟨Z936,Z5839,Z936,Z936⟩,⟨(R u38 Z1943 38),(R Z6522 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2947 113),(R Z7093 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3873,(R Z7779 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z5956,Z975,Z975⟩,⟨(R u38 Z2032 38),Z6563,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3008,Z7118,Z3008,Z3008⟩⟩,⟨⟨Z275,Z5175,Z275,Z275⟩,⟨Z1274,Z6098,Z1274,Z1274⟩,⟨Z2230,(R Z6734 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3232 63),(R Z7226 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5368 u22 22) u86 86),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6207 u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6867,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7491 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5711 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6399 u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6999,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3703,(R Z7631 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4828 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z5990,Z1004,Z1004⟩,⟨(R (R Z2078 u100 100) u102 102),Z6600,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3061 127),Z7143,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z5218,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),Z6120,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6753 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3260 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5393 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z6244,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6898 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z7515 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5768 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6443,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2852 127),(R Z7041 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,Z7691,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4887,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6026,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2121,(R Z6644 u116 116),Z2121,Z2121⟩,⟨Z3124,(R (R Z7174 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z375,(R (R Z5274 u36 36) u100 100),Z375,Z375⟩,⟨Z1370,Z6147,Z1370,Z1370⟩,⟨(R u110 Z2381 110),Z6792,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3320,(R (R Z7291 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5414 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z6296 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2636 113),(R Z6929 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7544 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5784 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6487,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7069,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3828,Z7746,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5099,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1188,Z6058,Z1188,Z1188⟩,⟨(R u44 Z2152 44),(R Z6707 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3199,(R (R Z7206 u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u12 Z1402 12),(R (R Z6180 u82 82) u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6822,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3433,(R Z7380 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z697 u46 46),Z5601,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),Z6970,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,Z7578,Z3661,Z3661⟩⟩,⟨⟨Z949,Z5847,Z949,Z949⟩,⟨Z2002,Z6532,Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z7098,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3879,(R Z7800 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z5962 u82 82),Z979,Z979⟩,⟨Z2039,Z6568,Z2039,Z2039⟩,⟨(R Z3015 u90 90),Z7122,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5195 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6103 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),Z6738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7231 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5372 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R Z6212 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6883,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7499 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5715 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6408,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2806,(R Z7013 u116 116),Z2806,Z2806⟩,⟨Z3726,Z7644,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4853,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5996,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6618 u116 116),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u44 Z3079 44),(R Z7149 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z346 79),Z5240,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),Z6130,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u110 Z2326 110),(R Z6757 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3265 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5399 u22 22) u86 86),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1494,Z6255,Z1494,Z1494⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6902 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3551,(R Z7521 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5772 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6448,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2870,(R Z7045 u82 82),Z2870,Z2870⟩,⟨Z3769,Z7703,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4901,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1153,Z6031,Z1153,Z1153⟩,⟨(R Z2133 u97 97),(R Z6662 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3151 127),(R Z7180 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z386,Z5307,Z386,Z386⟩,⟨Z1381,(R Z6160 u116 116),Z1381,Z1381⟩,⟨(R u110 Z2390 110),(R Z6796 u88 88),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3328,(R Z7310 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5454 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,Z6319,Z1529,Z1529⟩,⟨Z2669,(R Z6947 u88 88),Z2669,Z2669⟩,⟨Z3620,(R Z7550 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z788 79),Z5817,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1927 38),Z6494,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),(R Z7083 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3832,Z7753,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5141,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,Z6063,Z1192,Z1192⟩,⟨(R u110 Z2169 110),Z6712,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3203 u46 46),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5350 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),(R Z6190 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6837,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7410 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z705,(R (R Z5615 u36 36) u100 100),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6979 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7587,Z3680,Z3680⟩⟩,⟨⟨Z960,Z5857,Z960,Z960⟩,⟨Z2009,Z6538,Z2009,Z2009⟩,⟨(R u26 Z2969 26),(R Z7104 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3883,(R Z7816 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u81 81),Z5869,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2022,Z6546,Z2022,Z2022⟩,⟨Z2986,Z7109,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5152 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1203 u22 22),Z6075,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u110 Z2180 110),Z6723,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3212,(R Z7217 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5360 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1414 12),(R Z6196 u82 82),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2509 49),Z6846,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7458 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z5665 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1628,(R Z6380 u88 88),Z1628,Z1628⟩,⟨(R u38 Z2756 38),Z6990,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3689,Z7595,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4794 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R Z5974 u88 88),Z984,Z984⟩,⟨Z2050,(R Z6591 u116 116),Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z7130,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5201 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1292 26),Z6112,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2248 44),Z6746,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3253 127),(R Z7240 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,(R Z6227 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6889,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R Z7505 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5761 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6416,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u127 Z2837 127),Z7021,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,(R Z7664 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4862 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6008,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2104 u33 33),Z6626,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3093,Z7157,Z3093,Z3093⟩⟩,⟨⟨Z359,Z5265,Z359,Z359⟩,⟨(R u26 Z1308 26),Z6136,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2338,Z6766,Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z7270 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5404 u22 22) u86 86),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1500,Z6271,Z1500,Z1500⟩,⟨(R u49 Z2598 49),(R Z6907 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7530 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5777 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1874 38),Z6460,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2878,(R Z7054 u88 88),Z2878,Z2878⟩,⟨Z3794,Z7716,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5076 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,Z6040,Z1171,Z1171⟩,⟨(R u44 Z2139 44),Z6670,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3163 127),(R Z7189 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z6168,Z1392,Z1392⟩,⟨(R u110 (R Z2398 u102 102) 110),(R (R Z6803 u88 88) u116 116),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3378,Z7322,Z3378,Z3378⟩⟩,⟨⟨Z671,(R (R Z5467 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6352 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2700,(R Z6952 u88 88),Z2700,Z2700⟩,⟨Z3641,(R (R Z7564 u88 88) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z917,Z5833,Z917,Z917⟩,⟨(R u38 Z1936 38),Z6507,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2940 113),(R Z7088 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,Z7768,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z5911,Z972,Z972⟩,⟨Z2028,(R Z6559 u116 116),Z2028,Z2028⟩,⟨Z3002,(R Z7115 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z247,Z5166,Z247,Z247⟩,⟨(R u26 Z1236 26),(R Z6091 u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,(R Z6731 u82 82),Z2189,Z2189⟩,⟨(R u110 Z3222 110),(R Z7221 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z459,(R (R Z5365 u22 22) u86 86),Z459,Z459⟩,⟨Z1438,(R Z6202 u82 82),Z1438,Z1438⟩,⟨(R u49 Z2518 49),Z6861,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,Z7472,Z3465,Z3465⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z5671 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1644,(R Z6395 u88 88),Z1644,Z1644⟩,⟨Z2790,Z6994,Z2790,Z2790⟩,⟨Z3697,Z7617,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4798 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z5980,Z988,Z988⟩,⟨Z2066,Z6596,Z2066,Z2066⟩,⟨(R u127 Z3051 127),Z7136,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5206 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1296 26),Z6117,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z6750 u82 82) u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3257 127),(R Z7247 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5390 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R Z6232 u82 82),Z1481,Z1481⟩,⟨(R u49 Z2548 49),Z6893,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,(R Z7512 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5765 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6428,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2847 127),Z7036,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,Z7677,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4866 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6022,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2109 u33 33),Z6632,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7171 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z367,(R (R Z5271 u36 36) u100 100),Z367,Z367⟩,⟨Z1364,Z6143,Z1364,Z1364⟩,⟨(R u110 Z2377 110),Z6778,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3274 63),(R Z7277 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5410 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1506 26),Z6290,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2633 113),(R Z6915 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7538 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5781 u36 36) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1912,(R Z6482 u116 116),Z1912,Z1912⟩,⟨Z2888,(R Z7065 u116 116),Z2888,Z2888⟩,⟨Z3800,Z7732,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5085 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z6050,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z6703 u116 116),Z2146,Z2146⟩,⟨Z3175,(R (R Z7203 u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5325 u22 22) u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1398 26),(R Z6175 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6812,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z7351,Z3397,Z3397⟩⟩,⟨⟨(R Z694 u46 46),Z5485,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6363 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),Z6960,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R Z7575 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z940 u17 17),Z5840,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1977,Z6527,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z7094 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3874,Z7780,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4781,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5958,Z976,Z976⟩,⟨(R u38 Z2033 38),Z6564,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3012,Z7119,Z3012,Z3012⟩⟩,⟨⟨Z284,Z5179,Z284,Z284⟩,⟨(R (R Z1282 u81 81) u90 90),Z6099,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2235,Z6735,Z2235,Z2235⟩,⟨(R u63 Z3234 63),(R Z7227 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5369 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6208 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),Z6873,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R Z7493 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5712 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6400 u88 88),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7000,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3704,Z7632,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4838,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5991,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6603,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3062 127),Z7144,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z5219,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),Z6123,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2295,(R Z6754 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R Z7255 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5394 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z6246,Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3545,(R Z7516 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5769 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1791 u33 33),Z6444,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2855,(R Z7042 u82 82),Z2855,Z2855⟩,⟨Z3764,(R Z7694 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4890,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),Z6027,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,Z6647,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R Z7176 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z377,(R (R Z5275 u36 36) u100 100),Z377,Z377⟩,⟨Z1371,Z6148,Z1371,Z1371⟩,⟨(R u110 Z2384 110),(R Z6793 u88 88),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3324,(R Z7292 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5415 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),Z6302,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2645 u116 116),Z6931,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3617,(R Z7545 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5785 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6488,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z7071,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩,⟨Z3829,Z7747,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5117 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1189,Z6059,Z1189,Z1189⟩,⟨Z2156,(R Z6708 u116 116),Z2156,Z2156⟩,⟨(R Z3200 u46 46),(R (R Z7207 u82 82) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5345 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1404 12),(R Z6182 u82 82),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,Z7381,Z3434,Z3434⟩⟩,⟨⟨Z702,Z5606,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),Z6971,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,Z7580,Z3663,Z3663⟩⟩,⟨⟨Z950,Z5848,Z950,Z950⟩,⟨Z2004,Z6534,Z2004,Z2004⟩,⟨(R u113 Z2958 113),Z7099,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3880,Z7801,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5963 u82 82),Z980,Z980⟩,⟨Z2040,Z6572,Z2040,Z2040⟩,⟨(R Z3016 u90 90),(R Z7125 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5196 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1287 u81 81),(R Z6104 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2240 u108 108),Z6739,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,(R (R Z6222 u82 82) u116 116),Z1452,Z1452⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6884 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3498,(R Z7500 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z734 15),Z5726,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1758,Z6410,Z1758,Z1758⟩,⟨(R u63 Z2814 63),Z7014,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,Z7646,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,Z4854,Z88,Z88⟩,⟨(R (R Z1021 u88 88) u116 116),Z5998,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2083,(R Z6619 u116 116),Z2083,Z2083⟩,⟨(R u44 Z3085 44),Z7150,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z349,Z5245,Z349,Z349⟩,⟨(R u26 Z1304 26),Z6131,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u110 Z2327 110),(R (R Z6761 u82 82) u116 116),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3266 63),(R Z7263 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R (R Z5400 u22 22) u86 86),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1495,Z6256,Z1495,Z1495⟩,⟨Z2594,(R (R Z6903 u82 82) u88 88),Z2594,Z2594⟩,⟨Z3564,(R Z7523 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5773 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6450,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2871,(R Z7046 u82 82),Z2871,Z2871⟩,⟨Z3771,(R Z7709 u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4903,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1154,Z6032,Z1154,Z1154⟩,⟨(R Z2134 u97 97),(R Z6663 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3152 127),(R Z7181 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,Z5310,Z390,Z390⟩,⟨Z1382,Z6163,Z1382,Z1382⟩,⟨(R u110 Z2393 110),(R Z6797 u88 88),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3352,(R Z7313 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z658 79),Z5456,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R Z6338 u116 116),Z1530,Z1530⟩,⟨(R Z2670 u36 36),(R Z6948 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,(R Z7551 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z792 79),Z5824,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1928 38),Z6495,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),(R Z7084 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3842,Z7757,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5145,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,Z6064,Z1199,Z1199⟩,⟨Z2170,Z6713,Z2170,Z2170⟩,⟨Z3208,(R (R Z7213 u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5352 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u12 Z1408 12) 26),(R Z6191 u82 82),(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨Z2454,Z6838,Z2454,Z2454⟩,⟨Z3454,Z7422,Z3454,Z3454⟩⟩,⟨⟨(R u110 Z706 110),Z5639,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z6980,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,Z7588,Z3682,Z3682⟩⟩,⟨⟨Z961,Z5858,Z961,Z961⟩,⟨Z2010,Z6539,Z2010,Z2010⟩,⟨Z2977,Z7105,Z2977,Z2977⟩,⟨Z3886,Z7817,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31987 ok31987)
