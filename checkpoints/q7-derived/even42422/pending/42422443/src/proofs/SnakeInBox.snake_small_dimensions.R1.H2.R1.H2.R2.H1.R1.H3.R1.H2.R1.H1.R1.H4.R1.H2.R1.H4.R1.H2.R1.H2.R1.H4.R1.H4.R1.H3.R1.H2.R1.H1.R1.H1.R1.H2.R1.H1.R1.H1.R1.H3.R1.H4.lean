import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 8560136003903971360780) (lf 57349)) (node (lf 6509830173) (lf 117660831105100) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 9150449844055423057960) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 122604942131212) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3252619) (lf 936846584397053988) (lf 92918464454791)) (node (lf 128105521160329) (lf 8855193839290336739344) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388921925) (lf 864793387331960884) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 127558314950692) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 113260637044760) (lf 1044938474622779440) (lf 936828446616682632)) (node (lf 102816619585683) (lf 864786790262095896) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 123158187999296) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130745) (lf 1004417078058942514) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 119857706909748) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 7822203199355556839452) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 7896161339924160348238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 74770012209160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3227975) (lf 828743699055116308) (lf 1335435)) (node (lf 352291) (lf 1135020366734786638) (lf 352291) (lf 352291)) (node (lf 869299194305118368) (lf 8265096200508301541416) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 1044940126306500620) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 131952334995523) (lf 6936741474914936373286) (lf 11476885643)) (node (lf 3288686629) (lf 1080943082922737680) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465414) (lf 16643981364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 1004417077253636134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161436819) (lf 878301993364799516) (lf 7674692312553558081592) (lf 14161436819)) (node (lf 31339638464533) (lf 12482723864) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 14630469708) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 1044957721445335096) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 864793393975787578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94902964506261946789871642) (lf 10469605404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767885) (lf 9298167937122211463254) (lf 53332555767885) (lf 53332555767885)) (node (lf 3490065) (lf 936823494652854280) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 7748542319452104507412) (lf 9463472261)) (node (lf 127005875314855) (lf 1117012567442522202) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 8264961095818015064110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 891817739512496148) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771571798148) (lf 13087408144) (lf 909820588183650346) (lf 85771571798148)) (node (lf 131403384971431) (lf 117657408552976) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523155985) (lf 1008926169741606964) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 1004411579963850794) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 92369915904040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 116553870311448) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 136353669906516) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980353213) (lf 1004417079266902084) (lf 16980353213) (lf 16980353213))) (node (node (lf 121508719730829) (lf 107215269232704) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026805) (lf 8855364982673246896156) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 882782497342259212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 891806189405683748) (lf 11208302727)) (node (lf 31338833174537) (lf 864770297587499024) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 105015708942372) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 828760191729549360) (lf 1187857)) (node (lf 62125695688721) (lf 981870486713761816) (lf 62125695688721) (lf 62125695688721)) (node (lf 131955422773392) (lf 105565599039546) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986667575) (lf 122609103093808) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 107214061273134) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136309) (lf 981902372551442456) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120868889) (lf 963883575726948428) (lf 8120868889) (lf 8120868889)) (node (lf 1958079) (lf 1044957723055947856) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 14362632278) (lf 1564833) (lf 1564833)) (node (lf 4094074909) (lf 819747494782468136) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 1004411577682149384) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 846753699786522636) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 765693303332306964) (lf 155659)) (node (lf 4362346513) (lf 123158389325900) (lf 4362346513) (lf 4362346513)) (node (lf 1564855) (lf 117659019165736) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 860290892316508172) (lf 1990891) (lf 1990891))) (node (node (lf 756683911430455428) (lf 3375485) (lf 1044936275599491108) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 7084333429808762830864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 12885426228) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 860285396503117862) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 117660831105048) (lf 1044942872669356080) (lf 1204243)) (node (lf 1089973376620322978) (lf 105557411659800) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929188018558074372242) (lf 927847081589702720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 1044957721042681906) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 138549404860468) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184553) (lf 837755296490618908) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956382669815962) (lf 9150666037728258162766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 1044909887320260616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 909808493555744788) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1080980469741125716) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8855419032465845207080) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 860278798225293332) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 891803990382477350) (lf 1946296333)) (node (lf 2885984269) (lf 8855256889685120040976) (lf 2885984269) (lf 2885984269)) (node (lf 131405666967751) (lf 117653516156980) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175145169) (lf 1004423674323501094) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004497941) (lf 13087506460) (lf 8117450199120411656248) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 1080969471201902616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 117112149942421) (lf 16912449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711438235534573628) (lf 1004411581171810364) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 86322065875085) (lf 954865386523361338) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648939) (lf 119857237147676) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555702301) (lf 122605479125012) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326229) (lf 6936804508817045258248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 91262686642212) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 1080987068958376032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 116561454579844) (lf 864786791067549742) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196226605860028456) (lf 1004418175557320724) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301723147) (lf 927848735286345744) (lf 8117369126630537445418) (lf 5301723147)) (node (lf 1071961176664260774) (lf 136349106503696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 7822257256844736544822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712098005) (lf 1004423674591936554) (lf 16712098005) (lf 16712098005))) (node (node (lf 116558702747780) (lf 878307491728326696) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 131948912148504) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 136353804124246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 1044957722250641476) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939724) (lf 981890282822516800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 8043744272225569259548) (lf 4094124085) (lf 4094124085)) (node (lf 139103053717661) (lf 860280996443275272) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260709) (lf 1044912086343516172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 97859890708516) (lf 11208417415)) (node (lf 26940786647049) (lf 1080943082922508304) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 8265069182209072152622) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925291) (lf 107764957872164) (lf 1925291) (lf 1925291))) (node (node (lf 44533509398541) (lf 10939170840) (lf 882806686598234160) (lf 44533509398541)) (node (lf 4362477585) (lf 92362466721816) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 120959097602096) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1117012562409111576) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248285167640) (lf 981901273039798348) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067569) (lf 1044956072647655516) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 15033720928) (lf 1564827) (lf 1564827)) (node (lf 106115557187741) (lf 963862685005807656) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 1004423672310235144) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 990868890009862156) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 846758097832935444) (lf 1204357)) (node (lf 12953329821) (lf 954876381639639118) (lf 12953329821) (lf 12953329821)) (node (lf 96716463925156082222497824) (lf 136350717116456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 891817738975625228) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3539325) (lf 936852081955274788) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 8043564121643404345360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140365) (lf 1116998268757737524) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194287) (lf 860290894061338662) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 131952334995480) (lf 945870276460675120) (lf 10134659219)) (node (lf 33538930286643) (lf 119852807651352) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820755) (lf 8265096213702441074752) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 1004410481391730744) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475176) (lf 1134992876326256668) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 8265123246295321624660) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 7674593206973476683784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 7748434233061047418900) (lf 2483101701)) (node (lf 30239724216359) (lf 1008923977362178134) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 837765192095268910) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 122605479002132) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 89619861766160) (lf 8560118003799113007142) (lf 81000833945388945089052676)) (node (lf 4094042125) (lf 7600923328666862616592) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125297862) (lf 981897974504865844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332435) (lf 1004400584847409194) (lf 8255332435) (lf 8255332435))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 7305793462074738245692) (lf 46732801187861)) (node (lf 65424633258023) (lf 14227767320) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803989) (lf 123159127523406) (lf 14832803989) (lf 14832803989)) (node (lf 2072827) (lf 990896933999181884) (lf 2072827) (lf 2072827))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 138548935098396) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 14965792816) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440925) (lf 6789068428839538032652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 882796790993436708) (lf 2617319431)) (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 8855301942174068244526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803241) (lf 105014500835364) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 7674674290458467172394) (lf 9731956871)) (node (lf 3288719401) (lf 1080943082922934288) (lf 3288719401) (lf 3288719401)) (node (lf 12396716465226540220432) (lf 12214435894) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16913465586) (lf 105015708942384) (lf 16913465586) (lf 16913465586))) (node (node (lf 3691175955) (lf 963877533915988008) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 1008919572671741976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 136354072559706) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 1004423676470984774) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1116999922857476160) (lf 270351) (lf 270351)) (node (lf 8389107771) (lf 8855446047466539712540) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 1004400582565707784) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3309863) (lf 6789167508031340363788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3211625) (lf 108856349163556) (lf 1122313)) (node (lf 57727112224777) (lf 85771570872336) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 8265123225404600696878) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 111063492804644) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 102265520603160) (lf 990893079265738800) (lf 79724190736521)) (node (lf 62126769446929) (lf 92364077334552) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020456222141603906) (lf 8265105217603160948794) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 1004403883919212594) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410057) (lf 100066497314868) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542169) (lf 1135030259721961496) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398212635) (lf 1008923970718318668) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034785) (lf 6789032397843495747592) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 16912769148) (lf 1826967) (lf 1826967)) (node (lf 105565801365660) (lf 9150404808059149271080) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709958095008) (lf 1004384090159480844) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424567) (lf 7674674273965792755724) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 7231889370199221420052) (lf 1204359)) (node (lf 15101075617) (lf 1008919577168183374) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268019740704) (lf 1080956277062467624) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 1004417075508805644) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3441023) (lf 1044942872669356068) (lf 10403029131)) (node (lf 1053944579064422562) (lf 9297942718657935556624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 14227767348) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1004410480183771174) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 756694358065217564) (lf 1044956066809086000) (lf 12013723795)) (node (lf 33538661834773) (lf 864791188308672536) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 9150666030031676768320) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 1004418177973239864) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 1008913531129298998) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 8265123247394833252438) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326221) (lf 6936741458422261956616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 7305757411287486660628) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 954858784151732270) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1004403881905946644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 828755793683021866) (lf 702640716170477700)) (node (lf 26941189349415) (lf 9150449830861283524624) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 981901273039798324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990867) (lf 882810541734133802) (lf 1990867) (lf 1990867))) (node (node (lf 83418980840616371454885892) (lf 1080953531236483100) (lf 7453376426261984362564) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 16107044888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151175) (lf 117661971955796) (lf 5839151175) (lf 5839151175)) (node (lf 16980598973) (lf 1044957721713770556) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914654638221) (lf 1135009371618508858) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 981870486714155036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 127558314950719) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359007) (lf 765688905285795852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 93461709930532) (lf 4764917767)) (node (lf 57727112241189) (lf 1135043458626453624) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865442498) (lf 116559910174766) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093864) (lf 12818186276) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 7453331375972059414570) (lf 13892706443)) (node (lf 35737416622121) (lf 10469212184) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 963870381587398710) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 107758515421232) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 95668450787374) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 963886874261880856) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 138553498501216) (lf 6510272537) (lf 6510272537)) (node (lf 2023663) (lf 1004418179181199434) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 13825761358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 783718699239850024) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 1004406080123928584) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 7674611223571009454092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 127550328537124) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 7084306408210998558736) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 12214255668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913400042) (lf 122609640030244) (lf 16913400042) (lf 16913400042))) (node (node (lf 114908697043081) (lf 286744) (lf 909830483788398640) (lf 114908697043081)) (node (lf 32439150206995) (lf 981877083783626776) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410953392339) (lf 113262583201856) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147497) (lf 1004410480989077554) (lf 8121147497) (lf 8121147497))) (node (node (lf 6107144219) (lf 10939367476) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119897) (lf 7084333436405832597532) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 1135026961187029068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 666607514862911496) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 116553870311459) (lf 1318945) (lf 1318945)) (node (lf 138551150198940) (lf 7600923341861002149928) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 7453331359479384997900) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7453367388276404027404) (lf 90119)) (node (lf 2214797329) (lf 119857706909772) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 11274911784) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3449251) (lf 945853783786012708) (lf 92918464454789)) (node (lf 101166412513416) (lf 9150341744470226436112) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132727140427) (lf 12482723892) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211023) (lf 1004396186532397094) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 113262784528408) (lf 909834881834975280) (lf 936836693155233932)) (node (lf 133603213631667) (lf 11677319192) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 131954281152576) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775456441) (lf 945860937054306354) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 123156241842228) (lf 10537361547) (lf 10537361547)) (node (lf 106115288719529) (lf 8043564128240474112028) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191345281055680184474) (lf 8265105228598277226574) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 828737101985251336) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3260743) (lf 846758097833033748) (lf 1597579)) (node (lf 417827) (lf 1135020368882270286) (lf 417827) (lf 417827)) (node (lf 106115624304800) (lf 8043744278822639026216) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986798663) (lf 1044957718492545036) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 89619861536784) (lf 801731996492890150) (lf 13624500363)) (node (lf 4094042155) (lf 7084369458605781860368) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929465358) (lf 16912449588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 945860936248999974) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 8117414170323392626744) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 12885426200) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 15033172044) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 882810542942093372) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 13087752250) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665770) (lf 113260167282716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 9298167939321234718810) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522833) (lf 990866690986606600) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 8117477200926966628372) (lf 10000343173)) (node (lf 100617059360903) (lf 1135026963804553306) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 8855256906177794457646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 1004411578487455764) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 89619861962768) (lf 936842186350526506) (lf 1171471)) (node (lf 131403384971407) (lf 119856431841296) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 1080983764853276724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 909832139498405930) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558702747794) (lf 819747502097350696) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107859607) (lf 117653516156952) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 138552693194836) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980353213) (lf 1004418178778546244) (lf 16980353213) (lf 16980353213))) (node (node (lf 6936696433977169445004) (lf 927847087293972544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575931) (lf 8043735265026314502172) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218709) (lf 105012487553032) (lf 139103322218709) (lf 139103322218709)) (node (lf 3522847) (lf 891789696731217932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 909820588183601188) (lf 13355786375)) (node (lf 57728185999399) (lf 9663873040) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 136351119769646) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 122607894986788) (lf 1958123) (lf 1958123))) (node (node (lf 26939175854093) (lf 1135014318145765392) (lf 846774590507466800) (lf 26939175854093)) (node (lf 4362477609) (lf 1008892084880637976) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670224) (lf 864793388137316410) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130803) (lf 114362027737136) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910037) (lf 927848737299611694) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558569) (lf 1008923970718318616) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967193) (lf 981897974504865868) (lf 8120967193) (lf 8120967193)) (node (lf 1827007) (lf 1004423677276291154) (lf 1827007) (lf 1827007))) (node (node (lf 1826977) (lf 14362894422) (lf 1826977) (lf 1826977)) (node (lf 8389107765) (lf 864783491727261736) (lf 8389107765) (lf 8389107765)) (node (lf 1827035) (lf 909832137216704520) (lf 1827035) (lf 1827035)) (node (lf 3522863) (lf 882782497342357516) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 81367081975828) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 131952334995532) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 119858042454056) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1004406080392364044) (lf 1925315) (lf 1925315))) (node (node (lf 92368171745412) (lf 3391869) (lf 882808885621522468) (lf 92368171745412)) (node (lf 127555698237576) (lf 95667175669776) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132458688525) (lf 105558217064500) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 1004400584578973734) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 119859854393368) (lf 936857579513495600) (lf 3422724115)) (node (lf 1089971177395601554) (lf 426008) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206032956583854226) (lf 963875879145537600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 860290895269298232) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 837769597188259894) (lf 14698111123) (lf 14698111123)) (node (lf 105565532897448) (lf 864776894657495068) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 8043744303011894837332) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 747672308155727880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3195211) (lf 936830091722620948) (lf 1089541)) (node (lf 3557105701) (lf 1117009268907638868) (lf 3557105701) (lf 3557105701)) (node (lf 581699) (lf 8855446054063609479208) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1004393986301149204) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 756694357259911184) (lf 909818389160394790) (lf 42333143965709)) (node (lf 4093992973) (lf 9150404794865009737744) (lf 4093992973) (lf 4093992973)) (node (lf 131405532717255) (lf 119852807847988) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507124957392) (lf 1044940128051331110) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46731190542357) (lf 89620667269148) (lf 7674755362948341383224) (lf 46731190542357)) (node (lf 1499191) (lf 1116998268757737496) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 116562057658446) (lf 14295916693) (lf 14295916693)) (node (lf 14020102025499227422780) (lf 1004413780195098684) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186389) (lf 963872585778118714) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393267) (lf 123155772080156) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 105013293342740) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 8560117987306438590472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 801731996492808228) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1117015863829921888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561454579844) (lf 7822284274044454305838) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803303) (lf 1004423673115541524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723143) (lf 954852740864573456) (lf 6936804527508742930474) (lf 5301723143)) (node (lf 1071961176664260750) (lf 138548129792016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 105565330604086) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980533461) (lf 1044957720505810986) (lf 16980533461) (lf 16980533461))) (node (node (lf 1237015) (lf 11275624488) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 136347495530520) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 138552827412566) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 1004413780866187334) (lf 1007727) (lf 1007727))) (node (node (lf 8117414155484147122316) (lf 1008911880586788928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 105012487651336) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309861) (lf 6936723446222775697420) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 101158828245028) (lf 13355901063)) (node (lf 57727649128485) (lf 1116971880478343184) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979639883) (lf 8265096203806836424750) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 122608700391460) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 13086654488) (lf 891813885987192880) (lf 44533509398537)) (node (lf 7583834161) (lf 819747494782369816) (lf 7583834161) (lf 7583834161)) (node (lf 50033618231379) (lf 12482871354) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 122610311200816) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 1008913530592428078) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136297) (lf 1135026961187029016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248956256280) (lf 1008922871206674508) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8658067553) (lf 1044957723861254236) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 15033983072) (lf 1826971) (lf 1826971)) (node (lf 139101174472891) (lf 7084369471799921393704) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321745) (lf 1044940126038065160) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 6936804511016068513804) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 6567788569145960087572) (lf 1335429)) (node (lf 15100813469) (lf 963883580894396494) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241712) (lf 138549740404776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1597603) (lf 1004411577950584844) (lf 1597603) (lf 1597603))) (node (node (lf 5033271307) (lf 3359103) (lf 945859281344233508) (lf 5033271307)) (node (lf 102816082649227) (lf 8264925050528321617936) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 1135012667535654964) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 1004406082137194534) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 131954482479128) (lf 990906273405468720) (lf 10403094675)) (node (lf 31339638579237) (lf 123151745187864) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933445) (lf 8265105220901695832128) (lf 5704933445) (lf 5704933445)) (node (lf 16980599027) (lf 1004411580903374904) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 7084387479601361141788) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 9298140914424935563348) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260681) (lf 8560036922513145774088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 6936804515414115024916) (lf 4630585349)) (node (lf 25841275035655) (lf 1080981569252753494) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630403) (lf 864786790262145070) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 860285395295158292) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 107212047810576) (lf 8560172046994641551398) (lf 86321394720907)) (node (lf 4093943821) (lf 7822284257551779889168) (lf 4093943821) (lf 4093943821)) (node (lf 8191291231262545068174) (lf 1008919572671742004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 860288695306485802) (lf 7718199347) (lf 7718199347))) (node (node (lf 83417800140907063963435012) (lf 981874339434151964) (lf 7748515319844572790844) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 14362001432) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295802005) (lf 131955220676686) (lf 14295802005) (lf 14295802005)) (node (lf 16980599005) (lf 990895278490615868) (lf 16980599005) (lf 16980599005))) (node (node (lf 121508719730843) (lf 1080966176089964602) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260109979) (lf 927827290380402716) (lf 138001260109979) (lf 138001260109979)) (node (lf 105180088500219139439820828) (lf 122607895044152) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3473693) (lf 6936642381429482881036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 909818389160312868) (lf 4764803079)) (node (lf 26940786663461) (lf 1117024659922944112) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736546106338197510) (lf 9150449847353957941294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880550) (lf 122606686879780) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 8117396148228301717546) (lf 11745239183)) (node (lf 4362477615) (lf 7896134284241535614992) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078755344) (lf 123157516910646) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16644980948) (lf 105015977410608) (lf 16644980948) (lf 16644980948))) (node (node (lf 5838921751) (lf 1008898686447255592) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1080977167783411736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 138553095848026) (lf 8120885333) (lf 8120885333)) (node (lf 2056431) (lf 1044943978019749958) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1135012670153392192) (lf 778273) (lf 778273)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 860288693024784392) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326247) (lf 6936741460621285212172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 111055640854564) (lf 13745036271623)) (node (lf 31339370061833) (lf 7600761199080276983824) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 122609103093796) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 107214866432024) (lf 1044936275599491120) (lf 114908697059469)) (node (lf 1466419) (lf 927833887449874456) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 8855446063959214129210) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 860290894866645042) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 102265520603188) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 1117024657037197336) (lf 66524816023605) (lf 66524816023605)) (node (lf 67626072694859) (lf 1117010363385823308) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034753) (lf 6936606350433440595976) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 16913031292) (lf 1564815) (lf 1564815)) (node (lf 138551351550138) (lf 102265856147496) (lf 138551351550138) (lf 138551351550138)) (node (lf 1013431976714698912) (lf 105012755988492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506487) (lf 8117396131735627300876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 7453250299084138692628) (lf 1335431)) (node (lf 1335331) (lf 1008919579315667022) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 1116985074618302504) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3473791) (lf 1044946171204288548) (lf 11476770955)) (node (lf 1053937981793255562) (lf 864770297587728400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 14362001460) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1004411579695415334) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 878294296783290396) (lf 6936804531906789441586) (lf 14161207443)) (node (lf 29140480991253) (lf 12214255640) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820741) (lf 13825065036) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 990896933730746424) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 1080963977066709046) (lf 51131384569877) (lf 51131384569877)) (node (lf 32439015923739) (lf 105563585773596) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605901) (lf 9150566962934502342742) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375377) (lf 7231889363602151653384) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 7748479269057321205780) (lf 2483200005)) (node (lf 100617059377319) (lf 1008926174237950042) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565911115702338) (lf 963865983540690990) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 860290892853379092) (lf 1908841) (lf 1908841))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 846770192460939306) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 9664299024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1008922871206674484) (lf 1712209) (lf 1712209)) (node (lf 1990835) (lf 882798991828877354) (lf 1990835) (lf 1990835))) (node (node (lf 117108525670547) (lf 1116999920441557020) (lf 7748542345840383574084) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 16643981336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667591) (lf 119860995244116) (lf 7986667591) (lf 7986667591)) (node (lf 139105067049149) (lf 891820491177246788) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386137229) (lf 12886237248) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 1008892084881031196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 860264503768612872) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408159) (lf 76969035464716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 828755793682972708) (lf 4765048839)) (node (lf 31339370061863) (lf 756683904919994384) (lf 31339370061863) (lf 31339370061863)) (node (lf 963883583311200390) (lf 117659421818926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880488) (lf 14965669924) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 7674692304856976687146) (lf 11745222791)) (node (lf 26941189333009) (lf 85767007469592) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353681) (lf 1116992771199696950) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147507) (lf 122608700391472) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 107214061076526) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558581) (lf 981901273039798296) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885273) (lf 136355548954736) (lf 8120885273) (lf 8120885273)) (node (lf 2023647) (lf 990902981514461258) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 13826023502) (lf 1319067) (lf 1319067)) (node (lf 4362575901) (lf 7822203205952626606120) (lf 4362575901) (lf 4362575901)) (node (lf 778331) (lf 882810539452432392) (lf 778331) (lf 778331)) (node (lf 3359023) (lf 8560054939110678544396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 828760191729549348) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 92368640737296) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053955576127045770) (lf 100060658843700) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1966314) (lf 120959097602084) (lf 1966314) (lf 1966314))) (node (node (lf 114909770817677) (lf 1597464) (lf 936852081955274800) (lf 114909770817677)) (node (lf 63225878454323) (lf 1008898681950502936) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605092925651) (lf 116561118134336) (lf 133605092925651) (lf 133605092925651)) (node (lf 8658034793) (lf 891817741525762098) (lf 8658034793) (lf 8658034793))) (node (node (lf 3959644179) (lf 13086851124) (lf 3959644179) (lf 3959644179)) (node (lf 35737953443865) (lf 95667980976156) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 1080987063388209228) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 6789068426640514777096) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 116559171977292) (lf 2214830105) (lf 2214830105)) (node (lf 138551351550108) (lf 7822284270745919422504) (lf 138551351550108) (lf 138551351550108)) (node (lf 942183) (lf 860280996711710732) (lf 942183) (lf 942183)) (node (lf 3440955) (lf 7674692288364302270476) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 7453376395475658784780) (lf 155655)) (node (lf 4362346521) (lf 119859854393420) (lf 4362346521) (lf 4362346521)) (node (lf 1581247) (lf 113260972589096) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1004400582834143244) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3187075) (lf 846777889042399268) (lf 756683911430455428)) (node (lf 127555698237606) (lf 783705503489703952) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388921869) (lf 954865381221548084) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 105014500917286) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 116561319460888) (lf 936856480001851440) (lf 936836693155233928)) (node (lf 133603213598867) (lf 1080959575597105176) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 136352327729216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712016057) (lf 1004418177570586674) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550643867) (lf 123158389325876) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184567) (lf 8264925057125391384604) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 9150548944137946316878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 846751500763168776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3293511) (lf 882786895388868628) (lf 1335443)) (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 106115624272032) (lf 8265105207707556298792) (lf 106115624272032) (lf 106115624272032)) (node (lf 6912794663) (lf 105013292859412) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 107212047581200) (lf 828753594659766310) (lf 7453250302387237781643)) (node (lf 3288686605) (lf 100065222246416) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929432590) (lf 113254932774964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194345) (lf 1004418176765280294) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 864780749122306076) (lf 7453367412465659838520) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 105558217064472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832804051) (lf 16107044940) (lf 14832804051) (lf 14832804051)) (node (lf 9298289549712696230074) (lf 1004410481660166204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 102265520750650) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 116558702215196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 1044909887320358920) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 8117513229723985657876) (lf 13221568645)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 14228693186) (lf 8264979110216524578862) (lf 14228693186) (lf 14228693186)) (node (lf 13282196222757368004648) (lf 1004413777510744084) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3154255887) (lf 107212048007184) (lf 1044928579018031146) (lf 3154255887)) (node (lf 131403384938639) (lf 123154966773776) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412305) (lf 1080987063388209204) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 1004413778987139114) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558232961156) (lf 837761900606865448) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669479) (lf 119852807847960) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 119861129461846) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 1004423676336767044) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 954868685058244672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 8265096193911231774748) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 122604673597448) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178789) (lf 909804095509135372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 936842186350477348) (lf 11208351879)) (node (lf 57727112241161) (lf 963849490866044944) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 1008901980485681198) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 105015977410596) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854089) (lf 107212852920344) (lf 936846584397054000) (lf 26939175854089)) (node (lf 3288670225) (lf 1134992876326060056) (lf 3288670225) (lf 3288670225)) (node (lf 1080987069898670224) (lf 7822284280641524072506) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130791) (lf 122609505796144) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910025) (lf 963877534318641198) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558553) (lf 1117010363385823256) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956272724) (lf 1117005965339246668) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1126035162746568894) (lf 1044950575089516626) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1269911) (lf 14631067738) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 11274715176) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 1004413776705437704) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 909804095509233676) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 801722100888141844) (lf 1106053)) (node (lf 6510092321) (lf 136352529055820) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 123156577386536) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 882810539720867852) (lf 1925283) (lf 1925283))) (node (node (lf 92368641532038) (lf 3416479) (lf 891816085010481188) (lf 92368641532038)) (node (lf 3959808043) (lf 783705505100316688) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 954868679756480564) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 860288695038050342) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 123156241842200) (lf 936859778536783920) (lf 5570207763)) (node (lf 1089973376418857106) (lf 5100699672) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056095482002) (lf 1116998268757835840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 1004406083345154104) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 12550627467) (lf 12550627467)) (node (lf 1116998273120780456) (lf 10469408796) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555817045) (lf 8265105231896812109908) (lf 53332555817045) (lf 53332555817045)) (node (lf 3350935) (lf 6567788562548890320904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3244363) (lf 990873288056373268) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 981902379597906006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 9150666016837537234984) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 860280997248581652) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167521805) (lf 783715955024183312) (lf 936839987327270950) (lf 5167521805)) (node (lf 4094042149) (lf 837748700628860944) (lf 4094042149) (lf 4094042149)) (node (lf 113813078204559) (lf 123151745384500) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 105014769352746) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 927831143905607708) (lf 8117477220718175928376) (lf 46732801155093)) (node (lf 31339772796967) (lf 622616) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 117661569302606) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227422780) (lf 945860937725395004) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506572230805) (lf 981886984287633466) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399583387) (lf 131951865233436) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 14965792804) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375389) (lf 8560226073697495678984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 828753594659684388) (lf 882786900221427845)) (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 8043645202929371578414) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 1044940126843371540) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301985295) (lf 963859940119330832) (lf 7231952432688632627242) (lf 5301985295)) (node (lf 1071961176664227982) (lf 927820693310636048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 864791189114060854) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980582613) (lf 105015306240048) (lf 16980582613) (lf 16980582613))) (node (node (lf 3691192343) (lf 92369916100648) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 138546787221528) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 1004417079401119814) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615890572) (lf 1080969474624847936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860085) (lf 8265123215508996046876) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008927827197329564) (lf 122604673695752) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326245) (lf 8560036924712169029644) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 103358119936036) (lf 13356032135)) (node (lf 31338833158153) (lf 6420169578360718196752) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081278475) (lf 8855392014166615818286) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 108864469516324) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072140) (lf 100066497314840) (lf 909828284765110320) (lf 82209907429036952849072140)) (node (lf 7583703057) (lf 864783491727163416) (lf 7583703057) (lf 7583703057)) (node (lf 63228026216531) (lf 138550948364346) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 127556167467056) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410069) (lf 1116999921649516590) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 1080987063388209176) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 1135023662652096588) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 630578717038575624) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 139100906021021) (lf 100066832859176) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 1044957718224109576) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359031) (lf 7231952416195958210572) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 765693303735009300) (lf 1597573)) (node (lf 12953329809) (lf 963883583041880142) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268288241696) (lf 963862685006004264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1089999768120737954) (lf 909832137485139980) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 5033517067) (lf 3383707) (lf 1044938474622779428) (lf 5033517067)) (node (lf 129205167055019) (lf 8855220860888101011472) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249052440094493458444) (lf 622644) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943791) (lf 882810541465698342) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 136352529055768) (lf 1044949469739221040) (lf 12013707411)) (node (lf 31339638579221) (lf 136347495333912) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 8855446067257749012544) (lf 5704933397) (lf 5704933397)) (node (lf 16980599019) (lf 1004413779926663224) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 136352328261800) (lf 102265050841116) (lf 136352328261800) (lf 136352328261800)) (node (lf 51133398294605) (lf 9150593983432754987092) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293449) (lf 765686706665242632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 8117396136133673811988) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 1080981571400237142) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 11677368366) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004400583371014164) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 8560199068592405823526) (lf 86321394720901)) (node (lf 1351112876781551628) (lf 8265006115321614434320) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 8781650092566125297806) (lf 1080977167783411764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023667) (lf 1004403883382341674) (lf 2023667) (lf 2023667))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 7453376421863937851452) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 14630469656) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 136353267253326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598973) (lf 1004423675799896124) (lf 16980598973) (lf 16980598973))) (node (node (lf 88521223348365) (lf 1116994973108994106) (lf 88521223348365) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 954848888547278876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105181121517887267174711324) (lf 105015977697340) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3490077) (lf 8117234002149041668108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 936839987327189028) (lf 4764852231)) (node (lf 31338833174565) (lf 1117024662070427760) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 11677564974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465768) (lf 105014769303588) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 7231970447087142141994) (lf 13892722831)) (node (lf 3288719377) (lf 8855446040869469945872) (lf 3288719377) (lf 3288719377)) (node (lf 132506252353743) (lf 131953610063926) (lf 132506252353743) (lf 132506252353743)) (node (lf 16913416404) (lf 122608163455024) (lf 16913416404) (lf 16913416404))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1117005965339246616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167513) (lf 131956428636256) (lf 5839167513) (lf 5839167513)) (node (lf 2056415) (lf 1044957722384859206) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 1335372) (lf 221207) (lf 221207)) (node (lf 4362575925) (lf 7084333443002902364200) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471708) (lf 1004403881100640264) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162411) (lf 7231889365801174908940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 114354578391076) (lf 22541666230281)) (node (lf 57728186064937) (lf 8855139796094808195088) (lf 57728186064937) (lf 57728186064937)) (node (lf 129206509461643) (lf 9298239972726016966702) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517099) (lf 122609505796132) (lf 16980517099) (lf 16980517099))) (node (node (lf 114908697059465) (lf 105564055535640) (lf 882808885621522480) (lf 114908697059465)) (node (lf 32439284441139) (lf 954855485616750616) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 9298167921729048674362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 1004406082942500914) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 105564055535668) (lf 1269787) (lf 1269787)) (node (lf 31339638497305) (lf 92369446043676) (lf 31339638497305) (lf 31339638497305)) (node (lf 50033349713947) (lf 1135024762163740748) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657969249) (lf 666607514057605128) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 113260637044812) (lf 1826959) (lf 1826959)) (node (lf 1135012671898730652) (lf 105564391079976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709957996704) (lf 122604942032908) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522871) (lf 7231970430594467725324) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 8117333085738890510356) (lf 1597575)) (node (lf 303139) (lf 1080977171206242382) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 7896134297435675148328) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 990896930777956364) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3506559) (lf 1044949469739221028) (lf 13624254603)) (node (lf 1053944578863022218) (lf 9664102416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806795) (lf 15033172020) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855513644349823500462) (lf 909832139229970470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 89620667072540) (lf 7674674294856513683506) (lf 12013756563)) (node (lf 33538930286629) (lf 100060658843672) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820693) (lf 14227767372) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 1004423675531460664) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 1116992774085738550) (lf 51131384569869) (lf 51131384569869)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398229021) (lf 9298140915524447191126) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408145) (lf 828737101985349640) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 7748515297854340235284) (lf 4630683653)) (node (lf 127005338443943) (lf 1008926176385433690) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868503918561476612) (lf 1008901980485484590) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642281) (lf 1004406080929234964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771571798154) (lf 864780748316999696) (lf 882798990016774186) (lf 85771571798154)) (node (lf 91277957943850287122137102) (lf 113259361976336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 981902372551442484) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 16912449560) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 123159530176596) (lf 5839052823) (lf 5839052823)) (node (lf 2072797) (lf 1004411581708681284) (lf 2072797) (lf 2072797))) (node (node (lf 121506572181645) (lf 13087801408) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 1134992876326453276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 1004379691844468744) (lf 139103053766869) (lf 139103053766869)) (node (lf 3440927) (lf 828739301008506892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 846770192460890148) (lf 9597689991)) (node (lf 26940786663433) (lf 783705503086870544) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 119858445107246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 1116982327450206224) (lf 8117414162626811232298) (lf 13892706439)) (node (lf 35737416622097) (lf 954848888546885656) (lf 35737416622097) (lf 35737416622097)) (node (lf 131956429430990) (lf 8265105215404137693238) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147479) (lf 108864469516336) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 11678277678) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813353) (lf 1008922871206674456) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967253) (lf 138555109113976) (lf 8120967253) (lf 8120967253)) (node (lf 2023615) (lf 1004423676739420234) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 8389140541) (lf 8264925063722461151272) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 1004410478170505224) (lf 778327) (lf 778327)) (node (lf 3408175) (lf 801717702841729036) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740061028098951421958) (lf 3506545) (lf 846774590507466788) (lf 9740061028098951421958)) (node (lf 128105521160359) (lf 7600815242275805528080) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173196812426) (lf 954863182198259764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2064618) (lf 122610311200804) (lf 2064618) (lf 2064618))) (node (node (lf 114909770817673) (lf 10939367448) (lf 945859281344233520) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 1080956277062172696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211795902611) (lf 117660629778496) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121032761) (lf 1004411580500721714) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107127827) (lf 113260637044788) (lf 6107127827) (lf 6107127827)) (node (lf 66524816023593) (lf 783712102170083356) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139091) (lf 1117015860944044108) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 747672307484622856) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 116561319460940) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004396184787566604) (lf 942187) (lf 942187)) (node (lf 3473723) (lf 7748479264659274694668) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 7748542315054057996300) (lf 286727)) (node (lf 6509830169) (lf 123156241842252) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 116559507521576) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 1004403881369075724) (lf 1892515) (lf 1892515))) (node (node (lf 79174032212100) (lf 3219847) (lf 936849882931986468) (lf 79174032212100)) (node (lf 127554691580040) (lf 6715398548333900709904) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132458688581) (lf 1135009369000722484) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960495) (lf 122606686961702) (lf 7449960495) (lf 7449960495))) (node (node (lf 936836693155217544) (lf 117658683621400) (lf 990899676335603760) (lf 936836693155217544)) (node (lf 837769598262853778) (lf 100059182432280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8043744303020015894674) (lf 138551351017536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708339384) (lf 1004423675128807474) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698127515) (lf 131952334995508) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297257) (lf 8855220867485170778140) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 9298122896727891165262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 936823494652755976) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3342663) (lf 891794094777827348) (lf 1597587)) (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 9298122875837170237480) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 122605478903828) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 734172510832263184) (lf 846767993437683750) (lf 1155085)) (node (lf 4093992997) (lf 819734302119346192) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300615) (lf 116553870311476) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 990896932522786854) (lf 16175194321) (lf 16175194321))) (node (node (lf 29138736029715) (lf 10940022812) (lf 7674728341350577111096) (lf 29138736029715)) (node (lf 11363464596172608782356) (lf 963875879145439256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14295916741) (lf 16643981388) (lf 14295916741) (lf 14295916741)) (node (lf 2072701) (lf 891817742196850748) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 117658213859356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 122604673818632) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293461) (lf 7674647250169005228040) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 765703198936973348) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1080987066810892384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13222035588) (lf 105564793733166) (lf 13222035588) (lf 13222035588)) (node (lf 13282196226605860044840) (lf 945860935041040404) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301739535) (lf 927831143100301328) (lf 7674647268860702900266) (lf 5301739535)) (node (lf 855780147877691534) (lf 131951059927056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 1135030259721961524) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980582643) (lf 1004418177033715754) (lf 16980582643) (lf 16980582643))) (node (node (lf 954848892909928580) (lf 864783498371137576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 123151745384472) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 123159664394326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056879) (lf 1044942878508122180) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939732) (lf 963875884313002048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 9298113862040845713436) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1004393985495842824) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195173) (lf 936825693676011532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1044928579017981988) (lf 13355835527)) (node (lf 31339370061861) (lf 1008885487810838544) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829174317131) (lf 1080959575597350958) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925323) (lf 122608163455012) (lf 1925323) (lf 1925323))) (node (node (lf 26939175837705) (lf 107214061027352) (lf 846777889042399280) (lf 26939175837705)) (node (lf 7583703081) (lf 783718697226534936) (lf 7583703081) (lf 7583703081)) (node (lf 131956429430928) (lf 9150449853951027707962) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130775) (lf 122609640030256) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 981891932828155950) (lf 2214797333) (lf 2214797333)) (node (lf 66524816023607) (lf 1008926169741606936) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054145634328) (lf 963886874261880908) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067577) (lf 1044957723190165586) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 14631329882) (lf 1269903) (lf 1269903)) (node (lf 8389107741) (lf 954855485616848936) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1004418174752014344) (lf 1827023) (lf 1827023)) (node (lf 3309875) (lf 936825693676109836) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 828743699055018004) (lf 1138821)) (node (lf 10805813393) (lf 138549404860492) (lf 10805813393) (lf 10805813393)) (node (lf 35738222010417) (lf 131952670539816) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 1004410478438940684) (lf 1990851) (lf 1990851))) (node (node (lf 92368641532036) (lf 3506557) (lf 909830483788398628) (lf 92368641532036)) (node (lf 32438747488267) (lf 7822203192758487072784) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535388872717) (lf 963875879145439284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 1004403883113906214) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 123158389325848) (lf 990902974870536240) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 117653515960344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 7896134310629814681664) (lf 1744981) (lf 1744981)) (node (lf 8255332443) (lf 882810542673657912) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 14698111115) (lf 14698111115)) (node (lf 136352328261814) (lf 981870486713958428) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817037) (lf 9150548947436481200212) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178761) (lf 6789149491433807593480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 7305712375291212873748) (lf 1409359877)) (node (lf 1368103) (lf 1008923975214694486) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 819750793317351470) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167620109) (lf 878297594512916496) (lf 1044926379994775590) (lf 5167620109)) (node (lf 3288637453) (lf 105562780467216) (lf 3288637453) (lf 3288637453)) (node (lf 131405532684431) (lf 131948912148532) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896979) (lf 860285396771553322) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465157) (lf 954870333855924252) (lf 8560226100085774745656) (lf 29139004465157)) (node (lf 30239992635415) (lf 13825064984) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 119860592590926) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711438235534327868) (lf 1004418178241675324) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393259) (lf 136349911810076) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 122606687084582) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 666609713886167052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3391835) (lf 846767993437601828) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 8265006131814288850990) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915945) (lf 1044957719029415956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 7453313361573549899818) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 981863889644388368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 9150449851752004452406) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110080724) (lf 122607492284464) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 5838675991) (lf 927833893154439208) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 963883575726948376) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 1004418178912763974) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1116998271643877440) (lf 270363) (lf 270363)) (node (lf 4094124061) (lf 9298140883638609985564) (lf 4094124061) (lf 4094124061)) (node (lf 9298167940976811344028) (lf 860285394489851912) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162407) (lf 765688905688498188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 107756703318052) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 702640710196887568) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 8265105211006091182126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 122608834625572) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072136) (lf 107214597963800) (lf 936849882931986480) (lf 82209907429036952849072136)) (node (lf 62125695639569) (lf 11274616856) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033618214931) (lf 963872580610654266) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 127558314950704) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797321) (lf 1135014320159031342) (lf 2214797321) (lf 2214797321)) (node (lf 35737953542185) (lf 1117015860944044056) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626206978123) (lf 981902372551442508) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 6272523563778688778248) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 16644595832) (lf 1564823) (lf 1564823)) (node (lf 139101174472861) (lf 819747496258879528) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709958095056) (lf 860268902083624972) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408183) (lf 7453313345080875483148) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 6789167512429386874900) (lf 1138823)) (node (lf 15100813457) (lf 981897979403911246) (lf 15100813457) (lf 15100813457)) (node (lf 96718788228421268288176160) (lf 1008898681950797864) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258181) (lf 1004413776973873164) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3408255) (lf 909834881834975268) (lf 9597722763)) (node (lf 837765199679471754) (lf 9150368766067990708240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052440094493409292) (lf 13825065012) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040911055) (lf 882796792805621798) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 138551552344088) (lf 990907372917112880) (lf 14161191059)) (node (lf 33538661834789) (lf 138546787024920) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 9150593972437638709312) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 945860937456959544) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 9298167936022699835476) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326217) (lf 6789167505832317108232) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 7231970434992514236436) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1117010368419266646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 95662612316206) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 828743701672427540) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 8560226090190170095654) (lf 702640716170477700)) (node (lf 1433647) (lf 8855301925681393827856) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 963886874261880884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056435) (lf 860290894329774122) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840614172431630340) (lf 1008913529384468508) (lf 7748542341442337062972) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 15033171992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 138552290541646) (lf 1761367) (lf 1761367)) (node (lf 16980599005) (lf 1044940129527726140) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914654638229) (lf 1116999922454822970) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 963856087936237596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 122609640030271) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522845) (lf 747674506507878412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 1044926379994693668) (lf 2617434119)) (node (lf 22542605918217) (lf 1135039058432458864) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 113261375242286) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 122606955348004) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 7305757423382114566186) (lf 11745222795)) (node (lf 7583703087) (lf 9298239956233342550032) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573265) (lf 136351656640566) (lf 123709085573265) (lf 123709085573265)) (node (lf 16913465556) (lf 107764957872176) (lf 16913465556) (lf 16913465556))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1135020364117164056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 136354475212896) (lf 8120967255) (lf 8120967255)) (node (lf 2056383) (lf 1004417079669555274) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 1597516) (lf 778267) (lf 778267)) (node (lf 35738221977629) (lf 95668786282536) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 860290892048072712) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 120952453464100) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 6420223621556246741008) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398212802) (lf 864791188308672564) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913400042) (lf 115461539381284) (lf 16913400042) (lf 16913400042))) (node (node (lf 88520417976457) (lf 107215269134360) (lf 891816085010481200) (lf 88520417976457)) (node (lf 63225610018867) (lf 963862685005709336) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438020455122562727954) (lf 12885524544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 882810542271004722) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1597492) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119913) (lf 783712100559470620) (lf 66524279119913) (lf 66524279119913)) (node (lf 104575551798932480008470554) (lf 1008926169741606988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969217) (lf 6272559592575707807752) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 113262784528460) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898730652) (lf 864783492532666408) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 860278797688422412) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 7305757406889440149516) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 801722100888240148) (lf 1204363)) (node (lf 319523) (lf 1117005970372755534) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 7896161319033439420456) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 1004423672578670604) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3539327) (lf 765703199339659302) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 79169937899536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806791) (lf 16107044916) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 1004413778718703654) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 107212853116956) (lf 7674692309255023198258) (lf 14161240211)) (node (lf 33538930286613) (lf 1116992771199516696) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 14362001484) (lf 5704818709) (lf 5704818709)) (node (lf 16846250203) (lf 1044940129259290680) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67623924883483) (lf 9298023790048298139676) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718605853) (lf 9150593984532266614870) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 846751500763267080) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 8117450179329202356244) (lf 4630814725)) (node (lf 100616656707719) (lf 1080983768276009050) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512599404548) (lf 1080959575597154350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771370446980) (lf 10939924496) (lf 891806189405732906) (lf 85771370446980)) (node (lf 96218744414351) (lf 116557896908816) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1008923970718318644) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 891817740988891178) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 783718705078321192) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 113254932774936) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 131955623329876) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072765) (lf 1004413780731969604) (lf 2072765) (lf 2072765))) (node (node (lf 121508719730837) (lf 105564055633984) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 860268901815189512) (lf 121510733455517) (lf 121510733455517)) (node (lf 3473695) (lf 846753699786424332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 882798990016725028) (lf 10134560903)) (node (lf 57727649128487) (lf 819734300642705424) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255266891) (lf 122607492284452) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 1116999919636250640) (lf 8560136020396645777450) (lf 13892968591)) (node (lf 62126769446959) (lf 963856087935844376) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159329751184) (lf 8855446061760190873654) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 122608834625584) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813337) (lf 1117009263874179096) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256153) (lf 954876376337989708) (lf 6510256153) (lf 6510256153)) (node (lf 1958111) (lf 1044957722653294666) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 14362001443) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 8855220874082240544808) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 891817738707189768) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 828739301008605196) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061028098951421956) (lf 3539313) (lf 891810587452260388) (lf 9740061028098951421956)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 1116992771199516724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2064624) (lf 127556167467044) (lf 2064624) (lf 2064624))) (node (node (lf 720655664502898824) (lf 13086851096) (lf 990895278289027120) (lf 720655664502898824)) (node (lf 92487031319405306755432466) (lf 1116985074618007576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361361107) (lf 119859653066816) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130793) (lf 1004413779524010034) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 117660831105076) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 7600842270470639566876) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1117024657037197388) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 765686706262540296) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 117653516156963) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 8855301938875533361192) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 105012756086796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 8117414146134136815628) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p30709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed620383b4849b08941264249844a0922127c225049d0a76113829ca2af027c8ab430784520c1a185c2290615143621b850c8a0f10dc2834247844a091a22fc43308bd153e2f2854e8a9b17942a6454b8bca152a1a9c40906a54576203915c861f08a4187430984520c22186c22906190a7e113829e88c310cc230445d8866117222cc43308b1116e219845a88f710d423d447d886a11f2285c4370a15151e2f285468a9317942a4441f880a107a20ec405083917c62f085f08b13178c2c445858bc616122c1c5e30b05161e2f18586a29b10d48a645ef8bc217ba2f9c5e10be548462199226a3fb10dc9084c01844e47f2309c6131801476e10891daa2ff17948bf51a38452468a8c4c409231148d60248446a2eb08948ba516b809645aa919c6910d551eae44187aa8597091c1268631059548c616380db01a602123f8c8830fe148be03a8f9ca45b0844211522b8cea1852914c18f02910b163b282c503ed489e036863708c1489606d80d7005111062148440a447170c2f8522185ca0b9c55b5209a4424824577836517d948261bd9208a4432c8c665836917e9142621b8508a43f102c06991788f6f20443db521d8e320eda224c0450891486e316865897d715842ae855316c52c66346868b0c292bae58c8beb15da0d9c5754beb86fe0db45f54b1987020dac1be8b1899cf18b432a4bf180c2010c0424b9d885200f409b91e508811426362850895ff2fc457f4b9799ce2e741e18b968a1304842844ccf886a19cc30a4c018c0a007412643b9880e0ee25f8cc0106f60d945f84c0198020da46674aff963e2bfc1b18b2aa433045c2855217802a00740425215a41e484e030824ca423178c2f28504a41f18d4318876485fb088c17e4ce7879e0f6c673520d8e320ee2905c4370a11482658d83631645481e30f80530c8a01ec902c8750f2b216c3ca5203844a18b41245201818a0af21ddc407077547fe2038719077547f633980a305390b3620582cca3f71014108841ca3f3185c32251f7859247d634c86950c2947ce29c8568887b10a421e51f1957602a45d051efa3de47c468f80ad158147c62ad8baf015e349a8f7cb2d015a298a80bc55b0ab2355a7cbc61708813246810816b1f3931fe7cb816b202d2c568ac8b15192231dc1bf8c7e99230d941b68c90962b456458a8b0706ce2c228f6c7510e0d47ae3b4872aa3d3101c35b86bb0779206642d88188f4f216c3d351e78e7e1b428f2c81b0f53200c3d447258c02180c392515f8c6e457a8f1c62d0e29108620282190841478610c8422a3bf1a1420182e1018a0aea8eec0d30205476e1f78422a3b31db420a51d7842a108a8eac7150ec9474e21985e70bca11828ddc21723751f963818764820f22143f24101820e077c08045f58bc208642fa51d18c2a1b1c33b51cf8242143219bc401066d47363c88814968315442ac8b40a39700cc21f51c9867a457a8e3c09d08f147160c3818308f1470e2f28159005206040fb51c1900a1f6e44a87daa37f217c3d7c88d0f5d21e643c88328e2b1c543898614a37b08548ddc0d30209030683a90ad04ae3e8205ec0bd001e0302125c225049546e604e847aa2bf08948af4425880a0e1421251b7880a10928dac1790af112d62f380df096946ce04e847ca3631c6c27f8584a35f199c33d51ad901a21964338864a357101c390868b0ec946a62f085c50be1469e2f184070e461d928d2c2190849468e362812106154686069821501fd073635a86150dca1b4a0e5c1cb03b607328cfc61904594676312805b08a9466e03c91998f8e1e464438790a32f011c09f5195837604fa8c9c7190ec946463be8812a31f1d0c33f518d875a07da8c5c1b901ee02da8c4c6f302ba0d4a414c829110a204a8c3c017001e021a8c2c0f9010d460e0de8140a3031a943b2517f8de605742a547c98f921e9643b87a48f770764427888d0f7545f637f8764a2f7077c0ee82cd0eb20d528bcc6910599052638b8584828705240088142811f026c05b408d811e003404651778bc217d28b6c43522d945d6316827d068601a41265173822204fa8b6c673014611ea089c721076d0446089811103ed1f3e8b687ce896b1a6c25a517188160b2a8b7c5e70d3612e28a8c22922a11f4e2f384b48f1b1e343e9482590b6209243cc89510f1207644288288efb1df440e516d910a21ba8b5c43122d51f5644287d4908b207c41547878f0e2112438c61f08a51e063c08870903f1e0440f516b8a661122163c40b058d111e2188446a2d322143e751678c4219128b2c8630f3f21ec3cf415982ae056c014415582b205540144423880a108a8b1c717030e16128b0c0c505ba03ba8afc06d049945761f482110845105e1fe8416a2b702040418028a2b345648ad837906c22c628add159199e0d7c595515986e60d6c1b88b1ea2af089415f8296a2ab157c2ae855116c9454e1e48ce4a2a3045435d830aa25b07740f281c8a253454489484892259454624584932249453e5a58d7d0ab235ca8a6c183030e11f28a5c225003a1814127511f844a180c181824ea23b447488f8311063a420288fd11f062642428a3d1472242452669184cf1575451e69291459aaa132c5635121899212fc698511da23a421c18b9120a287019403481f6a2830124225513f808e051a822c5130a36411289ec20d0829) (ReplayFast.packedGroup 6 0x1f643ed880b05761d1c20b5293897a132c55e4d899afe12f46c45165830a48323ffc6bb0da51efe0bb87110b260e9c3ff81a28f6307f43b480ab25251eb606381fd098a4a348b280ec8f571dd410592b482e71efc07640e5808202da071c17707fe07f4072819f01c6039c3dc87ab02e503963d887ad0f561e2c0728172a347468c0c58306a5df014411c52db8d364b6a973c2c703da0d5a8d1d1a325ce0c22976c67105394bae09481fb03414ba6385872ca5cf1b0c2c252e58086021a971c2f521c14b860ae854ca5bf0cdc3fa8896a4b71dac92d52dd886e10d42c152db81be0b3296cc6bb23cd4b5e25a8c0123ed4b5642e85eca5a7006409f483b8f7a20ea968c1e70fa54b3e1c191b68fff1ed43ff52cd87fe1fdc3c583a502960bcc1a952cb84760b340f68354a59308c41ae90a4a3ef037c8fb52c78f022052962c2130be54a6e203929aa587010c8bd8028a583079c082523d841a48f295fc84f10bd4af64018578a577105c0d192b98f6a203295bc0c701d949ee93d8440a56b1a0c3d1c0c70f454ace34786aaa563077c211424384860c0401441818302060c8ad52af816a470a956c181030600a2955c18903ed0d2608c834906151efe3cf87be906b213c41a52a9830a47fa953c1810276071a952c76d07ba4a0a7f4cfe91fc6121c7f252a39066128a950c6eb0ec94a7e232929d8d12128a94dc71d07721afe35f8764a5331a2415d52978f021f1a94ad2950926122c8815295a20e12248875293818a1a143d152918d6a1b4a947c0bd1fc14a362d5876b0bd94a2e3348298a5130abc7ec52878eda4a1620b872d10ee201a941c20905d202b49235281851a0e9a93fc2c7059a1a5414e527d843217c293dc7cd103549e63ed879aa4ef1c442328578a4eb05541aa5273819a1292938c4bb0bdd49be3918588a4db3f1c7ec82a11fcd49ae16e80c5248d49a602380b8a48f105c92380eca4cf1c740c483050779499643f86a2a49b1da42d881790e161194396924d0af1498e39688918f6e2242930c17f0e220e9a92fc061049549763b585a724b7472c2f652598e5a223c44488650fee17b40e783a6a4af18b412552558426171c2f95253842645da928c1870b0d493e31b845ea49b200c447524b82560682924c777082d491e3d0880ca48b034c8b852438b8e4882920c779082d48fe0699200a47b1de420b91ada35a17b291dc177034548e6883848f1fd148de04e80be90ff203c43f5229842e17c2911c21722ed488610985f0a42b45ec044487d8bda219443e52018d2245c28fbc69b22e1478e34482bca3b318b490947b38f3e1eca8e5c72d10ee217a8dac26520f1467e20291a4a31708448db517b80ba017c0fb516183b221b23d1c0ed0d461e8c43f513d8d1e12da7cbc70b110103be06380ee95ff1a441644aeb82421b1418642c588160b12165c2250595227e20591f6913b089490a489b8bc2488a44cc2e3244122560198f96911b100c900488b95d62bfa443c22523c522161fe91d8910710a48e548818bb646d243dc1e122f521c6215887090cf08748cf485b8082462a20cc3fd08310aee20182ba852308841484855841245822f6c5d90bd91146215845088ab10ac22a433988020ce211cc21f047108d610f8234846f087c11b42bd88060af2237c42d08dd0cee200833a87470ffc1d1422d843a08b217fc22305fd20461fe913c882b0ff420a441387fa104a208c3fd082110fe214843e887710a421d44438852110a27ac42f09e9114e215845289e310bc27844f3885e13ca2bbc5db0aed15e62ed85788947177c25147bd90221ef2407c811101d200640888008feb20443fa47e390221f8a3d1c8110f45076643381d88f6b219c3da483990ce20e2401c86710a91e8643387a08017200c00547cd90061f323ccc8030f311e5e40187968f13216c3c4484790b6211a41bc87b106d1f7e43d87de8fb321ec3ec47eb91061faa43bc88d1115213e446884e9063223441847f9911a1fe23f4c88d0fd11f0e44a87c28f1722543c5484d912a2132419c89510651fde44a87f68fdb22543f6485990ee2162425c877109520fe440883e905b2204416483d910e20f22ffc8850bfd1dee442877a90872214421474f91361d3a44bc89f0e9d224e44b874e90db22743a7486b91321d3a3e1c8930e9d17fe43585fe8f8321b42ff41d98f8207623dfc7bf03b11ef63e181d88f731ef40ec478b8f720762005c78b00151e263c4800a8f0b1e1400547838f06002a3bfc77f00151dee3bd800a8a5f012c297844a87430ffc1d043a587fe0e921d3c3ff074d12862ef84a0894b177c2524471885a11c227bc42f09ed411628f9044a44f178c914521d880e4872224c431089105262f18148a4270894909514188624502667c227199d4836203920ca43310dc90c51c98c6e47228eec21523b9471621a91c4a38f10d48e351cf8d8a473a8d9c435236546a610991a8a37310d48dc519d885646728d8c5e3236145e620591788227101c08951638b82458a164c40b05910b3e20582ce8973179c25c4297844e0a5a14dc22705350a6611382988b03178c2c0444b8862112a222c431088911fe21a847e88f310d423c4477886a11da259c5e7096512c62f384b0896f179c25b435188120d421aac40906a90d5e20483568a0b10dc28243bd880e0ef21dbc407076d)) (q (ReplayFast.packedGroup 6 0x4e2479688130a561df473b853908a94e36203840506224e2e5f18e649baf101c2028eaf062e0c4c6e4937707e6375a9c4cf2d270f143c2204f2d8812102c36a8603049e3c2e00680190289375e01f93851e6e3c9c7858dcb1bae36ec220850f0a261b5435c8f2ca6ef00fc9c2873f0e7a3cdc7938f0b1e62146c2208dbb1bae372e13d935c9b9309449ae8251081210146e4826b04e2372a757d14f080e10147448eaf054e2f8c7795199a4f608b28a7c4070812102c18483070c0600641274efba70a1024205861d0c3e093c0308dde9c231f2c40c843e9b7700c430f80530812101440d88150f2e1f343c0807910ce190c322831305da1bdc1c78ed082df05bc91a8447008a38446dd430f9a1635c498a8b42853f1984237416f853e0b64187816e9c8f2d2c677ccef19b50c3e9c284070812102c8b58447088a0034008802b0a1e091c12782510c0618b41878e471ea639047368efb1e0705ac3c44e4783c214e4596855902d6348c72385230be1342e29b914f0aae156c5a34cef86ca0db46864cd989362b32654c00d088d05be14f875d05b24e140f7854d1686101c204840b195205bc0b88cd908960034008824f0c060c3a66cc75d05b24e140f7854d1686101c2048d0b1ae61b241844ca9853e1d7416c938503de15345a1816b0eba0b649c281ef0a9a102466c840719de45ac65482f51c65342e204875d05b24e140f7854d19b2101468581e10ee64c942b187ed1ae2201444d91a9082a35d41ef8bb6853f0b64222829f088d3b0e2b18d989c431e1c4114e15a33201ea708cdc3055e372a6f7c5df019a076252fca5f06ce29826e4c38b1e3d21c60b5807a8f13042c18d9376853f4e1420384090816003400780110056012c0228049048e093c12886010c061874316829f061e1e244388ebf055239b2438c40708160a7c4388e25055238b2438c40708160a7c4388dc305523722438c40708160a7c9c3847d1c2a122c0498871043a014c215840708120c3c761877d0ef61154086810b0a6e143478148718a5a39ea3c4c40708160a7c7108def1c22380c6dd8df30f120c6c029847b10ce12643e2877d10e13b0e3c780ad00f1385676182a91ce11e267108def1c22380c70a8dbb1be637ec21582230636042c029809510ce1e243e55293a52634c42608ac4a70f1d5c0f485270a5a16129c2c40908164e0e31b806d049d4e0601d832102d24dda9bfc601002e093a9bdc66723654de6031845ea6c302543308470a4331d0c0e083f69d5714b48a04ea7880e102409086c5061d3a8e33386769d3b1f8c44b4e9589b20412748c40708164de2744c40708164a2a728c1bb07e132d624d8cb485b30b647284c87878a321a742c01f028938a6203840526c2050a16cd35f1d120b6418b8e911bef101c2028be285b33a1416c87051d0a1024202838e85b30b641288eab0c324dec74a803f10ce1f2c40c8441087e143c28f85130a3638a47518ea7022e1ae490c857b1d3a12246fb913f837a44fa9bec73d0dad2e4635c8b8b8e7a1b525c4cb8b17120f1c5c8537b85b24d8c143537981360a5a9bbc1370f92219a9bac61f00a611529b9c03b26e304dc3e4822ca6df1d74383536d8c3e47e29b5c62b08bd4da6359810f09e93a3661a82df193d3a167428e8ca6cf147c09b4b1796262c442c88b169d0b10242028ae998f22c2c1b28c8885b30b649af8e8885b3394420484051d0a1024574840518ee2f8420582d9185d4d8e022844695d31024202838b15d12f8e39f83f295d34d8c2028e8d06c72ba41b1836916112ba6574836517c54d96204840507154d8e728935f1d1210242028e8586263a129b0c6cd07e93a161c58e8c85b30b64742535f880e102435d8308a6bb1024205935b80c2091a89ec4d922794d661ec8884a6af0ffc38687c2a6ab089c11282c88d7f1b0c35f53538e1a1cb29a8c0ab03fa068a9a7c21709b617ca9a6c6cb23e94d2e26b9176a693085c26d9176a68f45dc0ef87d2a68b19a433b529d819a4a729a1c865100617b40e78578a3971644385876b04024a341f291caa68306443918584a67f033c0688028a67b05dc38683a4a67708642f953398de20d5a99bc76b0b2217b299ac4e122ed4ade10584c5256d4cce10a9331871246da997d15d24fd1fee3f887faa65b09b483c532b8c361102994d3292656422413490f2a65709dc138906aa6533e747d5826b1f05365e2cf85991b2d4c9e2b185570a8e2cca3dfc2010f7d4c961b6814d0dbe0ce2991c55b0ac23632990cb37202f405c6a35307a60e2cea98fd31718114c760ae854e95cb1644572531b8e16496a98cd3171a92158c59953178aae156459d53158ac6453a989c11f023607da988c5a70b52163c5e7530f808a022a986c4f90a8d4c2e25c84dca613157c6a053078aba2cc2982c2cb2607003400b80bea60308141ec876d06e210528d2c4090706469297fc76d0e16166c94252fd880e06140fb52fb830a0eea97cc71d0e4218526c4cd891b494bde34d80df096d4bd61548e58a4c341b47f082a9217549061e187d9851a49820dbc1b702210e9e14683c30e2205fc92083a70ff2201a3ebc09b057719a414d42b58d0a0f0c14682b50fae1f643ed880b057607449244d35897a34d28e0d1c105754bce14d809f0136040a954c3ed25514bc61069240a56b0a341e182b50fae) (ReplayFast.packedGroup 6 0xc6c63b87cb1032110428f8e3a98ef05a411682531da50bee17b82fb18630a9c7448dfa85f70bdc9af82fb185f0a9c7488eb8960f199c33e432d82d208b412982a71d223ab217dc40705f62c1c7198317190a0e641964b07880e10141918c850786323217dc2fb0a3e38ca17dc2fb0a3e0cb67488e2c85f70c5c9c642f7a6be39746f98df705ee3894732831902d2101c2058e911caa0e6458342f7a6be39a46f9832d1bee39947308e5d185e0bdc1cc8e911ca90bde73482fb05ee0784618852b0a6239dc73d85f1021e39a40b48407081210141c5838f04a21bdc38286cd1bb639fc31091f910de21d4421881909ee10ec2cd858f19e930c67328407080a0f5467242fb808e143c289851b1cee39ec08b918285ef011c20384090d660bdc17d8e770a56045c66481470a3606f473d4c2f880e37dc732935f1cba37cc7488e55073205a42058b079d4e30c2196cdf3160e39746178e65062205a41968409080a31dc2078e58985f101c202851b243239ea583ce5d02d20cb46f98409185e389475f8c7d1cba30bc6f98e251d7e2c1c0b4832d03c2102429585311cee17c4359810f05fa1f9c42384f50ab2334a75fc407080a0c447288e64960f05a41968409160d30be6f98e591cba0c540b4832d0812102c7488e55057230ba753c2b91cb139c600b80ba9cdb007c05c4e4d8022007c05d4e418e8619f2708d27b10cd380e2b684709b7f187c029864300f2131c2294ce38c3e2a9a556c079240a190a553c6a10c852a6e0b68136874f0b4c1d3484585aa0ba462845218c3e190a16cc84508dd05be708822c82d30b64204840b02de1484901827f1c9a05a46df8a9b007e00cc6e14a9b8812102c316824f0032005c006920304fe10147018e5922a239745538e650622103c5568a9b01c202e40de8e6d19ed2a6e204840b240609fc316824f001a00645538e6522a2397420384051536390467183991bbe3952720c1e10812102c90181f304fe0414316824f003200347208e6d0a620502736c4090816452c112875703d239ec2438e7126f6199c2c286b90c2939060de8e7b090e3afc7384a9b880a2a6a556ce59081e370c0f981e1080a03fc76e8aae954f10248a88e5d1b86101c0f981e1027e06ec0df80ff1dba37cc73d8493153e2ab417a8aa69c071024205862d049e00640068e41063a0c4c8a78ef31d9a04fc0dd82af1c05390630d84090816480c128822d0f962064204840b0c5a093c00c800d270e05126e7cccb06da34120b4ce4d02d236fe7348ed70542377c75c41698812102c901827f0c5a093c00c804f04a24e140b4861b007e373c6df8e411cda08b43e5879502e236ea736c313229e38ca6e7c03f0c360c8411687cb0f4e1e5428f816d026e042c736807b1b9d39b62038409060d05a6204840b240609fc12893851cda370c712803302d236ec3c987a51d4e4d9c18a914f1cb93a9e085810d1cba3a9c73b4eed837a02e276ece5901ce37ca75fc6671d671aa433d4eaf806611048e680789d1b00fc8cc4e4d8812102c901827d1cc23b441508ddf1d6537ae13c8033103620543cb878100f60db48fc4de38c0219f26efc4070812102c14c937f052d14860b785211bb7376c30c86171cd1376e7a3861b1cfd14860b7852105b11ee63f887b89b97180433b4dc98d3e190a5f1c66723712f8639e86ce8a4314845f18e6917c2372c7968dc31c4a05ac5854be18a424dbc6e4436386c62f826e4c409080a2c541c78e609b77014c03d46419d1a3222290cbe3270a10242058dbb0076148479d8f471e1e187c6ed935d00c2094476b824f045a180430187c70f02190439f82ad1e4514866dd803b17c64e1421485211ea63724138822d0f96206428f88949b9300ec9c284090816377c77d935d00c2094476e824f045a180430187c70f023cdc320c6770da21a7c37b86408a433abc6e485211bc60944137935d26ca374a290c03b0812102c6f5935d00c20944127822d0c061f2c40c84410a1e148436a873d1ed13726085816b0a3e2e726ddcbe3270a4e4c7578dc91d7e36ec72681ef0eba153464d853927223d926ddc03f0852102420282711dee08b46dd873d0f8e22543c0850f26da1bdc1c786d3162a1ae478d85171e2d3afe0388eaf007e10a45f19385080e3d4c7208271045a1f2c40c88950a1e3a2475f8f2706b24e2477693769e4f4e14204840b271a3c9c39f86d50516180c124538d880e3bb61cc8c829b934e147768dc91bbe4e3476e8f378e7e0ab47934eed9bd64e34776873f055a3cda6e4d3931bc609bc6e44de39df600fc214821d0eae07a4204840b045a1f143e587c70efa20643c08441087e4db428786f70dae1b4c39e86030d5a182435c824f0bfe1614027801700c2114c23e84671bc54e4e9c9873f1e460ab476b4f0f8c3e10242028271006208b43e387810c8a1bdc58a838f1e1d4e4e7a393851e764e346ed80311ded4e36204875d081601846e5824f0c064e2e38386d09def187c138822d0f8e1e0432186450d3e1bdc6ebc6770c121b425f1c407080a453c6eb8e691dee0c5c5f18f229baf375c8a78e5d271a398420384051e5a389418c938a9e5b4e147368dcb1b86014c0198e7f0c3e07bc3ae854d1e5a1cf473d851b0882204c3be84550a7239dc9c8c6b9271f045c295920a9e5b4e147368dcb1b86014c0198e7f0c3e))) (q (q (ReplayFast.packedGroup 6 0x3a0609c831b1d01461698a85e30a563d9c2b6937b1ebd00268f2843d1026210c40e93150a1e178c8c2852b1ece4dec7af856d09e613c400485fd08e110f69b38f49262a143c21e803f1d0147969b38f49090e47928c2c5e30b164d9c98a85350bca1ae4286801915c2393c0b58ded008246142f285e11ec217ac6a35367a62a2b842998e4f02d64d8c6f64d8fa6be17842f28d8f0ab236529afc5e10bca4c8e2b19322a3333aac2f081e303d6178c8b59198a62b4c547a4935f22d6393a9afd3151e922b840b584491bd94c568dc8f670a264c5298ec05b0c4a114a24ec6b309e9058e385876b0ab2081c421842f021a058c27a8b550d5e1ef44348897093a4cda98acae10bc21794977cd390ab234f296fc0f909bd1e1e2f085e525bd1e163c38784a5bf4c546b84ec38bc217942f1855b1d854aee03191d2a533149c8dc51fd8bca179c7a94f398bca179c7b385391ea63d52790c5e10bc647f22e5c73d0bc2178c29885ca9ddf12242214ecb814e2dc62f081e303d6178c2e68f69038514a6294850696d71c9c3684b5b8bc6179c051867308fd2d5e3a085ce962f1aec1864ae18bc62b842f08b170e4e17440ca85cb0a1e14b429885251e92393c7b3803d021a04d43d2881726563a02588c5e10bc62c442328b5a962317842f38b1096a712f42618b48967f2cfc2648b5296ab0324065877a962f178c2f390251ebe2c5c5b58b5708ca2d3258bc73d15c12c465a8855716a92b862f085e31ed62b845b88b171e720f8c5884b179ed617842f18ae115ca3c8458b8e811dde0abc1508e231d9606ec1d48e4f06363c22790ceef1e423b2c1508e809e4319a414e809b1c460abc7404b7196d63c845b84b178bc2178c58b4add8bc2178c56e52038bca178c8c14ae18e7e2b82703c01f003204548e98f090c0231f423f856d1ebd2b8e5718e8096cf124c2214ae3855e3bba570cf6b1c0e17842f281e303d6178c79c8b1115c22b8c0e4804726f63a047af83171e121aec08a938f028a3d9c366856d16b72d9c2ab8b6895c72b845ad8e0703e217940f1875b0bce050c366852b1ece14e47aa921115c604541ab8423071d2b8e2f385e5027e003422d4ae19e723dac2f081e303d6178c72781c703362b6e5718ae10b1e2b6a790c58f16992d6e7908b1095cb2b945ad8b670b562daa5adc5930b3e2dc256ecb5b16ba164c56e4b119ed617842f18b131622163c5864f219e42480c740831d06420c4c79c8e4f1e1206ec35d81151c460c341d482a91d954a5635d938aa407381c9018e80a4f746dc8ac52039e4207c42f2875b0bce0c841898e4f1e12050c8a8852b06aa48447b385391ea947968128f5e9c03033494c4d838bca178c2f08d990bce360c6b891c71c0147062f285e31ade16446ba51678b1e359a8a5c4651acd405e8f281349e8f033434491c09c2707d40f19363246a03fa703c5e70bca2d3c2f18b61204a2d0c700c4651ebd37f6334867f07d60a726edc6f70bc217942b190168f4717942f38e230c2e480c8b3927b1e8e1bdc37e86fb1c0e452c2208813103645a43e68df5045a37f47008dbd0f46384c9088df91bb60cac1c847a390361e5c3d14e018086380470283171c164a1639f91e72433182433e4e0183c607ac08a86bb0ffe04fc8f38531039137f66fa88150f02388c37e8e07250a09ec7008df905420ab43108dfd1c16190c334873f24314a1640d87971c461bec2f285e71b7a0a1c9088e130f471e8c6dd4f47a40649ec8b38e230c2e3d1a93dc50f0a26141c70d5167a2ce388a7a3cf4710ea20648a58440a40737c4711851f24061bdc01e8617088220543c091671e8d486634f8678a40737c490192191941480e6f8803d0c2e147c220881b0f5237c4901927b2433486470591e70d76381418d8df4a4f717842f281370ac6493e2ad8cbea43337c41918df4a40717942f18109021a042c70d8e050d8a14328fec73d0b95141e2f285e30a0d46e635c91fca333070c2e64507822e141a8c1c437239d459e6fa826b1c0137ee3a181bf0b9d36fe19582fc8f4720543c0881b0f2e204c3be861f1b7e37ec029864300f21a0c17682030f45453e70992111bf1452e01f8df4a04b178c2f38fe98cce11da7b4c5e10bc63d963a185ca9ea7018c22d4f478c2e17942f3936d1c2648448b38df8978f2f1c2c88bc29e771c8c0c883ba9e6f1db438592849e5b4a547f44f279f5e40a424490249e3708941424f1780da493a572cae115ca2b8a787c52708913bee96386429def1bf413186449de70e5c14e4edd80b608da766c25904711a1e11b82390d0e1b7c96f4e038126122c7014ebf8ab23272753c62b08b939ee27a800508a93996274858b1cc939de3a18e549cd31c5c2c04e658b0215b42458d689cbb15b46b44e558cd219f271dc6690cf538ce333847a9c5b19cc23e4e258b961754704c1870b1137ee30f805308a537ce19e824c9bb718849774cf58c3e191263bc33d061530c6379931c985f007c05f432d807e4caa17dc2f726be0bec6178df7186233d41968317063638ea196c61b007e143c196927b18ed0cb630d803f0a1e0cb267ac61b007e143c7198ef306460cb693d832c986330c47044c2f85ee38346fb8c2e99cb1b341c74c2f985e3c8a17dcdf705f533260ff92ba98fb043c35984f685f70bdc9af82fb1de63c8c71d803f0c36) (ReplayFast.packedGroup 6 0x9c42e58eeb0bc64dec5898bf11d0d2c4e28385e10bc62c4c7528e9f1d4217ac2b68cc0994b145c2438e5c9627179c2f29211194a3b7c772849b1dc11f1e01f8619045a1f2c3e388190f0210fc3228d610b96121c2784b0f8bc21794587924f16252c3e2ab8563161d2b867b184871eb1119e57080090c3211a428380b10bc6328465a8d8f26f632c4214803f045a1f143e58819087e110428785cb0da61ab423384870a2e3d62233c619043a13c47ae84670bfd32c62f1937b0a0e17842f28f3f1e86172c7a2856d1982155c65e45078a56141a652c5e10bc6179c6528cb10b1e32ca6c7c7a31c1d32d68b5846895c311a4058800904d609641388d8f1d0e178c9bd825100122fc4650863d15c12fc66e680f917e12b862f385e524221d7c76f8ee50d5632d47704469816200246f88e270c3248d471f803f08d220543c08ae11c5e0a8471844698bc64dec722843f0882121c2878f211c95119e2f185e708d2119c6584aa78c3209ac5534ae18c3235b43348ae11b9219ea6dcc5e30bce027423f4da989de02fa297c7a30a5e383a6cdc1bb07f5363e3d1916b1c1d361629291b89ac74b1c8fc44ef803e04fa058d02509de02c46b18531055e36141598ed49b0b17842f18dfa9b070abc76d4d7389ba3d025afcd8f16bd358e27780b10bc2178c72d82b11cce06fc3a185d0995313747ab4b7189364c725abd1fd1cdd1f06310805104ca08da3ccc1bf0bc2178c2988b568db719a414e465f8c42187c238ce53242239ba10fc6bb0a622e2a058c4ef1c8a02c40538b7102a238fc24485e5043e1bdc2928e490a721e1c5a1421f9c7e00e40048617087e20543c08d6d23f218fc1738e3082a317842f1852d1eca4662058ce43016238fc2f285e71952116a058c4ef1d9613bc39e84ef014e17840f181eb0bc602c40e185d08163391424480390012185c2878443102a1e0440d87991026207440c8e4309de05442f385e5242238ac10f8093085a35b46d485e10bae178c23887c108de1c3c32f85d10c8a190c0ca876f0d0602c426388150f02204c8b486450db621b441c84a50196033411b465f84b2389a238c6611cee38ba0a8c0930b16029c00485e103c607ac2f185e70b6606540e183bf1ae638fc30b80390912054428785c9088635dc6b18d791026206c40e879908e202c432f84c50416496a0a8ce4303c607ac05385b3038635cc71f800902a2370403191d30c061a1e3a086d482a3122401c86170bce179472192111c56087c049842d1ada36a42eb826500a210fc4098815237245a440e877b0f02392411c847102a2043c32286431bd6197c3b786869ae714b47b44d6d8bca179c310861f1c5648447214d618bca179c310861f1d3e48447a5483b9076128a6afc5fd0bf239ea663c5e50bce188430f8e9924223cf263ec26b1db52e3e2b8856f22c12d9e021827b15c7018404549f98bca178c2f38d9b1b0a11946b944f18bca179c310861f1d5248447a844ef89e22d9c8b58cc7171e3d1424480390012185c8dc8f63012610b42f285e30bce31f46b38d691abe27e422184ed09de11ac409877b0bfe013c2278ae298fb46e42898f62971f331c5c7851b0916029c63e4b8f891646e405387550bc2078c0f585e31e8615b47328d770b4616946bc8b8f1771331e8dc80a71eb23d7479f84930a2e31f62f081e303d6178c6b48d6b0b22164c6b68bb5171f1cfc0e44b67a372029c0f181eb0bc6392c72281c51c9215b45b3851117852d9e7228e4b237239242b6848b0eaa39942f085e30b4a35da570c26b1c6113c62788e2710b30abc71844f78ada31f2278c0090a1e14cc29584f709e221645704ae38c3a474c7a84ae1855239f242cc0090a1e14cc29584f709e221641548e7290b321641548e6a90b3198424586170072110c409881d1c0639e41508ee68b6b1aec08a830c89e31d542f281eb0bce3af47628ec71d92185c01c856d1dde204c40a881d10861e047018c7d0bf217f475884f10d760454186853907763b048f392111cae1bdc741825923f113de29585330a1e029c00481e303d6178c27b8e6b1cfa39e473986170072124c5b3856d1026205c421885918fa397c35d8115061a0ea40e48e67033a16d41f18b8e89ef002428785330a5613da4ffcf2b062e3a7c78a8eff0aeb0cf48a844f7806e18642f285e7056610f47928f351e5e3cac2b68b67102645a440e88431c0631f42fc85fd1dea13dc2789151000a14e41958f2924223b34749443d8e7e3952004c00915c6388a0b1c5e30bce471a004d3671e924c5457085e10bc6179c0048f6b0a62393c0b58ded238e3d7c0b1848125be3d820b1d31500123dac6638e071b06179c2f191c71ebe17249b38f490a62393c01e85251ece143c5708db90bca175c21e8d6f1aea27fc6b088130aea058a703d31500123dac57085311c9e05ac6f685251e71331e0048f6b0b6717842f1873d0ba1002698a850f0bc6179c8f2843d1026210c00485b3198e14ac0238f670a723d54703813e998f2b8400485590ab6479421e881b0f52162c9b393150bca178c7278535086e473c784931515c217842f18e81025232843668cc10b3e331a740c10b26ce3d2401e93150a1e3a022d9cae1001215648f2843d102e216440d87a90b164d9c7a493150a1e17942f181950b6646147278535007a10dc8e78f090216)) (q (ReplayFast.packedGroup 6 0x47f474d8e6f1dbe018407286030ec607d401d82ff06360c84587865f067a09ec184843b87520b2a17fc13709d10bf62f285e3021204342868cb0820f06ec93440e5a57639bc0728b0f09e2197c95d863b08ce039458784f1257618ec0838f3d05fa11a43ad85330e0e1ffa083c0e5161e13c432f826f0c32480c65892bb0c7600fc11687cb10320bfc2e580b1020e40947a542ff807e186495d85e10bc6179c17f91c71e96120496f8f4c85ff039458792031962144c22142fd81ca2c3c9018cb109e2197c01d826f0c3208b43e587a7021a145454d41078a323bba072d2bb1d36018409b875f03ea07c43ad82f305fa197c1a9824d049e09447378edf22e2186418980e5021600ec11687c50f961e9c17f8cb10d66041c15785ca820f2d6c7a5842d0136041a17fd1b90a1e2a6a083c107044617fc17f865d1de503965ad8f4b1cde3b7c2f085e50bc618ec05884690b96141c04d8cb108761e640dd8f5101ca15b407c8cc117e232f221dc2ad1e510bf695d8e9b0a5e39bc21d8e9b04f601842f285e30c320c6c01d8edf04d608b43e2810705fa1ab43598cb10a1a004404544e98c3209ac5539297045910ee74d863b16ce11a209bc63b0c3a188430f8ae112924aec74d84e908d204dc5878b6516ce197a09bc63b0c3a188430f8ae112924aec21d813709e2197c233c31d1e521aec23344f1a57613c2274c6210c3e2b844a481370c3a3a6c21d831b06422c3c274865e95c3188430f8ae1161e04dc31d843b063608d25b2c137062610ea570c61f0c421d6c31d8ae10cbe1c1c0b886fd16752b865af81370d762b84191843a95c3188430f861d15c21d7c0fa8e9b1e520cf4185830900320ea48b8824e96bf18ec11a4b0f8bca179c5b4484784e208b23f3d1b919610bf6195833d1dfa042c17e44f19d3613a613d80611be504de2788b5f0c3e18842fb85fb0c3a17942f18137196210dc8e785072372149c35c8d6d198e143401e8109003211045ce91d3102605ac74d8de11dfa041c6d4413789e22d7c30f86210bf618742f085e50c762d9409b843b09d211a42998cbb0ab232da274cb0f194213a40f885e103d60494086803b02d625248fe8e9b0a5e0cac19e83851dfa048c17e8d610fce1e9c423813909ea06542ac8cbb196b1b341fd413796ca13c465a843b0c42187c4a484f10bee18ec0188271045a1f2c3d3879500f6001409b4cb596be187c31085fb0c3a18ec8fe8e9b0a5e09ec0308df306563bf421d810f05fa1f9c3d38137996a00ec09b4da99b7e14ba6b0c4310ebe07d40b5894923fa011474d8f29044a09ec030925f056600a42e5809b22e12d9627885f70bf6331c5b28d610a6235b4086803d173a1104409881b10861ea427a81390ab606546d44dc99e5248447494da98bc2178c65086cd0ba135865b284e90c7614d4659c12504692d9666384f10c7608d42fb85fb0bc2043401e8b9d0882204c42184f50ab232ea0dec1bd0b9913c630f86210a1e46e42788cb10a26331a278c50f0c3e188431d91b91962145428880b109e23aac2e54b5f8c3e188431d8b650162172c6598cb116be144428984f11d56331a5afc6210c3e197c31d8b65087609bc23486fd0eb61c1c2fb8d61198e14cc5af4d61807e3842659c63b16ca141c2344b658c42187c32f86fd0eb618ec38385e50bc6179c0b6891516ca04340858cb1239e2da677e92111d152d9630f86210cbe05b43ad863b0e0e1bf42f08b6f0bca2d942a885e316d217dc5ce8cc71a16163c0a884f0996317942f38ea524223d3a570c5e50bce11624a4c5e50bce37849088dc68cbf17942f38f1324223a3a2e5c5e50bce453a297c27b2425145e8b4878e89ef09641388dc6887717942f3865e846b11a405880090bc6141c11a8e791bea4dec8b585cb1ce639ac73e8617090e145c21d8813108613dc72f85b50d76454429789490eaa078c0f587d707761cfc0dd91e7084a0fea4ffc09b053525268a8833d0ebe07d4166452f88d2454435d85b5045202c46fa804700121d7c3aa81f103c607ac3ad8e6306aa119c733841d077619a404d829b1cb6090c9658275081e2522233c75b15c108d623480090eb6119c11a852f0b9627fc78e8313063a3c1c79a86bb15c31c1c8f349ffa2d6172c7a2803f0a0e3d8c30c85130882204c8b489ff0e7e3bac1508e551d9127fe2e584f10eaa07ac79a83171e0e16d48a883bb06560cf4334809b053632cc754452f88d202c42978e1e846b119c004861908d202c42f18cb51b1e4dec5708cb11ac23cfc01f85170882204c40a91690f0236a46e489ff1e56096418b8eff054e4544762832b0cd2026c11a829a9b93178c9bd873f1dc20a8472a8ec49b53358430c826f06260c743228eff1e561bdc96c4ae18bc64dec2c580090c32141c3ad8f4315c200fc21f881322d236a43838f1906260c7478292d91e5d36a602380091b9206ec6d44dc98a0e1d540f58f2f062e3c142da915107760cac19e866901363a9414d86211967096411ac2b7046932c62b685110bc217942f18d3b1a9a351469085a71aa6155c3668d5097e314e42f58f4c9627011c3aa81eb022a16d4014809b232a0eea3e3c7c706260c7477a47c79e1a0c5c77847a38f2e209a233c46908ce45ac76d82ad05423c9421e8ebc88cf119c37b8469016200242f187a326f61f1c128826b04b2) (ReplayFast.packedGroup 6 0x47cc233443b863639e429c849c82cf04340858f0480b3042c18d8b9c80ab12ec003844305fe039430b803d0882205c425881b0f52204c421877d026e175c0b3858b1b0a113c22a85690ace001402c80550df604d410085ed10ba10ec23384f302f21e2c6d6826b1b6110ee2c5844305fe039430b803d0882205c42580070ad21bec2b3881b0f5204dc409877d08aa001409a82010bda21744198b9d0dfa1be437b805500b211446c28139102a1e0402785e50bae178c3218683094610ec78c8db316c215cc24f443b8bca178c13d843b184608748e58741184d113e0b38d85000e04e422182ff01ca185c01e8441102a1e0402781370bc214e423391f90dfa155c78c827b15f5059e003844305fe039430b803d088220543c081250bc21794227846d0a6a2d645ae85390aae059a236c5e50bc611ae35c850c889f001c22182ff01ca185c01e844110361ea409285e502122e7409a8195089e480c29a8b5915ba14e47b1444f889e3c1c18d8e7c889f08740ca85e10bc61cfc5724007809e04e4030844305fe039430b803d088220543c085e50bc6001c35c850d0022376c045825126d9001e22182ff01ca185c01e8441102a1e04003855b0a72059e233936c800f113c027813900c2110c17f80e50bc217946a381250c2e00f422088150f02059c409877d026e114422a805508da14d4003842b0bca178c2b1936d0c7e094434184c30eea17b442e885f106621dc251808b1a8a01042f085e503c607ac2f1846b08ca17fc38787870d9a35d42e891eb077e070a236c617026e17842f285e326be362c6c6863f09861dd434185ed10ba20cc8a584a2889f110c17f80e50c2e00f422088150f02205c42581250bca178c2c5853526be4db4227856522ce362a227c0e50a72119a09cc44305fe185c01e844110361ea409285e10bca113c236858b027214d497741398bc61ae42f2850d021210dc8e785e102d637446e2831b027214cc64d446d889e11b46c2816b1bd111b622780e508860bfc30b803d088220543c0881310861df42f085e502d6379c29c810d1a8e081c22681370bae1d6c993816b0ab218fc6f38da708a213d434184c30eea1abc35887c325a9113e072863b08860bfc30b803d0882206c3d48813009e17842f2875b0bc6179c5998b31166a2cbc59b88f9089e13c4283846d021204340858f05262e1aec63b870688db113c215813516aa1dec100817908da175c29e85391b6e1eec2bb45078bc22cdc2f38b2f0bc62cd459885e5166600f4220881b0f2e1ea46c286b90a1a37a4084931700ee2e7409a86cd098a472c59e44f1824a17942f1858b0b2614d409a86b902121432221c0e50bc217942f18b5f05fe110c6ee816b16662cc459a8b370a724c5c7a186cd1b0a2cf42c88f4488872d7c2f285e30a0e3d0c35c850d1cd6042400882ff0c3200ec22184f1009e01840b68f1104f6022a283cb5f05fe039402785e50a7239ac221850702da3c4413d8c7d17d1141e30c810d007613c663e937089db1aec36844e9978e2f12233ce7904d63b9a10ec21d1cbe0c8c77a421d86360c64733404f81ca179431d804f1d32087417f84671b8e05ac5988b330a72149c752421d8bca178c2f380b108d237e429481631d4a3a7c29c8d2d1a8a119468f404f81ca04dc31d861709d213b405884691bf2394c10e804f0a0e3a92027c42b0bca14e428989e113c61104409877d1086357c22a85ff009e1acc5898e8a89db13a430b80e51b5e10ac09b85e10bca175c2f382ff0882204c40d8817102a1df442187a910961e042768ea90b963614752853909ea13cc4ef8d2d1a8e1154357870f16aa0164278849f826a47cc37d8179040207643c5886d10ba127c2f645cb8bca178c086810b1d4a460c74544f181ca04dc2f085e50bce376c31f869f09e234b46a384c309ba3a82278c5391b0a3a92276c5e10bca178c2768d451a8e163c68f44ed89d2039430b82ff0882206c3d485e10bca178c29c8ea5086e473c745810b09e214cc2768b9c8a6715640948c9c89e3042c09c84ed8636394a274c03f1ca511c60b58ada88cf0114233852d0895119e07281250bca078c0f58ea908ce3c3c6fc81c51d4a066429c8ba688cf058c74f85e50bc63aac7548f0f1d4a14e4233443b83c6018413d833d1be60e34301830908460cf43b181f50875110e18d832106464d8c74c8f251e223be413d86bb0ebe07d4030844288cf15b46a24443867a091c18483a922e10bfe28a82ff0a1e10be8dc851f1e850bfe0a8850f2372147428a8f6281cb039417ec5e50bce11c2072c63b046a0bfc072894904e20bf49c0865f09d232c421780310c32087409b85e10bca178c2f3863b02d61e249b88b0f06461aec22192111d0e0a1c1578af915e62bec57b85cb0aae13b4322886f0bfe197423584668887110c74d8edf067a0c241d482a11d8113a60728949006209c42f285e30c7610dc8e78b0f2372141c2878f0308d1119e6dc8e9e85fb043408582fd19621b1458744438bca179c6e442ff8a1e14543f340e5a3fa39bc0728f4d05fe03e42e582af1dbd0bfe8fe80e51e9a17842f384de81cb47f40728f291dbe0ab473740e5a3fa3b7c35084bb0c761d7c3558e9b01ca18042f18e6f04d60bfc05884690b96141c3cc8db919623d447a5856d1852330c120827b22a2197c1898b0e85ff)))) (q (q (q (ReplayFast.packedGroup 6 0x34fe6ad85611a7d395e921867e9c9f0e3c1424e4b872a4ca2711ce2304ee09ac7c34791829a15b23bfc0790f221dfa722c201079e48ea717c5870b02062c9054e23a13a09a47d64e1f8ef246b43d34e1b8b72161a708c38f0515381e09481a4960b2c140fb4e0380a62edc2904dfb8222057a6fcc5631a0937be10b934a9bdb04740fb4deb82ba0d526f4c03f0459379e00c80869ac300c401f8f9a910b189476e41cf83fe0f7c44241a781fe358408041a5834a073c0d347698ed21cbe3da888f0e5d3786292917e8e5322243944ddb8b561eec8df81a69b9348b405e4dc7965a33dc1bf8d268fa3189402d87d1046d36fe6818cd506ca2ce26dcc18922b536a60208da900822c4c1634db784ea096c82b4845908a0bac17682d715112ca61c08b289b1701a41264be997d2362a65ec099197936ce04e80ba96cf2bbc0948b7495032a0417682d705ce29da44ccb6711320bac1768a789b6301046584da981ae02ea6c6cd8d1b4f0bac16b8c4697bf2f7c17582d705ce2f52630cda7181e0b446304da785ae0b9c5eb4c519b4e36a25ffc19107792f7e6288bff05a62f7a6d7c06d049536b67be825f1f1136a660782e31a0532de0348cb69b4f0b9c1758bf49b3f2dbc91080bc985b0b9c1768a7a97d30bb41758aae8f9f035c5f447c18c421f043e78642960b079c61682c6952b06440c383f895032c1454082d115292c1616a82e517bd29a653482d516092a8655082d5187d367656382d518c1365e2b18d5a9b2b22549834d8d9a060b4c6304ab78ac631ca422c845156e0b4c54a4d8b958e0ba46814c5185c60b446284d75958e0b946074b6796ce22645404d6f8ac632826b6c4511b29358e64e856316150ca609683289ac3085c26e4d5f8eb21c1a696c29b1a17003c00b808a998f45d40fb4cc380c2017c1ab4cbd835e02da5c8c047172120960068cb08fa31f44412919c996f0d0c1264cb1813206bc05f4c7d81d63aba616c3ad014249fa614c3ad05392fc60df814297d3026c1634bc98c42190a5e3c1ed01fd2ede9028078973b08548db4b91837639b409f4b6f838202f2441c03311052da60318ea696cf0ba41728bfe910701e48e6888296cb034c1634afd97fe30b41bf8afc96bf0f8c6834b5b81a62d5610781049627026c05d4b1183b6079c07f4b0f87764bec0c680be8a2f00cc02887c10a2e01e257cc0f915e7010405d4ae1841e070a56fc06308b92b7677d843e95b7034c54dc20f01fd058e3b6816293f30b4c95a42438452090a4f0c209248d277e2c8931a8f1300ec3c447ab898e1eaa15ac2df05691ec626687b092930824935489da6ba2272356c2d50d5914a63138528893b047424e444397d6110a03bc59300ed211e30c88469213101c8c94907880637ba47cc5931b2d22562b19308902f033494f481182fe49da37dc61b0df51ffe2928b908273143c09c47e787a64cf23ddc20125191ea621488948f4f1de4408478781aa44f2387c5e322c51bee01f843e8df30ab415090de8d67076c0f381028d630ab415090da8d5f0b4c16889468d5b0b44455465f87f619760c283bc8c77185c44145ffa652099c13a8f888bd7147c22045cb8de64b822b9c6270c521d922b3c5bf0acd15b636f83368ad716ec96245698136025c8b8456789f215960c385848a6701ac22d45298cc61852283c62f08b913ce03381f689e309cc13c932c89a7083c06881f6893f05a412c82551e3d12760f581e90d7e0c32238c5e701aa07da236c225086618dc38a4467920e242430a44518dee4c82227c5d90bba367a221d15516de45542aa8d9e864f0bd4193443b8d261852217c7530fa50bfe04d829c82cf085c26d810282c7166c38592e925fe223c0e792bc82731454217407782f200d202ac20b098a4cda01ac2010345001e0039299027200d40a88f62806b04e40728055000e04dc31d85390bca078c0f5815122d611a40e28077006a4d8c6f4816b15bd01de23485e526c637a40b58b42806b387c01a80ab00ee4d8c6f4407780a605ac22a87a300ed04e60728055000e17842f281e303d6178c2c581390a7245ac0e2816302ce35c42ce8d9882cf17942f185a90b2635ba0b1c5e10bca178c5db8bc90b1e2f2a09cc58b00aa001c94c81e303d618ec70d80b1024a07140cc85e10bc64d8c2388de680ab001c9b1863b000e4a640728eab22d6015409c816708d2012422585e10bc6379c0b58163168a342c5a386cd0b222d320b1c63b000e039494c8eab22d611a409c8de7005e05ac02a816702c63d6458886f71cf2119c30c920682cf11a42f085e50bc64d8c0b38de682734a64755916b00aa11a4024844b02c614e49b185e10bca178c09c8de502cf05ac5a18b610b1e2d8a09cc5e10bca178c2b68d991ade2d842d38ec31b3a1b344fc405588d2058c2f285e30bce3d8c7ae853926c637a40b58b4316c211945a7404f9ac61102003c63b046a110c003804f24060bfc30b803d088220543c0881710960394226844f240617843ad8450809f0154003844305fe185c01e8441102a1e0409c8b9d009e04dc18d8f01154e3b3a09cc10908da059a027c0e500aa001c027813900c2110c17f8617007a110440a883d102e212c40988430bc239d472f810b062a10ec7318d8508da09ec73e80110bd61234044856b181a038431e84d288a34c9c59b444fa6da) (ReplayFast.packedGroup 6 0x318c63584fb1dce13fc54285630fd60ca44ac896912d620263658b188fd70f545bb8a6d18790ca61bf82050ee6105440487eb065229b462c432995121a2c3478b7f170a2e0410b84db269e4bcc2dc8477170611945bb812d0652050c150901a95132df45368c64950b13fc5bc8563189e29b62e3934e89ff07ec536877306fe0f6c20a880d0f6a158c542895912d225ac27f8b1892b3170c9a744ff87b61a2c347875318ca2564632858b0b3a31c427f92271a212a169a48c5894db158c9a48c4e94c307747a2495995da30f227dc95909f60b5453149599dce13ec58148ad94c20b541748b0089f73b9c456895909f629b416a8ac894db3b9c456895909f6256e7738c6292b3211454589591dbd22b6773895b108a2a2c55988ad05d229b42b18ee494db30cc536924316f129b662480ad032a0f8409480bd152e050c6258fb30b5a1d047da48ad95663b9c4ad8a8b108a2a2445685631d3122b61bf82050ee622b44578b19150a0f5420a880d0f6a2a34547924314d92a3e09480af15da067c2c5859d0b5a05d454891b1151d2ace773895b1516211416a82d30ac62ad45598a978b863d62549c01708b92a2e5458a9705d2314a545c2d505a62ae24adcee712b629d656482d518c5256616a895892b713ec228872f8e7e478227dc1a11dce13ec16a872f12b22a82397c4fb05aa1cbc4acc68d0d1e1d642b0855b118222fc55f8f5515811cbe27d82d508a247841df872f23521b5a397c1a115ae1d9c7738a750e5e2b4227dcee7034213ec61f868d0d1e1d644ac895b1632158461c8f0f0ab630ea3fdca8b05ca2f5a27dc45103423b9c27d868d0d1e1d64763855b12be25747aa8c5a89f747841df8c750ac231b427d91a914e913ee3b3872f18cd0e862b183a088a3158c07183a18d1a1a3c3ac856108a23c244f58d3d13d213ec58c432582960d5a071c32523b6038c16881a11dce2b545ce91d706b20efc1f5856318562f446628cf31e3a0a340bb8cdf05ea1e443fd83a0864b31ac7904305897a4972071cab723b60684773856318e625a44b58b85187a1a2c347868d0c2a07ec1bc83e1025231a42ef80e3188205341828a9323ae0fac6228bd502ee15b43f987ef0f6a1fa40cf82af06490c168ed8b85187a04a41f0875301523d0c62283eb0846076c90683bb060a0a6c04d800f027e3eca071cee70ac60684639868f156e30f4346868b0eb2038c549814f8e7e475a071cc690bbe476c5c2812907c20de41728bdd070646dc20f81dd07d60d4c6228f0301c6053c8bf8c6e9a2311ec2c04ab79dce068455b8c6b8d1619f262cc56118d506860d08ee71b4d068677382d718c6344477382d70342158493e85c318b106866888ee70342475c1f583bf173a0d648ed82d71ab63c742b18c3d170a31146208bd5025207ec0bb814d0ada1fcc63287b5015e067a6adcee705ce0b5c2b18bdc9a231a7c7904a998cda0a620d0c2ed05ae1a7c4228e650ac6356c0d0856124fa170c54741a185ae0bb434f88450ac6356c73a91e1077e2a642b0927d151e162c2e285b7034229b2567c5611a211da63488f20834304a40fd876f05da1da439781a102f22b3a4c7d1db11c923de47b836d131d22de45b836d11493e6e2b188a49f233e4446c82e913993e4617582ed11793dae1c891b69ed3089c112822925cd3d9e34a86990eb210dc78191f5044a0d5a7b2c73f0da93d8e7c8826920a93d8631386569ebf1cf433e4f5d844a0a0a34ec6030c121a727acc6a70bdd213e2ef88110e22213a7aacf0f16313d460ee854a9e9f06840cf849109164a727a6c5010e1d3d2e0c6829a9e9307b40824f4583da040a7a1c3cb01c53ce627d854a9e57076c2114f218cc619e2449c22504520d42427c84f11253c7e331867a9e3b0e0c5ce443b8d2e10ea78ac015004602fa10cc21926613c3e27d8f098a96151c0ad845c9e0f10dc21985469e0708a421b86c50c293c061c192cf047621ea77fc04101153be6113822516c93bce35c86d29ddf1d0436b4ee78d221a5433d45ff8bfe09cc9944bfb988e0b545574bdb97b60b441698bfa9dcb3a6416a8c4e9dbf311c1748a8a8f7f2cb456c8b210f7e2cd276ec09f05351efe14680af0f7d20d64088835102d3b562c481e50a9d3b3611890129d97365469e85611aad3b1e62c856118c5224644881a097b7312c1718bda9d8b2cb425e8b2e97fb3b141688bfc9d8b313c1718bdc9d8712f467c43a38e1a0e8a760c5631835381e1698b2295db02bc7034ae795ce0b8c1688b0095cf2b9c1698aec9d572bbc1688b0297fb0b4c5fe4ea99d520b8c1688c469d532f5c1698bf49d4b09ac1298f929d433a8484e8253216d3a86135825f20a93a7e13b825d04d2415a74dc2d315152ace2b08ab29d332ad4749c2d31525298652e82d314c13a2e2e092508e5f02bc094872e97ab310417a8c448e5f16c439781a494f304a46ed4a7797aa29dc17182d1151129de5ea8a7705a629e25eac2e505d20b545ea4e8795160b4453d4e8382ba0d5a740c2d517ad376e1f28dda9cf71f3c93f4ad58ac62b5273bc071050d39d616b82ed150939ce02993750f4601e25c3cb871f7a0a847e84b87855e0a9482d4ad595aa0b546394a7594ea0b545c34e6d854a3f02732c2d705da2a5a543c2d705da2a1a72ec2d705da2a2a6adc2ed05ae2a4a68ac5631a29)) (q (ReplayFast.packedGroup 6 0x1aac91a867526f618ac8a6870f0b821c5c9bc807f0ace3d3428192fd03ee48ac76582f705f606ec49f8e8b18b124fe0b48c850d5e094c49f4c859dae3ba4769851b19092d5626c80d516a935fe0e280a705f501fe2a0806b08bd01f6373854c800301fc000807c9837306c6bf826f04c6412276fc6330ec93b562b9865295db3c5c166869b15d93b2e9aa8029244a01841664e9d84a6099c8584ca3844a0b3a3e4c01300360222235c46b0a690af61048416845b177c20186891d3a0af2099c03b045a1f240994c8d8d721412642cc8d07aa0f0c6424c8da2a632325afcb5f19120f746514b5f87aa2d7a763c60312b10176044805d00c612da60dd0f3183641aa033c45f00ce1f4a762d107222e14648164ec38cde11da755c6650cf13a9632587149d43380494e88390fc13a663268714800f001c00444138eee49942094e8b8ca21aaa743c6010cca1f9432a47b183be45e22f5c02f0bd50e9e10683a685c30b843d84e658d4e3c7a70dc6eb1e7137e638b8e1a8f230db43c84ded8d1249ca423c031108d37ae38b8e8a9bb71bcc6f54daf8c6e36ba6dcc3ed22c92e3e2ed8b8e9077177c41d4d7fa15e095483c44a98952141a686c6a51ec1306e12c90a496932d246bf4b4b983636e45a58d0c9b730df41c08b249af7085c2f94b49969235ea5a5c37b169536b600880190115369e06680af13f1369624684832205365e6078c0d0992300a6aacea11aa93656009801b011535d603185069adb018468b4d698b3a16a46c8416f8c3600fc0b74d339a6644026adc491092644126aad075222a09648564d33a0da09648534cf38d4e040243ec63104911a8e3ba887d0d4521fe6998cf2883321fc20c4d498aaa30926a0cc05181a130c6074d3f97ea0f6c5ba4d3d90fe4922616cc2d1a4921fe43f8b5c853f025414f4d39a116122484745178572145a699ce9f1d4a36b260dcaf118360dfc5fb4d1584da3e2a13cc2791a2a3e247be82631f05345668a826f04aa3e4a68acd151f5509e6699827904c209b482b4d339a66413413290889a6709c412b90b09a2f18c41254d1584b23e3a28bc2650a2d33ce6888fa519e63e02688cd11236a4122688c27104ae42ba684cfa504de3e02617c011185d33ce13882591f1520a6414846e99bf431488082a720f1331604c80be98eb2b440d0810508e22562639cd470aaa2cda4ecc9d913d212f44ea48f791ee348a4f6c9d513d213244f64c7199ee0dec5964b7d8d2646cc5be4c6f897a34ca636cc11181a158c5774bd58062466c11646c584522f52285c6c50a152e565ca8b9b079e3382634c5931ad12e561ed83c317291ff63fe87df1c01319e0098021017d2dde1468e0096b32d645bb8d410aaa352262dc20d040a2cda47bd1211aa91fd647b87f498b336547658b3698a7266450d8937141226c451e86df0b3a213a20cc777083130b62618d1a97d70d9c1bf8b1c91ef30b41bf88f696bb1ddc35144fba6462fac27d8b5c912348747a5920c8e5b1c340bb88910e59274621b80150862009c400c13f0a691fd64e8891487ff122489543a587fe1b7c1b082f5112e1fd440081d58ada07541d24c4f897a2312625c087050d08e602d8238989316bc9254b498ac62d225cfc3cb079a2e7a622c5bb24a10d0e1458343050d3106819911b063642125eacbd5005130ee56f8282957330ec591450b8242142a555d29315752a8e020808694bf2aac52f837f06da2a8a555cab914d60d945554c3f83b617ca61ec013004202e261dc379191130e63a987591da930ce7628b36985b23dc1b388ee93a327441b2899e97ff1cf49144bd58ec21d7c08c8dec97a306346dc4bc7842e035426b810297330d4c13d8356970b08a408e915a9707057456047738ee610525c0c14302452dfe35d830a96fb03542594b798902220a5bbc5610ab634e25accb311666154c59d4b058b962b02580d22909b92bb6317845895af07745e3406f8036005c006823f02aa01ba56ac3c107ae0f645cc4ad183ba3d22567c54d15834c649904443888636546b6437386fe0dcc5854ab79a06340426184c91a112ad62d8859f1aed13fe3b087530ebe13fa559c66b08f52a6606a84dc952f1d843af8a918132025c0fb42c38ec21d7c16082c316092a3e6168d74951b476c05e495b8ec21d7c54c8edd23192566033845c8ff71fec16a8e86901319b414d47bf814207da27fd20f049d0ca61008dda81c7038c773832905ae2c0a194c0e31672038c77383291d5513ee2ab8b5886533b9c071832907432c8c1698b0286530ca44ad8ee709f6475c63583eb1532476c78e83bf01c62cdc1d08b2116062b643df8b0b16360a3417a85a90b7a468c86443a191fa23fc404432992b6038c6ca8b368343076c96040e387420ca416981a109fe2a4427f83a10342038c4ac44ff951a2a3c27f84fa9523345468c4a8f87423c82546c3a1034234fa4accd971b49225629a86b90da10e861d0889506520b4c27d8c6b151a25646fc8d16951b13ec0a78c6a95134c0c12748958742256c44a8d5688a334047618cf6874313ec635845112b20e82358c6b121220a8c832495ba69213ea228c4fb08a2256a542c1e70779256e27d934906520b4c2b18ace9137089c11489c917fe26823f5c3e107ce324a194c3291e3d13fe10b889a8653256c27d832908a34d2422843299dce) (ReplayFast.packedGroup 6 0x284c510892d1202270c27c857f142112ae25d85dd0e92074c0eb85df0e9a0b3c25786d7086e45dc0ed870f0e3618542eb85b709551c3e2dc85ee8baf12ec2ee874903a6075c2ef874d059e12bc8bb81e10bea175c367870f0cc61d943738d811a1e361c38fc57f169d1c3e2578213042e078416785df0bae17745df8a7317661b9c26687650d162f0236bd1770426076c2fa86d70bde16dc3678cff1b02343c6c38b4f0afe2efa36bc5b90291063e0c7918c8a8f010489044af8bb2177c1678d30895b182436a44ab8e3615ec2c34473842a10721e5cc3f0b090b3e25d82cf079611cc35c86b509564614217854a895711cc35c83cb0bae12ec8d884ab0a8d11ce25d83cb095e12b416785d70bb227a423944ad886e10d4219871e88e710ec8cd8f510e36185423987d303e612b43b244af859e4612227c38523f50f2e6a382cf87960384938858b0bb612ec8bb85f524a6077c16785b71dd22ea2167c4bb24a617d41e592710b160b3c2ed8ba51a7633ec2dc91a31a390f2e93885db09760f2c2db922315850f2e16784bb24462afa167c44f09760b3c1e584af0bb617742b085ef0b722d822b2c6b70d7215921e5c3cb095f113c37b850f0dad0f2e16784bb089e1bdc39f873d0bb617642ee8d990e2e28bc518850f0bae12bc2398d710e1e2f2c2d68f33117e4d0467883cb197d22fe2878ef28e1f1c5c0c3870f0d724e4430a843b038e077c0f08edf096d12be71786b922a9113e25782cf0bba17645b182cf095e113c2ed85d90bba366445f8bcb197e04b44938da10e1e4e446d58968924f177425785d9059e113c65f88bf1796249c1df83d9245a344a493c7270bba12bc2ec82cf089e32fc09688bf1796176c6cc850f0daa46642eb86b70d723d242b28dab037e36d245fc5dd0bb232fc2ee85d9124e344c202812b032a143c3a681d703a61d240a189691b420f9445f49698bba17645178a310bb636642eb8717219243143b28cdd0e020d7c71b4927825606542ee85d9145e28c42ed8d990a1e1d342eb81d703a61d2420689271b421c5c8648cbf02860dc46d58e370e021d92493c8bf07ca0f7c64744af859e12bc25d856b0e9a075c0e987490bba17d42f785b919fa2e9c5998d4b0aff0f7c45f454f8c564de2257cc5d059f12bc2ed85d91a9a464c16744af859e077c25d9177059e07cc2eb84af1e92176425d854f095a12c421a89e91ea112b63a8853f0959153e0f981ed0bae12ec3b2854f0866115c2ec89e90e35153e2a7857f096112be16781ed0eb212bc2a648bf8b5e498c62442cf8bb6176425d82cf117e1d6449386b90a9607748bb8d4c924f1d647838927087522fe16785d709761f4c25b91b108ae22fa493c5db13c922fe21a8b548af710d489e42cf8a1e175c2ec84bb1a9e1f4c25b843508e6115c22291ad236218546678225059e22fc75d8e970af625a415c8ed88af717bc2bd8cff17c122fe3a681d30bb212ec24689e90bea17bc91192530b7225744dd88bf124e27c416e9142a3633d2435c91b4a35b12ec25b84570fa611cc21a85d70bb246c44ea8615235a46d635a81ef0a9546c621a86b90af618542f78a069a9f12ec8d886b90eb23c1c34986971a9e18528d8c7590a8e152c255842e9a9f1a3c25d8d4f0bde16e479051ad8e361d943e986eb08e618528d1cd430e9a075c3a483df24c64d428cdc6030c0e115c7a851998d261a3c33b51959b0216dc2f7518d831600a2277c00f09dd140628086eb1e113d4621d84b1096e11cc0f68fd10c2910be0f281ed085e16226a7c5d913d112b60f384ad0b11151e2a4854703da1d6425b4cffa2ee1b9c7a84b558cce2d5430a4c5d8bb617746a24ba99a9e177c2ed81d70e9234bc67f8d531a422ea4561868f07be02ac3e98cc91c5a0b748fb8c5c9a9f353c8c68d20a32712ec0ef9176a31b133456151858bb617646a65167a6c604028b2c1e70b11458e2668a06a2ab16042c1875325a137e60c8926e987316e461f8df88e3f30e4258471b8e361c7c30a51538d1e1f4a8a7c0d5096d112e025844a9a8f17742ec8d46a29718a43758614a2870f7c943513d8cce1852895c6010cf521ce41e882a9097212c4395121813a00a2411c84b1045446e04b809d0fa5210603c87971081445e08b80289c3f083470f4aab95564a4c69184c51a354326363843aa18b1024374876486731b643ac8339045e0b3285bc6911d1538b60518e2c8a83150423850b189b2034c8bc901380da404a857c64b0c29415e0098021017541568a1824ea05b02b40578a6ea02718dc22e4fd18dde15327dac3af25d93ece34891791eb33d641644fad8c0219627d5c6bf0611331e66391789f4b0b248b880db04993e4e00b80d7049a45e27c7c6c10d7a1d927c5c6eb0eca1b042a74f89880a17843488f4923c2467c39f91e70e021d947bec6650cf9148e29184449eb3035c14e4f559d4e18ac4ac806d22f13d36316824c9e8b18b47a2838504993d2e55d8c0300ea2cb27a4c6b70d6a1d927a2c27d24353d0e0fe83e70152068a79cc719077904f609d813d24493c7606691e29e1f1a24118888c8dc71b9437186149e071b1c9154ee98b8617ba773c4d5256532161f791d6927f083c26c80d5127e040a570c20f15c21d0c0e24b55804211f249fcb5509b203543c384330d1e1f4c2f38a6d041e029c05980b523b6))) (q (q (ReplayFast.packedGroup 6 0x1a6c219843501be12e277bc1e503ba071a779c6e71e0d3bbe1468c869dd71a3c2584d8b830e4b72643d2b724f238025eec5630ab22f7451586e714492f762ac8f0714492a5606f916e93fb12244fe4501870a1ba41a981dd0849129e8fe84a708162a54760850117ba1d943388c871f66242433e4bdd8c662f7456f915f25b5321e76085010ce23b0428093550866321a280caff0a0245c2643c6371a164be414e4bc787be2e2256acb8915aa321a54ac08d094e2a5432d8b6925b63bac8ec4a95894e018c54a8d8b01a6023254ac08d152a457c80980631dfe2f1c6368eeb9b0e31426c5d2db0a0e0b3254ac433094e2a5411285010c6e3c5c8af815d17ba362c2a54ed78e6e1d926b1cd631941362e35c8e829b0f08542124a95894e102c8fe806325b6141c16681e703be034c90a8041008a36046c584e1152930ae84a825f209d129e253808c97fb47842734a959aaa03a42478aba8e6b2a541d8872489532f741aa44a7894e17a4254873518d92b9e1c88b9c8e6b018c6858eff15ce36bc39a8d8097bb18cc37993788e6b0abc1528eea894f018c04580451b2a3bfc57384a91b5e47f421980e317ba362c253845d0c0618cc5fe8c2b1d3a101439a91e098cb1ce46e54bfd85a2317a253cdaf1b0203545e384a7020608545fe44a7894e361c24482d118c92f7625480e300c63bfc5738ed7178e2f7426c86aa9daf12a4071806323fa11743198eef1dae2ff2777c06308ba18cc3018f530952038c6ca8dad15ce36bc8fe843318563a7420291e1233e1d941c88c3f07560c32615c4db07952f7661582d717b90f1e1e393529787163c2d485a1178536de06a84d902052b9e254862b0cb11b063608fc50072425a360c037007e400a254cd4715ce1b0407e8063095247f45ef840508461d9439c867e9a8f18cc37393789a5f34bc6db8d469dd70aec823825f20cd3b66031930e9b431cc433b4ae78d82018c25491fd09b2368422e8ae71daf10148eb87651d931ce46f14d819d92094c6c04ec99f9a09ac7db4ae78d82136426d8ae697b7124c2448f5a95cf018c22e8ae70d9a378a573cbfd15ce157c5ed46c1a3fa018c3608bdf080a085477f84230d6629842388da108ba141c39ac6010eca1cd433b46c180c610cc76086ab0c562da49bc80d50d813b063478d748d83328c3338eff1b2a298408190af191e07843608ba89d77198c33287649d73162c2f94e9d9d3a2f7a6b8cd7108453a7644c80e3197d3a5e35c86d49d1b0afc95586da9d0747d430a866922e139f6956820f03ee040c05981549ca3198c33492449c6f11f43e94e2f9f6a1d92090c12122fd3836190851f19fd055e27e8157191d343e06c8d0e9bf71b1c30a4db5842e040a674c3e519d1305e60b8ec115e136ae37386f30721368631986e708c136662478039087d2fc62988bf09a2719a46894d8b9b16414412f90989b1709ac12990b29b0f361c13582532169361e84d825f20a5360612f8fc89ae3077c1664d4f8072185c3108adc9a8f34bc826825f211134ee07186aa9a5f09ac74e4d198ad202fa68ac7590d55344e36d8299013e0b32687c4750fa533fe30d8e8c99e31cf433b4cdd8dce1c1a65fc0d30599328e06a868f09b21f4a647c6e70a95317610085930bd91a8e26485a90d45312633482fe987f1bcc7414bcb8c423bda5e0d2050c891ee63018652829b05343dc879088330d9416f8418834705dc1e981a2972714b47774b8997122b545cf8b92977f0bec20384051ca12ece5608ba98bca4a825b6c6030cb1204617884c71a7915e60578cc883a31194388817f102215e442981d1106e128a5a9c40d19422c549ac4b51841e071a5a3c043222d2cfe59f8b6d168e12fc5a84b3f96a62cfa5d3c76d02f2167c6644ba58b1e11942bc4ba3872a0d522bcc5ed257e15e25b9c2d5018a03b25b1c6171d5d2d860698b6522e207dc34c8d8a879b180c36a41d5879a075243cc879102d1efe14b809f0f7d2d5612a82571f392d3e68a90a496530e144e0c6e90e0d23fe4e089bf005123f647f88fd005129ce333847c9427193c30a49f19bf607da4f2c60d0cf90ffe1ff8fed1fe212047f743ff87fe449c242912487ff123c1ff48bf917e19da4b4c37d1651249e5b9837b1a31058e2328162917f180432a456b893615aa414c6070ca91dee30686768ecf182c33b474d844e328a3a4c5cb1b5e376a394c651070e1c1a38fc6e906a51b5e95681c28bbb3b5c2ee8e8905463ae22eecf230bba3b5c74482a51d71177620384051c1a394417d45d78222010c0a24091844202443bd457f9cfa15fc77582ad087a3cd22bfcec905423baa2b5c48110521bea1b0c4df1f1213820eac36105ea1c343b387290fda1fdc0ea45019b5e037c80944af8d921852255c40b0d321d921e5cb190d550b3e315845883af14b422241d3859e177c2ed8d2f097612bc2b582cf0e9a177c0eb81d30e9217741e586030dae2e8c25d84af0e1e17d4167874d0bbe075c0e98749095613e46958d3719f215fc59744ab897612bc38785f5059e1d342ef81d703a61d242ee8d0f1b0e2d3c2bf9194879712ec257856b0e1e17d4167874d0bbe075c0e987490bba12ac35b86b90a02343c5df85d70b6e0f2a2ebcd870e3e3602280c2cf0a0112ae25d84af0e1e17d4167874d0bbe075c0e987490bba45dc10986d70956) (ReplayFast.packedGroup 6 0x218440b8a37028e28942e185b7140228e451683d705c22854232924d1ff228d40559349119d0b867918def0656259446782e114690f5e1f2897e828f06543078027003a182c30280150a1e051c1eb81d1137a25942108389070a119c0a08951049a25fc4ca830b1241051e2878027086200544b189f7028e40da1ebc3d712fd22ce47183231235205e4598861123e0f6c40b48b3923e009c00e8023002a1e444018929091227f4298897b116610cc21b8a0493fb065449489f713fa1e42502d0390a7240ea4fbc027002a10dc28789630a26051c81d499192ce289c4b7cbdd1209259e2a88555121d258e21884370a2a147c8994961a27614e489c4929886210cc21b91330a7244c2430c9eb039e1fb2401c433086e3fdc29c8ffc8fdb278c3e8c55911f51e462198435086e44d429c9136839f073c77989ee8677157c1038bdd0b92283452c84bd266d073e48f8433086e15240ee81e5039e1f442b1855d120a0cec3c888e48677162c0ca833a8fa3247c0e78433086e15240ee81e50b16243c2b08a2706761e4629881c2839f3c1c21984370a92077421a81e50ea2162401380150f22073c20e85d3028a070a20ec5c51251073e7838433086e15240ee86d918623bcc20e814b09420cdc3f688050fe6079421a87510b1207b43ac81cf086610d425c8027003a008c00a88fd140a27dc0fd817906d6241c4b047918b862f1a0e7cf07086610dc2a481dd22ee12ec36c8c311de610740a584a1066e1fb440287f31072200c0f684350eb212e40f287510b12162c0e7890b122e1dcc48141cf886610d425c84370b1207ec1b587910fa2073c40bd1e113791f46511881714891e464b7896312ce1dce2328f96894310cc21b8c31132110761ac841c86770cec21984370a9207b421a8f070eb212e40f287510b1230c42b18937133228f450d81fb02f210043c8836d0bb605343f680cd100a25ac1b5c1d107b61dca19dc433086e15240f684351e0e1d6425c81e50ea216240a586d91de630c429b8027003a008c00a890b11de245448188e5121e23f425e820102f21dc423285ed174a218442e874b0fe220cc2b6833b102e12841b587d0978f277456ac8fb13473bcc2b089ee931f09a41298f8c924304a4766491f8c16390248dc433086e420c29c907e91c710cc21b90310a7240ba46dc26d19fd234e17480a9199107ae0f587649193186c6f448c58e7e366a3fac6e906a1107620e87f491772f1c56a48b3825223f2454c023002a3bb2394c6e90e51217e013801d0046005447e4625a322110211cc62504711ec66978c1a8963163c41a432b886610d434784d5096107463d881d1065626f45ce885f01a61da445482cc90bf034c3b482cd002a2b8c42f47b183a21ec44de48a984f6217e78a91a08f63475c1f580230c160a7491f867a87cf08ec185432b83a226f48ed80230c160cac1f4829d247e1d9a195c20f084507464de87b107ce0744799832b1f12217c7a98937123623942b1893b26620e240ef841f0e863954900485f803a1814128824d22f2077c8db921707221c1443f41d187ce26f43d8860b03a219f22f4c345049907464c781d11eb617a442f9217116622ec1c288a8917700540138ff1123e04fc48d807506ea3dec7c183230e823ea2459d1db127517a67ad8433086e22a461891db0bd122a68ed892090bf3c04490899f0eeb084499845e98ab624c21f3c9bd0f6217a41f3473b8bbe240a1f3c7671f12074479189eb13b607f44f983e70152162c26287bb10be1ebc0d18077086a10dc4d18df913cd17460ca85d08bd326f43d881950bd23cca309c7b300ed17a6011860b0bd246dc20f81df07d60a7490045e98c1e009c011860b0bd23c041858f2b053a48043a192b08bd3008c3058435086e17a421183eb0e760a747e69165240117a6348840b03be078c73491790eca0d1430941d183a2235c7c491e10bd21d0c47145e98c161c9c33c41d18eea236c0e880230c1617a414e920103be108c3a183f88bd31dd446d81d10bd200743028435086e37e4459885f1152108c20f81df22f222ec6f98f2b0ba122ee20f838920a2237a454c1d111523c8c46483eb11c6313c3dd48b383a222a44598437086a37e446981790b161ebc7cd48b387c222ca3bad05311761dd42c581d11152080479188c9098617b442f87af118a3912829c1d111523c8c46484c3086e10d46fc88d302f21dd42c582010bda217c3d788b30b160f847cdc035118b02bc46241d183a23e6c46f41d1a0a6084430593310c2607448ae8fb283a3162c829860f004e0c2c79188c9086a236c341877509861d9c6dc8deb118a22ec0e888d2a0a70844829842511bd414e21984371862155c46750519f123e6c46b47b1937a3d4c3d8504da09a29343ba8a54a09b1dbc3b88a48a007183c3684ff184220fbc20e4f53a3b63d6a3d8c7b113793cd62ac88e49cd3008c30587530e320a748b847b19ea6182c7ad8e690cf600743028f351f9a0fac795841f084637cc3d84fcd804e0074011860b0c0a3ecc14e8193049a48040ef81f503da46dc1a282c49e6b008c30587190e720a7479a84229cd310d421b8e689eb7182c33e4f539e023c8c30780270046182c33d867d06163cac14e8fb32402077c8db827d1ea30d849194f3583be4802799c60b0cf53cae1f58f2b2419362e2dd8d8a9e47)) (q (ReplayFast.packedGroup 6 0x40a2aec3890119144618083bc89d735f46b284c31b1112c6316827f242512861dc83b50ce227fa233c0d51d29113e3538f48886f356455a8baa886b188430c82590c8910ce30d861720f1107601e841c88631b9431c4427807a043420ed01708810f961f28da5221e120488343e5a21a444c243910487b3005438e8721215d0f5e2cc85af0b4a368a1b5c3d319250d9e11482270e460ef219dc1ff03fa22f219bc5890b061c5c2ea432b8712194414243278d0a21e45ae42e181520a347e741d196aa2d3a0e7c81d053d052e3748354824b44a47f940cb82f216741ed8578819312f42584027970e0072011c3750702328200ed0b920d60aa47ef4015804e10c400a8437003a03240a5896f0a6a049409f80231de6032c801414b8192008c779833a8197008c7798433086e30c43078027061636e406583591fe22c52065c0c9086610dc0118549003a3c1c3ac843503da12e44ed87510b02052c36c8ef31862032c48a899f148232844db820702fe0bd419b87f30fde241c3f4896d064e0f040e840cb819210cc21b80230a9200747838759086a07b425c89db0bbe1d442c0814b0db230c42b1877111de242c47588f308021c4417a856d0fde1fc43f4886b064e1a241e083d8819310cc21b80230a92077400e85f102963bcc6188027086200544878a4d133215841b680c90a6a04948a880cb14a204fc4c28db913620bd42b687ef0fd20c9c1e091db1379032e0118ef30c1e2daa05cc6831021008e00e87ed004628c4910801d004e10c400a843710021fb401189310c1618143078467003a009c2188015086e28940a0812b208a40fc288903c8047007401189d105c1008e00e922113d5007606589e30fa227ac00e836726920cac06589e30046005445480b9032a362c4f389d7039e0dac4ed436781960d9c4f1436b886a10dc275846506d6147c82040cb87ca06541eb8ef3019623ea1f2cf1500390cee2af833a8673035425c401d803a0ce44f5401d8fa200721ecc1d111cd0ce619c801c86d710c42198435086e258219cc36705c2275c2db850f26920cac4f381cf13b6230423280ab06710d9e17085c30ecd0ce62198435086e401429c9006803b00744eb40cb93d6158c4f740c997ba289a00ec43313c63c1c3ac8435086e15240f684b903ca1d442c484a10802052c7798c31003a162c213843101960dac826836706720f940fd83d9149a290450f8a5509923174232885d0d82213406443d983f6065421a84370b120bcc21384310ac628f450d8a4902f2119425f86830d820324629885707721edc1df92eb13090d9e779836686d7032c4f1836b0ece490c2e188e5134624ba1b5c9e30196007417983d9134615dc4f1801d05e6032c1ec89a3086610dc2a481dd22ee052c2508ef30b16113c2ae81fb097610042138431086a119436080c910a6215c41b880f253a10741b6836b12bd107652c896d14aa49341ef81d087b310cc7838759086a10dc2a481ed097207943a885890942100436c8ef30b162454485890312261dbc341884f11e60ee41df924d0e82245a065c43313c63c1c3ac8435086e15240f684b903ca1d442c484a1080207740a58ef3186200742c583d9019645dc9a484bb15aa176c4858903114a07f420e45db93c610cc21b854903ba032c56a917709764d2400e83d9094210040a58ef31862162c0fd844f083a15722bbc5c313b9157621984370a92079421a8f070ea216244f3441d886210d423286c10839113e2198f070eb210d421b854903da12e44ed441d82f2176c21380c910a6215c41b880f0f7a4a7406388af11be22dc1b540cb803a278c1ec819508663c1c3ac8435086e15240f684b903ca1d442c484a10802052c779858b084e10c42e6850f07ca07ec0658a4d1482287c25e84650d820324429884d106e217494e85ed12da1de40e840cb829610c421a8563147a286c23286c1019612ec2608a6111ad032e0bc85db03f6100421380c910a2214c42b87f1106e1ef4992929d018e08bc4b5921f11ad03260bc8223110215dc3a5810f26d220ec42480c90196002a1f2c223084e10c421a890f122a242c481873b0ee208040bc84bd08ca3174360885d109a1e2c2bb80c90196043c3c2936887b33bcc1eb833906cf268c487833b8aba245219cc4331e0e1d6421a84370a9207b425c81e50ea21624250840102961b64779858b0676243c4728905122a242c481873b0ee2172425e8465122e1c2c9a187f310da1a2447381d106ce0ce219dcef30c1e0cec2b18937144e1724368433b88663c1c3ac8435086e15240f684b903ca1d442c48ef3186228ac526893b1482287c10385c9067612f42328a5910ba21a4419880f253a25b45a981d087af2b540e7c41d13b9051e1ef92eb25724c0200ec1cf13c6051c1f283d7004e007401180151412156447e43d7828e0f944b38817123e051c1f283d71006217c2ac8905123e051c1f283d71006205c3c8885f0ab2245440b891f028e0f941eb880311d6183c01388610616113c4de83d9122d218629888b290bf29444c283d9245a26f240bc14707ca200c2e4899090073cd449b43e5883a0b8647d855513b9051e0a382e10aa6200c4ee85c3102e27cc1f28976902f051c170891f07ae156c42f4803828e0b843c8c55713d50f5e3c88803091224a2170c1cf13c5051e0e7891f086a) (q (ReplayFast.packedGroup 6 0x229600a914a831f00540c746d7802a1b5a1e5c0150795227e00a8eca827b005409e488d802a4aba443c0152559220600a8e9890f30054752486b802a3c0a371c0150dc521a600a927490c3005486446c5802a1b1242fc01517a1060600a818080df0054037443b802a10ea294c0150a51214600a934c909f005499f484d802a47d2424c01525f1090e00a8242907700549614835802a48aa40bc0151631204600a889e900700544434801802a47523f9c01523a11fc600a91c2839b00540e64715802a1c520aac01502a9056600a81588fdf00548ad4029802a00a230ac0150c291fb63f682a125111fb683282a51f8d1fa600a917d0ce212ba1e4c3c90fa309441128d9510fd0fd60a483f48f57168c39547a78f4e23b41ba89708f4f0da41ae88e88a83150475347918726222c013478582d239fc1318e608ee71d4c35541eb83d207aa3b8c59b0ee51dbe20688ba87bf0f7c5d346c185b63c3a161c2c30d8114460c485108d5b1ab403a46af8d5e01d23b3c09b1f691d2e3498d0e8e5b005415b807524490f4e1e9872c8e772df48a746c18cda256a0fdc1fb14f1183e2d68d688c173a7c68843c187822e7a2bcc1d1209241ac1308f808793184438286d087330e644e9432780ea0a344b9415380ea089c1e48327051a42ec03a83270c0a054c4f280210c1a0b5416991db117a182c4e5893f137e11ec4e18deb01922722193c3270792415c2bc432782a608a411389e5243a1b0419384bb24aa183a193c0750452089c4f2921d0d8226cc8eb89a105be26940a980210c1a1cec4d7925509ae11ec4d38deb064e26b239dc0750452089c4f2921d0d8226cc8eb89a105be1a141e4820d1a791b06114822713ca48744d283c902a601d4010860d14da24fc64289af08f61b044d08deb05a626b42c7923c8d8326bc4d384bd13491a0606a87d28c1f26cc4d284c9135d182e4f2815300ea0084306925509aa26fc25d847b138637ac4e488350b2a46a44e2456789aa4952252cfcf054e3eea1e4c15313ca476c1e48229044e279490e84a507aa25ca252c3c3079308a411389e5243a26841e4897489470094009813e8667273c1cf898c83b31f843ef81d906661d3a192c5d900ea100c11482250ef24bc4406880503b20c943e141538452089c4f2921d02a6319c2bc4401815a24aa1fec07505a60b5445e43cf87fa16ac1e743fd9266164449a43cf8b3e28ea1dac7090e161c3444d43a58e121c2c386856713590cd640287db101a100c0628209111a0cd40ec439f845208941c387f4873b07544ba43258db20c921ccc5a7137d0cc61148225070a1fd203ac95d044a089c5b28074865f0084306847b1416163c2d485a7147e24e46f58a5682a7054c1e483e11245054e4b983cf1239053629d88cc81734a0c4a6407580ea2574307860b0d82138a03ac95d029a01d477c874b0662131436088d880eb053403a895d017208a411282271df24d5457f82c711561a043a988d903ce077c1de81532662080e451856311b9054e45c88bd041a0bac1e18d3c817301d44ae8229044a089c9aa8aff058e1d643a981e71ed20ef405c8955128a250c0a98940817325740a680b926aa1d647b48227044a0b1c0ef8203131a4cc447685631339080e4ae814d0172080c4dd42f18036004c043420384524d543a98227044a0b1c0f383bd03be2bfc99882031ade23a2101c2290406294c0a989b4840708a42b1891111e2054e17a82ed21c902e60a6820b0bb225743078225044e080c0a982f101724d5416387590d02030c7b4832f13250bc64ae814d0406054c1788229044e43941cc90c282a70e5c20683310d821cec063820b044a089c9aa82c70eb21a043a981e703da3da44cd815306ca24420a9c77907fa1e9c70f880d0b1620e425284a3089a118c2a68587146628fc3708153171d080e4ae814d040608a4112822726aa2bfc1638753150a26ca198c60f044a089c57f8a1c8407082c307822905e2080c91e80b9134e0d9c50b85930b2224b46dc8a208407183c1df83b5134e1eac11382ab056641920a6c60b12ba183c50c807512a61b0452386830bbe08a411282271df24d5416388d50e961d643a980c303ce077c7b483bd132e26bc200832f1396108c99883bf121a292c4c182030ede0e9417a90c7073e0532197c4010452089411382f10eee082487290c3215a0e6c1ce832f06624582360c225044e2bfa03ac95d044a089c57f8074878f0f1c79b86c085df3ce41f8407592ba183c77c876700ea1d2c46c84c5143901d6114895d26aa1d4c1138225058e079c1de87591ed23be412880132462030403a82ef117222d445882f5131e420203ac22911b226cc4cd891100ea261a3b3c95d1df209443058225044e004c52388d505de1d2c91880c08e9b272c47a8559138d01d617a80751f4d1d2e305895d0c1e1d343a588d48e9b182c4ae860f099e131c50c474b8986231a32ec229044e197239dc9cd078626ca1dac229044e0ed41db81e70ea61d32390c8c7015624b2360c8d106ce22e234dc4bf099a231a307c0df0d361d32305c95d1df2089496d822715fe0b1c0ef93348c0b183433d45db82d61e222eac31b033d15e611385790b3a16be7df82a520b9167615082af1fa515e611392608aef13242d4923c86cf06441b3456d802a0354204815d0de62e642388b850132) (ReplayFast.packedGroup 6 0x219441c89070ff237b494087450e121c442f688d10b16169429e8581119613e446640ef8016015c03a80ef143224d414681fd0152380493c8b7281df00840058013016e03bc03a822705c224b2077c075051a321c05484008017015c0a9807502e605941f483ef001623844dc8a21149e0a3464380ad141d002e0a9816507d205cc055805700ea0efc1148225029a002c50c89af13060a3470087dd0ff20e8c17a8997187e0cc4517890d0ab6292a005c15307d201d411482250016269c4b9817b135630fc4c5817d01de1b7c4da832b128a08c4115904882fb0e944d4855f11e105ee0a983e90016269c30880250042183429b817b01de1c2438589ad08f6494470485bf241503be1058153077e4974077417b8dba1b844da8331131503be03a86890ed6082c2ec84030f86225c436885d0f361f8c41c8055256e03bc016817c8017082c0a983bf0e1a002c92e89f4801701d400587e116ed002e03a86890e1a1dac10585d9018a100c43287a1107201542f692b701de4a746f685a7005a014c005817b0a76225c3f1817c82f7467422a86230459002e216809302a60efc03a821b104e2084005882d02f64d843fe9280829b054c1df8075080608a411288c711aa22e445885df0d121dac386828d1c021f843ee87df10721fe43a78ded07460bd445a8c3f029905960b980ab00ae054c1df807502ca231c46a88bd0bbe1a243bc92f1247a2034402858b10724a746f68463033e23842d18591119623440c383670b0622e427c814d26ad067e0a9807507da37ac45c83a711a105960a98075033e07640b28a4f14320fb44d7828d1d42380423187dd1bd61fe49208a3a82cb01d40628153077e1de40b2928313e9059603a8153077e1de44a492f1101a1e8442a802d100a1f6c41c923d0d124a746f68e011e3a122c04981650ade05f60d181d482cb014c2168153077e4bc440788050ef2082c2ec8075018a100c10d88970a7646744138821001620b49b0817d0f160c9419a816511d907660a983bf00ea270c4e983ed13420a347508e0108c61f746f587f90fb227220cfc19f13d207644c68225045230fc3a641d982a60efc03a92f1247a203440285a70b221e8441c87db10aa27d40eac07100ea089494e8ded1c023c749b0882f0f1a08e41e4860a833f054c1df80750806067c4e58a190eda177c34482bd101a201440387a110721f6c43b8855253a1b04038895303aa26bc32e83670e1228ec3e192e90ae20cd20eac22526ae1b7c5258651050d067e03a8153077e1dac0cf92f1247a252440688050b4e16443d088390fb6215401689f503474a746f68e011e3a1b049b0882f10561e5c40f8dbb0ab246720cfc20b02a60efc4e1819f13420d9c4ef89c8833f01d434483b50ed6082c2ec80c5080608a41128227073a273c0cf894704621b0484f90a3073607620cfc76b04161c9c328819f073217b20cfc22510c61e7c73b80ee82e70ff4055805700ea0894356832b05aa080c46a40ab80ae01d446c80ab12720b5403a8a1d0d12177c5238153077e100c0b98a570ed6067c4e683e913661c341468e010fc21f743ef8865107221dc3a780551bda1eac36c853b147e1134514930d1465067e5238153077e068a0b9c153077e01d41f783ed139a26cc978828d1e8d02ae46c8057148e28740a983bf02e602ac52b819f139a068e197923c833f054c03a83eb136602a477740ab81561eb20b9c8d9025f0b5403a405780ea240c17888d9143a24e42518a5700ae3e4416d919f0baa25541c483831366294c4cd81d5130d015e52b88d9127222844c385d51366015c055c0ab1415015e0bb81fd0bbe01d40628153077e100c10d80ed02e61e6c3ce87db0fee20cc3d78e011e3a1f9c94e81a3033e0a3c02b82f90b3e16c40978783105a4d822eac1fd00ea0d9c51f81790b3e02a47a187b316e5128e17888d9120624e40fe8a1d02a60efc03a8021002602dc16a80a916e61e6c3cf87db1016380414689b307d62734251898708223eec1908fae85e3240c17885d50042004c05b815300ea08a4012801b0c1a089c39c874308f617cc99d8c3903f2076c1de87c913ea230c49588ff134a033405489f88f9301d43e488a7118e22e46d388bc8f93054c1df8075044e02b47ec828d134e26843a389ac8bab175400d822500261aa462545d58d5a01d448580c50f92054c1df82290042089c00980b7120a24644a781fd015203b43cd879d0fb61ebc700828d128a3ce40ba89411f7617547ee4905844a2412485c7c9044a22ac482c87f07931aa406042f19206184436882250792194417882868793054c4a583c9233e0fea481d24313c913ce0f481e11afd01ae03584f28ce702a417489e0853720ec0e240a3814619cc14d4747818e0ba410480ad25061194076874725461e6a341c68305d634f247dc8fb2486309247dd31f0d9a307c2af8af691e708bc907862d000d23be06e802891d7103475482e901a629ea474cdaf096a404a473c26b0c3200c4472c05301d62edc67148e38e0a1b4a136c03f04da385446448df8c0e1962351c2010d45235e32892b2919f1ae4293920a918319c430a46498c5a09fc32b46478c9217dc3234871805e21c245dc62f1dbd005600a8e7c916f005474148b3802a37ea457c015168d22a600a8a12895f00542574547802a151a38dc0150e35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8a0bacaef06e22fd209fc043027d05ce721831b1df905360a6864482cb14e48ce41618cd21cfc33c414d84be096472d414782d605b46ea4141845e13dc1328dc4816f02dc0a085e11a45050605b85e10bca178c18781470d9a05020a3cb411686157c6b3412f825e2ef42c88bb8828347042ac8b4d0b222d12097c5930b5635e2066c0cd0b4a31a2066cbb90b1a2ed205cc6090cf502de81280b70bc2179c05c8483090e35cc81280b9016e17842f384dd0916120c06640b9816e17842f380b91e7e123465440b9816e17842f384dd1eae48d42488e16816f05043af86ab025e179c2f180b908ee17840a380b71e7d051e09785e70bc602e423b8ee10282002409b869f0bc2124c30b8e1709be038407c8de5006609dc32188750f2a01e4072c05100a603920a0c12f0bce178c05c8477028248d479f848d0d523d5a0a0ce170d5212447ab412f8906122c24381410d5204ba0a0c4870916120c00485e10bce05047078f4109be39ac76d80f91bba09dc07081370d3e186401882a11d7a1f5c8588f3d00a62ab20a0c5e10bce48d405b8e18825f3d04066d2351c3102e630086090c1a20d405c85e30b4e163c6a940c5801a39c205cc6010c1a182441a85e10bc635342cd8d58816f384c26f408f880e178438c88ba810b127c3c24077880a3e3a010c359173a222a00dc1b9011d004e38284ec8017006c45880850036002c0a98021044e004c097898900ee25d41f583ef064e247405b80a91f9d01de0a980210c1a103403b87770ef2261c4c1868f0ace13541f8934706ce11f203bc40d00ea03140a983bf0452089c15e880d100a1ed43ed80b9123a0fc4054867306ce3ce425d898102ea076c03b88d31d72260a05cc075018a054c1df83ed064e477c4c38567130625e42659282810b1c9c4f2405d86f20d7c1b8833280af23d41ad88ec803701d400d805705aa01d416b88d880af006c02b805d0406006c0a086ac80bb04bc00d40578016015c03a82d511a9015e26a805c8037054c308801b0282479a00dc0571296006c11280130fa2237c04483310e0a07443d3906a80af08a400d82250026015c3e888df01121c1404287f5019a2632042c7d1010a1c1446f405780ae22ac4a3814712ae1db403a8153077e031405c41478e7e054a0a0c01b044a004c04382870e0a0a0a02bc4bb00ae054c2fa80ef8bde494c055c74107f501760a98611004218343478f650bde45dc2db81df1c6d015e25d800b00ba02ac3478e8b00ad02ae05588d9148e132c50540ab8156133c8b140ab91aa1324461405d8452089402e80ab0fa220a438286ff06a203344cd88b5099e265a066c075044a4b22055c9551156133c4a9405d8976002c11280130d1e015c355870500ba15e44a54085844a07441b7906a80af054c01ac61123cd002e005803500ae02ac25d80850bea270a042c0210976009400d8013098217d447f405780ae00d400584bb015649544f24057806a002c055803500ea0b740428057001600940098c3d019a03bc0a089f50e42240409f812982523eba0a0c4bb004a006c0108013098223f477485ef141e162c2db814702f2280a077c9fb09822842066c1530c22143c7b24085806a021400540ab815627d42628a06815713042658a1880af00d402b800a810b24b4260892a80af25f42608978806b22c405580ef00ae23643088225006a0cac3684035815601d4463800b0452006c010860d044a181c455803511720d9c23f86ad045641cc824849b046241c445a8c3f08c100d604280351169021645580750452006c112801304620bd4851904b010a263a055c0cd117a03bc47088c7001612ec055820d24a62352055c8bd0eda02ac45c836711a205042c58591258a23520a0c8bd0eda0ff40a983bf082e201c43b83c6819b229c19d88bd0282229c07788e10eda01d446380cd0016074c0a983bf0806230c25e88d51146053446585b711a21dc40bc885310ae20dc3db880f0f7a3d3c0b08414829b162c45388e10a1e04ac2e9836707a622e20a0c8c7001612ec46184bd0bde2352077c8c7001612ec07788cb1dd2235425e88c281df231c00584bb02a60094010860d0026143c23d88c3097a235492a8c39114e050446888a3025616b42328743208502ae0a983bf00ea0ff41468f47082d015e005869b1186131c4fa400b80161a7c30240358452089461f8331119a228c2ad88dc801701d407780c50156002c02b8153077e00d40b2814d124a1de4941892a829b082c0a983bf00ea053416a80a916e61e7c431880b0f764bc44e989a10e32226a0b2c153077e28644d789cb06ce28ec3a38a06806b03bc055800b00ae054c03a8035135e24d4054836707d607f45b98a3b149e1e740bc83cf0f5e3d0a01ac00b01de02ac0a983bf041600d4491836707d624cc4ef893c806b082c03a814d05aa02a45b9879b0f3a1e7c41987af10c61eec0b289a7137226b4643929d064e118c01a85a9134900d638b8153077e00d40d281750262161c2de89a882cb054c1b383eb148505361058153077e01d4054861316e503be055800b00ae054c1df88a711aa22e4100836711a2164c07783eb13be2382077c153077e0ff491e88bc815702ac02b822501de1ab409788d507fa0cac10140ef81de002c02b8153077e01d445388c711aa08040bb828d1d42380423187e10fba) (ReplayFast.packedGroup 6 0x7f600190c483ef000c26941f5800615ca0f8c0031211078e00186be836f000c0db41d980064bf20eac0032625074e001883a837b000c94d41b9800645ea0cfc0030589061e001889c82fb000c3f24179800620020bbc00322f905ce001918082cb000c8d54151800645ca088c003022105360018764828f000c0fb414186b213c42ff8d08827304e40a08c210ab2307a0a0c55f1a9104e657a8af70aa22bea064cc0518062f5c6068bf30192302a09bc003035245ca09ac49b00a62104268412f800601ac22e40e5a62204ba05bc06104fe495a027cc730aa2157c59940038006013c58540b199fa1564591404f800617842f28ebf193500be3cb887080131e8c0b24007806205349954003809e000c05b857f1b0a1d0405880e502a200bc0098009000e04dc73c8e6b0a3200f430b8441102a1e0409a402f805e397c072c1410272051c003800904b2186402780b70afe1d043cc802f0a5a1b5435d80e51ba105060a381410162002400381391b1e096415781d4829b473403d4139827205340a08d831c1d053602780b70afe051c004800704b2186409b87410f3236140178b930a5a47f437b86d50c8a1aec4378f0502e61df40b241398872051c003800904b2186409b80b10076013c05b857f0e8204e422088150f0210d432186f70d3e13b40a0804f005e381415481611d61051e02780b70afe000c3a08013028200bc70282af1d9d05060e9804e8163013c05b857f0e821e64001802f08d2004c71a404f8162051c05b857f0e7a08d410e83230d76013c36a852d1e49013e058803f016e15fc39e8147000e002412c8619026e05040178ef51e5e061c27685190dee013a09ac4ed0dee0532058c0b1028e001c0a08e79001202dc2bf81770a5a39ac30b8135007a145422088130efa05945ab4177805e397c35d80b7171615fa058c003005e02dc2bf81771bb237146e883230d7637042988115227e36f447180b082ef051c01780b70afe05dc0bc8e5f0d762e2a0bcc14702ee002400382650c3232cc072c00901ca04dc2f085e508d221c427d8bc082ef0024003826501ca02dc2bf850f0a6214b423488710f2e206c3d48e6b06463c920a3c0030e0a17842f28ac080f700c4028825700f5050605b8d850afd000e0bc802f1de202dc2bf81f10eb6000c003822f06aa45440be87410eb64a52001c179005e3bc405b857f0282000c0bb84ec800705e42f185e5005e3bc48c18f19028238e428a810d016e15fc3b187550bce067c29686cd1e2200f40be8e63028e2da478985392656204c3ea877d1086059427a8e8f0bfa17ec479827f08aa497c00182b7037236b458b41b9872e0ea41488eb4828f186c28a80b70afe17842f181470ba2109a0cfc179005e3bc40a086bb016e15fc36a81778e8205f20a0c179005e3bc405b821f0afd00be0bc802f06320c5c73181350e0a02dc2bf85e10bca389c2988442826b02dc2bf85e10bc611a40588531037a37d2017c2f3033e08740cf831b02f2398c0cf831b021602dc2bf85e10bc606e40048d850e82001c73c851502ee2d5c6e28141005e01440b588710f261e5c3d2881b026a1ea40ca8e6b0a5a173a0eac0091b9a3b6c02886170bd647344384151816e05442bf41b9863602dc2bf87410e0a1b440e981b91bea1c140fa85e10bca078c6e2816b1cb603fc0738a6714ca155c53541d3816e074c2bf419f816e15fc0c3819f1c4e21646f881d3838216ca0dcc28116d9068e00692d2833f02dc3cc857e830f38f40bc8f0d016e15fc2f085e50a62061c3828442830f38f405b857f0a6217842f180b1037a382a0bcc0b70afe36140bc835903e217943ad85e70372074c0d1819f063a061c3cc8f2f06aa14e49088f28833f02dc2bf8d85037205e40e981a3064217942f3819f2422392429c8e4283a7179c131826104aa002473c8dc50a722da473741b982f20dbc1ba83590bca078c8db8b26834739e429c82fc82f305e405b857f1b0a17940dc83211cf20bf40b681a283730d643ad81f103720d4c05b857f03a6087c71341d38bca179c1ac875b03e206e41aa921106a61aec05b857f1b0a17842f1831d03a6075436a85311c92390c29c8c25184e30746118af7040e1c2c1828c1483ab02dc2bf8d850bca1d040be8f291e5e14c429c88fb0285074e18e85e50bce0d643ad81f103720d54908835302f2001c05b857f1b0a09fc11d81d50e82376479481d31e5d07560f191b70d7602dc2bf84ed0daa19442988d8d1c6106e60bc8007016e15fc6c285e50bce061c0cf9211096206e47248e431b82074e29c8171166506e60bc8007030e067c25880b70afe0d646c285e5064239e417e8147034714e4599419f9c560c84729417986b202dc2bf81f10eb608bc1aa81a302fa36143a0819f06420c4c2348e491c6a1aec36a830b0a1e14b400c8e3f02f2186c01f8e430c4a05920cfc3590eb607c41178355034605f405b857f0e82361473c8e270a2a05b418a8e5f0d760c2c00c81b902f213b473786f7033d06e61ac875b03e208bc1aa81e30e0e49ea0d1c3590eb607c41178355030d067e0b2882323e5061e1ac80b70afe45443cc87c71cbe0c44733417d82fa061c71c831d1c79061e19083231e1905f67318e27063e399a0bcc5e50bce05e20bdc25d18f905e6315846082ef14e40b28e2126d105d60ba837506de)) (q (ReplayFast.packedGroup 6 0x3f22267c383050e133c26944558c3e014c01986170a4221bc43a877d0f2a2064229845500f218ec3d4853705d20b54232850f189a482c6fc417b8c2e3bec6cc408989ee475c27b80e101120a84156825b0a321f5c91a90d51d520a0413e8f9921423634354865102f61ac228cc2ad0b3a0aec334840f001e005c27d842d0cf513ee0458bdf09f31aa408044f78112096c2458dc9055e0ab42ce840f1f96094c261842d09e1130e33482990576007c54084cf268910b635282bb0cd2344c05084428113130c8eb82a1055a10b43eb90df246a022426180f91f3218641358d6101c23634754869f09b20a1c8098e0321ad130e2168dc9091510b626191d709860ab415780890b3a0aec00784471fea19a414c80a101463fe4800826b1b1a1a7c26c86a7037a13dc754842d050e187c8098ff689ef0ab42ce82af0576028433482991b1a1a9c0de869f001e111c7fa80a31ff209ac12d8ea904f63f2c310842d807e18643218875103210b2261c2ad055e02242ce82bb0cd20a64050801f200209ac12d848b09861a9c0de84f10712133c36844f19d0229ea261c01f002e096c5408383099e461c6e5824f050d022626191d70986372404444c381121f5c245808905420ab412d86b121be48d486a8ea91b1a13c414384c32026235c69d44f19d6e054c041827b01e202048508621154e21d440c86fb090243645f1923711ae00541c74089855e0ab412d859d20023fec05182bb04d6003c00b809f011213c48f082690712038c35584f58fa6451a278c2ad055e4004135859d0576003c00b809f0112028c7fc8ffb04b6122c080827b1f9618846c68aa710de1df43558b711d823fda044cffb1d5209a40448f7301d629ea267c3890706038c26744d39bc6093a267c405075a3caa263c24b0c6a13160f88de289870a8415686b121be3e6447390d684d30854081417b84d200c402880790f2e206c30d817b0df6143c246937d21b9105602886211559096e20a825a895734e4251ccf705a63152248c6a5088510b637d8441090e143c5c58ffe881f18b40a982bb0cd2005c05082990c2a447c38e83b8860301040308300881b3fe47fb849b1ff50c064ff809b0c020c0414b4135890204d212dc491081e096c7c2842d0516128c2398d8d0ca210340b88e070979096e25184730922103c82e842d081a096c05b904f057212ac32884bd988e2c0c1bf8c628957128c2398d8c84b71244207905d054a3efc25180f9212203dc2399235211610b412d9095050a363424f84ab1e2d127e8468787093e2f8c84744aba02615b49c141cf806601e43c78481039d127e240861719c6126c0e7886e892310b4207825b02a60a842ce8eb7092248d486a861b094611cc25582831f3218b46c686a50d521ac424f90131e2e4e0c65191890cce078c30a44ab894611cc20782a10b3a1244216825b081a02dc6c6865108e648d486a9349158231646ed850f22b233fa251c41f0915127e070914f21ae2f8c0298b7921b11246207859d085a10340a9828b050a0184248847301f2363424f8427884e3a2a24fc2a121be1bf463182d31a091246551859c89172fec1748e9a890712040b7447f90920eea230cd5f0d55109e346868b10d619f2207c153055a0a8c15884151f7211842398427081e3634328828b01f23a2c346886b16bd11f68958652881f1184239840d081e11ee55c8d04884f109c23044778ca247b4394846991e6093a230c41f081a103c5fd4417843a02ea20ac1531d1219a414c8e3b082a19f438c86e3029a1a344354415882a38ec239866905320aec0508e8902a6038c7548443050a19f40de871911e620d220ac66905320aec0508e8902a6105420b846101c639542218719050a06f4231c8f30c2911860a9844f8ca2113637187068887054c32681bd0c2910b620a842788e63aa2180c1530052093c0c483010941105e20f8844882b107c53b440d881a0ab415182b120b61f5c7de4273822a00a212dc40d04ce096c1398275209e3e1405b9094881b421415082af21961f5c7f544038a4e3a5a200c32120e9063e0c7858487fb1ce40fa43d3a0ea3f9c15990fa879f07840f98102829704640af405d82960d54314865280af017402b43c98dce3c221e3cc09181a156457743b5a4da029c3f690750552430a1d6c1e30615064e38b8192874b101c1ec814c85a32f941688c34874710140fa439d863a0c4c871439b993e325c2618c9c831b06340c4802887330d941bf8cda872f07dc98143679fc64414242910286a348d48b3433b8cbe0eda034c06900ca051a19ac1e7238a453434984b6866709c467f43318c2e187c9b682e70c7d016630d8058865f153403e929082a3010c0a8432b8c5a12c442486150dda0532192c405042a475c5ce80d3243e0c940a38cb70c0223cc193c7390cf90c9691f91d7061f0eb405086da85fb200c75542f9880a14040fe81e3118101de03b817102d6403a03bcf8302da3dd2001c00300ed01ae001806a85eb000c45d429b80060a6a179c003089d0bc600187e885c3000c7d542dd80063a3216dc0031d750b160018ed6857b000c717401580060052148c00313e10a3e00187be84c7000c5b04259800612aa11cc0030bad08d60018f8a845b000c76a421f8006331a10ec0031521086e0018f8e841b000c7a4420380064152100c0031d0d) (ReplayFast.packedGroup 6 0x137c047867c85cf0a4c0a98089081613c433480e70a322ff45f440e78526000c1588fc91f8e1a8404480e71eda03ac9198ac681cf0a4c00182b11f8e022417392f701cd0b9e149800305623f1c044815305ce4b6c56f84ab081d0b9e044829309e2129c160827b0d56107c5f4410f841a22da001c10f0006022496d82e70d520bda173c10f0112000c96d829309e219a4848840f0d220b8e8bc8fb303ce35c42488442821f0a4c001904f212a1884615808925b63efc278810f08720bdc845869122f2111c6b8804504470a1c221410fa5b64244073d233081d024e33484ce80070a4c278866908f23acc14980031f0a13c4334847902a618b430a80890582102c04990131e2e4b5c452871d02e611b2049c29321223efc01680e709e2022484692f700a6043c03c878f0efa207411185f922da423c22a8093090a11ba111d08d081a114a087c293211a014c2158fbf005a039c278866902a618b430a80890582102c17381e3043641f4849916d0446043c847845501261214268883f0f05000e23c80030d521922001c47904fe129c258829309e219a40a9862d0c2a022416082931f7e4244074808925ee423427885cb22da115453e82e315a62ac429c8003212511e614984f1011219a4205815308f211fa24fd363211511fe919867a887300e421c82f70d3e14848b68d3888f3146433d440da2da1152156c75302a6010407b808110be1b141dc42938112054c23f8669093e1a441498c49055a10348bc825b83ce096a221c2e511d62fd2172c2e305ca2aba206c6a918921a44334840b02a618b41958615037a06840c280bc855b11fc149849f0112145c90f80bd1626011c334917903ce077c7af81c68527022424f869108fe19a415782ad02a6159c90f8fb322f24b6c7e5829303ce077c1298423098a1aa422181bd0c2a18a431591a708f2103453e82e917f1131615682af0ace3f2c1298089093e4b6c23f86691f661a4415b90010c32188434f86430f8221bc7b99169110a3fdc56f86330989159e044849f0d2211fc334840b02a6145c2abc62d0aa3083430a453d8cd209fc1958d0b05391466231867c8a2f022424f847f0cd2102c0a985172466118e179873108c5145e72a847e89f72fd41748a7a899f19e420582c10c5a194c261c6e302f10bde17b84e4893f38ec23f446d8cf211b45d4861488ff0a841568089081647dc2ce8be321b211fc91f920115fe077c809842321ae127c37c86a90d62126c55e82e919f1127e34f923521aa00fc5f190d904d6187c2908481090e02f486d90dd09be17141798b8a88ff022411b808923ee1384358840fa28e0bde8f08be88093012405d42379ca219ea0bdc3410759022624f82370846076c0bd81530d4a0224334829904b706f430a862903e219f2044c23723ae48b404480bd09e108de24f817b0112096c354840f014e1f5c91a86b109ee0bdc11b82a30916038426181a11efe00cc754825104fa1934823805100f21e3c3be82b9172a083c059846718ea38cc29e90608573054c23f42378112103c053923505ee1f5c27b817b093e1aa412d905d091603842678f8500663aa4128827d0c9a19448278051057201e43c79169110a08dc84685f718ea3abc10b850f18b1133e0bd825b09870a04754440f893e05ec04484f10576103c216800f002e13ec53b449f9b1a475c044825b093e3632250ce3b09e1127e26184f1151a19fa0bdc4cf23ae1464044817b0fae48d427b80a705ee133c070849f0546419c7bf861704ee00cc6c68ea90d3e0a1c25084d92026380c83044a181120a8c7bf827704b61ac40d088e520c218dc9c18c75067a083c2508b94893f1464044817b0fae48d427b84cf01c242547c2905d0c2e09dc01985171b1a413c34f849f09b2404c29dce032119127e04485191f0a05ec3eb923509ee425426780e120ba145c82782770d62127c95990128a33133c8eb817b0fae133c07c86b1011248d427b825b0a760a8c83386a10c2e3634754825104f6411c310864310de1df428c878720c22f8c29ecb7120c514666c680f90a3114ee0bd87d7099e03e43588089246a13dc84a905d1b1a3aa4128849f0a333b0435544ab8c060f2a22ad08f093642320bdc4cf0112134c27880a3057619a4007801f013e028414c817b020203fc223821509560ac47b68fc51f8209dc6c68ea90d3e1a9c26c8287037a404c22a8fc28957022427882bb013e05ec07f8215001e111c05184ab1f7d05ee28c80fd084602240bd825b09e20aec744809f0142146407e81470cd20a646c686a7037a2d7c33482990576007c00b8153112207c441a83410dde057a28cc08909e2028c0bd82b10576027c13481031b6a3f1c1078519194611441ed82d316f505ee04484f10576003c051825b1f7e05ec07e84471a72422c685825104f6413c310853b0846363229dcfbf00721a7c290c61715b905ee04484f11f7e0aec12d8d0b04a209ec827862101124244350817b06a2422a28cc08909e20aec04f82691b1913c62d782a305623ee2267c48b1b92122c044825b09a6146429082a305623ee47b682bb0cd209dc00b801f0532133c27845218112134c24591e104b63efc7c2827701ce13c456283891592158c53145198112148415182b10a323ee2290c0891f7e0a9482e8519a30e0aea27bd08b0546417a269d0950562))) (q (q (ReplayFast.packedGroup 6 0x83c76e8601040500e621e91f700721a4491f84fb0afd00e601c8579087a159c297808c8b0715cc39c81868b031864099452fa48a2d9410a8b9d01c61a64212852e8af310f48fb857f0af248fc7a845798af215fc21e8039151e476c20580d3248a2d9410a91a101c61094982457f887a00e42b3923f012d15e621e91f7007215e4348923f09f6025a2bcc039151e10f4790924484ef08ac23f82771eda0a947bf45738d220adc03a840b0ae319d439c82e5898a0532032c00305ca1ce420582c922e2019428b42e59b963c847d242cb80ca0932131c40b01a62d9410a91a10596098c00681af05c915be5778c0d0abe301a2b6c3fb0005159e01c8c508aaf30bc8cb453b856e01d4205814d059a131431a824c8a731a4415b807508161b8c0a640d7856e01d4205869101ae3eca28bc8f30499035e0a688f3098a093201cc0390d2210f48fb923f01ae13ee7c484df0d5513de736905e81d73f0c152906081af00e421e8aff047608f4075852f09ee480406b82b700ea000c1f9923310d62be458a802681d713dc01c843d15fe08ec11e800307e619d42368e1081d303a40758f6d05423dba27bc039087a2bfc11d823d09ee480403281e7247e1a4415b80750816021c0088849075a0ef227bc43d00722bfc11d823d0d220adc03a840b05160e3c424845489e31c7430a443d887a000a25ecba9093f1bbc30a446d8d220adc03a840b09850e6693383bd0e4614121b6c46d097a0d7c24f430587320db466642078e1a081c18244d385ea1172267c3f107f60eb479c44c58de21bb430a44bd94c60bb459c44a1856e01d434c8695095d126615b80750e02096445944918cde053222ac70102990afe9148c5881cf344c164408f8cd2185201cc455056e01d40018039046e2fa4998918701ce077c6fe91708073115415b807501c612645f484a1050a467c11e803909220afc04744a197d2038c001827b0592461c6fe449f99aa0bb45524499856e01d40718cbf047a034c0474491a3ee451c27287ec88ff419c1528fc888f3421c15090d088df05341de81e30de902c60588d0088ab0a2c001845507121cfc6eb446d993e0bb454e44559e3e2fa40698287047a0adc03a808e88a71ce40a6444399960d7c591417b82f607c221cc1e103e6041220ec7ef109e0292175c4bd05a60baa207c15310be0eea206c0330c2e380a1cdc67d0e26185217bca5f05d20bae6e78b2285bb02bc0568a7084b70b740b6825a858b0b6c162867c82f705ec90642e5998a2c42073c69901cd0b8e31a85e885bb406480e848720350a4e117816903c60d2c16d861484b7434c8668487219d088e1178169028e0554101409785ca13ea044c24d110e05540a340038006022404b87cf052636a412d8dc905c61aa411191788527487c11b425b8112025c001815305260b743488aff22f219a412d8c4885bb025c0448e3b05473c7c1644293812e02241439233011208dc5474097800602240a982dd05460a4c02080f915f22c4c04b856924023c7a151c6a901263c7c8fb924509c10a4e00182dd246a0a4c04482eb0d2215a41518f8521164254019861704ee0bdc05d80bd008e06540179010838f079c0ef81c685ef1a7c07090b10a750a8e00182dd01120a4c17582f7017a065434885690176011c6e482a3246a0b941cd84f71efe419c8048617005d0e6e00180bd01121a440a98c49030a06f41cd81f10c6a20d21cdc0031b922d7a17bc40b02a6394428c42eb80060b740448f1f0ad208dc171c67f09ce138405d80bd0426171c8fb80df008e3bdc0ec8c4885bb000c04482e305ba1a442b48af3247e03dc17342dd85c6000c0448f1f0ad22bcc2b48041113e102c07b924518920b740c48119241a19fa171c08900060b8c31682eb048648d414980bd05ee037c15f895917c61ac41cd84f685c70b8c17543e787ce1fac5cd43e787ba0f6c5d842eb800619fc17580bd23b62fa2175c00301123c7c2b482eb002219fc05c8e51248a06848de82ff241a0f9c628439b85260e6c15190631efe418424080eb19b10e6e7c2908f08aa03ac2408acc85ef1a440a99201116e31240c281bc8487054c0698243116d0bae05d8b5b017d090e348923f034206f4624414b81a6102c05a81851b720764121806902b2052a017c51f02d617ac20e881b000a00ba173c6910ad2010444f840b02a60b740aa84b10d55039e071866311663c8201cc56915e5000e14980890816054c2788669000600e40738519243d0ac61b28cf68073000c14984f10112102c0a9810100720ac4348853d243d0ac615882930072000c04480d3020604041348db509e2054c04992db059a2adc68682eb05020e6c43d83d51b7e4212158c29321220ac47e34039800602240698103041e09a414984d300723efc7e386a124662eb41ed8d02807300e4171d233011100e614984d305624244001808901a6040413480e1093e1a8415882930c2e00e42478d9918a220541288781107a148467184d10c3a423424c8ade80070a4c00184f10cd2022420580e70d220b8c0a9855681cf0a4c250400381120a4c27880e7000619a4732867d0cf60b9c14382cd1ae2110a173c66902a6102c231408f8816043a001c0e70526000c1588fc909e219a404482b726c63f0430b82e725b63edc6c082f70c421a7c7d9864310de45a44428fc315be) (ReplayFast.packedGroup 6 0x22631680690111024e0698e511a1a0b34922921b0ece14e404944a3806a3aa2237c3f1080e16921d0cdb103410e0e7d6865907fa19f2193c2d30005044607881110fdd00d601a9333080a00e400182d3064e00d401c8b9d050213e2193c035266600e423e80352666038c20283270663476c12f432780060c9c39f83f8864f000c01a83eb00720c9c140933301c609f465f8383080a1aa43eb81a1185e319c1d685b2864f2e7401a42038c5a080a175c2db0cf50b4e3298dcb0e7208b201ac035046e00d46c6425b915e0bec0ea412182424622075c62b1fa10116203814d02ca13c201ac0390ca24d24560825b007203ac91a80030376070427980b3008a03c407b80810ca200d4446425b807219449a48ac10072193402280eb0ca2038c3548083017e446c56f825b05a31d740f7854c84b7011404180eb185e319c01c865101c609fc65f87d7000632c42d2404580721aa49a480eb0ca2038c326800308722b440d08397008a09f465f87d704b6083c05a80b318ea0b4c01482eb064e0fcc1c788810cea0b42193c8490a2211ba175c4fd0a91096e01c865101c609f465f87d70d52068421c800318ce30bc2d2404580721aa456880eb246a000c157820f016607040dd8b5b08ce011471983a1094601dc150825a85a313140b942af8e7e0fea111c849175107ee16d832681d700e427c934900721aa453083cf0ca2038c13f8cbf050203ac01381fb09520baa075c2d3007203ac00141fb804e2c1417540eb88fe19a40b988a5158100e60fd82af011a000c01c81fb00820abc77f80f701d6101465881b881d70abc2de403983f60abc01c808c808b0aec1878e89019e051a01cc2af03f6129c01c8d0b057631849a48585001a00ac02284ab01d631b45828247044503ae168861700720abc0fd84a71d5203ac37b8d870662091c43a822310322bbc606855f088116160fd82af094e2b8c045822300be31b403e83c68abb48d4053918705e6041c17d42f3808232f48c3858515450abe15782f2865313dc0a642f385e6038c194840504bd0bce2c982f303f600e42d8855d065116c6142806108ed0ca6194859385e607ec2c980e30b6203e435545b180061cfc00182f30b9e0fe4203859301c607ec04186ab01fa03d44f2885f028e16c42e5815889fb13f462c45cf85e6083c6db93490b2607ec6f18adf0b9e1d740f78ace8b9f0bcc10781fb0b26038c35589e50302020c07a80810b621fc42e5c67d1caa199c05245b185e6164c9a48ac08b4f1cfc33e4593855e000c01c82f303f6020423b933307e61c040b2867c88ef0a14383875d08ed0b4e03a82d31375134e04084d28acf0b6c33c42d780ea0b5c2b3447f8ce211fa2c2c85b03710276020809d0a8e05640ea854a8aff04641d6456780ea0b4c4e642af8e7e000a075c0eb05420abc7eb42f380060a9639f867e84ef0bcc36a421d843a02fa12fc20d0da1088e1688d8104d6097c1529046840f09dc10341fb844607ec01c87fa8447000c39f822289ef0bd422f86eb1069088e111828b0712088c2bf85c7080a0bcc36844ab89ee0a841578fd488ff0ebc14c43438436482a194c03909150b4623f82a1055e3f6a13bca8b0ac622b2111c03903f6122a103cee505d23a4a0fdc0030afe07ec103810100722a6c06782bb09b612ec1df82231d520b441f491db04ee2fcc6098c0d18062f5c386828d0ed6169c92c42238072000c0fd82071622171456b81f70afe040426d820f08ce0a1c1459013044616c41274223870e2c12103c57f03f6083c233803900060efc05980b5035e07049a78329068603cc2de83e923b6378c4f2822310fe2bbc6028c0d1806304c1038bf2868707ec2bf834323b6171a1a1c57f03f6083c2338be3000607043b99251035e10e4568839706524d3c01c86af0956092c43f85c707da0322194c00303f606bc05a80390fae02cc107857f050e0a2c112822f02d201a4014832901e614bc11183430b0a378a194c22f02d2089401c80030ee612ac10183830ace14441f941fb8b2615fc01c8003065204045888cf30b8a12ec26c84db0b7a08545ce80ff01a2033c71981fb0e861ce41f58587029a0b8c2e541fb8072000c1fc84c710fe2dd46018c0d05a2304c05781fb15dd0ca6001873f0651172e43f80c8865315fc01c8593014e4c0c6f1824b10fe171c25d84db05a2304c5ba8c0d16ce0ca22e3cc6b0d55134e2698ec908b917160f081f301fd16f601c8ea88b670fe46f185a990920ef22d2c3fb07e2133c33a84c503e1164e2bf859319e62c440018039050e0a2c11781690b5208542d282030b63378c39c85788b5308bc0b4822500060fec39c86750ace23cc261838e8b274c0c01c8003050e0a2c11781690b261ce42b384688b270a1c1fd8de30b4a093a2bfc03918c215fc2d285928b3b2a1c2d445938072164c72e8d9c8b2700e463080030afe164c01c859c85db29a417682d714b916be73a8aa08b532aa416a8c428b3b085407f80d1080a0a1c1278c6511e5164e2bf85930b3a16961c1828a8b3f003465e80688b27164c2cec03918c1166e03482468b2715fc01c82870cfe476c981912b049d164610781c48b0b08bc0b48739196215e22b3c567000515fe01c8d8c8acf1ce42b3457991e6080a2b3c22f02d20d141c380e3029914be07d80f3028d13ee6ef8b111536)) (q (ReplayFast.packedGroup 6 0xee418183ca8147041c00e82ab052a0a8c11a866923ae087c142823b01463b74651816701c90aae00183d2854709fc90f842c846b041c1518234852b000c14a82af05660aac82c42af80061292151d1d7071d08d608391d704690a863c38ca30a9e199c452401d820e054c26d80f901fa03d4353801d04f6038c1508ac1187e05740a3885f0939038e74480e28543041c8eb838f00390a560019260803b041c07c86a923ae0a1400e823b046b2c5410fc003040f439c7ef82b320d5007608380f90d520a1426c901326c61a9c26d808123ae2c1400e410f8cea1c54172401d845e05a4001824f08d218d46f187190e2e0b149458fe91e5a00e400e4107a50a1944087810705160a1c1c3822f02d2081c0d08ad124661dcc1cb8468840f4a143288107050e08bc0b4822505160e1c08780fb040e07de3348518820f4a14087933301f2235c7458be30d1a198c91a8003020e4d3c1f28d23165a27542af84af1a39043e94293330ca2087c91f80e3021e2b5c588828b050e33cc1c3809f003207dc267410fa50a08d40878e8a846b020410f80e3247e4a14999865109b21a9c07e80f509a608d41c3827b08621cfc1f989e507f607642bf8849067508d63288476843f4a14999821f14c23a2c161820f055d087e3348e89044e4a14328821f0a320a1a111cadb09f5087e353830f1d124a1404080fd01ea051c10f838704f6487c23f82bb029a007c373815e843f4a143348227089d081e91f820704331ce47be4207845e05a423488250af105c66908c551a4633dc1d38cea82231aac087c6630b4d041e0e080aa81d30254330856a81cb1144619837f1b8e34d46ab40e380063ab497a8dfe813f08bc0b4824f1d9211a204bc367091e12047f2409388a230cc1b2837f19ad022630e86210c3e117485440778dd6127a032cb3d16462b641ef8b3480bb039421b40399c8e00e45f58b2480730c14677403581ee044200dc16d02e23de2001c003007200d400d805d15022264049843d00ee0e1478f806480ef10f402e80350036000c44c8a81236e077c8b8873f1e41017601c801b00ee017413f843d0545017601c8077050200d400d8845080a000c04b827f05da027c99882f303ba009c02e80890b39027e00d8035007221142028326812f025c9a24077803600e401a8003087a027c20282d304320e2403b91f71e0213948a3836d08f101de01c801b013e000c20282d307120a0c3ba864f087a00e400d82fd006a002c03b8143034612bc127866303f901de00d803505da01dc1508c7f02da05c47bb409f80360b5204bd28b07d62112044c35f0b5d006e04b809f003600e404482f924022bfc06d8f44813f025c01a8089003646dc0ef92010ff5025e0448039012e09f457f86a90006006c20d865122ee0af204bc0890072006c8db81df2402467c32882bc811300e400d8003080a0224071830f0836087c04f80970db5022607186690036101401c86a5006a002c8db81dd03be45e4316861503c60224073c4c506a5022600d80e3236e00e400180350016077c8bc862d03ba19a430a8089012e0caa044c03922f218b400d8f89080a1a9401a800b0ca2022411a8ac081c7000c00d928b012f0fac72a401b806a025c071801b00721aa401a865101ce2bfc1da827d04fe08ec0748a5f170d039e01c80350016038c32686690c2a102c352820c8113102c35286a91eaa037c96b822315d9006e01c86a5006a000c083808901ce006c32c921b07461d9c57f401b880a006c8db842505d2167c7a640e785f2022600180350072041c20286a5001619443268089021e09f407383eb04bd043e20291b703be043a083c035012e00e4328803500061a940058207020e09f41ab80e7052a2bfa083c003007200d410386a50ad2041c2ae8651050608ec1fe82f7058231fc150807687fb000c01c80350d4a081c205864d0ca21aa45b785ef001619a43b38bb30c290d5e0f6917505990cc60508c2886570a747d9862d1f250be601a87fa8037077c005864b0d2248048bc82f9003600347a642e9881605f43b382c8852b0a541c742d5806a2fa214ac295075213141ab42c1806a2c8c1748a62857b00d416082bd0ac629d215ec0350579038e01a848a811300e432880e3040e10141988088858300d453182d516050af656282d518bd081e01a80031b3e00e43288206846f080c1414207806a081a044c0bd006b00e400180350112024c15e823717bd0af62028b9d0e060baa049cce71d3a10140fd4089811200d401c80030126102c0698ef9243e1a443548e5123ba0404081832b0b06083c1fb4263841e0fea049c093006a00e475487051739024e04480390d5200d41e7809283f70ff445f40938706000a044c003007200d425184a90112034c0fd809307d60af473d8d8709e20b04258826289e3102c922876702f9022677c80d30816083c05981af016a02240a3932f02aa0e2a0fdc1fb0952034c2518039006a000c981856d057a361c7a68f6105990af6071856901a6102c0718391059a49141a282bc895300d40fd8c6087fb0ff432a41fb894600e400186a509521c0c91a84f1038206ec27981fb02f913c6053855705f613c2254c039006a000c2548405070512a625484a289e3192c63383a502f20fe2255c1b91dfd12a601a839489472e74049c4a3006a1abc01c80930005) (q (ReplayFast.packedGroup 6 0x2eea066cbc30199088e1118c551e3a346a0a0c1412651008601084db269e1d0c90c89e502fa0f2a015c0151a2e1aaa010c269002a0c94015802102fa08cc43f8daf160909a6119802b02fa00540a08e4a846700546364021802a2b9c00a8393004200ac0be80030d3e03847ce90f320d61864018829904ca43ac8af90a481d30e4c00a802101d1088e601822318a9049e011812706de0ddc5954127824e32820fbc6ef0c71049e1c0837d161100ae015809181f20e8407b801506a20b0a015c1f70d4e29843598691002a35b4347875901c605f4001869f01c23b041a88d0b1b5a36544048ab3076a0acc15c8097085210cc1348215165a315460182c1109e074c119802b053e10fc4098c950456049c7dd809120b107de0fb817d0d5507de26c80151a1638cc6ca80fd26c6136c071817d000608640a681f71caa2b0437980210722009a0fbc6750e86131479681871ed6305c0e8c3930f6105f615786a903ee040421c8ad103421a9400a800304320e5c0fe814d02fa145c3738b9d2692482483581d1078d0b5637183a485a741d4882902b21de383483a90ad04aa43ba0fbc1f701ee48d4354801507420b0e02080a71a163bfc05f81b903760bea0fbc2c30d520f3c15786a5002a000c10c867d1caa0d440be8667076a2e74013809703ed0b0e35483cf055e192c35286750e861ce4261934f02e6089c6a383b50f0e2762160d0ab21520a5c84f42bd880e051a157c2af002a3eb433e42af855e1a9400a8739057a101410a83ef0746319c0878f6a857b0abc15e81bb0d52029c00a82c108720e0a160d36305f60e0a15ec2af057a1a9435483a118ce30bc23742bd802a31243eb83ed0ae6487c9818f4c85732e8c3c842b380063f8c83782a921790a7e8148faf204e0a7c80a42af8d520f3c00a8382854716345e742998c320a620c2c3e7030a007214cc031053109961328414853f121414b429984e2380a14bc49b09a221cc14f415582b2055407342358902198404a849b05b22dc2111c23119a1080e2ac8d1e83ef31c460141cf82023eb4696417b95822c148098c3e810b09e404288f30491052e8808f9f04ca429a044d06d22023e7c1388088820f41b488082711f3d03a69948c6c81cf18a437a402d89b242c401640a3989219a43eb809b0cfa34640a5921e81270904087402d85320a5c3008a92803b007468383d119c100761ee83c319d900560838251002a0074016865105160a1c1c3822f02d2039c04981a115a23a2c85b839709fd024e001869f01c20224117816923ae054c35380fb246a028c5af866918921f5c04d814b0125039e9c190b1216d00b6073802d002a0a1c1178169003a041c8eb80e10d3e094491a80e903421dcc09a83bb172a028c107863718e9028e00180a2826b48cc3eb40e9803a00b491a80e7002a0a1c08380e10d3e094400184d9202604d4051ccdf01460a9c0744135802a00b4143822f02d2041c0a981f681d3000c66f8d61217e3e5430c8e0281cf00b400a8287020e038434f825100060224036c06d045e05a40a990130d1e136465187730cce0ca433e40a39f0241c4206906e811341b48808f9f21ee18640188e02805b00b400e8015020e475c070869f04a2000c326827d243e1aa491a87d7034210e415c808902ce2e54107846718ea2f8c05190491f024164838907320de014424d81ce8147000c15390c1217a42fc7ca8d610269022600190fb20da429c7cf90f500a2186c75788830a1e12349be90fe805b007400a810723ae054c128828b0506193411781690d521a9412181a10fae0ae4051802d01122e52051c6a915a2090c352923502a6000c87d906d21ce43d4051829301ce0e74333848321f1028e5448089834208bc0b4820f16b6080a00ec015020e475c0a980e10d3e094400181010b8a0a5426c86a70d5219a41439013003a0224111823501272e545af871911e6130a044c6a7020e475c0a98241005b043c5af401da0da3f8488090f71f3e18640168e02802b041c0a98015003a03e4213401d802a1944083829501c619a400e838704f6487c15d928b003e0284044877316fe0ee2044c6a702f619f200ec107002a19440408153050a007474590b714c213fc38f86bb0795007600a8651050a041c14a866901c6054c28c40158106020408391d702a61a7c1288003003a028c07880930ee648d4074827b243e1f5c66f840f071e102400a9237194602245ca90fb20da43d487c803f09021482074c0a3003a024c91a877301e203dc0418081020e475c0a98003050a08bc0b480e5081e0a8c00a92371946404c5ca90fb20da43d485d90f901d243da151d23f045e05a43b9846881cb0b9c1804093814603c407b801d0106020408391d702a60944001864d050209fc90f87d7246a1a940498409002a02740879237043a19f40f282db05720d34072816704762e5c9a48c3306fe1142072d0fb20da439c87a90f9073a120a049c0a304fe487c3eb8281003a0204083825101ca059c11d82a12692024a150c0031d5a0a9c72c4093a3ae02040a9809d012508ee001906b054e42e20b3c00320ea0a9c86140e5a46a475c0a9800321f63b4c83690e7214e43d48ac88c90f8a1df404e8b6917c643dc5b890f8813b03c407b878719460a8404e854e8147007408381530d660a5411a82a30ee6028c13d921f2516) (ReplayFast.packedGroup 6 0x854911808c864b07f428b4215a6c6000c04b8215011a29841928215011a0f3c12a8d95064e1a0431786930fe50c9e031845d1aea180404e8dca864b01f407dc0fb1a45045e08b813e846b08d48434215842a129c12a83250cb631b458283911a5d08569b18214864b023453083cf00c223a45678b050ea2145a10ac2550cb6025c0468a610d660f3c12a8325064e0cac10a847106510cae1ca87b1182d0ca612a8c171aaa13ac59f85631a450c9e6d78b0526b50c968ee84b5072a2d2c87790f31a8213ac31e8b48861f19c43368454860b4d9422a43038e7a375a180c4090dd20b6a17ec6011ca2497a17cd1291fd90b4616880b685cb102417242f79f7641bc244907285e747dc6008a9485df2bf44b4892685db180432b42e9985a348a173cbd917ee3064578820517dd0b66071845305290b568958656859b080433d42c3887612da160c84d059905be836816f21e90ae66018d270c7a3492159c6090ced0abe38082a785b612ba14fd0ed1fbe12248744299897e1a0a12bc263116d08161028256852f054c36b428d8cea11b2135c0030d450996131881081231b0c04842639df2002a130c675002a002c30a4021845e008212bc6850831069e00a81a68403198c1004097812e0d9c88684891fcd095600a808c84870dec585423584d644ba093c127046305d45f24223987e2b02101d17f1581073e449886883930dc459d41898436152a0c2cae906b60dc458d417d823a051a0b8c14118d905661b58c80826b0f04674412f82b2152a088cbdb1c3903ee1018b2c81d320d438a8ba881af205c0a640cb81fa03d40a34093845e05a41128092816f12f40a640a38d2221f204ec6e30e620532048c3ab06110226034824a80db02cc05a8028806f0bbc1fd402d82d200b413082551b8500c635d8816805b05a46e982571cc100ae1178249004305a4479401d895e111200ac0150042054c8eb802d003a19d401b9235005600c435486a5022210e407287d70c5a18ac0748166806300ac01b801d0cea00b401091d702a6005401884db0d4e03ec079806d247e0bfc0518719001a14ea036c67502a61f5c150806d0a3221fa036cbf5181a300c1e1877901222fca018c02b005a48d401b802123ae00540d08ad1087248cc3558135072e1a3c68b850701ae059a015c02d246a00dc00e86750042054c00a80031da600ac35486a5022203943eb862d0c5607d401887870e2e3b0a015c03700420054001869f01c24404036802a806f0074016802123ae005407c8037247e48d404e82a102ce032c05b808901d31e1c06bcbe301ad0396261865881af039467b83d51929032e0b3923500821aac3b9868f1ada3b045878be3172a039492a8deb02e102760168037247e03e40208021002a027435587731ada032a00ec02d0042475c00e80d702221f5c5af80e882231aa490f862d048503a6010800301ae00b491a90f5003a1aa487d906d002a1a7c070923f217603a43c390f717c604bc87c40e98c363e7c21c80e10c5636bc63a90a7042e095c0288c0d15de157c75740e580060394153906f20e241cc11a904881cb42f424090c081af005401091d7005a007404e8037054203dc0c284aa813b00dc91f80b7005a48d4354802100063b4c044878717c600c2044c02d0042054c5b48063013900c685d90f521f6429c87b823521f10076016801d01ae1f5c018806da43e0084001869f01c201b404440d7803a00848eb80150d3e038491f800319be2d7c015403180420722015d06d1f3e022430c80311b5e0994853401d806e00ac01680f90ee6010401091d7161e0072015c02d006e008491f80f90ee6010400a80cb00c200aa065c003217634cc5eb828d161e2fca01bc02d01f203dc01087d701ca487a016c02123ae000c34f80e1052a00dc0808cf30d5200b404480cb1a26455c54d8b948197032c01b81010d52136c01082950cd233cc8eb8153002a07c437184c501d100b60658037020233cc0718021052a054c858802d057607c438c801709ed00de01082950cd2038c0a980150222073c01b8021052a19a48eb801503121a9c07e80f502fa018406b87190a76131a06bc6692516035c39b80b1172905f60108295002a487c0be41cf804200dc0e4d1d716bd00de01082950cd2038c0a98015006e04463548110806f000c010936321ea41b47f08037052a19a407181530d3e44040c484d922da43e424481c921ee187c29085191a6507263348015216234b20c4c015246605f668582ba82231a9429e921f1a260b540e740cb8042395414a40b182a607240e58043110d024600192a91e762dd40658c0a810b0eec0c483ad076d0086010873f13c9008639f8021010a2e74111817d24320f2a042c0b10e7e48646f189e5004205f400a80910222136c35380f3046247b438388b703fa1b9c04283c68463044401082238d4e08666fb8218825f120414b4091812202c2088c17d022102c639f826301621cfc6f1802102fa00549a4822309b217145888ad701fe04bc06880d300fa092c43f83c6844702c4080421984321152058c73f02fa171c39f80e301620b6c33e40b189b200546858e3326c6136c25d8021077e000c3a886e90dce061c90f82bb04d20d6405883c718b6104440287db04463cb42c5923d19a634c462f82311e3909a69048026846703346bb8d6b0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0d4806b005102ae141801c80cf1b2c30a405598222bbc2ad8c08809f03ac30a88a50311012e02782668093019c1674023999e06f4600401d8046012402580ab0e0e1b9491a80af03ae4884914800b088a007465a80548097008c02480ab13821c1c025919f0282252c371866904d1012e0258023009202ac38386e50d6a467c0a08c0317ea049c33f92430e7a48a405e41278976005426a826114f630140be8c128097008c02480ab0e0e1b9435a89c10bea488c929804b001615ec90483ff23e205e2055c0230092049c35480aa824f049c68686571b961cc407181768157008c02481271a1a467c911917724a617bc00581e1015605940ba40ab81560a52093c04b01df1aa416a404ba446012a057c1d724f9012e92980bc809303bc0018023233e012422381410096082a024c1ad01de000c02481870046467c09390f31f3a3f7c87480af231e0512057c00321d23f7c00a84d51e960a7c05780ad09263fa453885bb21e106b607780030092061c011919f040e05040138101076a002c0fd82ef169619fc2668ee9035907ee2f783cb0e864862077c0030092008c8cf835703f61aa407741878046467c0c38141118a082e0938c9115dd061e32d86a9030d081e72a87430bdd074653d80a916e906b65418a7f0ac2296a044c0210111061e00a8b6f0bdd05fe11d90e68093008c2108187004601240bf84210006050491a812717ea2bbc60890e720d643a41ea856119fd05fe00a865a8273404c09c411982320c2a024c0230842061c011817f084206b40938141032a000c87390f31f3a41ac11d861901360124874802f2042011c58941ad8cb61aa4929417f804602f4210818682fb031c95241799e963dc20bac669268a1b8c07e81f5116505c600a84de82cb192c178802c82bb07d430a41399bb61164299863306a904866018a7b0996303202ac6690529011600190ee80631d04201402d8dfe05e410686d4804700b4636802d1ac600b41158003004641aa016c04502ea00c40168b288063074412a8274805b0114016805500620f1c5778c0d06be157c5f68de1180d00c6022802d043e00c202acb0b03a2081c64e812122fd00c600586ff02ea10142c5835d06ea2c6c59b8a63048a1764105864b00621c243a986b70e660f6438d8615167a2c8459a829b07c61dac0bf872b111e222443292cd0bda015406184bb0fa62cba022c04515de30342af8c07000600b42988c90808b01140a041218abe149464c40458006011400a8120805b00b409c8170804706b40118b3b06ee2c2a09cc02d0cb218ac32d8c6d1ac604e4582817c805b00b40ae8cdd078d05760a0802d800600b437f8045002a192c0058139078e2f945778c0d0abe301c257815702ca2c5c5f9918925c62fb209cc01500060486835822b161648bc54e4045848a04e2016c045005a05d459482a303a100b6022821f00161bfc0168b0b03a2081c64e855f024205748c4917f0e92326470d80eb162e3d9c1d28656805b000c0ba802d06ba0dd41158b1b048a192c018871b10f20842151cb2904a9084683b91b704222b92122c02d0dfe3d8407e814c806305dc0188500808b2f9410f800b078e2bbc60686e70abe0d7c3838c0717da1b240ab87492312376c122884d162e011432b41399ec20bb432b86790c0e18ac39886cd05a204e20d6c1ad182109d6577835f17d909561ba835d1635087e5ce817483a331e4585836917c906c608c830c830f049c10f417d80460ddc1a8408b87ae168c151407d8c1e2f1202fc73105c9010604680410816101400a8bdf00821024202805f24123b4202fd3650083022c91a808b011a03e4911808b1dfe018c02f804100fa023400180f901ee06e498181b1066a0f9407d40418082023404580f7236e0104045808d01f217d40458eff00c6061a020c08d011603dc77f806301f201045719177002a196c58281d118d9046608c817c842b005433f41d98e3207d2092d129024a0be42438fee835b2f941bc8aee8117000c0454187960a0e4207ec2db1b41022e68581871b5a02340ec8d9501fa022a0a2d0f109260ae207ec13f08e606fc13a408b84aa061c0218ae31b5a0514045806303b203f409f91a900be01f417b87b1078d03f60ec81871b5a04fc10a808d01fa010c04582550cb6049c7688fdf21e606e40d690f10572124c9b190e883b3061c6d6813f042a023407e80430116076420281b90356108a0ecc1871b5a04fc10a808d01ea03f4021808b00be07641ca838b0dd216d46614207993a2c2c2ac8c9a830f4d8c1738207011a365410a80fd09760954193873d0e7e1cc417e85f123ae061c26e92db05aa0e2c36387070f621b942bd82be85fb0c0467886770be21b1c39881fd08761372173c20704aa0b9c17bc2ed06550b9e103808d0d9a085425d825506563a8c79086651ca20bf41828b9d0f6207f415fc2e705ee0a7c793832106c5081e046820726fa0afa103d36304aa023418188950e7e475c1ca8127040d0d965bf86bb057b047408c82bd06110d5e0938ed086a30d7458f434d86460c6c871421584aa46bc10a4275880a04fc108827523f50cee835902106364382195c6cd0ced0ca634e820c853719ac248427583560a6a133d2ef1661090e13a8267213908c6200902a82eb08c40ba824319110c9e2568676833f096465b819e842b) (ReplayFast.packedGroup 6 0x1f404c84dd164a2c7496d835b03e5026603e8057005a01041aa9333024d01f6020827f0502376c02b820b01f5015e02083550c9e005402b8ea30cce0dc4459405780ae0054105801f01ea0d5433d83271a8e0b6a02bc0150c0a026400a820b003e13743b083390a9e03d402b80f903d2029402085dd03de0d541638157022e0ccc2e6807d0221045e1aa801f01f201040408ae1115e323a04cc0150416007c26e87610672153c0f4805701f201041aa877b0cee0b1c0ab84ac80af010400a83550c9e089c047866911660aca016c01f00820a0407c8025802a38ec013401f804a298400f8b69041600b4197804a805b01041058355003e0094327801504aa0ed400a808f0d9a0aca012c04106aa4ccc105828101320094016839f00ad00b602080a704fe082c1aa8099004a0bec00f93330c9e045c016812f0d8e14a2097c0a705f603c402080150daa0ca43e783fb033a49fa08bc041014e082c1aa80990dfe009417d864f054d009607b80f10082020404191970286054408b80250d9a14c43ab82d102b2063c02e8f308137005412a4099803e082c00a825501e202cc07b804106aa4ccc13f808305021bfc0e782150d8e0b041b2873f223a190477182ea803f01041aa864f0102020c00a80d504d2029c07b86ff0132007c012825b025e153c16186090fe502661aa826901ee0104999864f0416020404183710fde151c12e806d0132446c54b809b0e96060c06c82ad0ea62184001842f23d212bc35d8e25026a0d4419540578452005414d805705ae0cea168c0a705f606ec714429b82a60efc03a897512f2260c168891d05be15da134c0d500820d543598a61079e040c1078373004a1bfc1348681041a0a6c4544269804a09a421d437380820dc43f7874b05b90dc60a980150e7e1dea105c20b06df005471d420ba446135c07c80150416463c14a436d811a00721b5cbb10b7634dc2328d5285c305341a082e086d319445ac40978006025a1b3c0db1529086e10d80b70a19076630a81d905fd07de0fb80e886c70d14124435f817a395c273435d80d20b8a03cc079240a33d21abc14d068a11a21aac01508f90d461fb8c67017e026c2d4416f82de43ec87a848d21fd0d365d78d051aa20f7c6ae433f867a061a19bc7530ece491219ac42b00a61dfa187c53f0c661af437a42f783623b1417b425384a63d8a050c0a1061e0a72199c503066d08de11b828a865743f487f90f5194a43e20ffcb75180a303c5fa8d3f03fe300a136c05304d90c9e26e91af1e3e12e2132c0db04c90c367cf90a700a243d47cf8b6322010c2e5ca920d07cd09ae6018bd716ea303c1358c0c81ff005407f810081fb1d4407e4309a6820fd214cc405162246842cd40ff953203fa135c68504d507fe0ff8298860f10cc837861922110c161508ed285fb0c5c80f42f9a0460d34836423984720eb217bc2f7220d061605e804703090bde67f9076859b4d9416642c9a4020b2c16442f581721b4a178d2190da1096637882588487441428f902a846b0bc4121823485e3445483a826f21dd0bbe45986e304b10bb6010824e85d341d487d832320550b9e2968be0821f102408742938cea0a4a172c397018904de0f4813685bb005433d42c184c60b0208fc509023d07de34b81f684e708a4139408f844e023a168c00b002a261a072cd0d01c9096e012825a859f089428c42c781061072156c54126d50a4e1128462835b08a4149419d81e20ab209bc1db026d047e08f8398811713a404581ac833706640ce819b1f610666819912303323faa15fc66911224a2a0b3c16721f504761858309023a47fa0e4c0ad14dd064e0c981c919750af63968205909a45c20f9cb0d18f6322c61b8205195d060e0f987610fa5044e0c180a4810b19942038113010a0ae6204834105b50ac63e984b30d2e117a06cc0d908761f4a101c203071d09ee80984b5019900460088de68473101c18341c38472070a12ec0d90a8e12ca0dac27b0081069e06991f7034d037e11d938281b72bb406d80df08b500a60da802884a709741298f86854703cc985429f8e6208b210fc21f228a13342648ac484eb08ec6d742698d721aec3648b8084cf3f8487a848921f109968fb8e2d1529095647b82e9099231ba122c319069a41a20decc8319120f145c640cd9e2e45fc9c1407d819a06f403e423ba3ee404c1328ec7058d08ce1199239222508ce6ad8fe3091a3f9a115c22f02d107ae7119075222a09c47d041b1a0ee44641388fa2828f0cfc1a081b103d6051a0acc405080e04d60ac8b890ede04d20acc76f02b22e2206cc0d911dd087e8a48d24842312dc06c8a7284172c0427041f788ae07da103c6850825080603b854a83f7003c74241d783ea19520d8c147076606c20e4ccb90b1e329a0c9c19319561634656407d819a01f411941bd846616542d68bcc835b2f4c2cb8bcc83531d443ac80b6832716842ca8cc082330464184869d05c104661dd808503ce1a7408c4189840219da0c3c2bd061506160da8416802f09240108719045e05a412482470b36008400b8019032505e638d858882eb33ec68e8abf1a8605f46954165880e0d0c6fc414585ba47c20a0c2cf08be005c06e8a730fa504ee57481850885049e1588cd081d711ec1b981c9194102be7d09075222a0ccc882406b841a1cc417a82608053)) (q (ReplayFast.packedGroup 6 0x3012073c14b061901e6029807881831aec3434035818200d2072c01b0899038e3ae835c819703040c240638eb2018a064c387008102de1268603044a081412340858cc60212014c0470051027e13182bc811b0efc1224087802a2aaa035c19b03323fcc0cb903480cf034c1604023811a0b32010c01b0d55003e1288040801b00849b1801b050e1cf403386a701260a2c223800f001a021c00a806b004608f41468361071d01ae15d809f0529019e9b182870516111c00686ab24661a3c27f8387067a17bc0bd40218d9a00842e485c3010e006c00a80670d5634ec3478aab028a3f9a033c0210e8617242e18737002a02da010c02100ce10142048ce480cf006c128808700ce032c355801501c6137c0358015001607da035c01b04a2021c03380cb00d6006c128808700ce032c00a80e30cea002c06486e31581038e00180e2819319d431c80c881c7006c128808700ce032c35584d5002a036c71992431e5a0a1c008813f028a325459681291741036e8c382868197005434f86a70d1e000c11980cb0bde2aaa065d1051fce44546a790ac80cf19d400a800b019608bc0b4867500360b3c3554021810e19d400a800b01b61a9c01087510e3203ec94582d8804319d400d801500160a14010806681b7006c00a800b0d960f2a043c0870182005405e85c9246a13ca043c0150cea002c04380cb8d1a019a043c015017a19d400586cd246a021c065805f02ad021e33a801500161b3405e91db018a011c04380d700be0e3a06bc01b025d032e00a80bd0b920314726867500161cc429a80670436005400587171bd600842a380aa819300540058066818710d4902807a8183000c748840922a20c1474881e9080a06ec01b40ad803e032c1158158812f049c14f407383c604d2032c75100420d8a031c3410471008e2058675002a002c35380fb0352036c8fb92db04ca0d9c179823d0322008c1f682610e860fac35e8308809f1cf402792190d9d013e00a800b0e7a378c01c80c10d4e013c2028455233d013e01c873d1bc6013c00a84d50d4e12ec0ba806319fa155403240638cfa199c90c8de3011e002c06084bb00c62af468d8d37015a0f74952876d1292030c12b8c5680c7000c22284bb00c62aec56583dd02c62b0c62280bd04ce0fdc6fc811f02c9018e0ba80030b16082406380631a5202b4076879d0f5e20c424a84970a3e0dac1ed81a480c7082400183dd254a1db44f08063188a0512032ca63167a2cbc596817d1645013e26a87ff079100e639e803900ca149401c806522ee0784929801b002a174c2be804f06da27046af8cdd216e0d0c00c801108d202aa027c701009d0196929917703c2076c2fa8de32432005405e800b1ebe15ec0608817060205e422a85d3028a0f9c65a813b1fd5013e00a800b0d7215f406b4039807245dc0ee81db24a617d400d8015001602f40a280490cea3ba42dc8743040234ec285830b1fc1012690c80150036002c1e54039a2ee07e492985f5002a2d6477485b723de000c1f3834d00ca156c68f8d451a964bfc67e401b8d52023432880490036013c01c40639a52348479b8cf68073023401c86511581013e2fa838e80731a9400a800b011a193403f80e90ca2097a00dc6a9003617bc8bb81df0d4a018c25b8073011a077400a9253017a17d4024865100fe0b1402786090cd2039c2a485230071013e354801b22ee1a9404681dd002a01fc005867d009e3ba41b440738cce3fa4387867c80c70234354801b0bde45dc0ef81dd00921934328807f0d4a005400582c5061e018c333867d009e16e40644063a2a609ec61d401b80920234326865100fe1a9400a800b018205cc00d820d0de9006e03f80150016023432680c102e6039402486510d521a940d48ba90cd2018c7758aab00e6150c04b801b246a0ed204bc015231602f41da401b812e000c1da910b21de41d48828fa1030a006c8ac826c812f12c407140738a9207940ee81ed02b6095c127823726c6038a031c07f002a002c046864d018205cc0d486690d4a039402486510d5201cc141936316d2018c3e981df236e2a8c01cc0970072009a072c08d00fe1a9400a800b0c9a199c2a840c9828208447f44049802a002c352808d0c9a043c03f86a9018219f40b986670cd21bcc02480c9234a494c05e83fb0529038e00183b502ce2e4416940c98ca22c12060c6650735023635481330cfa01fc07187370bde200c38c8fb30d4a344c00a800b01ca18ac3a88717011a0b649bd8eeb15560304064413380fe005416d8fad0e060db2071c015001605cc0fa86e30cb101fe74480031d5a01fc72c80e305420aa45df8ed280ff48d4071407384761a943158275019a3c5c06f827d00fe14fc0d68352800b00140398132830f3aac79084551bad060e5b78743042905c60348f4c82bb0bfc0ae406f871e01bc1ca415d866207120acc2850081055e8ed838e816f139c26f868f001619d40ac80b702ad0566202840700062e5476941578d9a2b020a8c26b09ae07fa0a3c181008104de0628aa2826b051c0c3412f85160072093c7310cea1a94106815c8183094c0604117a35204460b884dc81f7102c0a681f10e2a08f47d940a5866e0a6204cc041003901f6020810080af0104082402d81e604dc297401f8082020c2238057005a007c25d804106aa4ccc105827f002a) (ReplayFast.packedGroup 6 0xf34986813d0335005e11283f9002e1c040f186c7109901be0d184ef03763ed405b4067883e0944033814102a61c040ce806f031e02746f1861480df1d4c051887d09323c82033c41f04a2008a015c249036e1cd4015406180c2019c56c406b80d62e82023c04706b2462c0754047802a002c023860906b20392023c01500160d64023860101c9011e01486d506b2006c38386e90ea207e402383590036005400583cb0e0e15ec3738367022d01b634a8699056e01d4459876880cf04ac0988b0a80c304ac0968b8c80bf049c3684057802a3c7a029c4b703da1532019c03303ba076c39f86bb04521cc41b7811d07760cf457581f30a52014c0e2829480a7050410b91d700ae03dc02f40338e7e005435d80530e620dbc019811905720b7202fc287072a1b342b7405782020324101405380ce034c19f4033845210ec06a8072805b02f4014c73f0e621cf401680290016476c02981cb225a015c1c5839503fa0c04366849911663c2c0198d170b6a4ce202bc02d0131014e0168041003a00b48ed838b072a0c04055867a80971cc409381d6808f0a14145806105d900b639f87310e7a00a4005802d03960a5433480470d764544047805f0c4e18c412c80db1011011e334873f0e6200a40058db9057e0a74023814d10a207ea023c6690eb21ad4087808e805b000c39f80290016490c025802d008e36cc02b80c51c9a032c05d81ed02be01b42a2875900ee12e433a84e300a5015e0168029008e1cc406580bb00da0d1c02b406d83ca00340fd405780161ba4262834f0cea065c1424053a28e059a016c04b00061cfc39e80292486071c0168f1f235e0d7c27a8166805b012c95480030e7e00a48ed80ab001a39348a0802d0cea006c006873d0e7e3bdc014800b248613143698b1717321ae42b2803503260bda016c38f162a00b2025c7310052002c8ed87d7189219a41778db90d76023c0ec823d04b2393a01ac2f9011a0bf48054033a55207ec15d402d800605fa014c033006a03cc10780150172012c39e80b3016a03e48ed92430e7e07948d786cd02a63c7c9538deb00da48d4029802d00520554037812e80a7083c953801503ca014c379846a80a700548d781e5017244ac37a85350a7e0a8a025c033006a03e400a924301721cfc0f280fd05ea054c3808111087605d40974035841e490c07f8035009606fc0a985c90066010407a81c28097012c54d803324860354088404b86e200d41078041010202c40d5803301ea06140bd8015248604441b7912b0172044c23a8614806b005401a8591162218140a34035841e490c07f8041010602043a18296806700cc3598ae1041e00cc08180cf00fa040404186b302f209cc6dc80d314c2026c0cc83b480670dbc01a80b5002a026c0a48605109e042407880d101a6476c02584471d4e014c6c6801501c2430c88591051f420884019910d012a0cd412882d480a700548d7404b806a03440a48015009644ac22e404b806a03c404d92350006445488591051f42012c1389074809700cc30b805301c201e201ac20f00ae041404080b3016a00543028177030200d4921873f16a217240254149841e005406a8057020a18140a4409b841e0054921820d0136035402b810513da052610a81af0382020406a80b3016a083c3f7817702fa0ac40a48210842b020406a80b3016a083c0a98035030205dc5a882b10b8208468d9873b0c024de204dd2430135083608180d5013502ae00d80aa841719d407240ab841602ac230420b84161c040ce801500161b1c40b809c815702ac35381b90e62082e38081e9833a19f2055c20b008202ac0d686a90d4e0054062867d0cca07a2105c015018a2a8c35486a7050e0a2c0d48665037107a614581e90155082637e826f23f107fe0ff873f0412054c29441ff8ef6372c0ff4209812e1cc40ba41ff8a52194c0ff8614839b1cc40e6814c840b14ac35c8f648403185c22041ff8cca05d20fcc04106b20072063c0031a3633dc6948abb018e1db41ee89e083ef19d404e41c3841e060407c81c283eb0dbc92241f180d206ea04bc73f02a6025a0b2c241047e1c540f8410f847a059203fc07f021d025e03f8096805b01fc016418980fe0622093c07f024d05c603f817083b301fc0ec41f380fe0b82039c07f00e507c603f8356814301fc05041ef80fe15c20ebc07f03ad070e03f81c2805301fc014411980fe0462044c07f011103f603f80fc83d301fc19241e580fe0baa074c07f01d1078e03f845283c301fc15741d580fe09da04ec07f0139074e03f825e839f01fc10e41c580fe14ba0ddc07f0a2d06e603f8454836f01fc2cd41ad80fe0a4a0d4c07f059d01a603f8068834b01fc172419d80fe0b6a0cdc07f0521066603f828e832f01fc116418f80fe08320c3c07f08e1061603f81b682fb01fc0ea417b80fe074a0bcc07f037105de03f87f082eb01fc0bb414d80fe05320b9cd2b157e130468e408b811623e41eb8d930b5636420b4c3e1026204d20b2cf590581021e043825482c747dc088415b8d1e00820abc07f030d052e091858719190506128804110fd04fe03f86ff0c9e0b6c459856682774e0c8bf9210826b000c811407980f239ca099d3751b76156c67a4129863a0c4418f900c823f445430f910a80f33abc2a98078821f07d438340fb832e3f9a076ca7b0982))) (q (q (ReplayFast.packedGroup 6 0xee071803a807f09bc706403d8dca01fa01dc19f011100e616f8206806319a4042402f81522a7a00fc5c324fa0e5200cc01500dd004e01c85ee801f00940804009802a053c33f400780060002002c13518820c8418a907c800300140048095000e000401f801305d21cfc27686f7001e149c888850f0012445483a86190032001400f8fa11db2442c8f9884b19e9007e000803f00260ba439f84ed0dee08c48778009222a41d430c902b0076006400292072216472406190ac802700fc8158007001e149c888810d0a1e002488a90750c32006400993728033001401f902b02d6016a009c0090135003e002804100020014004803f205607ac00791130a3a2f9c00982e8801f000400380c122820aaa000d07500124454003803f20564394085831b001e00647d081eb02d6211c2c087cb0f2a450400080a91fcd0066872801f001f0014287804120ea002488a803f20563e840f585da800b003c1288009222a001c01f902b20ea00ec30c802f1f4200640b590fb05d2219c3e5879510e20004002914101f500be007801f8892001a00cd075001e09440049115000e00fc8158fa102d6004c87287890a3a145488980312221004e35d8f64801f09440049115000e00fc815850f0a4e4444086800f1f4205ac0099075051618643c4937321ca0ba435d833d18ee1cfc048801909da06e425084fe8027003c0048286801f4d8c0034009800e00249b18fa0801301c40078009050618b47ae801b027e019a007c00726c60074004c023007e40ac00393631f4205ac83a870504a209f400d90ad00f61e3c3be91af01fa020c885919d001214dc88886b90a4e233c17385090a0a062c08d814a800f00fc8158007005e003c0b68041050243ba007c03f0486441400990ef0462001c0079074802741d4003802f003e002c01f8243220a40ac382828100b243940258012805f001c01f8243220a40ac83a802f21ca0c6c007c00f19fd00be01f808120ea4414121902b007a445410088150f02206c3e680070d7606d48568141086a219c37b91e705d1001e01f902b220a00f41218fa102d6010c88a87a90c2e41d405781eb0102206c017800700b20ba43cb8195215a439439f8079067a0fe41d480de808700fc8158fa102d6090c8829075000e016485690e5008643bc11888da80871aec112870504fa017c673403fa2d60134047910520ea01d404d8cff222a0cb440a87811026210c01f804321ca0c5c87d82050e7e44440ab93690d3e17bc29b86470dee2b02021c03f011e41d488280750136445419688150f02186408a857500c642b45e4869f03c900fe0479075220a01d404d8cff065a20543c0803f222a1864877812f00da1bf41048313063a022c02190ad0c8e187408f90e521f6089434f81150d7605842bd8056809b023c882907500ea026c67f804d011a43ba026d07500ea445404d9105011e0cb440a8781007e027c856881b0f2e204c3be8619036a3e84099910b0a621cf43ff937d02ae0134066409f8c3210d45e486f70d3e0c0a04dc251012b01040f5408f811e441428991110a361ffc889408f8a1e112a046c313063a439487d85310181022e67f831d040a43ea03ac01b00e901e603c8fa0810308d4040902a810718ac0334081a1de41d4706910480f336ec885406d97964b1c100405781b2027c09d404583922e8201bc13500ba04a40de4025802a19fc01280370e7a35ea01bc04101020dbc04180150cfe02e4014802500ae007c78d8285173a01141b783f10e8606346bd80ad069200da02bc0150cfe009402b87432451015e03c836f004a00541818d7b008b03e414a402586de009414a80150549009603680150cfe1b3400a867f0052010404180f7039e00945c1814f071d009600a867f00520dbc020808300ae022c0468025017e446c022408b80da022c5ce80ea811b03e40134045810e0112045c0150d9a19fa036c01522560dbc0208081003e022c1428c59011a093c0369244811b1ba40f2408b98b201e600a80778e02079203ac1ff0f721b1c159407383c619fa02dc0411f41002602d800910e101ae092806a80df00a433f40698e7a17ba033c01b0ca5013600d869100ce1a4400a800b00de01a4594807307120132039c06900de1a448db818f03be095a034c0690d22005400581f7005501be00a800b0d2207dc6f140698d2201bc00a800b03ee01a46f184ae80df01a48d486910d5619a40b140698d22019e00a800b03ee0754355402d805a19fa02ec003204101361648669095d00ae1fd83e7000619fc00a8145251d005e12880670082005c43f802b0e06013400b82510082006c43f404d831234340f1402b84a2026200bc251008200741288067002e0fa402681e700de00aa026c25100ce106c00b83eb07d20104001817103e21c8c0158bf100b900ae12880670836005c1f5802b07d20104001870500e607c40348753075e1c8c052824d22e20f3402e83ab009901760d885f100b901360f685250a5a048c39680bd009901ce380870507d60fa420d82510082000c1d88191029a12842e981b10be2022a00bc0670836094400b802900e600ac1288067083601d416586010b4d01d6014807500d20284900815680eb00a40dd824d016e180439283cd0b7e0572039c25100ce106c00b802922be08940d581f100d2038c0db824d0e4a) (ReplayFast.packedGroup 5 0x400d8284802f005c33f844500021b3404b9363025d006603a828a802f4d8c00080d6800b0014094805d06460c6483d400d80ea0004006400f80020072006c025025d00261458001800200a46f192190012005400586d103c21b52000c009002a002c0078675002e003400086a7039900060a18015017a00843478003000205140b980611f5d003e00b8009001e1a9c015838903a5003e02480098062002400c8be9001e010a00cc01f0cfd003e004803109cd002600b836f001e00c408891f70012181433f81e51e3e00cc380838f02ca088a007c017004a003c91a800906de094400c81a102ae1cfc8ff873d00662e54001816f0aae00d2018c67f17fe19ec33f92431c76015c05e91e1007213840188b9523ee21140a28fe0807301a433f401f8e5e005c1c4801f0047003462c401f8012087c2738006802f005c01d82f50076008c00f80388077005c03b40398cfe005e00b80230bea008c00b86a7009a478200bc01b004600e4773803b0282016400b86a7009900ee00b8039001600ec028804b07f5014634585a68077008c00b821300a21d4c353803b03664b12028c01b00b61aaa00bc01b0046004c01c805b017a005c028405b8046135408b924303a9014600181d11a7e3f82011c0230072139c02880068047014400180230001005e0a0805f002d008e02d8023002f005c1c840238046017e1a2819d0351008e011814100b70144001805b0072002c02f8675013a31b202fc67d033a36ac1e3405b8d4e0002028c0870072087c25d815a807300e4001800900820dbc00a805b00fa068400080a70032018c028875307762e540838c0f17ea2fcc15a8bd7237647dc6a0405180120104001805b00fa48d40318307003200e4070805f10fe34fc5ba8f9f20da039c853805117aa143c0a1816880bf07d4020805b002a01f456881a122560694125405b80720dbc00a805f052900e600a8039002a19fc03e818300b601046bd873903c601940d080030082005401d806315a2000443f81871a810196001804106de077c03191710002019443f806680b7016c02080150072040202dc019002a010402d81a10306005402d8d7b00120fc4686875300060dbc1de838b067a05040008067824200546cb406380360b5201cc05f06de01040d3805f06de00e414a80651cca01ca01cc05f01de00241b7835916ca05046078295077e2fd425d803917ad017e00c805b859a4c0c004805b05c6079202dc36f16ca05040a84059980603b4003404b80960e340f783fa80af1cfc33e8663009b1cfc10c82f0809719d437181e2808b072c035402f808a40b40174017802e0e2a021c21f0001)) (q (ReplayFast.packedGroup 3 0x6c68a870700261a3c773800e8027004c043800a8027002c25d8012801f014c560400b801e001c01080150016000410584d500460db2010c00f0d1e007c58384b901ba2a5400386a9002a0004010870723da00f4374824f050a0db2010c00f0d1e074a007c007001e1cf4013400f801e01040078015026e003c001801b00020a149b18020801f001c00780010d520a2a013c0010222467c0278117005500860108f2d0cce06a2010c0010222467c00a81ad018e39540a28047004d007e00a800106da000401081390d1e007c6ed86f3012607a200fcf17003d008600a800b003e18dc78b901301be1a3c0748e54803f) (q (ReplayFast.packedGroup 2 0xfc7fa400980322dfc000807501320044004401980320d2c00581e4803300046ed807513820564144827900a9004e00080190039001e005801f0026001a006c00d00590086006802e80230034008401f801a087a00dc02525c90056000919e80270034273400380064402007c67f0017002c25d801f0002) (ReplayFast.packedGroup 1 0x400a80068003003c01480010346006c009400180120004007873f000a005c398873d0052002c71d91af00ea003401083b7008a2e5401b80031f7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30709 : (runProg 6 (evenMask 217) (s30709,get4 s30709 0) p30709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z6989,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4600 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5266,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6048 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z173,Z3854,(R Z7220 u82 82),Z173⟩,⟨Z1016,Z4781,Z1016,Z1016⟩,⟨Z1925,(R Z5521 u90 90),Z1925,Z1925⟩,⟨Z2806,(R Z6224 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z402 u88 88),(R Z4090 u76 76),(R Z7519 u88 88),(R Z402 u88 88)⟩,⟨Z1273,(R Z4955 u76 76),Z1273,Z1273⟩,⟨Z2121,(R (R Z5713 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u122 Z3101 122),Z6424,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4402 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,Z5095,Z1414,Z1414⟩,⟨Z2342,Z5817,Z2342,Z2342⟩,⟨Z3320,(R (R Z6750 u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7083 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4646,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1655 u128 128),Z5294,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2598 49),Z6090,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3963,Z7296,(R u65 Z237 65)⟩,⟨(R u22 Z1077 22),(R Z4823 u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1998,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1998,Z1998⟩,⟨Z2878,Z6268,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z452 65),Z4140,Z7636,(R u65 Z452 65)⟩,⟨Z1302,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1302,Z1302⟩,⟨Z2154,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3165 127),Z6484,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4470,Z694,Z694⟩,⟨Z1468,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1468,Z1468⟩,⟨Z2359,Z5859,Z2359,Z2359⟩,⟨Z3397,(R Z6799 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7146,(R u65 Z62 65)⟩,⟨Z952,Z4704,Z952,Z952⟩,⟨(R Z1736 u36 36),Z5439,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,Z6134,Z2669,Z2669⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4012 u36 36) u100 100),(R Z7403 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1168,(R (R Z4862 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2034,(R Z5577 u90 90),Z2034,Z2034⟩,⟨(R u113 Z2955 113),Z6316,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4198 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1371,(R (R Z5022 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2230,(R (R Z5772 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u122 Z3222 122),Z6544,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z717,(R Z4520 u102 102),Z717,Z717⟩,⟨Z1501,Z5169,Z1501,Z1501⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨Z3465,(R Z6907 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7193 u82 82),(R u65 Z117 65)⟩,⟨Z978,(R Z4740 u76 76),Z978,Z978⟩,⟨Z1817,(R (R Z5470 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6186 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z4046,(R Z7489 u88 88),Z353⟩,⟨Z1192,(R Z4916 u76 76),Z1192,Z1192⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5653 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3037 63),(R Z6372 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z568,(R Z4336 u102 102),Z568,Z568⟩,⟨Z1398,(R Z5042 u76 76),Z1398,Z1398⟩,⟨(R u44 Z2258 44),(R Z5790 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3261 127),Z6644,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4566 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1517 22),(R Z5222 u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5996,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3542,(R Z6948 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7038 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4608 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5271 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6058,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3873,(R Z7235 u82 82),(R Z190 u100 100)⟩,⟨(R Z1020 u82 82),Z4802,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1931,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6242,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,(R Z4100 u76 76),(R Z7528 u88 88),Z406⟩,⟨(R Z1283 u90 90),(R (R Z4968 u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2133,(R Z5717 u102 102),Z2133,Z2133⟩,⟨Z3124,Z6440,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R Z4418 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1438,(R Z5103 u90 90),Z1438,Z1438⟩,⟨Z2347,Z5835,Z2347,Z2347⟩,⟨Z3325,(R Z6761 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7087 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4662,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5304,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6106,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3980,(R Z7311 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),Z4835,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2009,(R (R Z5553 u90 90) u102 102),Z2009,Z2009⟩,⟨(R u118 Z2897 118),Z6280,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z471,(R (R Z4152 u36 36) u100 100),Z7648,Z471⟩,⟨(R Z1314 u58 58),(R Z5009 u76 76),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2171,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2171,Z2171⟩,⟨(R (R Z3199 u54 54) u58 58),Z6500,(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨Z702,Z4486,Z702,Z702⟩,⟨Z1478,(R (R Z5152 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2363,Z5882,Z2363,Z2363⟩,⟨Z3420,Z6818,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R (R Z7174 u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z965,Z4712,Z965,Z965⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5455 u102 102),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2673 u36 36),Z6148,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z4020,Z7419,(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z4866 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2044,Z5591,Z2044,Z2044⟩,⟨(R u122 Z2994 122),Z6336,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4212,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1381,(R (R Z5026 u76 76) u102 102),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R (R Z5777 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),Z6560,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z721,Z4534,Z721,Z721⟩,⟨(R u22 Z1505 22),Z5178,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2393,Z5970,Z2393,Z2393⟩,⟨Z3493,(R Z6914 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7202 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z982,(R Z4748 u76 76),Z982,Z982⟩,⟨Z1879,Z5484,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6194 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z369,(R (R Z4066 u76 76) u90 90),(R Z7502 u88 88),Z369⟩,⟨(R u22 Z1196 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6386 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4354,Z579,Z579⟩,⟨Z1402,(R Z5049 u76 76),Z1402,Z1402⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5797 u102 102),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3266 63),Z6690,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4574 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1529,(R Z5229 u90 90),Z1529,Z1529⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3564,(R Z6955 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7042 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4622,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1627,(R (R Z5275 u36 36) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2538 113),Z6066,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R Z7241 u82 82),(R u1 Z200 1)⟩,⟨Z1049,Z4808,Z1049,Z1049⟩,⟨Z1939,(R Z5540 u90 90),Z1939,Z1939⟩,⟨(R u127 Z2841 127),Z6250,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4110 u76 76),(R Z7546 u88 88),(R u65 Z434 65)⟩,⟨Z1289,(R (R Z4974 u76 76) u90 90),Z1289,Z1289⟩,⟨(R u44 Z2137 44),Z5734,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),Z6456,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4432 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5114 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2351,Z5843,Z2351,Z2351⟩,⟨Z3352,Z6772,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7101,(R u1 Z38 1)⟩,⟨Z922,Z4680,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6116 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z269,(R Z3994 u90 90),Z7340,Z269⟩,⟨(R u22 Z1090 22),Z4851,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2024,(R Z5561 u90 90),Z2024,Z2024⟩,⟨(R u49 Z2929 49),Z6300,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z478,Z4168,Z7688,Z478⟩,⟨Z1356,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1356,Z1356⟩,⟨(R u122 Z2181 122),(R (R Z5764 u36 36) u100 100),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 (R u118 Z3208 118) 122),Z6518,(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨Z706,Z4500,Z706,Z706⟩,⟨Z1483,(R (R Z5156 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2368,(R Z5898 u88 88),Z2368,Z2368⟩,⟨Z3454,Z6889,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7178 u82 82),(R u1 Z91 1)⟩,⟨Z970,Z4720,Z970,Z970⟩,⟨(R Z1786 u36 36),Z5461,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2691,(R Z6170 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z331 79),Z4030,Z7427,(R u79 Z331 79)⟩,⟨(R u22 Z1183 22),(R Z4873 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2053 u36 36),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),(R Z6354 u88 88),(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4232,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,(R Z5032 u76 76),Z1389,Z1389⟩,⟨(R u44 Z2243 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3253 127),Z6588,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4548,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1509 22),Z5187,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2398 u102 102),Z5980,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3505,Z6934,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R (R Z7206 u82 82) u88 88),Z141⟩,⟨Z986,(R (R Z4758 u36 36) u100 100),Z986,Z986⟩,⟨Z1896,Z5499,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z6202 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,(R Z4074 u76 76),(R Z7508 u88 88),Z380⟩,⟨Z1202,(R (R Z4928 u76 76) u102 102),Z1202,Z1202⟩,⟨Z2104,Z5694,Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z6404,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4370 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1406,(R Z5053 u76 76),Z1406,Z1406⟩,⟨Z2304,(R Z5803 u102 102),Z2304,Z2304⟩,⟨(R u63 Z3270 63),Z6719,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4586 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5245,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6032,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3575,Z6975,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7072,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z4634,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1631,(R Z5282 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2545 49),Z6076,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R Z7254 u82 82),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),Z4812,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6256,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4122,(R Z7561 u88 88),(R u65 Z446 65)⟩,⟨Z1294,(R Z4980 u76 76),Z1294,Z1294⟩,⟨Z2145,Z5750,Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z6472,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4456,Z689,Z689⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨Z2355,Z5853,Z2355,Z2355⟩,⟨Z3380,Z6782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,Z7119,(R u1 Z42 1)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨Z1712,(R Z5424 u90 90),Z1712,Z1712⟩,⟨Z2645,Z6124,Z2645,Z2645⟩⟩,⟨⟨(R Z295 u102 102),Z4002,(R Z7399 u88 88),(R Z295 u102 102)⟩,⟨Z1130,Z4857,Z1130,Z1130⟩,⟨Z2029,(R Z5567 u90 90),Z2029,Z2029⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6310,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z484,Z4178,Z7733,Z484⟩,⟨Z1366,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2191 44),(R (R Z5768 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u118 Z3212 118),Z6524,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨Z1496,(R Z5160 u102 102),Z1496,Z1496⟩,⟨Z2377,Z5942,Z2377,Z2377⟩,⟨Z3460,(R Z6902 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R (R Z7188 u82 82) u88 88),(R u1 Z103 1)⟩,⟨Z974,Z4732,Z974,Z974⟩,⟨(R Z1812 u100 100),(R (R Z5466 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z6178 u82 82) u88 88),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,Z7436,(R u79 Z341 79)⟩,⟨Z1187,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1187,Z1187⟩,⟨Z2066,(R Z5619 u102 102),Z2066,Z2066⟩,⟨Z3018,(R Z6363 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4314 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,(R Z5036 u76 76),Z1394,Z1394⟩,⟨(R u44 Z2249 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3257 127),Z6608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4558 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,(R Z5213 u102 102),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5988,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R (R Z7212 u82 82) u88 88),(R Z164 u36 36)⟩,⟨Z990,Z4773,Z990,Z990⟩,⟨(R Z1919 u102 102),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),(R Z6212 u82 82),(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩⟩,⟨⟨Z392,(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7514 u88 88),Z392⟩,⟨Z1241,(R Z4932 u76 76),Z1241,Z1241⟩,⟨Z2110,(R (R Z5709 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u44 Z3079 44),Z6412,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4386 u90 90) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨Z2319,(R Z5810 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R Z6734 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4593 u102 102),Z758,Z758⟩,⟨(R (R Z1551 u86 86) u90 90),Z5260,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3591,Z6984,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z6993,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4602 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z179,Z3861,(R Z7221 u82 82),Z179⟩,⟨(R (R Z1017 u82 82) u88 88),Z4782,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1926,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1926,Z1926⟩,⟨(R u63 Z2814 63),Z6236,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4092 u76 76),(R Z7523 u88 88),(R Z403 u88 88)⟩,⟨Z1274,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2122,(R (R Z5714 u36 36) u100 100),Z2122,Z2122⟩,⟨Z3106,Z6426,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R Z4406 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1425,Z5097,Z1425,Z1425⟩,⟨Z2343,Z5824,Z2343,Z2343⟩,⟨Z3321,(R Z6752 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7084 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4648,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5298,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2608 49),Z6092,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3974 u76 76),(R Z7307 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1078 22),Z4827,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2001,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2001,Z2001⟩,⟨(R Z2883 u54 54),Z6270,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z455,Z4142,Z7639,Z455⟩,⟨Z1305,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1305,Z1305⟩,⟨Z2167,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2167,Z2167⟩,⟨(R u127 Z3166 127),Z6494,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R (R Z4476 u36 36) u100 100),Z695,Z695⟩,⟨Z1469,(R (R Z5149 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2360,Z5865,Z2360,Z2360⟩,⟨Z3399,(R Z6802 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z7148,(R u65 Z63 65)⟩,⟨Z960,Z4706,Z960,Z960⟩,⟨Z1737,Z5440,Z1737,Z1737⟩,⟨(R Z2670 u36 36),Z6136,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z300,(R Z4014 u102 102),(R Z7404 u88 88),Z300⟩,⟨Z1171,(R (R Z4863 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2038,(R Z5578 u90 90),Z2038,Z2038⟩,⟨(R u113 Z2956 113),Z6318,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4202,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5023 u76 76) u102 102),Z1375,Z1375⟩,⟨Z2231,(R (R Z5773 u36 36) u100 100),Z2231,Z2231⟩,⟨(R u118 Z3223 118),Z6548,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z718,Z4522,Z718,Z718⟩,⟨(R u22 Z1502 22),Z5173,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2386,(R Z5962 u82 82),Z2386,Z2386⟩,⟨Z3467,(R Z6908 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7194 u82 82),(R u65 Z118 65)⟩,⟨Z979,(R (R (R Z4741 u36 36) u76 76) u100 100),Z979,Z979⟩,⟨Z1871,(R (R Z5471 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6188 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z356,Z4048,(R Z7490 u88 88),Z356⟩,⟨(R u22 Z1193 22),(R Z4917 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2080 u102 102),(R Z5654 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3045 127),(R Z6374 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4340,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1399,(R Z5043 u76 76),Z1399,Z1399⟩,⟨(R u44 Z2261 44),(R Z5791 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3262 127),Z6660,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4568 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1518 22),(R Z5224 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5998,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3543,(R Z6949 u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R (R Z7039 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4610 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5272 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6060,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3874,(R Z7238 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4803 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1933,(R (R Z5533 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u127 Z2834 127),Z6244,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),(R Z7532 u88 88),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2134,(R Z5719 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3127 63),Z6450,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4422,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5104 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2348,Z5838,Z2348,Z2348⟩,⟨Z3327,(R Z6765 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7088 u88 88),Z35⟩,⟨(R u22 Z875 22),Z4668,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5307,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6108,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z262,Z3982,(R Z7312 u88 88),Z262⟩,⟨(R u22 Z1084 22),Z4836,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2015,(R (R Z5554 u90 90) u102 102),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u128 128),Z6282,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z472,(R Z4154 u102 102),Z7660,Z472⟩,⟨Z1341,(R Z5010 u76 76),Z1341,Z1341⟩,⟨(R u122 Z2172 122),(R (R Z5761 u36 36) u100 100),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3200 u58 58),Z6504,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z703,Z4490,Z703,Z703⟩,⟨Z1480,(R (R Z5153 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2364,Z5883,Z2364,Z2364⟩,⟨Z3434,Z6826,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7175 u82 82),(R u65 Z70 65)⟩,⟨Z966,Z4714,Z966,Z966⟩,⟨(R (R Z1763 u102 102) u114 114),Z5457,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2678,Z6156,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z318 15),Z4022,Z7423,(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R Z4867 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2045,(R (R Z5598 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u122 Z2997 122),Z6340,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z512,(R (R Z4214 u36 36) u100 100),Z512,Z512⟩,⟨Z1382,(R (R Z5027 u76 76) u102 102),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R (R Z5778 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),Z6572,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z722,Z4538,Z722,Z722⟩,⟨Z1506,Z5179,Z1506,Z1506⟩,⟨(R Z2395 u102 102),(R Z5974 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3495,Z6921,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7203 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z983,(R Z4749 u76 76),Z983,Z983⟩,⟨Z1885,Z5490,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6196 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z372,(R (R Z4068 u76 76) u90 90),(R Z7503 u88 88),Z372⟩,⟨(R u22 Z1197 22),(R Z4924 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2084,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6388 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4356,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1403,(R Z5050 u76 76),Z1403,Z1403⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5798 u102 102),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z6692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4576 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1530,Z5236,Z1530,Z1530⟩,⟨(R u44 Z2465 44),Z6018,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3566,Z6971,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7055,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4626,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1628,(R (R Z5276 u36 36) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2539 113),Z6068,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R Z7242 u82 82),(R u1 Z201 1)⟩,⟨Z1063,Z4809,Z1063,Z1063⟩,⟨Z1942,(R Z5541 u90 90),Z1942,Z1942⟩,⟨(R u127 Z2846 127),Z6252,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),(R Z7548 u88 88),(R u65 Z437 65)⟩,⟨Z1290,(R (R Z4975 u76 76) u90 90),Z1290,Z1290⟩,⟨(R u44 Z2138 44),Z5739,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3151 127),Z6460,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R Z1445 u76 76),Z5127,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2352,Z5846,Z2352,Z2352⟩,⟨Z3355,Z6776,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7107,(R u1 Z39 1)⟩,⟨Z923,Z4682,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5420 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6118,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z275,(R Z3996 u90 90),Z7359,Z275⟩,⟨(R u22 Z1093 22),Z4852,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2025,(R Z5562 u90 90),Z2025,Z2025⟩,⟨(R u49 Z2932 49),Z6302,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z480,Z4170,Z7691,Z480⟩,⟨Z1357,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1357,Z1357⟩,⟨(R u122 Z2182 122),(R (R Z5765 u36 36) u100 100),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3209 122),Z6519,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z707,Z4502,Z707,Z707⟩,⟨Z1492,(R Z5157 u102 102),Z1492,Z1492⟩,⟨Z2370,Z5906,Z2370,Z2370⟩,⟨Z3455,Z6890,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R Z7180 u82 82),(R u1 Z92 1)⟩,⟨Z971,Z4722,Z971,Z971⟩,⟨(R Z1788 u36 36),Z5462,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6172 u82 82),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,Z7430,(R u79 Z334 79)⟩,⟨(R u22 Z1184 22),Z4877,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2056 u36 36),(R (R Z5613 u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),(R Z6358 u88 88),(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4238,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z5033 u76 76),Z1390,Z1390⟩,⟨(R u44 Z2245 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3254 127),Z6590,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4550,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1510,Z5189,Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z5982,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3506,Z6935,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3797,(R (R Z7207 u82 82) u88 88),Z146⟩,⟨Z987,Z4760,Z987,Z987⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6204 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z383,(R Z4076 u76 76),(R Z7509 u88 88),Z383⟩,⟨Z1235,(R Z4929 u76 76),Z1235,Z1235⟩,⟨Z2105,Z5702,Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6406,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R Z4374 u90 90),Z586,Z586⟩,⟨Z1407,(R Z5054 u76 76),Z1407,Z1407⟩,⟨Z2312,(R Z5805 u102 102),Z2312,Z2312⟩,⟨(R u63 Z3271 63),Z6720,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4588 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5248 u36 36) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2504 u128 128),(R Z6034 u82 82),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3578,Z6978,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7074,(R u65 Z26 65)⟩,⟨Z811,Z4636,Z811,Z811⟩,⟨Z1644,(R Z5283 u102 102),Z1644,Z1644⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7269 u82 82),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),(R Z4815 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6260,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,Z7567,(R u65 Z447 65)⟩,⟨Z1296,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1296,Z1296⟩,⟨(R u44 Z2147 44),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),Z6478,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4458,Z690,Z690⟩,⟨Z1464,(R (R Z5138 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2356,Z5855,Z2356,Z2356⟩,⟨Z3392,Z6783,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,Z7122,(R u1 Z43 1)⟩,⟨Z948,Z4694,Z948,Z948⟩,⟨(R Z1733 u36 36),(R Z5425 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,Z6126,Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4004,(R Z7400 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1153,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1153,Z1153⟩,⟨Z2030,(R Z5568 u90 90),Z2030,Z2030⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6311,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z492,Z4184,Z7742,Z492⟩,⟨Z1367,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1367,Z1367⟩,⟨(R u44 Z2197 44),(R (R Z5769 u36 36) u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3213,Z6534,Z3213,Z3213⟩⟩,⟨⟨Z714,(R (R Z4514 u36 36) u100 100),Z714,Z714⟩,⟨Z1497,(R Z5161 u102 102),Z1497,Z1497⟩,⟨Z2378,Z5954,Z2378,Z2378⟩,⟨Z3462,(R (R Z6903 u82 82) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7190 u82 82),(R u1 Z104 1)⟩,⟨Z975,(R Z4734 u76 76),Z975,Z975⟩,⟨(R Z1813 u100 100),(R (R Z5467 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2699 u100 100) u114 114),(R (R Z6180 u82 82) u88 88),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,Z7437,(R u79 Z343 79)⟩,⟨Z1188,(R (R Z4912 u76 76) u102 102),Z1188,Z1188⟩,⟨Z2076,(R Z5623 u102 102),Z2076,Z2076⟩,⟨(R u63 Z3019 63),(R Z6364 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4316 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1395,(R Z5037 u76 76),Z1395,Z1395⟩,⟨(R u44 Z2252 44),(R (R Z5786 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3258 127),Z6614,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4560 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1514 22),Z5215,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3536,Z6943,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R Z7215 u82 82),(R Z165 u36 36)⟩,⟨Z1004,(R (R Z4774 u36 36) u100 100),Z1004,Z1004⟩,⟨(R Z1920 u102 102),(R (R Z5512 u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R Z6218 u82 82),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z394,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7515 u88 88),Z394⟩,⟨Z1242,(R Z4933 u76 76),Z1242,Z1242⟩,⟨Z2112,(R (R Z5710 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u44 Z3088 44),Z6414,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4388 u90 90) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1411,(R (R Z5092 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2326,(R Z5811 u102 102),Z2326,Z2326⟩,⟨Z3317,Z6736,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4594 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5261,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z6042,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3593,Z6985,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7001,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4604 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5269 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6052,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3866,(R Z7227 u82 82),(R Z188 u76 76)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4799 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1928,(R Z5525 u90 90),Z1928,Z1928⟩,⟨(R u63 Z2815 63),(R Z6238 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4096 u76 76),(R Z7524 u88 88),(R Z404 u88 88)⟩,⟨Z1280,(R Z4963 u76 76),Z1280,Z1280⟩,⟨Z2130,(R (R Z5715 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u122 Z3112 122),Z6428,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4408 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1427,Z5098,Z1427,Z1427⟩,⟨Z2344,Z5826,Z2344,Z2344⟩,⟨Z3323,(R Z6753 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7085 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4652,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5299,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2610 49),(R Z6102 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,(R Z3976 u76 76),(R Z7308 u88 88),Z244⟩,⟨(R u22 Z1079 22),(R (R Z4828 u36 36) u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2002,(R (R Z5551 u90 90) u102 102),Z2002,Z2002⟩,⟨(R u118 Z2886 118),Z6272,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z459,Z4146,Z7644,Z459⟩,⟨Z1309,(R (R Z5003 u76 76) u102 102),Z1309,Z1309⟩,⟨(R u122 Z2168 122),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3175,Z6496,Z3175,Z3175⟩⟩,⟨⟨Z696,(R Z4478 u102 102),Z696,Z696⟩,⟨Z1470,(R (R Z5150 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨Z3417,(R Z6803 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,Z7159,(R u65 Z65 65)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5450,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2671 u36 36),Z6140,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4016 u102 102),(R Z7408 u88 88),(R u15 Z308 15)⟩,⟨Z1174,(R (R Z4864 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2039,(R Z5581 u90 90),Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z6320,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4206,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5024 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2235,(R (R Z5774 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u63 Z3232 63),Z6556,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z4526,Z719,Z719⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨Z2387,(R Z5964 u82 82),Z2387,Z2387⟩,⟨Z3488,(R Z6909 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7195 u82 82),(R u65 Z126 65)⟩,⟨Z980,(R Z4745 u76 76),Z980,Z980⟩,⟨Z1873,(R Z5477 u102 102),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6190 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z359,(R Z4052 u76 76),(R Z7494 u88 88),Z359⟩,⟨(R u22 Z1194 22),(R Z4920 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2081 u100 100),Z5656,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3049 127),(R Z6376 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4348,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1400,(R Z5045 u76 76),Z1400,Z1400⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5794 u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6662,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4570 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3553,(R Z6951 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7040 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4616 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1606,(R (R Z5273 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6062,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3875,(R Z7239 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1025 22),(R Z4804 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1935,(R Z5535 u90 90),Z1935,Z1935⟩,⟨(R u127 Z2837 127),Z6246,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4106 u76 76),(R Z7539 u88 88),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z4970 u76 76) u90 90) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2135,(R Z5723 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z6452,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4426,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1442 u90 90),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2349,Z5839,Z2349,Z2349⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7091 u88 88),(R u1 Z36 1)⟩,⟨Z888,Z4676,Z888,Z888⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6110,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3990,(R Z7313 u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1087 22),(R Z4840 u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2016,(R (R Z5555 u90 90) u102 102),Z2016,Z2016⟩,⟨Z2912,(R Z6294 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z475,Z4158,Z7663,Z475⟩,⟨Z1343,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1343,Z1343⟩,⟨(R u122 Z2179 122),(R (R Z5762 u36 36) u100 100),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3201 u54 54),Z6510,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z704,Z4494,Z704,Z704⟩,⟨Z1481,(R (R Z5154 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2366,(R Z5886 u82 82),Z2366,Z2366⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,(R Z7176 u82 82),(R Z87 u82 82)⟩,⟨Z967,Z4716,Z967,Z967⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨Z2680,Z6158,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z320 15),Z4026,Z7424,(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z4868 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2046,(R Z5599 u102 102),Z2046,Z2046⟩,⟨(R u122 Z3003 122),(R Z6350 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4218 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,(R (R Z5028 u76 76) u102 102),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R (R Z5779 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),Z6576,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z723,Z4542,Z723,Z723⟩,⟨Z1507,Z5183,Z1507,Z1507⟩,⟨(R Z2396 u102 102),(R Z5976 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3496,Z6929,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R (R Z7204 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z984,Z4753,Z984,Z984⟩,⟨Z1886,Z5491,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6198 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z377,(R Z4070 u76 76),(R Z7504 u88 88),Z377⟩,⟨(R u22 Z1198 22),(R Z4926 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2095,(R (R Z5671 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z6390 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4364,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1404,(R Z5051 u76 76),Z1404,Z1404⟩,⟨Z2300,(R Z5801 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z6714 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4578 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1536,(R (R Z5237 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2478,Z6020,Z2478,Z2478⟩,⟨Z3572,Z6972,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7068 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4628,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1629,(R Z5279 u102 102),Z1629,Z1629⟩,⟨(R (R u113 Z2540 113) u114 114),Z6070,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R Z7245 u82 82),(R u1 Z213 1)⟩,⟨Z1064,Z4810,Z1064,Z1064⟩,⟨(R Z1948 u54 54),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2847 127),Z6254,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),(R Z7549 u88 88),(R u65 Z440 65)⟩,⟨Z1291,(R (R Z4977 u76 76) u90 90),Z1291,Z1291⟩,⟨(R u44 Z2140 44),Z5747,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3152 127),Z6464,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5128 u36 36) u100 100),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2353,Z5848,Z2353,Z2353⟩,⟨Z3357,(R Z6779 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7114,(R u1 Z40 1)⟩,⟨Z939,Z4684,Z939,Z939⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6120,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z284,Z3998,Z7374,Z284⟩,⟨(R (R u22 Z1100 22) u54 54),Z4855,(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,⟨Z2027,(R Z5563 u90 90),Z2027,Z2027⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6304,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z481,Z4174,Z7697,Z481⟩,⟨Z1361,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1361,Z1361⟩,⟨(R Z2184 u108 108),(R (R Z5766 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z3210 122),Z6520,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z708,Z4506,Z708,Z708⟩,⟨Z1494,(R Z5158 u102 102),Z1494,Z1494⟩,⟨Z2373,Z5911,Z2373,Z2373⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R Z7181 u82 82),(R u1 Z101 1)⟩,⟨Z972,Z4724,Z972,Z972⟩,⟨(R Z1789 u36 36),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u114 114),(R Z6174 u82 82),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,Z7434,(R u79 Z335 79)⟩,⟨(R u22 Z1185 22),Z4898,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2064,(R (R Z5614 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),(R Z6360 u88 88),(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4242,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,(R Z5034 u76 76),Z1392,Z1392⟩,⟨(R u44 Z2246 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3255 127),Z6592,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1511 22),Z5211,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2400 u102 102),Z5984,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3517,Z6936,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3799,(R (R Z7208 u82 82) u88 88),Z158⟩,⟨Z988,Z4765,Z988,Z988⟩,⟨Z1913,Z5507,Z1913,Z1913⟩,⟨(R u118 Z2781 118),(R Z6208 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z386,(R Z4078 u76 76),(R Z7512 u88 88),Z386⟩,⟨Z1236,(R Z4930 u76 76),Z1236,Z1236⟩,⟨Z2107,Z5704,Z2107,Z2107⟩,⟨Z3068,Z6408,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4378 u90 90),Z618,Z618⟩,⟨Z1408,(R (R Z5063 u36 36) u100 100),Z1408,Z1408⟩,⟨Z2313,(R Z5806 u102 102),Z2313,Z2313⟩,⟨(R u63 Z3272 63),(R Z6731 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4590 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1549 u90 90),(R (R Z5258 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6036 u82 82),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3579,Z6982,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7078,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4638,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z5286,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6086,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7275 u82 82),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1980,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1980,Z1980⟩,⟨Z2855,Z6262,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),(R Z4134 u90 90),Z7571,(R u65 Z449 65)⟩,⟨Z1299,(R (R Z4982 u76 76) u102 102),Z1299,Z1299⟩,⟨(R u44 Z2149 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3163 127),Z6480,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨Z2357,Z5856,Z2357,Z2357⟩,⟨Z3393,(R Z6794 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7131,(R u1 Z44 1)⟩,⟨Z950,Z4696,Z950,Z950⟩,⟨(R Z1734 u36 36),(R Z5427 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,Z6128,Z2665,Z2665⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4006,(R Z7401 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1154,(R (R Z4860 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2032,(R Z5572 u90 90),Z2032,Z2032⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,Z4186,Z503,Z503⟩,⟨Z1369,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1369,Z1369⟩,⟨(R u44 Z2198 44),(R (R Z5770 u36 36) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u122 (R u118 Z3220 118) 122),Z6536,(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨Z715,(R (R Z4516 u36 36) u100 100),Z715,Z715⟩,⟨Z1499,(R Z5164 u102 102),Z1499,Z1499⟩,⟨Z2380,Z5956,Z2380,Z2380⟩,⟨Z3463,(R Z6905 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7191 u82 82),(R u65 Z115 65)⟩,⟨Z976,(R Z4736 u76 76),Z976,Z976⟩,⟨(R Z1814 u100 100),(R (R Z5468 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z4042,Z7440,(R u79 Z344 79)⟩,⟨Z1190,(R Z4914 u76 76),Z1190,Z1190⟩,⟨(R (R Z2077 u100 100) u102 102),Z5639,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),(R Z6366 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4330 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1396,(R Z5038 u76 76),Z1396,Z1396⟩,⟨(R u44 Z2254 44),(R (R Z5788 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3259 127),Z6616,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4564 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1515 22),Z5218,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5992,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3538,(R Z6946 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3831,(R Z7216 u82 82),(R Z166 u36 36)⟩,⟨Z1005,Z4776,Z1005,Z1005⟩,⟨(R Z1922 u102 102),(R Z5514 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R Z6220 u82 82),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z397,(R (R Z4086 u76 76) u102 102),(R Z7516 u88 88),Z397⟩,⟨Z1259,(R Z4934 u76 76),Z1259,Z1259⟩,⟨Z2113,(R (R Z5711 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u44 Z3091 44),Z6416,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4390 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1412,(R Z5093 u102 102),Z1412,Z1412⟩,⟨Z2327,(R Z5812 u102 102),Z2327,Z2327⟩,⟨Z3318,(R Z6748 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R Z4596 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5264,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6044,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3594,Z6986,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7010,(R u1 Z10 1)⟩,⟨(R u15 Z765 15),(R Z4606 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5270 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6056,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3868,(R Z7231 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4800,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1929,(R Z5531 u90 90),Z1929,Z1929⟩,⟨(R u63 Z2821 63),(R Z6240 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4098 u76 76),(R Z7527 u88 88),(R Z405 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z4966 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2131,(R (R Z5716 u36 36) u100 100),Z2131,Z2131⟩,⟨(R (R Z3122 u108 108) u128 128),Z6436,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4410 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1429,Z5099,Z1429,Z1429⟩,⟨Z2345,Z5827,Z2345,Z2345⟩,⟨Z3324,(R Z6757 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7086 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4660,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6104 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3978,(R Z7309 u88 88),Z247⟩,⟨(R u22 Z1081 22),(R Z4829 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2004,(R (R Z5552 u90 90) u102 102),Z2004,Z2004⟩,⟨(R u118 Z2888 118),Z6278,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z462,(R (R Z4150 u36 36) u100 100),Z7645,Z462⟩,⟨(R Z1311 u58 58),(R Z5006 u76 76),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u122 Z2170 122),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3177,Z6498,Z3177,Z3177⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨Z1471,(R (R Z5151 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2362,Z5874,Z2362,Z2362⟩,⟨Z3418,Z6811,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R Z7173 u82 82),(R u65 Z66 65)⟩,⟨Z964,Z4710,Z964,Z964⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5454 u36 36) u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2672 u36 36),Z6146,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z4018,Z7416,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R Z4865 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2040,(R Z5583 u90 90),Z2040,Z2040⟩,⟨(R u122 Z2992 122),Z6328,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z510 u90 90),Z4210,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1377,(R (R Z5025 u76 76) u102 102),Z1377,Z1377⟩,⟨(R Z2236 u108 108),(R (R Z5775 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3234 63),Z6558,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z720,Z4530,Z720,Z720⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨Z2390,Z5968,Z2390,Z2390⟩,⟨Z3489,(R Z6910 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7199 u82 82),(R u65 Z127 65)⟩,⟨Z981,(R Z4747 u76 76),Z981,Z981⟩,⟨Z1874,(R Z5478 u102 102),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6192 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z365,(R Z4064 u76 76),(R Z7501 u88 88),Z365⟩,⟨(R u22 Z1195 22),(R Z4922 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5661,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3050 127),(R Z6380 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4352,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1401,(R Z5047 u76 76),Z1401,Z1401⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5796 u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3265 63),Z6664,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4572 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1520 22),(R Z5228 u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6008,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3560,(R Z6952 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7041 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4618 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1617,(R (R Z5274 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2537 113),Z6064,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3878,(R Z7240 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z1037,Z4806,Z1037,Z1037⟩,⟨Z1937,(R Z5536 u90 90),Z1937,Z1937⟩,⟨(R u127 Z2840 127),Z6248,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4108 u76 76),(R Z7542 u88 88),(R u1 Z426 1)⟩,⟨Z1287,(R (R Z4973 u76 76) u90 90),Z1287,Z1287⟩,⟨Z2136,Z5726,Z2136,Z2136⟩,⟨(R u63 Z3136 63),Z6454,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4428,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5110 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2350,Z5841,Z2350,Z2350⟩,⟨Z3351,Z6767,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7098,(R u1 Z37 1)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3992,(R Z7317 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1088 22),(R (R Z4849 u36 36) u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2022,(R (R Z5556 u90 90) u102 102),Z2022,Z2022⟩,⟨(R u49 Z2926 49),Z6298,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z476,Z4164,Z7670,Z476⟩,⟨Z1355,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1355,Z1355⟩,⟨Z2180,(R (R Z5763 u36 36) u100 100),Z2180,Z2180⟩,⟨(R (R Z3203 u54 54) u58 58),Z6512,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨Z1482,(R (R Z5155 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2367,Z5890,Z2367,Z2367⟩,⟨Z3452,(R Z6887 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7177 u82 82),Z88⟩,⟨Z969,Z4718,Z969,Z969⟩,⟨Z1783,Z5460,Z1783,Z1783⟩,⟨Z2682,Z6160,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z328 79),Z4028,Z7426,(R u79 Z328 79)⟩,⟨Z1181,(R Z4871 u102 102),Z1181,Z1181⟩,⟨Z2050,Z5606,Z2050,Z2050⟩,⟨(R u122 (R Z3012 u114 114) 122),(R Z6352 u88 88),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4222,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1387,(R Z5030 u76 76),Z1387,Z1387⟩,⟨Z2241,(R (R Z5780 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3247 63),Z6580,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4546,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1508 22),Z5186,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2397,Z5978,Z2397,Z2397⟩,⟨Z3498,(R Z6932 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3793,(R (R Z7205 u82 82) u88 88),Z139⟩,⟨Z985,(R Z4754 u90 90),Z985,Z985⟩,⟨Z1894,Z5495,Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R Z6200 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z378,(R Z4072 u76 76),(R Z7505 u88 88),Z378⟩,⟨Z1201,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1201,Z1201⟩,⟨Z2096,(R Z5674 u102 102),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z6392 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4368,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1405,(R Z5052 u76 76),Z1405,Z1405⟩,⟨Z2303,(R Z5802 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3269 63),Z6716,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4584 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1542,(R Z5238 u102 102),Z1542,Z1542⟩,⟨(R (R Z2501 u108 108) u128 128),Z6030,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3574,Z6974,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7070,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4630,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1630,(R Z5281 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2544 49),Z6072,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7249 u82 82),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),Z4811,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1950 u54 54),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2849 127),Z6255,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),(R Z7553 u88 88),(R u65 Z441 65)⟩,⟨Z1293,(R (R Z4978 u76 76) u90 90),Z1293,Z1293⟩,⟨Z2141,Z5748,Z2141,Z2141⟩,⟨(R u127 Z3153 127),Z6470,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,Z4454,Z688,Z688⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2354,Z5849,Z2354,Z2354⟩,⟨Z3359,Z6781,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7118,(R u1 Z41 1)⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5422 u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6123,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4000,Z7380,(R Z294 u86 86)⟩,⟨Z1129,Z4856,Z1129,Z1129⟩,⟨Z2028,(R Z5566 u90 90),Z2028,Z2028⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6306,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z483,Z4176,Z7706,Z483⟩,⟨Z1364,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1364,Z1364⟩,⟨Z2189,(R (R Z5767 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u118 Z3211 118),Z6522,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z709,Z4508,Z709,Z709⟩,⟨Z1495,(R Z5159 u102 102),Z1495,Z1495⟩,⟨Z2375,Z5930,Z2375,Z2375⟩,⟨Z3458,(R Z6901 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R Z7185 u82 82),(R u1 Z102 1)⟩,⟨Z973,Z4726,Z973,Z973⟩,⟨Z1808,(R (R Z5465 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6176 u82 82),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,Z7435,(R u79 Z340 79)⟩,⟨(R u22 Z1186 22),Z4902,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2065,(R (R Z5615 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),(R Z6362 u88 88),(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4250,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,(R Z5035 u76 76),Z1393,Z1393⟩,⟨(R u44 Z2248 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3256 127),Z6604,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1512,(R (R Z5212 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3527,Z6937,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R (R Z7211 u82 82) u88 88),(R Z163 u36 36)⟩,⟨Z989,Z4769,Z989,Z989⟩,⟨(R Z1918 u102 102),(R Z5510 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6210 u82 82),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨Z390,(R Z4080 u76 76),(R Z7513 u88 88),Z390⟩,⟨Z1239,(R Z4931 u76 76),Z1239,Z1239⟩,⟨Z2108,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2108,Z2108⟩,⟨Z3071,Z6410,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1409,(R Z5088 u90 90),Z1409,Z1409⟩,⟨Z2317,(R Z5807 u102 102),Z2317,Z2317⟩,⟨(R u63 Z3273 63),Z6733,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4592 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1550 u86 86),(R Z5259 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2509 49),Z6038,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3589,Z6983,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7082 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4644,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5292,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2597 49),Z6088,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7293 u88 88),(R u65 Z232 65)⟩,⟨Z1075,(R (R Z4817 u90 90) u102 102),Z1075,Z1075⟩,⟨Z1983,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1983,Z1983⟩,⟨Z2859,Z6264,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),(R Z4136 u90 90),Z7581,(R u65 Z450 65)⟩,⟨Z1300,(R Z4989 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2151 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3164 127),Z6482,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨Z1467,Z5147,Z1467,Z1467⟩,⟨Z2358,Z5858,Z2358,Z2358⟩,⟨Z3395,(R Z6795 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7133,(R u1 Z45 1)⟩,⟨Z951,Z4698,Z951,Z951⟩,⟨(R Z1735 u36 36),(R Z5428 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),Z6132,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4010 u36 36) u100 100),(R Z7402 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,(R (R Z4861 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2033,(R Z5573 u90 90),Z2033,Z2033⟩,⟨(R u113 Z2953 113),Z6314,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4194,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1370,(R (R Z5021 u76 76) u102 102),Z1370,Z1370⟩,⟨Z2229,(R (R Z5771 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u122 (R u118 Z3221 118) 122),Z6540,(R u122 (R u118 Z3221 118) 122),(R u122 (R u118 Z3221 118) 122)⟩⟩,⟨⟨Z716,(R Z4518 u102 102),Z716,Z716⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨Z2381,Z5958,Z2381,Z2381⟩,⟨Z3464,(R Z6906 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7192 u82 82),(R u65 Z116 65)⟩,⟨Z977,(R Z4738 u76 76),Z977,Z977⟩,⟨(R Z1815 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6184 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4044,Z7441,(R u79 Z346 79)⟩,⟨Z1191,(R Z4915 u76 76),Z1191,Z1191⟩,⟨(R (R Z2078 u100 100) u102 102),Z5647,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R Z6368 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4332 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1397,(R Z5040 u76 76),Z1397,Z1397⟩,⟨(R u44 Z2255 44),(R Z5789 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3260 127),Z6620,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4565 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,Z5219,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5994,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3540,(R Z6947 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3832,(R Z7218 u82 82),(R Z167 u36 36)⟩,⟨Z1006,Z4777,Z1006,Z1006⟩,⟨Z1923,(R Z5519 u90 90),Z1923,Z1923⟩,⟨(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R Z6222 u82 82),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4088 u76 76) u102 102),(R Z7518 u88 88),(R Z400 u88 88)⟩,⟨Z1260,(R Z4935 u76 76),Z1260,Z1260⟩,⟨Z2115,(R (R Z5712 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u122 Z3099 122),Z6420,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4400 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,Z5094,Z1413,Z1413⟩,⟨Z2338,(R Z5814 u102 102),Z2338,Z2338⟩,⟨Z3319,(R Z6749 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R Z4597 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5265,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6046 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,Z6988,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30709 ok30709)
