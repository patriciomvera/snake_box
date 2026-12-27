import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39678 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195187) (lf 891806189405732906) (lf 90117)) (node (lf 127005875314855) (lf 7822257251347178405932) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979607051) (lf 111063492804644) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104127590573) (lf 1062958370958917640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624369291) (lf 3309923) (lf 1062957271447273520) (lf 13624369291)) (node (lf 59926672416811) (lf 138552827412566) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 1004423675128807474) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 6936804511016068513804) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 123154966773776) (lf 8707809062073997606972) (lf 12013756563)) (node (lf 1378164162030911539) (lf 12818645087) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 68725987057755) (lf 990902975072010314) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 6936804515414115024916) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 6715398561528040243240) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 945832893937762316) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 3221520392) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 6979715108) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8707709972986590625834) (lf 2483101701)) (node (lf 31339370061863) (lf 100067235512366) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893198023) (lf 882796792805621798) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1099008059235991560) (lf 16175194319) (lf 16175194319))) (node (node (lf 95117487743109) (lf 3277173) (lf 1098999263142838320) (lf 95117487743109)) (node (lf 59927477723149) (lf 9298167919530025418806) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 1062954527768805432) (lf 16443416725) (lf 16443416725)) (node (lf 8121147447) (lf 891789699013197836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 945863680867319876) (lf 1237015)) (node (lf 11437512781245968597014) (lf 105015306240008) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053766869) (lf 1098993770618060882) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 882786897804951572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 138549740404776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 860280997248581652) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 990883183660941320) (lf 7047274535) (lf 7047274535)) (node (lf 3408135) (lf 1062952873400696868) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 8707854088174666743850) (lf 2617368583)) (node (lf 12349415590) (lf 131953073193006) (lf 12349415590) (lf 12349415590)) (node (lf 16107962512) (lf 1004423674591936554) (lf 16107962512) (lf 16107962512)) (node (lf 13577380161132323209264) (lf 846753699786424332) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9731956875) (lf 3359103) (lf 1098976173398753330) (lf 9731956875)) (node (lf 11142328842871013425166) (lf 123159530176596) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9076798001593970114710) (lf 1004413780731969604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 81367081975828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 153935386165268) (lf 113260167282716) (lf 1098987168515031110) (lf 153935386165268)) (node (lf 1515577) (lf 120952655151112) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 666609712007053320) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 990873288862040084) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 8265069178910537269288) (lf 1564827) (lf 1564827)) (node (lf 175925887434800) (lf 891794096455729172) (lf 175925887434800) (lf 175925887434800)) (node (lf 8121032745) (lf 103358119936008) (lf 8121032745) (lf 8121032745)) (node (lf 3375385) (lf 1098989367538040868) (lf 3375385) (lf 3375385)))) (node (node (node (lf 335881) (lf 3178845) (lf 990893079265738800) (lf 335881)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092909203) (lf 120952655151152) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 7748398199865981878284) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 8855193839290336739344) (lf 1098979471933636664) (lf 9731956877)) (node (lf 7583703087) (lf 8265105228598277226574) (lf 7583703087) (lf 7583703087)) (node (lf 121510733439179) (lf 909835982755938374) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7453250299084138692628) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 8855446047466539712540) (lf 9003074072938827055186) (lf 14698373275)) (node (lf 1531963) (lf 765688908842614796) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 747678904554258440) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 882798990016725028) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 9150368781461153497132) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1062972117538930708) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 1062950674377408520) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 7231970444888118886438) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 93465468076074) (lf 155659)) (node (lf 127005338427527) (lf 119858310889516) (lf 127005338427527) (lf 127005338427527)) (node (lf 1486246157188947978) (lf 120952655151140) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1135039063399415980) (lf 111057654333448) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740957888523) (lf 3244397) (lf 1062958370958917680) (lf 24740957888523)) (node (lf 33538124898317) (lf 138553498501216) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 1062954527366152242) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205973) (lf 8707691942095406694412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 113259361976336) (lf 9003002003250161090620) (lf 1220629)) (node (lf 133603213631667) (lf 105013292728328) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1062960575552520266) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 9002839851673342902292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 7895990182247599030312) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 1004423672578670604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 107756703219720) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 846777889042399268) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 882798992432857130) (lf 4630618117)) (node (lf 57728185999399) (lf 116559910174766) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165199) (lf 1004423674323501094) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3375481) (lf 7231970451485188653106) (lf 702640716170477700)) (node (lf 130304812884109) (lf 131953878499386) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 945860937725395004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 909804097522712588) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659591) (lf 6420241642551826022428) (lf 1062957271447568452) (lf 5838659591)) (node (lf 101717107859607) (lf 107764957872136) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890928797) (lf 1062970471157170268) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653501) (lf 891794097059708948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 102265856147496) (lf 778267) (lf 778267)) (node (lf 139100906021021) (lf 81370236190740) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 801734195516096520) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 107759119400996) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79187223900077411688054791) (lf 3277139) (lf 828760191729549360) (lf 79187223900077411688054791)) (node (lf 12349415590) (lf 8855446057362144362542) (lf 12349415590) (lf 12349415590)) (node (lf 63228026183699) (lf 105015306240048) (lf 63228026183699) (lf 63228026183699)) (node (lf 140753663541484) (lf 945832893064970252) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 3473791) (lf 8707709980683172020280) (lf 11745222795)) (node (lf 131403384971407) (lf 119861129461846) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950549) (lf 990899682979577924) (lf 16711950549) (lf 16711950549)) (node (lf 13872496543863466164280) (lf 909808493555646484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 100066027552796) (lf 9002956974950468698186) (lf 3959660571)) (node (lf 8120639543) (lf 14966128648) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 76969035268104) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 1098959680724336660) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 8855401018067335692328) (lf 1564815) (lf 1564815)) (node (lf 175930450837552) (lf 1004413777510744084) (lf 175930450837552) (lf 175930450837552)) (node (lf 7315742763) (lf 115454224236552) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 1098993765584617508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885804043) (lf 3342685) (lf 882808885621522480) (lf 2885804043)) (node (lf 129205167038635) (lf 1785946) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970819895442) (lf 129755190755376) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315699) (lf 9002776796880513089548) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 94567664025616) (lf 7748515319844572790844) (lf 1812111379)) (node (lf 7583703085) (lf 8265123246295321624660) (lf 7583703085) (lf 7583703085)) (node (lf 138003542139035) (lf 1004418178912763974) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 828743699055116308) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 6715389554328785485864) (lf 1099008059235991656) (lf 33537051025429)) (node (lf 11584825526706189451290) (lf 801717705861644300) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 942187) (lf 828743699054886920) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 990885382684229668) (lf 1827007) (lf 1827007))) (node (node (lf 56627600613383) (lf 1409068) (lf 56627600613383) (lf 56627600613383)) (node (lf 118211393151111) (lf 105014769303588) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 990895278289027080) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 9002920926362240368678) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 9002812842170206535722) (lf 1204357)) (node (lf 1035923583082487942) (lf 138550008840236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128657491869899) (lf 14966128676) (lf 128657491869899) (lf 128657491869899)) (node (lf 7584211051) (lf 115455700910088) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 111057654333488) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 882806688410271800) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 8117414146134136815628) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117108525670547) (lf 123154966773776) (lf 7748524331441874059332) (lf 117108525670547)) (node (lf 133053390676114) (lf 6375637000) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718556701) (lf 990907373118521426) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 7748479269057321205780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 100066832859176) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124077) (lf 1062926485121916940) (lf 4094124077) (lf 4094124077)) (node (lf 16443613413) (lf 120952453365768) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 101162049536036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7748542331546732412970) (lf 10000375941)) (node (lf 57727649128485) (lf 7822239238048180518958) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101190289) (lf 860290894329774122) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 8117234002149041668108) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523460) (lf 3187075) (lf 7453376416366379712562) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 8265123232001670463546) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134471) (lf 105015977771068) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 8707809035685718540300) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 95667980976156) (lf 909835983359918150) (lf 12282159239)) (node (lf 135801968418983) (lf 122608834625544) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008927827197329564) (lf 1099000919389798492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664395965) (lf 8117477200926966628372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1288081172219478030) (lf 113260972589096) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 138551150198940) (lf 1004400583371014164) (lf 138551150198940) (lf 138551150198940)) (node (lf 1108016365720617126) (lf 891806189405683720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440913) (lf 990900775847247908) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 97863514603568) (lf 13355901063)) (node (lf 32438613270539) (lf 1490998) (lf 32438613270539) (lf 32438613270539)) (node (lf 12470512453668838203410) (lf 107758515421232) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986896979) (lf 1098955282677268492) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 85771570872336) (lf 882806689014251576) (lf 13892968591)) (node (lf 1071961176664260750) (lf 123159932829786) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 107759119622212) (lf 16644751572) (lf 16644751572)) (node (lf 136905775554745) (lf 1062930883167944724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 116558702215196) (lf 1062960569982451786) (lf 10537361555)) (node (lf 8120639529) (lf 134153237331976) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922204) (lf 891789696731021320) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105583) (lf 846767993437601828) (lf 2105583) (lf 2105583))) (node (node (lf 15100813469) (lf 9298167911833444024360) (lf 15100813469) (lf 15100813469)) (node (lf 15302557893) (lf 990896931314827284) (lf 15302557893) (lf 15302557893)) (node (lf 16846266603) (lf 134148203610120) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 129749620686884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 990895278289027120) (lf 5033517067)) (node (lf 1053944579064430763) (lf 2064508) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327672045651) (lf 860290894866645042) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 882782497342357516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570256915) (lf 8855211853688846254096) (lf 9002893916859104002108) (lf 5570256915)) (node (lf 62125695639569) (lf 9298239994716249522262) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003407790235) (lf 108864469794886) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 909808493555744788) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 7822194198753371848744) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 882810539720867852) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 909808493555515400) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 97859890708516) (lf 8658067553) (lf 8658067553))) (node (node (lf 10846928735012546469894) (lf 119858310889516) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 126457663250566) (lf 105015306240036) (lf 126457663250566) (lf 126457663250566)) (node (lf 13429788191944845590572) (lf 909834881834975240) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244331) (lf 8707854085975643488294) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 80273610948740) (lf 3408193) (lf 7231970447087142141994) (lf 80273610948740)) (node (lf 26940786663461) (lf 8265123224305089069100) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212746) (lf 105014500917286) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449927727) (lf 1062970465587003400) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 3482023) (lf 1062964968028782640) (lf 86321394720907)) (node (lf 59926672416781) (lf 131953610063926) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 990896933730746424) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 6420223628153316507676) (lf 8117477227315245695044) (lf 116558702747794)) (node (lf 30239992635415) (lf 122606955347976) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441811996) (lf 122609640210514) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245757) (lf 9002857866071852417044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 116559507521576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 105013292859412) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 765703198936973320) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 909830483788398628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260747) (lf 9002920928561263624234) (lf 1105927)) (node (lf 31339370061833) (lf 9297996778346138517550) (lf 31339370061833) (lf 31339370061833)) (node (lf 15034073232) (lf 909832139498405930) (lf 15034073232) (lf 15034073232)) (node (lf 70926084186161) (lf 747674506507878412) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301723147) (lf 3416479) (lf 9002956961756329164850) (lf 5301723147)) (node (lf 26941189349415) (lf 123159127523406) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430036119) (lf 891820484734795844) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 9003001976861882023948) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675913) (lf 9150368772665060474908) (lf 8707809067571555745862) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 115461539381256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232471708) (lf 134153237332072) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345000124) (lf 8117513229723985657876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564833) (lf 131952670539816) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 882810540257738772) (lf 1564859) (lf 1564859)) (node (lf 7047274537) (lf 1062942977795899400) (lf 7047274537) (lf 7047274537)) (node (lf 3178773) (lf 945866977925742628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1140924423) (lf 3391835) (lf 882806686598234160) (lf 1140924423)) (node (lf 10994520702001000833034) (lf 1523770) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 118211795902611) (lf 111057050353712) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 6936741460621285212172) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 92368640737296) (lf 990893080071340088) (lf 1224988445433233416)) (node (lf 62125695688749) (lf 138553498501216) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133398278219) (lf 1062972120760156228) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 8117315071340380995604) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 131951865233436) (lf 8707854110164899299410) (lf 12550627475)) (node (lf 16644513974) (lf 666609717040283660) (lf 16644513974) (lf 16644513974)) (node (lf 17248821469) (lf 76972793364488) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 1062940778772611108) (lf 2056431) (lf 2056431))) (node (node (lf 1315106069726691365) (lf 7600842279266732589100) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 125358554259588) (lf 81370840555540) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943787) (lf 882806686598234120) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 828753594659766310) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3539297) (lf 891820483057057840) (lf 13624254603)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 891817741525762098) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 76972793659404) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 8855220860888101011472) (lf 8117477222917199183932) (lf 12013707411)) (node (lf 32439284424723) (lf 9298276037806919712880) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 1098987173548294214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 1062930883168043028) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 8855211866882985787432) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 891789698409218060) (lf 138001394393259) (lf 138001394393259)) (node (lf 133056612319460) (lf 1062930883167813640) (lf 133056612319460) (lf 133056612319460)) (node (lf 1056889) (lf 108856349163556) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 100067101294636) (lf 100617059377319) (lf 100617059377319)) (node (lf 4765294601) (lf 107758515421220) (lf 4765294601) (lf 4765294601)) (node (lf 139104127639725) (lf 1062957271447273480) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408175) (lf 801734195516145706) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 909820588183650346) (lf 155653)) (node (lf 127004935774343) (lf 113261241024556) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486246157188972619) (lf 111057050353700) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135039063399416036) (lf 1098987168514752520) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3342691) (lf 1098986069003108400) (lf 13624500363)) (node (lf 33538124898341) (lf 123159932829786) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804051) (lf 105015306682418) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 7231952416195958210572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 131951059927056) (lf 9002956967253887303740) (lf 14161240211)) (node (lf 1378164161762451474) (lf 105012755791880) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 53332555816989) (lf 1004423676739420234) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 7231952420594004721684) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730843) (lf 95668786282536) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260044443) (lf 1004418175020449804) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 97859890610184) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 129749620228132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 7305793452179133595690) (lf 4630585349)) (node (lf 26940786663433) (lf 102266258800686) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1004410480183771174) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 666609713080860684) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 3309941) (lf 129749620686896) (lf 95118293082253)) (node (lf 103915460059277) (lf 9298239977124063477814) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206597) (lf 882810542942093372) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798679) (lf 9002902897670079692812) (lf 7986798679) (lf 7986798679))) (node (node (lf 188423) (lf 8264898035527627112476) (lf 9002956971651933814852) (lf 188423)) (node (lf 101717107957927) (lf 122607492284424) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 120959097700444) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 9002893894868871446548) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 100066832859176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 765693306889125908) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927719) (lf 91266444738568) (lf 7449927719) (lf 7449927719)) (node (lf 3457287) (lf 891820483057057828) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 1062942977796407338) (lf 4764852231)) (node (lf 12349415590) (lf 138550143057966) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 105014769811498) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188991536) (lf 882782497342259212) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9731956871) (lf 3383707) (lf 9003074055346641010738) (lf 9731956871)) (node (lf 11142328842320922066958) (lf 131955623329876) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101255893) (lf 945863686705791044) (lf 15101255893) (lf 15101255893)) (node (lf 66528306077753) (lf 846758097832935444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 153935386165256) (lf 123155772080156) (lf 9003074066341757288518) (lf 153935386165256)) (node (lf 3825655849) (lf 122610311200776) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 76968229961736) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 8707854076080038838292) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 8265096200508301541416) (lf 1826971) (lf 1826971)) (node (lf 1441222253529727024) (lf 1004411578487455764) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 108807751488355205487820840) (lf 107756703318024) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 990907372917112868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138699) (lf 3244381) (lf 101162049536048) (lf 1138699)) (node (lf 96218878664843) (lf 1687630) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954121427) (lf 122610311200816) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577880275) (lf 8117333081340843999244) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 9150341744470226436112) (lf 9003074058645175894072) (lf 10805715085)) (node (lf 62125695688721) (lf 8265123242996786741326) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139091) (lf 1004413780866187334) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 8117333085738890510356) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 9150666010240467468316) (lf 1062970465587101788) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 105012756086796) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 765693303332175880) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 891806189405683748) (lf 2023615) (lf 2023615))) (node (node (lf 30239724216359) (lf 9297942734051098345516) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 1098983322371915796) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 882808885621522440) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 846767996390572070) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1161938600137375748) (lf 3424567) (lf 1062942977795948586) (lf 1161938600137375748)) (node (lf 127005875298439) (lf 123156845821996) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519692063694858) (lf 122610311200804) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1135037413930598572) (lf 1062960569982205960) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957921293) (lf 3260781) (lf 1098987168514752560) (lf 24740957921293)) (node (lf 59927477723179) (lf 138554572243056) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 1098983324385181746) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 7231970430594467725324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946329107) (lf 116557896908816) (lf 1062952873401057340) (lf 1946329107)) (node (lf 102266796662930) (lf 81370235961352) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725987057749) (lf 1062960569982378058) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 7231970434992514236436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 8264925063722461151272) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 105012756545548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 108856349065224) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 882806686598234148) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7453376411968333201450) (lf 2483200005)) (node (lf 57727112241161) (lf 123156980039726) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714383) (lf 1099000915765919782) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 7305577262904345001996) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 3424633) (lf 7453367409167124955186) (lf 774698310208405636)) (node (lf 103365704237196) (lf 136351925076026) (lf 103365704237196) (lf 103365704237196)) (node (lf 1761367) (lf 990896933999181884) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 9002920912068589207564) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 94568469331996) (lf 1098986069003403332) (lf 5838921751)) (node (lf 135802102669479) (lf 107758515421192) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1062970465587028060) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 8707754996888236507156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 188431) (lf 7822257249148155150376) (lf 188431) (lf 188431)) (node (lf 139100905906333) (lf 122605479002132) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577781959) (lf 828755793682972680) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 1062957271447273508) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 882803388063301680) (lf 11208351879)) (node (lf 1507497) (lf 9150593962542034059310) (lf 1507497) (lf 1507497)) (node (lf 12470512453668972429395) (lf 105015708942384) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1990771) (lf 990868890009763852) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3506559) (lf 9002857885863061717048) (lf 13892706443)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354475983060) (lf 990899676537126980) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259417144) (lf 945837291111481364) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 8855256896282189807644) (lf 990902975675990090) (lf 6107144219)) (node (lf 466985) (lf 129755190755336) (lf 466985) (lf 466985)) (node (lf 1827023) (lf 828739301008310280) (lf 1827023) (lf 1827023)) (node (lf 14093889000144529899614) (lf 9003074038853966594068) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1826959) (lf 8265123222106065813544) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 945860935041040404) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 120952453464072) (lf 7449960491) (lf 7449960491)) (node (lf 3391773) (lf 120953259130916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 891816085010481200) (lf 5033287691)) (node (lf 129204227498123) (lf 1835104) (lf 129204227498123) (lf 129204227498123)) (node (lf 1089990970954113170) (lf 129749620613168) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16309182643) (lf 801717702841729036) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 7600833256674315042832) (lf 8117450201319434911804) (lf 3422724115)) (node (lf 62125695672337) (lf 8855446078252865290324) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003407855819) (lf 990900782491205702) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 846758097833033748) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 6862963506918730334248) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104750433446281258) (lf 860288693293219852) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1594336947366314084) (lf 846758097832804360) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445859000902036996286) (lf 93465468026916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 30239724199943) (lf 113261241024556) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007486173319) (lf 93464864047140) (lf 127007486173319) (lf 127007486173319)) (node (lf 110016824881924623630630956) (lf 103361072824328) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227943) (lf 8117513239619590307878) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 6936804527508742930474) (lf 1138823)) (node (lf 1035927981128999046) (lf 7896161321232462676012) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119860593516682) (lf 129755190755364) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211047) (lf 1062964968028782600) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997286160605194) (lf 3375473) (lf 1098989367538040880) (lf 9887652997286160605194)) (node (lf 59926672416805) (lf 117659958689846) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 891817741928415288) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 846753702739410956) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117108525670533) (lf 131951059927056) (lf 8117459212916736180292) (lf 117108525670533)) (node (lf 1089973376620322962) (lf 14965571592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12839492374438441861204) (lf 1004423677276291154) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 8117414150532183326740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 102265856147496) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124061) (lf 1098983321835044876) (lf 4094124061) (lf 4094124061)) (node (lf 15906676933) (lf 6979616776) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1062950674377408548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 8117477213021594533930) (lf 13221601413)) (node (lf 31338833158153) (lf 8264961095818015064110) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174932113) (lf 882810541734133802) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 666609717644263436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3219847) (lf 9002902918560800620594) (lf 1171471)) (node (lf 1062952877763674252) (lf 116562057658446) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16577650899) (lf 1062954528037240892) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 95667980976156) (lf 8707773038774536716358) (lf 14429642887)) (node (lf 135801968418967) (lf 111063492804616) (lf 135801968418967) (lf 135801968418967)) (node (lf 9298167940976811344028) (lf 129755190755432) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 909808495569223700) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319067) (lf 116559507521576) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 860288693830090772) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66528037642343) (lf 909820588183601160) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 108858631045156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1062947375842476080) (lf 13356032135)) (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (node (lf 12470512453668972421138) (lf 108864469516336) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986896947) (lf 747674510937079820) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600842263877932630150) (lf 6346436645261274316816) (lf 9002893914660080746552) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 138553095848026) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833494) (lf 122608700686404) (lf 16644833494) (lf 16644833494)) (node (lf 16712130745) (lf 1098959680723779604) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 117658213859356) (lf 1098989367538286666) (lf 10537361547)) (node (lf 136901614297257) (lf 134148203995144) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922204) (lf 909804095508938760) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 909818389160312868) (lf 2105567) (lf 2105567))) (node (node (lf 15100813457) (lf 95669054717996) (lf 15100813457) (lf 15100813457)) (node (lf 14228693124) (lf 990873288258060308) (lf 14228693124) (lf 14228693124)) (node (lf 15906726091) (lf 990889780730806280) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 134148204068900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 103361072824368) (lf 9597722763)) (node (lf 1053937981860438154) (lf 119860592590926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132995624981) (lf 882810542271004722) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 891789696731316236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 9150359758868735950864) (lf 8117459208518689669180) (lf 5570453523)) (node (lf 7583703057) (lf 8855446081551400173658) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029675210) (lf 108858631249990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 945837291111579668) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 7895981175048344272936) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 882782499154460684) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 945837291111350280) (lf 1925351) (lf 1925351)) (node (lf 1056893) (lf 101158828245028) (lf 1056893) (lf 1056893))) (node (node (lf 10847144912193109426215) (lf 123156845821996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 126458200121478) (lf 105015708942372) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429788193594314358828) (lf 945863679390810120) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309867) (lf 9003001991155533185062) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 7305757423382114566186) (lf 1089541)) (node (lf 31338833174565) (lf 9298140892434703007788) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1004400584578973734) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1098999263142838280) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743115) (lf 3506545) (lf 1098993765584617520) (lf 95117487743115)) (node (lf 33538124849165) (lf 136351656640566) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 105015709335608) (lf 14832803989) (lf 14832803989)) (node (lf 8121147507) (lf 882782499758440460) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558232961156) (lf 92369446043676) (lf 909834883848290372) (lf 116558232961156)) (node (lf 65424633258023) (lf 12818186248) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890978005) (lf 1062964973599031378) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 119858042454056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 81370236092436) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 91262686642184) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 945859281344233508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 8117513241818613563434) (lf 1006706695)) (node (lf 57728186064937) (lf 113261375242286) (lf 57728186064937) (lf 57728186064937)) (node (lf 16107815056) (lf 945860936517435434) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132323242088) (lf 765688905285795852) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239495) (lf 3441021) (lf 990889781536456754) (lf 3154239495)) (node (lf 25841409253391) (lf 131955220676686) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 1004411581708681284) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 1062926485121990668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825393685) (lf 100066027552796) (lf 990900776652734534) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 115455096930312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 134155384815720) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 945837292588253204) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826977) (lf 136350717116456) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 882786897200971796) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 1098971775351734280) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 990902974870536228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3440987) (lf 891813885987192880) (lf 73735)) (node (lf 10994736881380318609451) (lf 116560715481146) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 133605361361107) (lf 115461539381296) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 7231889365801174908940) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225005488064806924) (lf 7822176171160722800656) (lf 8707854095871248138296) (lf 1225005488064806924)) (node (lf 3288719401) (lf 136355548954736) (lf 3288719401) (lf 3288719401)) (node (lf 67626072694859) (lf 1098986074036666436) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018041) (lf 8707610881700160389140) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 136349911810076) (lf 9003002015344788996178) (lf 14698111123)) (node (lf 136351858475176) (lf 105012755988492) (lf 136351858475176) (lf 136351858475176)) (node (lf 2105569) (lf 1062926485121237000) (lf 2105569) (lf 2105569)) (node (lf 2056415) (lf 93461709930532) (lf 2056415) (lf 2056415))) (node (node (lf 10773348923201055662084) (lf 7822203208151649861676) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1630279) (lf 122605479460884) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 891813885987192840) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 91266444820518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476787339) (lf 3162467) (lf 945863679390810160) (lf 11476787339)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045637) (lf 1004411580500721714) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1062926485121531916) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 102264245534736) (lf 9002920938456868274236) (lf 14161191059)) (node (lf 63225878470707) (lf 12818571300) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 1099000917913403462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1098959680723877908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 9150359772062875484200) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 909832137485139980) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 1098959680723648520) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 111055640854564) (lf 8657969249) (lf 8657969249))) (node (node (lf 96218610196615) (lf 7822239236948668891180) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047012361) (lf 122608700391460) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091621) (lf 1098986069003108360) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 828755793683021866) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 945849385739485226) (lf 90119)) (node (lf 100617059360903) (lf 116559775957036) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360290619402) (lf 115461539381284) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9298240007368016167084) (lf 945866977925742600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 990900775847247920) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 138553095848026) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 97863514972210) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 8117396131735627300876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 138548129792016) (lf 990895279094595644) (lf 14161436819)) (node (lf 1378164162030886930) (lf 76972189384712) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725718605909) (lf 111057654505546) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 8117396136133673811988) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521223348365) (lf 7600842277067709333544) (lf 88521223348365) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 990896930777956364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 101158828146696) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 134148203610148) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7453367404769078444074) (lf 1409392645)) (node (lf 57727649128487) (lf 1425454) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197967) (lf 1004413778718703654) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 666609713886167052) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 3342709) (lf 134148204068912) (lf 95118293049477)) (node (lf 130304812884139) (lf 116560715481146) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510330671253) (lf 882808887433527356) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 7748542315054057996300) (lf 7986798647) (lf 7986798647))) (node (node (lf 450583) (lf 8855193845887406506012) (lf 990899677141106756) (lf 450583)) (node (lf 101717107957911) (lf 105015708942344) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 120953259155548) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 7453376399873705295892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 7896026211044618059816) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 1004396185324437524) (lf 103916399599773) (lf 103916399599773)) (node (lf 6912794663) (lf 1062940778772611080) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 945863679390810148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 1098971775352242218) (lf 4764917767)) (node (lf 1384614) (lf 8043735274921919152174) (lf 1384614) (lf 1384614)) (node (lf 63227757764691) (lf 1062954526829281322) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194349) (lf 891789696731217932) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745239183) (lf 3408255) (lf 8117414170323392626744) (lf 11745239183)) (node (lf 96218744414351) (lf 136353669906516) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 945863680263340100) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515496) (lf 882786895388770324) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 153935386148872) (lf 131951865233436) (lf 8117513259410799607882) (lf 153935386148872)) (node (lf 466999) (lf 12818645000) (lf 466999) (lf 466999)) (node (lf 1843423) (lf 747674506507681800) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 9003001981259928535060) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 8855392010868080934952) (lf 1237135) (lf 1237135)) (node (lf 175930450870328) (lf 909832138022010900) (lf 175930450870328) (lf 175930450870328)) (node (lf 1925227) (lf 108856349163528) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 115455700910116) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 1062950674377408560) (lf 2885787659)) (node (lf 129204361732267) (lf 1736788) (lf 129204361732267) (lf 129204361732267)) (node (lf 981902380739747986) (lf 12818645040) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880243) (lf 765688909446594572) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170764) (lf 6420241635954756255760) (lf 7305793462074738245692) (lf 87970662170764)) (node (lf 3288703017) (lf 9298239990318203011150) (lf 3288703017) (lf 3288703017)) (node (lf 121510733439131) (lf 945864786217418822) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 8707628896098669903892) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286173) (lf 6420241649148895789096) (lf 1098999263142936668) (lf 1286173)) (node (lf 32439015923739) (lf 76972189679628) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 81367081844744) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 909820588183601188) (lf 1958111) (lf 1958111))) (node (node (lf 30239321546759) (lf 100067101294636) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027736550504854511622) (lf 1099000914557960212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68727060930667) (lf 891816085010481160) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 7748515307749944885286) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1098971775351783466) (lf 1106053)) (node (lf 819750800968704134) (lf 131952938975276) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129207314800843) (lf 12818645028) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399366828) (lf 1098989367538040840) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 945866977925742640) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 102266795671606) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 860290895269298232) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 7305757406889440149516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704491029) (lf 117657408552976) (lf 1098981670956892220) (lf 5704491029)) (node (lf 133053390700723) (lf 122605478772744) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555767837) (lf 1098989372571549770) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 7305757411287486660628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 8855220874082240544808) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 76972794044428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 111055640756232) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344281824) (lf 891813885987192868) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 891806191687614506) (lf 4630683653)) (node (lf 31339370061861) (lf 131953073193006) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 105014769352746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 7453151215494289850380) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479523466) (lf 3449251) (lf 8117450195821876772914) (lf 774704907479523466)) (node (lf 129754989961386) (lf 138550948364346) (lf 129754989961386) (lf 129754989961386)) (node (lf 12618104422856248672278) (lf 990895278490615868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 8117513225325939146764) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 94568469331996) (lf 9003074065242245660740) (lf 12282159251)) (node (lf 135802102669463) (lf 122608700391432) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053717661) (lf 1062972122370768988) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 9002902902068126203924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 8264979106917989695528) (lf 778263) (lf 778263)) (node (lf 103916332482716) (lf 860285395295158292) (lf 103916332482716) (lf 103916332482716)) (node (lf 16577781927) (lf 846770192460890120) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 1098986069003108388) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 945853783786012720) (lf 13355835527)) (node (lf 1400875) (lf 9298276001523035996206) (lf 1400875) (lf 1400875)) (node (lf 12470404365078758055954) (lf 105015977410608) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852679251) (lf 76972793561100) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3539327) (lf 7305793459875714990136) (lf 11745222791)) (node (lf 855780147877691534) (lf 131955757547606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034138836) (lf 1004423676336767044) (lf 15034138836) (lf 15034138836)) (node (lf 13872528070710125199416) (lf 990873288056274964) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644179) (lf 102265050841116) (lf 8707854105766852788298) (lf 3959644179)) (node (lf 8120639529) (lf 129749620613128) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 846753699786227720) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 91262686642212) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 8855446054063609479208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221260487139332) (lf 945837291984273428) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7181262891) (lf 6979715080) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 1062970465587003428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885902347) (lf 3375457) (lf 909830483788398640) (lf 2885902347)) (node (lf 102816082649227) (lf 1966192) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 134153237332016) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 828739301008605196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 7822194185559232315408) (lf 882808888037507132) (lf 5570207763)) (node (lf 3288670225) (lf 9298239993616737894484) (lf 3288670225) (lf 3288670225)) (node (lf 120410684874907) (lf 990900776048754758) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 882786895388868628) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 94569274638376) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281242) (lf 860290892316508172) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 882786895388639240) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 1062942977795899428) (lf 8658067577) (lf 8658067577))) (node (node (lf 56628540203047) (lf 116559775957036) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200178887) (lf 12818186276) (lf 126458200178887) (lf 126458200178887)) (node (lf 13429734148749317144620) (lf 1062952873400696840) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162411) (lf 9002956955159259398182) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 7453313361573549899818) (lf 1204359)) (node (lf 1035927981531652230) (lf 8043735273822407524396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656686538890) (lf 129749620613156) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584211023) (lf 1098993765584617480) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 990907372917112880) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 119858981978166) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470319253) (lf 1004411580903374904) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 8707709956493916209164) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85771907383428) (lf 136349106503696) (lf 8707755023276515573828) (lf 85771907383428)) (node (lf 1499191) (lf 122606686879752) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406669852) (lf 115461539561554) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245805) (lf 846758100785922068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 1376296) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107771) (lf 1098955282677751820) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 129749620129800) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 882808885621522468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 909820590197129258) (lf 13221666949)) (node (lf 57728185999397) (lf 102266258800686) (lf 57728185999397) (lf 57728185999397)) (node (lf 16175079569) (lf 1004410480452206634) (lf 16175079569) (lf 16175079569)) (node (lf 70926084186217) (lf 8707529812508821061644) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3375485) (lf 909824988243640370) (lf 3154255887)) (node (lf 129754989961356) (lf 117661569302606) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134423) (lf 1098983325056270396) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 990868890815528972) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 8264925057125391384604) (lf 9002920943954426413126) (lf 14429905047)) (node (lf 135801968320663) (lf 111057050353672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 129749620686943) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 8707773011286746021908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319063) (lf 117659019165736) (lf 1319063) (lf 1319063)) (node (lf 1135011022429847708) (lf 860290892853379092) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584161895) (lf 990885382684229640) (lf 7584161895) (lf 7584161895)) (node (lf 3490065) (lf 1062958370958917668) (lf 3490065) (lf 3490065)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 1098976173398310960) (lf 891803995751956615)) (node (lf 32438747488267) (lf 136351656640566) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953392339) (lf 108858027065392) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332435) (lf 765688905688498188) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 6420223621556246741008) (lf 891813888269008952) (lf 1187857)) (node (lf 8781505959233624260750) (lf 131956428636256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644833492) (lf 1062957277017636932) (lf 16644833492) (lf 16644833492)) (node (lf 17249018101) (lf 7231871355800711905300) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 119857237147676) (lf 9003074068540780544074) (lf 12550643867)) (node (lf 12416630952) (lf 134155384815624) (lf 12416630952) (lf 12416630952)) (node (lf 193522637217886) (lf 945832893064773640) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105535) (lf 990883183660941348) (lf 2105535) (lf 2105535))) (node (node (lf 123156108116112) (lf 6862972516317008347180) (lf 123156108116112) (lf 123156108116112)) (node (lf 15302434948) (lf 1004423673115541524) (lf 15302434948) (lf 15302434948)) (node (lf 15906726059) (lf 1098976173398310920) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 1099008059235991588) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403029131) (lf 3490145) (lf 1062952873400696880) (lf 10403029131)) (node (lf 1053944578930204810) (lf 138552290541646) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135158341) (lf 882803389875388466) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 945832893065068556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 95667175669776) (lf 891816087292264508) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 9150666047623862812768) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191345281055680184474) (lf 1062958376529264710) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 990873288056373268) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164998020038606868) (lf 8043555127638289121320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001394393267) (lf 1004410478438940684) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 990873288056143880) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 103358119936036) (lf 8658034801) (lf 8658034801))) (node (node (lf 10847144907794660253702) (lf 131952938975276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1035945575865442438) (lf 105015977410596) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091627) (lf 990899676335603720) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 1062940778773151782) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 8117414162626811232298) (lf 872488965)) (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 860288695038050342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 129749620686856) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 3539313) (lf 120953259130928) (lf 95118293049483)) (node (lf 59927477723173) (lf 138550679928886) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416773) (lf 101162049855544) (lf 16443416773) (lf 16443416773)) (node (lf 8121147495) (lf 7748524300655548481548) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 92369446043676) (lf 9002920942854914785348) (lf 954848892909928580)) (node (lf 11437233557518980268054) (lf 6375735304) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139103322218715) (lf 1062964968028889170) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 7748515297854340235284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 123156577386536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094009373) (lf 122605478903828) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 828753594659684360) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 990895278289027108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 945849387216158762) (lf 2617319431)) (node (lf 57727649128457) (lf 116559910174766) (lf 57727649128457) (lf 57727649128457)) (node (lf 131956429406352) (lf 990896932791222314) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577312605488510992432) (lf 76969035464716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301723143) (lf 3506557) (lf 9003001997752602951730) (lf 5301723143)) (node (lf 61026049810471) (lf 117661971955796) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 909834889686761540) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1098955282677825548) (lf 2039929) (lf 2039929))) (node (node (lf 3825377289) (lf 102265050841116) (lf 9003002008747719229510) (lf 3825377289)) (node (lf 9076653869361651826838) (lf 122609640030216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1099008064269221996) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 8707809040083765051412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269911) (lf 138549740404776) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 1004410478975811604) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 97859890708488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 111057654333476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139273) (lf 3490139) (lf 909828284765110320) (lf 139273)) (node (lf 10994736874783114616842) (lf 123157785346106) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410819158163) (lf 115455096930352) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 7305676342096147333132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225005488064806920) (lf 8043537100045640073232) (lf 9003002001051137835064) (lf 1225005488064806920)) (node (lf 26941189333009) (lf 138554572243056) (lf 26941189333009) (lf 26941189333009)) (node (lf 104576584825608357357961242) (lf 1099000917779185732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 9002758786880050085908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 138548935098396) (lf 1062964968028962898) (lf 12550627467)) (node (lf 136351858475176) (lf 76972189581324) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843361) (lf 1098955282677071880) (lf 1843361) (lf 1843361)) (node (lf 2056383) (lf 828755793682972708) (lf 2056383) (lf 2056383))) (node (node (lf 1315106069458231300) (lf 8264925065921484406828) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 5839118407) (lf 1062954525352886292) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 990893079265738760) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 9002812839971183280166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624270987) (lf 3228003) (lf 990899676335603760) (lf 13624270987)) (node (lf 33538393350187) (lf 138552693194836) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132995510293) (lf 909832140035276850) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 1098955282677366796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 1179664) (lf 8117513251714218213436) (lf 12013723795)) (node (lf 63225878437907) (lf 105015977697340) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 945866978798223434) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8707664924895688933396) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 9297933724652820332584) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 909804096918732812) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 91262015537160) (lf 7315726437) (lf 7315726437)) (node (lf 1056881) (lf 115454224236580) (lf 1056881) (lf 1056881))) (node (node (lf 127005338443943) (lf 8264961094718503436332) (lf 127005338443943) (lf 127005338443943)) (node (lf 7046995977) (lf 108864469516324) (lf 7046995977) (lf 7046995977)) (node (lf 132507057823917) (lf 909835981346619400) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244337) (lf 846770192460939306) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 990885382684278826) (lf 155655)) (node (lf 127005875364007) (lf 117659287601196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486246156383641610) (lf 120959097602084) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1080994218402152620) (lf 990902974870536200) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 3178861) (lf 108858631045168) (lf 1155085)) (node (lf 59926403964965) (lf 131956428636256) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 122607492726834) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 828739304229896204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 8707854098070271393852) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 122604941836296) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 122609103339594) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 8707691946493453205524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 7822203205952626606120) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 990868890211549196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 103358119837704) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 1098976173398310948) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 8117450191423830261802) (lf 2483134469)) (node (lf 31338833174537) (lf 113261375242286) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714439) (lf 1004418176765280294) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 1099008059235991600) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 123157785346106) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 909832140706365500) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 8117477196528920117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 712727) (lf 9297915703657241051164) (lf 9003002007648207601732) (lf 712727)) (node (lf 135802102669491) (lf 122608163454984) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218709) (lf 122610311299164) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 8117459186528457113620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 9150404808059149271080) (lf 221199) (lf 221199)) (node (lf 139100906021037) (lf 105013292957716) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 93461709930504) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 990899676335603748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 9003074050948594499626) (lf 4765048839)) (node (lf 12349415590) (lf 8855392014166615818286) (lf 12349415590) (lf 12349415590)) (node (lf 63228026200147) (lf 1098983323848310826) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 909804095509135372) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 3441023) (lf 846777891995222072) (lf 13892722831)) (node (lf 131403384971431) (lf 138552693194836) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 1004418178778546244) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 891794094777729044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 138548935098396) (lf 945866979402203210) (lf 1269787)) (node (lf 8120639543) (lf 6980100104) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 765688905285599240) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 1062930883168501780) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 9298113868637915480104) (lf 1564823) (lf 1564823)) (node (lf 175930450870320) (lf 909808494965243924) (lf 175930450870320) (lf 175930450870320)) (node (lf 7315742795) (lf 111055640854536) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 1062964968028782628) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5033271307) (lf 3293533) (lf 1098979471933243440) (lf 5033271307)) (node (lf 102815948431499) (lf 1753174) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089988771796639890) (lf 6980100144) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16846315731) (lf 8707628891700623392780) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 94567664025616) (lf 7453367414664683094076) (lf 1204243)) (node (lf 3288702993) (lf 8265105231896812109908) (lf 3288702993) (lf 3288702993)) (node (lf 138003542139083) (lf 945864779774967878) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 801722100888240148) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 94569274638376) (lf 9003074078436385194076) (lf 15944730714125)) (node (lf 67623924949035) (lf 860285394758287372) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 801722100888010760) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 945849385739436068) (lf 1958079) (lf 1958079))) (node (node (lf 56628540153895) (lf 102266124582956) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 122606686879780) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 945859281344233480) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 9002893904764476096550) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7453286339975785627690) (lf 1138821)) (node (lf 1035927981531660455) (lf 136350985551916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416439435) (lf 6980100132) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 990907372917112840) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 990902974870536240) (lf 9887580933094851559428)) (node (lf 33538393350181) (lf 7822257256844736544822) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785941) (lf 882810542673657912) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 7748479264659274694668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 119856431841296) (lf 9003074060844199149628) (lf 10182981046450943836164)) (node (lf 133053122240658) (lf 12818087944) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 1099000918181838922) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 7453331363877431509012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719763613) (lf 9150368779262130241576) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 1062954524816015372) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 115454224138248) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 990893079265738788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 8707755008982864412714) (lf 4630814725)) (node (lf 26940786647049) (lf 138550143057966) (lf 26940786647049) (lf 26940786647049)) (node (lf 16175079631) (lf 860288695306485802) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 7748299120674179547148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774704907278172292) (lf 3506553) (lf 9002893911361545863218) (lf 774704907278172292)) (node (lf 129753983303820) (lf 8043735281518988918842) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248573974) (lf 1004423675799896124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 945832894541742092) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 8043555121041219354652) (lf 8117477228414757322822) (lf 14429642899)) (node (lf 100617327796375) (lf 108864469516296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520916) (lf 1098999268176199772) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664527037) (lf 7748542319452104507412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778255) (lf 9297996775047603634216) (lf 778255) (lf 778255)) (node (lf 138551150198956) (lf 801722103908155412) (lf 138551150198956) (lf 138551150198956)) (node (lf 15503777959) (lf 882798990016725000) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 945864778902454308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 990889780730806320) (lf 11208417415)) (node (lf 32438747504683) (lf 102266795671606) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469814947858) (lf 107764957872176) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7852679219) (lf 1062926485121433612) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 85771570872336) (lf 8117450199120411656248) (lf 13892706439)) (node (lf 1071961176664260774) (lf 138552827412566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 107764958167108) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130805) (lf 81370840072212) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 113260167282716) (lf 9003002010946742485066) (lf 6107389979)) (node (lf 991289) (lf 129757338238984) (lf 991289) (lf 991289)) (node (lf 1585337444088922204) (lf 882782497342062600) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 828753594659684388) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 9150593959243499175976) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 1004418175557320724) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960235) (lf 129749620228104) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 1098999263142838308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033385995) (lf 3408225) (lf 945859281344233520) (lf 5033385995)) (node (lf 837765199746654346) (lf 2031736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995625029) (lf 134148203995184) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 846753699786522636) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 8264916043329066860560) (lf 8707746011679214305340) (lf 5570224147)) (node (lf 7583703081) (lf 8265123247394833252438) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855771) (lf 1004423676470984774) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 891794094777827348) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 7600833269868454576168) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104750433446215706) (lf 846753702135431180) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 891794094777597960) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1098971775351734308) (lf 8658067569) (lf 8658067569))) (node (node (lf 56628003266567) (lf 117659287601196) (lf 56628003266567) (lf 56628003266567)) (node (lf 117661570228358) (lf 6375735332) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429788193594314407980) (lf 1098981670956531720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195179) (lf 990883184466690086) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 8707691958588081111082) (lf 1204363)) (node (lf 1384489) (lf 8855392013067104190508) (lf 1384489) (lf 1384489)) (node (lf 128657491845258) (lf 134153237332004) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584210991) (lf 120953259130888) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605188) (lf 3457393) (lf 115455700910128) (lf 9887652997286160605188)) (node (lf 59927477755949) (lf 123157516910646) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804037) (lf 909832140437930040) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982748884) (lf 9002857861673805905932) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 954848892909928580) (lf 138548129792016) (lf 9002902928456405270596) (lf 954848892909928580)) (node (lf 31339772796967) (lf 105014769303560) (lf 31339772796967) (lf 31339772796967)) (node (lf 105181121531399715726983196) (lf 115455701016658) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 8707709960891962720276) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 113260972589096) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 1099000914021089292) (lf 33539064438813) (lf 33539064438813)) (node (lf 134156258156740) (lf 134148203511816) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260675) (lf 891816085010481188) (lf 3260675) (lf 3260675)))) (node (node (node (lf 107762072780933) (lf 3244363) (lf 8707773023381373927466) (lf 107762072780933)) (node (lf 57727112224777) (lf 7822257252446690033710) (lf 57727112224777) (lf 57727112224777)) (node (lf 16107962574) (lf 891817740988891178) (lf 16107962574) (lf 16107962574)) (node (lf 62129722695729) (lf 9002677717688710758412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301739535) (lf 3391869) (lf 9002920932959310135346) (lf 5301739535)) (node (lf 1433647) (lf 119860592590926) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 891820491177246788) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 8707854071681992327180) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 8855220867485170778140) (lf 8117513257211776352326) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 122609103093768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 129757338239080) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131196) (lf 9002920916466635718676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 123156577386536) (lf 1319055) (lf 1319055)) (node (lf 138551150084252) (lf 1004406080929234964) (lf 138551150084252) (lf 138551150084252)) (node (lf 8121032807) (lf 93465468026888) (lf 8121032807) (lf 8121032807)) (node (lf 3522833) (lf 1098987168514752548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1140924423) (lf 3539287) (lf 846777889042399280) (lf 1140924423)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092925651) (lf 111063492804656) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 6789167508031340363788) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175837705) (lf 92368640737296) (lf 8117513249515194957880) (lf 26939175837705)) (node (lf 3288719405) (lf 136354475212896) (lf 3288719405) (lf 3288719405)) (node (lf 1794139) (lf 1062957271447494724) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 7748380189865518874644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 123155772080156) (lf 990907373722501202) (lf 14698127515)) (node (lf 136351858475176) (lf 860268902083624972) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843421) (lf 990868890009567240) (lf 1843421) (lf 1843421)) (node (lf 2056439) (lf 91266444738596) (lf 2056439) (lf 2056439))) (node (node (lf 1315075283132653572) (lf 95669054717996) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125358554259588) (lf 105013293416468) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 846777889042399240) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 7453250308979743342630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 1098981670956531760) (lf 11476770955)) (node (lf 1053944579064422538) (lf 119860995244116) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 46734814781461) (lf 1004410480989077554) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 990868890009862156) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 7822203192758487072784) (lf 8707755018878469062716) (lf 10403094675)) (node (lf 1466419) (lf 9298240000213807661152) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1062958370959122502) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 81370840170516) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020038606860) (lf 8264916056523206393896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399583387) (lf 891817738975625228) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 81370839941128) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 107756703318052) (lf 8658034785) (lf 8658034785))) (node (node (lf 10847144912192706764806) (lf 138550008840236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047012421) (lf 107764957872164) (lf 7047012421) (lf 7047012421)) (node (lf 132507057873069) (lf 107759119400968) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359023) (lf 9003074048749571244070) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 846770195413827626) (lf 1409359877)) (node (lf 57727112241189) (lf 9150666019036560490540) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339913230) (lf 1004403883113906214) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 134148204068872) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 3178869) (lf 1062970465587003440) (lf 86321394720901)) (node (lf 59926403915789) (lf 8855446061760190873654) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295802005) (lf 122607895380024) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 8117459182130410602508) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747780) (lf 7822176177757792567324) (lf 8117513256112264724548) (lf 116558702747780)) (node (lf 11437512781245968695318) (lf 14965669896) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890977949) (lf 1062972121699680338) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 8117450179329202356244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939724) (lf 131952670539816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107757) (lf 1004393986301149204) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 846767993437601800) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 103361072824356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 990885383489945642) (lf 4764803079)) (node (lf 57728185999369) (lf 123156980039726) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429406352) (lf 990885382885965866) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242032) (lf 828739301008506892) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301985295) (lf 3539325) (lf 1062947375842918450) (lf 5301985295)) (node (lf 11142328842871013457934) (lf 119860995244116) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 118211661586583) (lf 909834883244310596) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 9003074034455920082956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153933104447496) (lf 1277980) (lf 1062958370959196230) (lf 153933104447496)) (node (lf 9076653868811560468630) (lf 120959097602056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1099008066416705644) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 9002956945263654748180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269903) (lf 7822347321140702724136) (lf 1269903) (lf 1269903)) (node (lf 4094107697) (lf 891817739512496148) (lf 4094107697) (lf 4094107697)) (node (lf 7584161833) (lf 101158828245000) (lf 7584161833) (lf 7584161833)) (node (lf 3326229) (lf 1062960569982205988) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751602697) (lf 3539291) (lf 945857082320945200) (lf 2751602697)) (node (lf 10994736881380184383498) (lf 131953878499386) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133605361377491) (lf 120959097602096) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 7453250294686092181516) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225005488064790536) (lf 8264898028930557345808) (lf 1062950674377801784) (lf 1225005488064790536)) (node (lf 3288719377) (lf 138555109113976) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825608357357895706) (lf 909835989198389318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 765693303735009300) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 8855392004271011168284) (lf 1098993765584797778) (lf 14698111115)) (node (lf 16644513960) (lf 860280996711710732) (lf 16644513960) (lf 16644513960)) (node (lf 843877) (lf 81366276538376) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 846770192460890148) (lf 2023663) (lf 2023663))) (node (node (lf 1315106069726666756) (lf 8855220876281263800364) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6912925767) (lf 1062930883168428052) (lf 6912925767) (lf 6912925767)) (node (lf 15772246187) (lf 101162049536008) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 828753597881057318) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476885643) (lf 3260771) (lf 107759119401008) (lf 11476885643)) (node (lf 26941055131661) (lf 131955757547606) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 990896933328093234) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 9002812825677532119052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 116557896908816) (lf 945859282820808764) (lf 14161207443)) (node (lf 1378133375436873746) (lf 107764958093380) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 53332555817045) (lf 1004418179181199434) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 9002812830075578630164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 95668786282536) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 945860934504169484) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 93461307228168) (lf 7852597349) (lf 7852597349)) (node (lf 1056865) (lf 120952453464100) (lf 1056865) (lf 1056865))) (node (node (lf 100616656707719) (lf 9150404810258172526636) (lf 100616656707719) (lf 100616656707719)) (node (lf 180326886850628) (lf 122608834625572) (lf 180326886850628) (lf 180326886850628)) (node (lf 139104396091565) (lf 990900775847247880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 882798990016774186) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p39678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b62a5842c89e7151c279433987760ce219ec3bb06790cfe1dd833e871b0ee41c6438787720e1a1c2c3b9070913062a484c0866f0eec19b433b87760cea27dc54709f513de2a384f689eb151c27a44f98a8e13e28f0c3bb23c120ee01a883aa48703ac1819243021d4ade43887c3915a1f0a95ac0fb02394ace285928ca56315d4347485590ee2152405c8ad10154abe02581cca55b188c32452ab82aa066276ec82b11453b5676a8edca553126c08c52a78f7a228a952c5ad0db90f662c983d8a54717d42fd857885971dac16581cca543014c2d783f4a53f033406480188aa314f43bf85509fcb3bd4838816d1ced3b5e37685250e713b5676a8ed709023f9276ac47908ea3b5294ec39d0a1a4a3294dc3bd018a471293dc393029205d27d3c479223d1f3e41187ce9f4b1bbc1c34ec5a4f63e9476284731f4d155629e8554a533187c30e8578a52f21c4455c8ad11554a5605181a0a5274a4c94a817102e6350294acd7502da355a949cd6b1a9a05bc6f451279e8a449c23b915aa51f1d3c3ab87349fdb19ac9474fe78f0617fc39b4edd9dba3fb423b8fe6a523420c77d847721354a3e0828466a51b14f43bf855124320f1a945c5df0af10e261dc83888feb20543fa49a786960d144d3528981f611a2943c5490a8a133a942c5470a92118a941c5ad0b521daa940c297054238f293fc0fb08cd49f63778388a4f749ec765846f1d9949ee23e84771f8548464ad83931555224e3c192108fef224c3fb5279816a0b021c5c3b9071549de1dc86ef071549d60aa819ea4e7177c0418274a4e314ac22042d3877a0b4a937d26f1cce39641408e949ccf45b413e8e66a4df3954737828b1cf549b60328258a4d70b3c934c62b0c4e15e2933c06504bd29561a2834f14a949961dc865d0cc20e32931c02924bd4986038825ea4bf161c1e6482b90d620aa3dec86b0f7921262c68849108a224445887e1113e07741a88678a4bb1b641af525b8e62496624c8690a4af05bc8ec9207105a1efe40a87bea4ab383c70d84751be9494e929847f08e63852929ce0f08f2386a928c5730aea1bea927c56f0ae21bea8cbc5af232d493630b82e3016a0afa925c7730789154e29e877b0aa51cfe051809d0e7e012c00c52038b0a008490152498b0a1c242f852478b12172403291ed04ba49168d987daa4871ffc3dc5241a44a1e043b5523f8a9615241fa523d85aa01f40688414a47701c412e523984c6099420b47ff91621ffa91bca0b0bce2b62896d2370b1a162489652379f5616147d652358af219fc3015233820a11aa918c04d01a20fd2917c323232d48b603c8412a4571524306801902a20732914c817244f230c3fb47cb91721f2a912c6eb01631ba42bc40ad815a003c058522380f21052910c6ed0a4a1cea90fc079082d4876378845b09ed486e29283ab0e79486640f887590ee21d290bc0312372006290ac6e7029e0db2909c3b90dee484630e876aa41f151c1dc86f90ed5483601a83d4a4171a1c39c52098cd6041418741a38cb615e43558692834306840d981a2a3e315ac8f885f0a40f1204075810ea40b160c0ee5203853a077a900c6ef0ed547fe3c18734a3fb22243ef51fb846e076a8fcc7070be147de3998608a3eb08c413d81daa3e715b41f851f1910e22c443d51ef8e0e11fc33d51ed804e0a7c0ef51eb8b8e17b28f4c5c9051a17b28f3c0a702f206140e651e586ee0732444c8a71111478e384867a8f331e64450867aa3c31ae409a833a906b20d44588824a3bf18c421d51dd906a22c43ed51db801e0f528ecc58b005a12041e651d78cd21be418851d588f203b408751d38b1a077a8e8c10f239f1f843ddc8910f75473641a88b10f49472e093869f02861b2c8e4c7c510ee22ba8e3c4a10231471631182d2a387049435083210d96202446188a8823f1bb427b4119823e004408c45f38652013c10945ef8be615842f751c1a37204528dfc5c70be146f62ef8083082946ee37b8386a37303dc07a81cc85a30ef416851758a9618b4216473f82f2061404e81cd01ea45d239ec73d0e9a1cfa8bac0a9003205e40c29174a35318340e6483190d620c23f6d1a90fd946de3a586411182224e4618892905f22c441a47918f2220ba8dac5a103e946ce45887eca363172412e48858f3221223c9c793110922ce24f83d29003171c20347e98fd222cc40051af8f3a1fca8d6c5f1235720d48d4c8b1110d20ee2ca84a707ad0b361de82cc8f3b1e7441d47ef8fd222cc3f747e791621f9a8d3c8030fe3229c3f851a581f6122408e51a390e61ece44c87b2a343073c04f819a8c1b04bc09980188c1318342b78608a33f04c40968018a33b151c06380c30032117427b84f50bb610528cdc6ed02ae13da8ccc0b505be03728cbc053042546560d386e306de1c4c40788c311691a5e07c830e8d231a5c2b88690a327464472a829f20154646149829104f6399a8c7ce3d1f060a347ad518d9faa3e1414c8e50a3170a7c1498e7ca31303e48c3c661061d46160da81bd033d460e0a98157082d46060db81bf033d45fe1918358a2fb15d41848214a2f71d543a68155071145e63aa875322ef012c8bac04f039945ce01983d8a2e300c408e516fa2de45c400e80211c4545c68b78d5f004e35028b7c01f004a00ac6a1516d85420a5c1458e54a2d70a2c14b829d1eb5) (ReplayFast.packedGroup 6 0x54c13a53bf824a049c54952b78eee4ada9dec00d002602ba9ddc3b902aa07329dcc15507154d5e8be9356a76f0a145f653b59eea39bc1428ffca7670dbc1e393b1902220629d7c077275b1754139535587524d529d5c15524f94ea629581d124e94e9e926877d244e205c1e453a58dce1fe29d1d1a301b548e631692cb01a20b4c91c81fb03fa4e861f9842ca73f3bd40c88e76a62f4c5c06e5389a712056c185539d8b221a3a9cdc03d03ed4e661528608a72f10ec9bfc62d26fd4e561529393a59610ea9c8c1c5067d4e3e02e8142a71348249c4830ca71b177413a538b834a0dba9c4c66909ed0cde096833684db0b34136919e860f0c1c94f538782a204440cd538581f20c2a9c1c46b095118f641f884f0c7a107a8cac24f23294afe3b892bea7034a7c16946438c1e190a9bfc0d105a51fe6127924d0ff20dba991c0150229210699188408ff320443fc537d807a168492b537b84c60b429bcc1f9059e0b343af93788f3b1e742045379838a0cf20a6c14d06d94b2e06892caa6ef1eb441653758eba1cea9b9c03307b14dc68dc811aa68b0ee49a2536f8f86206c1e4536d82ae07329b5c1570a3e067a9b4c0f902354d9e2b785770d254d964298870a6c71bac13a5361878e05dc9afc7cd103d4d7605b80daa6b7148c26a5359840a0c1c00c522b813e48aa3dbc1490f6d4cce0a8815300311ede1cd93328c7b1d2425740df8b7e017c31e87b701bd4d5e197830ea58b16fc02f92c4a6ab055493b535382a204440ce53518e9e1d5c39d534f8be24d363d6888ea6971e14377873aa69303ec244811aa68f1ac43b5441d8c3610729a2c6f307124d0e332876aa683186c15f479d8f3a1f5299fc6ed0a3a1cea99ec78f26771f6c0ef520782920e4c0bb46a5a40e0e6c352533984c21d343a8838b037e4c0299bc75907154cd60a493338dc60dba998c5d504e14cbe2ca83d6a65b1dfc2aa532b8e264ca64508818a64f07e419e81c523894c9643f932390a612ba990c05d01b9190e05981a70c854c7e02e92b78aaa4adc0a1531d80660f4a98dc2cd05a6189c13a486f8f861ec23e5c1770f9621bc2a853198fca20b298bd1a30aa94c5617580b5049e036c9269313a44e1eba988c3c525aa050a987d19f06794c3605f841ea6171be427d53098bfa15e2983c0a1013600628cec6a7025612ba352c6e30292143c3b8853d10da21bc40787cb11420dbc1b6817502ee1c4c388919d00ca172432780eb0bda221c8d987ff0fb2097418186a50c3221f2982c03101514bfe30b82e125fd4c0e062930184c20b4297fd2e7117f227431f47cf8f9e22fa97ec14f0dce0dba97dc277055d4be62c983d0a5ef055c27c52f58b5e0fca979c14b0a121b8426f52f18b120a7c8f692efa3fa17c2968d2d10c7d46563718713232a22d491382bea5db058437c84f88e8704340ba464386de0934168463d8c861d0c31e52eba5c24ba640f88750aa94b9e3be83c6a5cb1ed440f52e3818a0b42970c77f078d4b7e0b78ef6a5bb031496652db912e1902969c77f25a54b6603c80aea5af1bb427c489d90422272968d2d10aa94b563e2881ea5a70d2c1e252d190ea226a967c7b701b94b3631182d0a59718b416852c98c360b02963cdc31ba212046b252c581ba1edc32052c3910a20a2960c6e109b94afe2a78713114221ba95ec22b1f014a064508712a4d7207c43a8550a4af1e6c3ea5247836222023dbc7b7113948ee448856aa46b02dc06e520b9eee162c7c252078ee247e6287854ea3eb11d477651ef9abe11e46cb51e78c460b3a8e9c1050cd60c428e1c8bb0f86050a8cec7110b0a1c4a39fc0310e7d399e060919c85970ef416549a78062479a466c5912469232e1de926a91930a5473348c78b0a47ba462c58d23c5230e2c291f891730d248e148938dd6224a45bc29d250122c61a789a6915b0a7c92348a7805a495a44cc5cd247521de01591d290d700b4903485d8f02482a411c58323e9137e29f84de883b150c20e47d190461f42410c8231041204e4118812901b208c40647c790461f1a3dbc8230f6d06c643b81b08f9b21dc3e6484390ee210a419c87710b91ed643b87b4902b21dc41947c590ee1f12005c81500151f9640a87e48f5b20543d64807902a201a3cdc86b0f35219e43588668f5721ac3d5484b90d6212a3cfc8990f3d225e44c889690a722b442948a1917222da42cc8b910b1204645c881090fb230c43e47a191861e82427c8c3109d20fe461883e901f230c407480991862022448c89111412196448886490c7229c4314837914e20da3fec8a70ff91e9e45387a68fb322c43ec478f91621e3a422c8b110891d2e464874a918323343a54883918a1d2a440c8cb0e9521fe463874a90fb23043a5456b90fe15aa43dc87d0ad51f6643d856a8faf220c2b547d5910215aa0d8c7d703611f4e3ea81b08fa31f640d847a38fa606c23d0c7d1036101263d080488f3f1e8c024400b8f3e002a3cdc79b00151e5e3cb800a8f2b1e54005478f8f1e002a26ec53f09b912b62a084ac895f1504257441f8a86107a2a7c53d0a9d3e961dc8fa4823f151c08f527d877249f2917c5af245d4aee3bf83c8a4c3173493052338cd648ca8f6c58923d948762a3921ca38b0ef48e252b980660f528ddc3b92375466e292919a916700d445942cf877a0b3a16ac3bd05a9)) (q (ReplayFast.packedGroup 6 0x475433c867b0d3e049c370850902961db436591cb115e00f441981b10f1e01ac26f51e388f219348f154bb87720eec9c2425783da095c3ec54b78432086c62554b587720ef46784b0987720eec9c28b08962f1b0c33c4b09a96a2c5c1fe8b08962f52d401781c7043e48143f1882b23b20ee41dd8b1728562e4a58bd4b7162e0ee41dd83bd00ee09dc2bb830c962f0ff458b54b7805e071c10f9205287e0ee41dd94b7297350ac69054b7838e16841dc83bb01da11dc186864b0cc21f6c42287d908a217242e684d71a7a517468654b5a87e330c5b881c70b42087c17b83b907760ef41859385061a2d1407380171772192c2bb802b08f209dc9028c330fb621143ec84510b92173426b8cd528ba32f2a59cc3329630ae462754af87720ef42ea8cf0a95b0a7c0ed54ab8b92230aa54c4d90811529e0ec91fda3fa17b2a52c0950a1246faa51c293050e30b2581cb03004600745b84b03965200a458154a1911a1eac66f549f85c617b2a4ec65f08cd526e38391bea9331c34a2d549787720ef4a445495832202baa49c5570339524635e8678a91f0774a46c7e3291720ac1e65489856a0aac2ea8276a90f121c233548591ce0b7c4e9548387762952a2fc6bd14a930662b9860a965f0ee41dd83bd04e2517c13741c7838e2cbc60c548185be2592a3fc5730c0551f63c985c28d1b164434685770c0547268e48140a8f7174c91154799052193c4488678a8ef0d144c8547587760d52a39c6c314dd51c62bb868ea8cb197c07d849508cd50160068015023534ce1dd940499eb0c34185857519d7005410a4b4587720eec66d942b18e52cbe5978ccf19d62d12678c07704ed33aea3183f919e1337e03280909887155c2204b2f98862cbc5944c5387ee314a597d46307ee2cba621d46307f60ff465b4c3787720ef45fec5df010609da5a5d469089d22e60109204838f3064a3181c70af616542c983bd077615b41078217042a0ee42b7801304ee15c400a8313169600341e988b907f62ff467c8cf5186e125ca328021050e33ac20b870728b6337a45ccc0d1a7234cc6218c83090a127c1438d1511722f5a5a5cb5116962cbc5a28b0f162e2c842e4859f050e193c3ec8b3f8fb6076259cc00d07a9071e60c81c707760ef490692b907aa0f44006801b08da121424b820d168a2c245818b0f16722cfc10b920501da05bc8e84ce580220f5a5c5c78f0fb60772489c8f505c2244a599c5730829071e0e38c1928c60ee43b381c907760ef490692b907aa0f44006800f0022006c242849728ca083410a82170ae615d413b841706262e2c2168b3328e606e40e0819b19d63394a3884d912a951ce1ee83fb156e345426c8d22838f0f4460c9463038e07240dc8763090a130495c805d01ca2432a38cb77177e05bc675546f81da1934227546d86da4982a35c543017e06c28efc41b01aa477aa34c84b0fc52cce5e28cdf18722ccc6008c7d050a019401f80eb28ce4fe25c5cb8b16ae2ddc5b38b7b16062d6c5af80eb007e01c490294678f361f8aa32c75d0382121424b84f6a8c70eec1de94618b5e014c10a545f8ae6004c10a545d8ba6487aa2dc58903be47f48df5459802602a2a2bc035094a0f4aa2ac2ad015d514e03387e30f560252a28c4212379513e270921ea89b01c42e68408a897019c04a54498b2a0f42a23c6370bd551162ab84cca887059437e83b28947165425154418fc2224433a44a3894645ca45cc64f0056077c3ed87ff01d60c0c3f0889108f219ec33c876d117150fe1dc83bb020a19ac189543d8ba6180aa1dc55709a950e644485eaa86f0ee41de9418a86b0ee41de9330a86706441d6543185be28b2a17c57d285b18dc2f6542b8cc20c32530c39314c150a69a68094a84f019404a54258aae14e2a11c0170235508637e86948f4f1e9c3ef540ba8160772a0fc3bb283b1b641ac541b8cbe1cb434a493d927a0e544a34c19848a3062a0cc07704dd505e2b285c2a82b12c493f54138cb203cc227541181f6046aa07c7550ec61b72a06c1df281719e460ec8910fc130661dd8c1d13220ef460c5405a80a0d5a60ccc191441502639783ae983b0eec1aa83451839501e32f9288a80b1d541dd876306aa1b7260cc2db1831500e371887ca8034c640ed53ff8aea0fc4230c46109814ff63c38648a68719a49a153fb8dc61c4a9bdc55708714a7e00c929f26f54fe601581d6a7ef165495c53f58d061a2c93453f385a20b4c13281fd0af11b1634f86c4a7e31754301441d817e10729f7c74f0ebe19229f6c69f024e12ba9f5c1610df213da9f4c0c101860062972d2e507914f9e35b833ea2f31d448bc82d286431a9c0958320895b049c34f84aca7cb1f943eb5087a10e0fe483f53e3a14638741178fd0a7c3143c4e353df84663e029eed3dd27be3e441179062a7bf08f411b8f72a7bb36fc6ef82311b0920362aa93d9101a21e29e7c4870981485e03b921695432bdc9e78aa0a56f0d2495b53db901e4cd29ecc349024a1a8419053d7a7ae0a7c14c8f80a7af39e41498e4ca7ab4f5473682931c7d4f5614f82991ee53a2674482911f254f4e7e890a305223aea91bd23715a94f462dd89cca79f16ec45c53cd8a02143c49753cb8dc6185443e53c9826a130295bc125256d03fe08180ff03994f1e22a84d2a78b0a647e653c3885a10da9e0c19f24ea) (q (ReplayFast.packedGroup 6 0x323465385a100e2226493091bf0fae0af41b28367080e1dcc329813b28d622025adc02f0b1e31c45da8a4f0fb652bc618825708ee11f42408ca919562d6c65a4c078b221a5212bc1c707720eec1de8a5314b628a417d8256980b11dc23e8ca9289e32aa527c1c703ba0864626406d80d21f540dc81c100da2dc45b38b57033200bc2c7876903be1f6c3f187bd149d07b60e383b9077a07b2527c0eb038e293c18b8b6b180a301c1c981c707720ef451181eb0f1e018ca4b41ed83da07ac3eb878f0b8a018c13b4c07877621aca0e8b92980b0ee45c7c9e7072624aa3b4c27905060a745af9435171d01b603487d50ed201b45dc4c0184f20a0ca1b8c3280db1f5463981c707720ef40368c3306c652c4511406d81d600aca5794b519aa17142b785770b122fc43ed87e50ffe300437e806c9803071c1de869519b6193c38487d7060607b4517406d80562bfc2c4829d17e21f6c3ef91b30ffe22240368c33296a171462785eb063318dc667406d81d6071c1b185c904b6097c18282ff0bd60af415d806d0ca6195c3be8319248d2fd62c885d30c152fc60e381dd03be086413c8283286e30b25f4c2b9174d2e662c7802f286e2d1613c8b21a91a077a3b4ca650ed2295a580c5c90be1295e64183fd1641288613c85c50ade517c34a4769838e0eec3b48a2108ee120423e8a57062e294252bcb990b1e00bc5a28b01053a077c3ef888914ad2e66a578c47187630f45adc59128352c0669e8ca11a36311432f86d9160252d252bc5c714ad2d165a28c37296a343464b856f0aee1b643494b45988e30ec6178c3d1872197ca2786d9160315bc3494a578be21bf452b8c47185e2bee36c869094af17c437e94b50ade15dc34a8c6d285a34e2510c58f005e2e84a1b94af296a09e45ee85c50ade15dc0ef87df111249242f8942117c51da61b183b914b101a63ea83bb17e22fdc5ad8a2117e601a452b8b990ed21204a0e8c168ed32fd45fb81c707720ef43b48be906c62bea3b4cbf501d61da252bc3b900d22fd43ea8bf117ee2d6c5108bf314ae2fa41b181c7077a2beea5d8a2294af00c4a1b94af296a09e42e2856f0aee295c3aa864f0cb2305c602849501f64a2434a92210239295e609858717ea2c040e3875d0eaa0eec1de866f0e121cdc51791f103da295a522c89111151da6a1b82790ed122363bc83c88ed352bca5a8c130b8a161c52240698faa2fc45fb8a2117e601a46028b5b168a0ee43b48afb075e0eb40c8819723362e64603888d18261cbca2e84a918024e1626c8a76911b00b45a2875d0eaa178c2c38735079a20ac4464afba70a2d6a403d2a90e6901a65ad875d07721d540348b990062064407d83ad076204741548495091e1cd2034cb5b168a03ac57d88a3111a305c3278069100d223644683b9270a50dc1d78be90dfa1cbc60985870b9217c41408beca8bf1bf42f85385838e0a8c5f48bed05720ef45124afb805a2d6c1dc87bd10562bec60b945f075e0aa49c2545f8e5e4e1692f8c1295f70ee4435806902ca0eb2403c58b005a0ee433d86fd0766059408787bb10520f32034c64f0b1600b41c78b5b15f6071c13c82a90546304c5f48bed0b920ae49c288c700d220b41e6406981d6071c3df87f5100e0104087825b060605240928068a70b00b4a4588a280d31e843e48176808301a4020800a968b4e14602846d07722d14603819707621cc460b8481173203ec8b8538588ea2c06a0f8c1694432d6c1dc8b0114424e14a2f8c0508ee2e640c883b0a8bf4e1451083b9168a0ec40cb8c06944328849c2cbf5077e2fb2510cbf1270a30140e3831707720eec1de8b45180e065c1d682a3144252ec5f44b4588fa2e640188b44a70b11d42378c170e62301a527c3b90776293c1c9893a968b06448d24b0197e2071c18b8b5b1602161c2c58c13168a305a8ecc4d908a12d16a578be907722d141b18bf5181b1cbc15483ae968b0ee41dd8a4e96032fc40e383170776294c5f88b011732128460b8b45091230125a2c64f038e0c5c1dd80f306061ffc44f945f0cf12c0609e8b0e955f07cc2b383028fab2c045a287d516b5291601683cd105a209c3df8889021e0e842f84a3587720ef41ca8a348fab50fc5fb83b907760ef41859385061a005c5cc864b0aee198413b8c1717d252e452287d5075d291660b8c0517ee2e6423b875d07721da43aa83bd0faa0eb40cb919b180e12a439a945d180213645578a45049e28523eac2a9182617248ec81c70faa168460651d990564762a5cc3b90aee0ef413b8be9180a2fdc5cc8477038e2fd4a5c94bb85722fb2a5cc3b9077a28a451184a9072a0e4c517852d126152de3f381f4968b2c045a2858b17ed2d1658083b9077650ac60b4b0185ee2c042c7858d1689523e10c8b62961300bc58481dca907004c0554d158022005c0544b09a96e071a580d4c1005e52eca1f81c71602086c5848bcb298a2f8c23a864d03ba1f844488d149613071c580821b298200bca1f83b9077607743f088911612520c23b94b8a907071c017821b291d2c262408b090c96345633c86bd29052c261dc83bb06192c06a6094bb1612530c5eb802f287e53145808d151a7252f40ee54c587720eeca1554c3838e086410b83bb06aa312aa60cb09199d52fe10c8c4ea97b193423c80ed038e1f6c3f187e1108a1ef4448844f08a2) (ReplayFast.packedGroup 6 0xbc23681eb196a0946a468bf083d7071c1dc83bd03d62ed45cc8ba106c62fa451141eb8c9e163c01781c7077603ac0f58a4f0fb61f843ff8891060619e418b86bd06b232320f5c0eb0c9e163c01781eb17e107b62c7802f16ce2d5c5b68769172603ac0ef864f03d71f6c3f187e10ffe1ef4448830510d60e6c33d41e582ee01b403481e50b1e00bc236948d0b1e2c220f2c06902ee163c017806d08da1f541288b6716ae03ac0f58b9303ca473c0f641eb8c9e03ac2c7802f168a071ca4781ea84a301a40bb806d08da1f5412882ff14ae0aa412a81e7038e0ef43298c4718da09ec15c89d28ca703ac15481c70c9e07ac1b3c2190637087c63242ff83ce163c0178ba1291a28c40ef425b91521b2a128c46d0b1e00bc1288b2103ce30bc622425183ce163c017948d2946077a0f6c3b90776077c0ee8279042e0ebc343835683cb11b41dc83bb021e059417f417780da11b403487d5038e0ee41dd8c7316e22ee401580eb03ca0c5c64781ed03ce30cc128825b19aa0a1c0ef87e30f7a043c0b2817719b60bfe1d8868706b105de01587d518e603ac5b881e718660a1c0ef87e30f7a043c3f088910fb61ffc1c781c70c9e19ec463817684b703ac0e382a904aa336c32794bf03d509561dc940884a30ee42c6858919b6303466a41ed98e6071c5dc81e5062e323c075802b194607b45f885610ac6162466a94af18660a0c1b193f9060a078c40187f104b507b66518c73177203ac015846d07761f8c3f087bd1122043c0b88cc90932336c1ac858d0c9e52420f2c1c7297e03ac01582bd19b6079465181ed1802075a0f6c0eb08da1f6c3f187ff0f7a0c0c087865902e2330c2468cc883cb00ac07581c704a207ca036c0690faa071c03681e518e62dc45dc81e7005603ac61981ed04aa52c40f942fb802e02aa15ec58d0c9e077418182578ffe1f6a12ad4bf038d07ce12a87db03ba158c2af83030fd207ca12ac7e70ffe2aba0f6c06903da2dc40f38c330faa31cc0158aff038e0ee41dd83bd062e0c6c647825504ae336c36c8a230d220d5c537836705f61cbc10b877919aa1b1c2c485c91152077443e87db0b461f6212bc1c703ce30cc23c847f198633240cb825704f20aa443b8cd5189e1f6c2e4821923661f9c44c825d197a0014a2784e103ea15dc23185a5096232da12bc3b9075909560e38b7104a3079ca5941ed96e207b41de8a2883db079c61994b1038d07ae015858d04ae07720f2c06d00d21f540e3802f0b1e07945b38b5701d607ac5af81ed16d60c5c10d81dd0fb61f9c3ff83030ace192c32c81f716fe00e40238b7707720ef425883f308ce15cc00b827683db07b423e8481170a2e4c3988afa83db1f545b381eb16be03ac2c7802f038e0ee41dd83bd14a6296c51482fb03c607743ed87e503d907ae0758251038e0ee41dd83bd14a6296c0f58a2884a303ac2c7802f08ee11f42408b7f170a2e4c32f825116d6094e36c925a84a3071c18b821b03ba1f6c3f387ff105e0c0c17f85690ace07cc0fb82550072011c5bb84b107de118c20d84d709c2102c5bd41e583ca09445d6847d090231fc3298c8a84a307941288253057a11f45eb42bd83ca094412982bd1a4612043298d38857b071c5e8865317c60af410c8ba6857b11d45e5858f005e071c0ee89fb0fb615942cc85a5105e2efc25883ed07e6106c00a846509ae13845e280710815094e0e3821f0b42094c15e8bd113f6194c5f149fb8b1e00bc327847503ba2f2c3ed87d90b8a1734a278bc4857b071c2d0821f0b1e00bc23d8be3283e2ecc18b81dd0fb61f9c5f481f284a7071c10f858f005e0eec23e848103ba1f6c3f38253032e34bca0e81c70b42326418b82bd03e5094e0e3821f0b1e00bc0ee87df11121f6c3f391b30fca0ee41d681c70b4209e415482531a7a31b42e482b90fae096c17d81f284a70ee432983b11a52317c37e85c9288d09460f38ba108fa120461e8653188d07960f281e704a2094a12bc3b90fc61f843de8891021e510c33d4253877a28a44f682d7185909462c7802f1689079e151943683cb07940e383bd18920ae451441e59402079412b858f005e079c57e417786060c1418b836502ee4d7c92541e784f631b20f2c0eb0b1e00bc0e383b9077a193ca46887703ba09e44fd81e503ce078c51b825104a6495a500c58f005e304c5008a3184f62e9a500c9fb038e0ee41de8a0113b60be40f5c25503d5095e2c7802f0772095c51883cd105a1f946028279050e0ebc3978bdc946301c40e383bd16b62fd40758c1713f628a40f5c58f005e078c0f58b8a93f70ee41dd83bd151e28c412789fa97eb0ee46068c8884af095c2c7802f18fa2fd4684828715f92fd61dc8c0c84af2d6c5fa8c890b1e00bc12b81df185f09ec6344c178b1e00bc609c27915f92fd639782a917e904ee079813a980b163c01781de96b70a1c5104afd83be095e12b87da9443163c0178b208ca70ee40cb873107610af615c8c5e82771964228406d80d21f540368ca316da00bc2c78a4f0fc620ac5ad8cb324be2d6c659802f0b1e2ed452787df111211dc2408ca9196a197c09d8c31286e2884a5a413b976a2d6c659802f0b1e31c452787df11120a1c2e485f10dfa17241438481196a11dc654865f005e163c52787df11121f6c41791b30fca2bf40e386950d2215bc36c8c051962)))) (q (q (ReplayFast.packedGroup 6 0x1e4441787ab111201bc2b485670ca2111432a855716b6383420b841509ce1084211841b1c060f940028045008607ac0b281670a7206c437e863483d7023406a8b45088101be8f687df11121f8c3d587db108a20bc14f80ed0aae2d6c706841709ae28c42294057801a003c008801b0b6611cc23c85e501da15bc2bd856d00ae3afc7288eb9046e07ac0ed87db108a0fec75183f107e6106c25582f500de114c26b85570a5e14c4223c3ab056901be23c857b08e63ae411b81db0fb61f743c983fb1d4620bc5ca85690ace194422386551152155c755840b00d601bc09c84d503621af431985c285eb110c23c857b08e6394411b856f03d6076c3ed83fb1d4615b41f8882f05ea15a422386591cfe106c2b788a91d56102c0388e6904ea0dfc1be84fb13e10bd675c823703d6076c3ed83fb1d460fcc25587df11122114076845309ae105c75585c70fb2155c29786fd0b6a17aa0f5c0ed04f20a1c14e8e691d2e09d41b0837103d639fa02bc00d001e004400d85b308e611e42f280571faa3f3c8c6857b05ea17b47e0488f847a3e122f6c8a907f63eda17ac5c705ea1e943d6882f111e20042f6841b0c621ff62ab843685eb019c584809501aa05949bd85570a72106c37e87ea80af00340078011003616cc23984790bca15bc2bd82f500ae455420a83fb0842450a0f5c65903d60c1202bc47900ae0a44853405780ce08dc076801b03b61f6c3f1878f0f56043402b808c85eb00340078011003616cc23984790bca08dc2bd829f03b61f6c3f187df105e21143d587fd11120bd25adc5c710022d9c58446358bd618ce31a863311010bd623c84730ade15ec2b682f507f615bc20a841716d6151c2bd88a9084a108c67c908b227a18dc2ab84e7168a110407281cf099a2e142558b5a96d7035c454908a85eb0bd48a790a101ae2c2217ac3fb05ea035406b937b2126106c40042f58aae2c24849913507e20fcc21384ab096e18dc5848d0d2126343c17a82b716b605940468065207209dc13983a505692d6e29c85310dfa2eb42b485ea8bcb006c8b291691fa63af470f829f23da1f8c3d590a501ae17948a98b0980ce02422f2c5571a7234ec2b7800f082e10542738423027a13545c290e10db61daa2d9c56f0b663d1c7a48ecf1c6611c414f91ed1e821f6c3f1882f0f5617947998417082a139c26b8e3308e23d0441785e51e6621143268bd717b6155c2118b09168b13545c287870ed52c265eb8bdb0aae110421180d5099a2e142558b7a8bcb019c4008b8b012116ce2d98d791abe35ec6a0829f0c9a11c46ba91ed0fb61f843ef87dd105e22444448793168a2c243188557086e106c40085e51ae12c262bd8b08968b08c46b245e58af622a46b7859f0fb217942dd8674961317bc2f68671282d16ce2b8856f0af615b42d98b5b16da2d142b7857b0ada2c2476488a916ed2c2611b829f03b61f7c3ee88890f262c242388f310aae0fec79283f107e610a425c8b6b0c6e3bc25d6c4d70dda2dee229876b00122dea5c9c52f02ae14e25b5cf3108862e4c5b585eb0dfa2e8629785391733055c27d4b939e622e4c2f58b6b8aca2dac2e14b93978a2f2437e87090a5e14e478784e9031e07325c5c41b01aa4dea584c417082a08dc14f81db0fb60fec26b884508e21934584845309560fcca228f26961308dc14f81db07f6151c3f187ab08e200242108f27177e139c211855716122dec3b58b8589aa2dfe35684cc96f702340b285390f0213525b6cf35082a0fec2108f2a96b7019c5b68f4b1da219345af87db0fc61ffc3d58b7b0aca17347728b5b1dfa03cc182836104ea09e477c80d701212d6e7a58ed116be1f743c987e111221f6c3f384711e8608dc3268b5b146e0c541874b5b9e9608dc5f08bdd1db62dfc5ad83fb0b863cac31883f107e612e421485570a5e110429c81cf26d92d6e5ad8eda96ff3d2c37e867516b71b0c5ad4b7b96be1f6c417864d00ce1f642cf8f2b07e2106c2034b6d96da3b4c2388ecd16f620f441787ad110e171c0338b7f0be2025437e816528492dfe14c8ec096f7200420d83f116ef0fec7634b6d8b8e019c11b829f03b61f6c3f187df105e1eac444880101222d9e8ef85ec8b6715ec2b68e351c4638dc5af84710fb61f843ef8e31112222242d983fb1c5516ce5b383f107e612ac2d984211c592dae35e84d48b67106c422882f0c9a171c3ec85b309ae102c00484528b67155c29786fd0bd616cc33a4b67852638925afc23711712d2e11b864d01e62d2c45c4b5b861e0c8c7834b5786e20c425a2cf37082a10841fd8f2c96431c1c2894b0981ae3bba57fc31106c20dc452b8d629003019c4004afd8aae2b02557c809102e0f12547d1e302da228c3de91d494af17241469266949f0c8c1094a378b424e6a518c4ab09992806191830e93f71ae49e448a98ade15b421083f11007004c20a47eb80ce171c8d684068fd30ea49d44769804e00846a7465384ce05741c242ff83ea0bd43fe87ea84af005c0574251a5860f320f6c21903b507ae12b81dc83cb11bc9c2417789c24a22036c0690faa01b42368177005e163c0f281eb03da2d9c5ab8b6d0ed203ac0ef87db0fc61ffc3de810f02e20e4c5c28305091a19645bf41ed8b1e00bc23681ed291a293a0f6c58f005e11b412841eb8b1e00bc23681ed03d6094463841eb8b1e) (q (ReplayFast.packedGroup 6 0x2ec3a5827506c20c143ff889f0cf61bf430584971c31048e00d858d08da0f3c32688770fb61f8c3f087e70ffe21143de889108a2113c8ea867b0cf214fc093816702de1b843b6869f01760c1418183492396050c3e08809101e213c3d0887d06424cd425782bb0b46087c078c04703e902ee24b8dd28113012432a858d001619342f6846d006a006c007808905223592044c1df0fb6211422884d7082e35c426c8088809319542c6800b006a006c00780f301da359c05d933b001619542f6800f006a03b40798d6701761634326846d0036077c3f088910cf601243858088809311b4326858d0036003c01a80ed01e6359c05d81df0fc2224433c80491ad21b0c6bb4049801e004401a80450c9a03b40798d672366163400d80bb03be1f844488d6b024611b433d86fd001203c457f80491af103c601a8d6b08da19342c6801b03be1f84448867b0dfa0114007800d088615d433480f11af216cc6b183e11ae2105c24b93eb09ee055c1d8412388da163433d86fd0c1635e4078c707011102ee13c829b050a35ac31a8d62809309e42d98311061e358c6b283610646096415c8d60801719542f6803500361714078800b01da357c6b880490fb620bc1b68089892e35d2024c58d0091002e2f6865501e219342368035003600340058d5f1ae2163403380890fb60122044c5730b8a21143ec878f089e12ac1f187f4809347b40ef8d79050a17546b1400b8bda1954078846d0036002c1b28d8c801719542f6800b0b8a1934236801b0b1a0f3c02491ed16a21f6c3f087ff108a1f64448830506061144227867b0cf21b9c09583490a7e1c0c0a186a327b61f02024c6550b1a17b400585c50c9a11b402488770fb61f843ff88450fb22244181844f0cf619e41a480890eda167c8e54049850a0a446e785d51b4d002e236801b009202ec2c683cf02461f9400588771bda0a142ea8dac824702ec2c6804901e21714326846d003621343eb844f0112167c1f1812310ee0a1470e85d51b6d048e3ed878f00ce3822044c00d0ae612ac1f980f108da006c6fe8b770251002e00d80bb0b1a11b41e780490b8a19343df87e523aa21dc0ee816f050a0a44044800b024607a42b58891110a19ec33c84510dc21db41a891c30e2507a610b8573008a00340f483df0c321e7c2ea86331c311e7e6d48a4f1b3118ce3198dce8c3337746d586331bc10f7e326846d00360034424844f09560f8c1f98128817703c42e2864d1b1a02ec42388370fe60db603394a8817711b422884d90fe501262c285c50c9a012405d87d88093012400d8585151e15dc00887db03de35fc6c18b571b0d0d965bb87f283df0a7c43b40bb803603c42b9864d08da0034422844f09560fcc05d878f07c637f45a28129892e37fa05dc06707be37f2024c01b0b0a2a3c2e2864d08da0a3405d80490fb102ee14685c50fb621dc05d404980ca46cc933804904b903c62e2864d08da00d400d800d0ba6177c1b282f701e2357c6ca8d7f01da16141468065151e1fc4933825d017601243ec40bb910e212a024c8450f1e11442278129017607bc1f1921510220122078c36505ee006c01a846d0bbe174c2e2864d0b1a1e7c3e980ed01e21f6c3f08b0b1af2358c8d987d911220a7c46288ad24ce19ec33c86190dc61db434e888310220db21b2c03506ca1e7c07980ed1acd1e7e236858d001a006c32685d30bbe1f4c3f088910cf219ec3b687df111217143ed87d9108a15cc228844f0a7e12ac37083f310f60a7c46186a30e97125c6da46a38d460194456878f0c3204a405d81ef07c61e7c3a5487b9b72380403283e30f1d1f4e8f681df050a36e21b2c00d003600d423685df0ba617143268b111abe36546bf8d8301da1614146806514ae0d943f8825d0fa62224425c8c30fe7125c6c847d381da1934423887b0f2a113c09480bb03de0f8c3e947f18ae617143f987f110961e6c43d844f09560f8c5a94a57860a469c52b4b5387e6362a32ac01b006a35ec0768d970bda11b432a8e2116d62d4232acb671c1a365c01a8d7b01da17b423680450036004400784430ba6105c26b8b7b23662114228813b0ad2158c3258dd5079e37bc32a8b531b76499c1b0831096f717b401a8d7b01da006c3dc846d16d6043a5b3c0351af617b4236801b16ce2dde03380ed02de136408787b9105e21142048b6d8ad211425b5c16f16cf125c70d4b5384f20a7c1428e211b76175431a43cf85360f3a3d4c10f0f761ea2402c805021d1f4e3cf87d296a347448f64b4588f21934076816f09b24754402c451108a1ee23fac3f31add136e425880485bb17340328285081220f43fa87ad0fca097404882dd03b50f862e6864d0b1a2c2c0ef87db0fc246cc3ec83e11122097426c84db0cf22d1433d43e1905e21143ec840b0896106c1f084ab07ea35ba5a2c6190eda1a74940888294630a6c0ef46558baa0a9431993eb04e918d61b882748c671ccc2d945ed808a0f422f2c16d23a916d637684f28b671754152860a888b175430343cf82da47440ef42f58ba610520f5c2730ae60842037c4790c9a03b40b791d50f721eec42287e108a221dc26b84d9050a382c6dc80578bbe105a022c033006a006c008800f001a110c2bd856f0b2a164c1e78a650b6611cc23c85e500ae388492991ef16a62d546ae8b51053e47b43ed87e30fbe) (ReplayFast.packedGroup 6 0x30949508ce2963301042c08b2307fa2c62591c02908de0db441a83cc9633295c59e4705925e0b744ba804114ae1c141fe8b3c8e0b24bc16e897500821c141fe8b368e0b24bc16e897500821c141fe8b548e0b15a416e892f12ea11bc01480410b020f34412884509b21144073882f00ce101409d85cd0b8e20a44328891105a1eb42e28b6b03d219cc38583fd16462c9c58c8b4f0e0a0dc4152800f04e91c163398705022a059404a808f0a2a0a4405b931696d70b74497897516a701041fe8b1292eb25d46604b498a92152c2d0859f14e7308c9508cba92eb337452b8cc708e201043a987610c661b744ba8cbb07f62cb24baca57198e136403380870a9206ec0e185470a964a841f683ef184615d40068039002a2cb400e822b143631dc1888697022a0d4c0cf83a506e225d45fd82851869286e09d80f30f2928662a4854b18564a8467d492f925e295c689492f85ba0d440208d31125e127c666857f08da2d4a497c029093e33321ecc03507b1208e1488c62876b30a49508cee85bb0d4404380410376070c23684a117aa2f240cd806714e62f845a482dd09222ef42c08029079a209441687ad0fca02540b98bb7076a0a945d28bab10462e7216ecbd5010e06ec0e1819b0a8e2f3c26c892f173a160c16e8bb702e6255216ec027054a2e9416e8baa925f15142a3892f143205cc9e68bb70e5e286a5b3c583004e077a5a4c4a1173a0a445d5413b89b204ea1dac72f108a20bc23683b5090e2f3c26c836d027617345d88371174929ce033846d008215f42e38b49179e12445de8029079a20944168827105e1eb4444840916ce29ca5a4c5c700820db4417888716922d9e14f8b9c9693171c2be942d17552bbe3308ae381f20c42539c0672949230e2c8886b8e5e16ca42fc28d284e4ddc92f404180820d442508bdb0a8a152426986d9193e04f45a4485b87ba29ca409c5470a9648b23cfc64d0c324752020c0410396334a3cbc033092e0f6446141cb8eca1d4c2a2854b0872072c21b4795910a1e5a3a5c5490a8e122c2329285002a15d491f470f8f2a20dc40044dd88da0d462a285490999010669d804108da1c3a020c041005e3042037c6dd09a5010669d858b079a20a444880410c9a19e469d804100de042422183cb0d7a4a1c1a884a8895b4a5c36543518a8a19342c583cd1052224441687bf0a8e47540b5c67b017305943a5406f9a76010432680b90b160f34414889117b605ac35e867b00de2dac693416b9a76010432680b90b160f3441488910ce601bc5ed86fd1a4e15142a3849b0a5d01be26c87070f3e341a020c0b91a76162c1e68829112220943ff882d0a9214ec2a38d192466321c0208a5717b5010632787bf0b1621ac075867b0cf2052c03783050606142426e839b024a216c42f880b10261f449ec8041266902e669d858b079a20a4448882d0f7e20943ff85490a8e2d9c68c9233190e193c1a88d2714ae2f6c43580eb0cf205ac18180b90a1e19ea05cc5450a9214ec2a3854b15de2b8c09584ad0172214c3d143519a7620a4448882d0f7e162c5bd86fd090615242a39233190e15141a8853317b605944354b7b9a7615242a39233190e2dde327867a96d7126c9434b679a76162c5a9c3cd0c9a20a44488b458a8a152457fc1670cf12a3e0a087c310e2155252bc48906a11c3e24084750e1e2f6a461c75b0ea615142a3852f0a62065c39b48bd8b8e136420148bb890a151c2a488b588ca4a14456c57119c9220e36c928690fb15b460c487b8b264ae2425ca6b127e140c53448498a8a06ec0e185470a6202ec0cc483380221192408c5930feb125c1e847f3851a52aa3f8c57708d51f4e33083108f3f04a469b474b8dfa14d2387c3511a3102f62a3854b08261044007856f07ad02e605c80bd0f1d1a8e994870e8caf15242a392328cab00bca0083cc8c6b00d424f811a8c6715142a484d28c334a9c33d45a3817e4d020e5c649039606ec2c9856ba572039226fc3ab0e750f8e1ef83c887c34ddc58443dfa5b620721b2c3ef07da00342b683d486a315242a382588577197c942425981f611920f4c5450a92059e35e84d28253151c2a581238ba6104205dc5450a8e1ccc29740898df205841c5406f8cae1b8c182404980a64bd2022c7832401010e07f9486801717b432a800b008600d46af80ed0c9a11b400d800f0092363420b84d708a221343df8044809300d46af846d00360d92022d1d502de1fca021c00b0caa19342f6846d003616340248089079e02ec17b804500860a1443b87db0fc61f848d988450f7a224422891d50cf619e40b3816f0eda1b8438988bd116a20cc407946d09bd01162c6864d08da006c00791ed16a20a7c3ed87e30fbe05bc41788450f56222422884d7082e125c5ad8e068087006c02486550b1a17b42368089079e193402288770fb61f8c3f088450f7a2244228844f23aa19ec33c853f024e059c0b7876d0dc21a7c38988bb117a214c41984af09be019c3cd80430361011605d801b009219542c685ed08da02241e7800b0c9a01140198035001e09e403781230f7a47543a5827506e2125c94941238b1a1f8c451867b0dfa182c3e986351bd902ee00d80490caa16342f6846d0112002c3268045001e048c13c829f050a02ec037c29f04f21634326816f00de043c30587bd0dfa228c33d40bb88da))) (q (ReplayFast.packedGroup 6 0x29e0c88115002e029a68dd19f06b1343e17082f311c9332607f846a993332646878cc8895b12b42aa4d19884646f2687cf9f052e27a2686c56f0ada1d9c65b80e5169203143174d098932135204bc2f311d1024e36c84d48003025c00080929a0f0ba467fc2e5137133ee9748c2899f318b43fe43e180520f849314ce985e60bbc4694ce5941a338e177896c8c771dd4350863b0d96336e455889499a703141664cc999323f42439c873112e18ea661c34f14dd329e4bc85bb12f525f6163862e92d725f41ca896a993315bc64c8cc9194e0a5c1408c9719863d7a664cc990ade27a47d08c9704fa3db4661c07704e60b1c1224cbb80ee02aa65bc1b3037e039265ac0fd061d279e4fb839513cd326664c86371951326664c823d1b2932663ac875112da326439b859519673eac1fe8d94993332647d04cb1839e0662654c9b905ca2832653c63714193286211922299330ba464c4c9f8c9e03ac1824c99873e2a2a64bcc97052e0a547274c979c820a647d04c898ade15b46444c95821e002404a4c8f818a32360e780e4991703ac1814c89858e0844643c01304e5320e163827098fb06fc733479f88f21e7a5d5c589294d2d460138b5080872eac0214c7ba4d24fca06fc2f101bd2c5e2bf8b16959311cc56446738b0a19ca1e7c027079d31c60279356989b4f5c9e94c478efa4bfa622c3bd24792ed60808bb49877009ca564c378056077245ac473116901161dc80448bcb00942f24c3580520f32618c2f3274d305e066917896d70a3460b4b238d722c8a3cbc02116d5128e2518796946f08ac51b4769805e1da2230c6b108c130be2449414985707449b54c298efe0f12613c2a7275d125624a9406984b151c8cd4c23851e09ec80f4c1f876e05541c64c1b80664b6260cc63712f122e623c88b884774f74116823b1b25305e03291b09827138420b4c11a63609ba08ed1b90239303627f8550980301dc03982d097eb055c27b4bf18ebe1d64336929897d301441f74be7837a06d40cd4be5802a04bc9ff4be38b4e0fc25f0c04d03992f769ee8239847208fc9ef4bdb85be0f0491492789797073c06181cc979311ec2408f40978b03ac441436786ce071a5dac1c303822db69a183109693152c06381cc968b16bc9124b23890e4f2258ac863108d2bfe1c9894294e718942bc455385c602d49d1855294af01dc13a4a198ea21d6439a48b980561e7a181c64f060522d607691d8915b21142274883805647440ee485b842e0d7a418c4d916da0db2382c877248a226229dc8310fc5137626e853a8c671ccc1db453b8a92152c42d44dd86a214ec5e484dd1432193458a8021046e160c2a2854908da07743f0889115fd137658a82370c66072c26e84a1176a092c4cc4633962a04f43198bc48a7714ec5d58a188a7715242a392330a76220c45a846d0902119494288ad0e0922d658a823711721f84448864f0b062d12441ca5703951c162a4854b14e516e62ca91728b3f11e433c44a7894e046a29dc5490a962f2a15dc59f0b420aec5a48b150a761c140e5453b8b3e16844418a1905762d242ce859b0abe159c2a4853b0a8e007c59185b90fb61f84422889117b622d45e44bdb81da11e422784510cf219ec09386c10dc24c92564c1710e161e7a441c2bb16922b2424e88828b7308dc0ee42bb8b3e16845ed85b908da120423b8a1905762f222dccac90b3e16842dc8a190c671b6431945b997b600b42dc8b2297b7167c2d08ac903962c8c52b8bb5005e2f2450c84750b73157c2b385b70b72502a5ebcc1d03b92f4634383b6979f22242f44bcb98f64a8460d4bc98a92152c61392a119d12b265e48ac9179600ac5914bcb964616842cf8bc5046a157c0ee87e31056157c3a985450a921d8426984cd0dba11b424e83cd16912cc61258212962b15242a58b3125422c525e4c5450a9201bc25084cc80df1d4c2a285490ec201ba5e2c5490a9632549508c1e978715dc2b8860a964715242a58b22977f01dc1394bb58db22ed25dbc231046e2c7a5dac5450a9212842654bb386460c3258cc49d26e5072e0208b1903962ef25d8c1930a8a151c24d8530975b065408c4bab890e0aea5d2c1730129123624682ba8ce71c1c339412985720bfa05dc0bb02521d943a985450a96192421b4b9f81f2045216ec0270b060a4411881da81770b7405d849b06a12e760798304972b06542984b8b905e20025bdc5a1007a08ac0fa4b6b8b0647ea59cc58303b52c9e2ea8274964716842cf885b97ce4a845ff479d8efe49ac1e440bb8176072c5de83f70081112624b884881772f2416e8041178602ec3ce8bbd08922f842c9874b8a92152c59c83ee8893152c2a492a1173e2c3401e822b003a1d2c5e78067159215f42e384490fb652b45ce44498f1e11243ec40bb978606ec0e1808710b6066405d8bbd0f3b2c6402040bb80ce010456485450a8e1d2c5e784970a5e02ec3988be117ca15f42e3864d0f39216e0208b0d10b60ff45de485b8a8a151c24b853085bb010416e8bd51792216c5de8b1987fa2c32564c5490a9616842cf8b9f25422f0a4bac279076d216e2a485470a9622ec5e784d9125e2f0c42d8ac8925f15242a58364916b121445a42dd85ba1c1624f835085bb24bc16e804114ae25d42c080290e0a2c6467f8d0f08de19341e688250fb215242a585a10b3e) (q (ReplayFast.packedGroup 6 0xe846144ca986b2090a3e3c8570f8e050a136c26d19c632a2705c1271c1537de7d4822f1bed47460de833ea1c313e4279815b08cd338e13682e919c53e8e1ce8944901b1ddc406426d84da29b2767d2d50281382e1ee869f095d36ee3bd855484db0ba41364d678a3a13e2136c26d1419358e2ab87389a1b09140fc8c9986b2092a439c1ab083d09b61368873048a07e412585911e5618243be87590ea20d6435e85570e720e3c6b3487393be21cc644cc89012d277e8e88dbb1ac60b6c4ef4873993221ca4b9c38f19f523c61fe83fb1f4521ce4fa826d21c2164c2b7856d0c5e109c30485910496091421887590ea21d7c4398d0d11e208541a983291dfa25cc39c85bb1b263b3c7d448f18ece1d643a8923e90e7382c1a085e30ade15b43ac860f0366073c43985bb12e60d4c10a801304e60b8447850e19b6a0a3c12583410ade15b48704db59b6a27d291fc00d0026013c0578b491cce060439c5201826608528f7c5bb10e536a66d481cc85b300bc1e6426da40209b467282d9052609ec12282c70ada36e482183fb23dd480664c82d8a3df3a8c81751cfa37204da6afc0311abd44ce35083490d9521ce3bd88730aa944c608081cca08b0d144f2503f8e1a1c2486e4929a3de091216cca0d05b236d431680c51252349a799d3c709a927e6507834713f1382e17089dc8b4b16941f2492984da24a46724b3f82c2056423448f191e22772494c2e1125127561a982149253091410b89d70ade32842b68ea303c215ec16389290c6e275401081db0fb61f8c3ef91b30f7a222459f902d206a0fe4814859500660f4c8228497293640fa59fc0210b92226412e913100c60fe488d859500660f4c4599153015e1214799816523aa451a4eacdb71c1222648d987db03b600bc0158df7116635da494c56f194215ec49492011c1622648d98b3e925300840ed87db236624a444c91ce925345441fd913291e324a467d838f07260e2c4ea4097812e23c416f89de9ccb04d419e4e5d9a8e39741fd8e64975b126c5d6409785d2025a91ec02f03b948c6a5b87da902b205444d52019b720b1c6d2513f9c3a44a41fc913ea3f71d643a883a90e75343ea1c87de85b30b6468751a38aaa468c06c40f18b4a03c2687cd0f13e947c60cb8a18a3df07e41ac430782020c1a8f1c3a12495349e69380e4a3bf216440c51d19b76358c4bc4cdf804e474466f51d9804e00048e8c7a703b5473e81783fb2085339667282e517ba3392204d1dd081145e601581daa1170f4c2cb41a5834a05d27e0c4c9023133a67e08ce912f20bb44784f8da54248c41664f8b87e203341664f27a362014c3168be29e0f12ac2694efd89aa134c24184c099ff0ba489a4bdd85d2267a136ccff17ba09b41258fc11a1a074c7958dba84db33fc125826c99330ba48454c8985d23c1a136cc9917ba33fc77e8fc11b7645e42b78f27006622c40718c8904d93bf66dd8fc10ada36147c88c8907f63e340718efc9e4f36ec7e085710ebe3e2c4588c89067a0ce47938cd2996732cc7e84f8b9f1636141fe8f90a2f303142b887670ea21d7c11d86dd0d12165434283b7039e3cac0cb8191098e010c76289b2a287450c8bc426d9b52334c1368a56a3971de498851c3892e0f4a8dfc07901553f061748fc0a1c318bc21882e921c136ee17491be99ff36ec5ee8c9919fe0ba41a0838f0ade15b48e1862f0862438667d90e0a38715b41228ea3058e360a8cdc161071933fe8cd8cff17b946fe17282d7131946c60298210a35b35f41128d92a3370ba45ee51738bce26f26ddcbdd05b30b646dd8f06991315b46448ea31b0745cc6c182811ed60fec7b142d985d60b646dd88f4a2f33db413f8e4e9ad303246b451739b2a0a046bf514385320a0471d4aaf8ef22aba69cc7590ea234e26d4c1bf1b520b32701ce031c3e0fdc6fd513d80a212e41f9430786e60c42136c307038a09b2183c7670eca1d7c0e68307067d44d61738902a1c30b5c524508b85ae28b2783c2e705ae23e277ecefd1e0d3f0617382e511c13c1e31687670eca0fd491880131e0d3bf631687670eca12e45f18013019a3bf27dbcf2117923d22795c62d086d349e0e9843697bb349c506423b97ba08ea792c7770aa9349e6938f249e4f0dc409683109e4b092c67140a78062029a783c0511dfb4c6c8f282cc8fdf003473341f58fde07d2767c0e10ade15b43b3876507f23ecc2138ea307da18bc66984b923ca295a755c6d90b2d38ae2ab87349a4f32646938e2b048a3aac6da4ec7892e4c72755c1f90c720e3c1ac86bd1acd3a8e213805307e1399e03a817f015d38ae69386371b263786030896c9a4f349c6f084271b053786122856f0ada18bc0fd8be31b05349e7e88d950ada358c3168d830b760ff41f683f11a4e3eac2628dd3801a0f4a687cd0f1b7718b421d4d839fa2360c6ca4db585c2275a557caaf27b136ae24289fa92e70b844f0496f92e625ba6d4c37700fe4c6a6ccc37704e925ce1ee89729b070fec7da44ad8eee12b26b4c0770599359e1a08a6f06a60b844f289d3024a18b41e28cfb13d6206c4f98853098e27bc35383dd095d358e17082ef12c935860c881189abf1d9c3b28191238134366868d3d838a039269dc3fb07fa4452614c551243230a267dc77f19f534e629387349a6f132421f4d2785de25ea691c62d0879) (ReplayFast.packedGroup 6 0xbcca1847778eee017498f81ab234550b60069458a82f34541884b9d8c9e2e729e6c7590ea24f329abc19f09360662388c7590ebe1c42161c0bf058547be25484d4a26316443014d5f8ece1d9407e913089bf1d643a8852b09bd099e133808495f3467c19f4aa3a19218dc8634aa18efa0f12526c07f291528ce09a84d2929704d41ac49398ef20f1249ac93d19c62982406cd5f0b9e19144068431289d20362698d5f101a191469e85cf0bc619c4307944f0496031c213834129024d5c3008a6f282a47bca4b8cfa901b357c33882a90136028405185cf0bc61d9c3ac87650ea2183c32280e101c6513c21884270496091426984d506820784a488487090603fc39c930703fe2034a0b89350ef22a841d08a332859203649c8af9101a252a49cd1ef149a24e218ec12506392a7e349873487eb169c1fa4a4b864609124a5caa31296338c54f4a3385c233ec5258aaf1465529601082bca9471d6415183892915526e027936a95f3505c49c8ce315f129361708ce3149950b6a168cfb155e2a7aa4bc94507422a2aa45c5d904ed521e8bf8244a903073c05180e4a8d7169c1f64d3d836a34f2a23c0c30262015297fc56d288d4b6e009800d03fe467c02a51c9a6d609126afd2db03a6472433887670eca10c46af944f048a092c2ec82af01c203fc98381ff06b1357e97f91c925b610c42ab81d30ce21d9c3b2944f048a092c2b785d906820abc15680a10136038495c8d5f29221344254866f06b20ca40e6814714de29b42dd86c9115e299c5318a25024e51aa97fc5a725fd4b6ea4394810c52135426992db090a121c22b948aa9231d7ca47c60d0981523667d9414a917165c53952db93f60d6496d8240a90f109ca40d1c9086d4d5e3af9356a8bf099c1d85357a6ae29ca8e4c6712392517a57fcaff14b9472604d80a1086a134ca40860d2391520630f92fea8db0abc15a83a504ed517e21a945f01ca06d430f92ff23931354269875f2391517e26a84d30c3e18843af81c5208647269ab91c9098212142cb9298a89f18bc4b1c5a9048924e649c82e112c524d649a8960a88f15bc317493585c224d2a21c68b143150e64a2839314bd4dae3b387590eca1d449b5542d99f62bd2a10c5d7082944ee89d83f92249506e0638436a82f2bd41708a4aa82b2a1c1708a2aa80301d403981cc9b531d9c3b282c7059236a28f2c7670eca2b943e791e4a79f003400780d2a08701341f848738d3e0f7443984ae9f6701d47d9502f8bb209ca6dcc65f09e5360e6c1827b0526410c81783fb1b714f1e03f81cca6d74a0c10a523f82f202ba8e4d3cf09a519c64f482d70ce146a624c848317e119c63388a24a22b004c1f84e0b88be4daa578c50114d12b962ec82708ce3188c136867128024e8c69c8623282a2b6c311941504da505c33894012746074c06289e90eb21d445728a7b26ee2bc4295873b23521342578c34f0c462bc44a58e5723912bc61a7810d23922a62572c2e50c4626e2338d4150ce2188c56d467184da27a4a0a8623278e5004a0b80c50c5618b43bc834f0ce2506c57284c307da2bc470583dd247e096c42b83fd1042349c1e292b9052e4452a0dc4c3069e0e7c925881b1156214c3bc8623159a1a7c09384af0d960fec98846718c4627a4a0a82e513722b74311834f073e492c40d88ab283619c435093771531506e3118ac2a82f188c89ad415226a27a2a00d4152802188c543541585d227a231dc26d27450d261a4863aa817179c5385409923604344cc54078a86500a9abd357098150062a6937aa7ff0a047af4e89a7aa3a229f9c72f0d294f7e2d38ea29c571d643a886451c554f6e22f866ca54f15d42bb862e834b06941e249db93b60b7c47651c98ef21d643a881252392050433792a6a7b304341d085112496069640d881f0f861f340d251c9824a1a848e453d786760ce40988210a7a7057413941758a2205d28d4c7670eca039404f817f013246a29e6c6830e694f260188114a78f173c30253af8bb22efa0d2c1a502814ea61f889faa74f0b844ed53a38b9e181a539c62914e519c63b686710d8d4e1609a938513f54a9e95387369a734fd469c425b84b6382a9c2c66b067d4dee3118f2aa26716ec899443f8c5a188c21f537783f209129b6c66b0af14dae185866c9f670604057484f9f660fe47d4425b8d3e213c12d535788ae13524bcc5bb0b8225e23a0c45f0a611b3632f86928d931b343a086c8a68309b4303533b8ea21d64715533581a60732994c3a90e6d1f3e03d82728e2313ec0de84c0883f0434498412b817e04ac20f41758e221f3c0ba532583c2090a1b5c6e306d509b64f4826d05ae188c51246a7869e33ea20fc3dd0d4e107a96cc4d325b2135298dc27300f6039298bc2310432368a97fcea304894bd624284c0a5b71d7c7518215009e130296cc45513f5464611e8223045e3d5a8a1d19122854a9e3e1838f10360f12950c52525ed47268e486c6a52f0dc413852878c4210e2942c08b126549ae00b801501a5496e92d926b05ca0b6c472526ba4b6234c16b88d4a4b70bb41739480a4af04d419f524789f6120c29c4e57928a043453d492b925604344f64e3f83f2090a420c8411c7e09ec72b4841852209fc7ae463b8b7618ea2a7c7710a16153a20fc841083d29fe0938a7ea48b073c5a4523f824e1f1c7054ce38a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac43b586670981552e2c983d4aa93122c97c5547819209d2aa2c65d0cb61daaaa1c6ef07190f1e1cf83c6a59302fc96455418d561aa42bc553f879206ac40d87c3271d54f6311953b8bfe4ff2a4bc5f9292d4b963c392a30d5219fc36e51cd9612473440040dda5ca037296ad2d529a554e6207842caa6f1bb4a9ac7810e6954ce3a48640a5770d3c95d5361839e32c4399819a931b066c043806c91c30b6c1d0936091ab23544c682df11c154c61f6946b234716ac3b54a9f8ade15dc54f4913a346244a46ac2f305c223527efc04905a618b4a354cdb88de11ec8af4a9f8dd62a7a116c219045a3f7a362c5bb0c2e336c36254d78c2e0b043fb88949137454c8b284d922bd22563ba94d690e718543ba85bb0c82225444d885310e5036e97280daaa5f43a487f83fd1bcd21ce4218872aa5b27b41c88a5aaa5716ec36555299cd21462a93c5752085549698b907d2142120477a552388fa41ea66dccdb0c81548683e83fd1b95547e6278c5398a63192a8ed07d212a11dc77a551b806a0f4aa8cc2ef0c2a1902a8bc6872a2b14b439e53b38eb21d3432441a785ae0e44127877d0c2e545415f81a727655456913881725cd10762d1841d2a27210c3fd48bf8efa22fc1e154f3843a00f4a17d46703ad4e161178c3a924b171c149942e923324641708924a5bf05bc0b98eea95ef4b7c73c4af38b26180a4b0caf315ee14244b049cb939627442848922924314344904a49949253ca8c7ce79050a402245cc58d117131c607e8c70a287450c8c7497d8bb225f271cc6451c714af62c792bc9acf1bb46b3530d8d724e12950c61b2619320e2ec8c8297cb1ac45f24c3b8b1230ea8d8c6ed2541399635c8e64994316bc8d844618bae3282097c12f08c14eae1d493aaaa23418c82c83f720b53c9e2d48f26aa1f109c5f1550d85de541e1708982a9b70d2c6ce4ff59fea536a8c9d48b0565463e8c7950723260a1473d516d923a0e4c4d44ff5a2da3fd472082871cb13fd614f8ff4aa173e7c7498285203d541616d8a40a9ef050c96a83c09cd3218c4134e619cb639847b782891c9211d47284e6185360a0c73084751cd1396ea8282830536396a948c16f021e002404751f5a9ee47d49485317a62e3bec23d8eeca62f11fc23e9082948f0b6c1778a469fdf03140724da19b424c5c11b821d1fdd46462d4820e94930b6c1778a489e9b46447a6489d913a534a4bec5a912f9069608681a492f725ec1a38968aa130d3c4bd5507a31e0a1c8c94ff5851a0a847af4da59b9e08dc7c14d9b9b363fd47e8821d1c39366e6cd8d95043e36926cdc2371b353a8e2d384270c5d3a0e2d48ea320f1352e6a583fd1d05532e8318d59a0b20ff46df4d519aa20fdc6ac514187fa0fe48a0489d913a532aa82cf610512390a6a3c2831a8d3dbe7b78f6108ea3d9aa81c47b08de38526d0cda11b22087c70b4e539c9a0874729492189fe2482a80c47b144153fe1448d7e9c73164c9d14d459a8a087c6ac422b9c9a08ac71c53179f9608ac7aa51ad9f863b3423c8fcea323464498b91ac9eaf261c17089c49b47162c7e94d9d869e26ea6cdcf5904563f426c2c2331b3535f62c690a68453089c6ce8d931afa08a46c24d9d9b3a08d410d8da29b3b36746ef4227a9fe08fc11382331ead53fea7f8f4f04563e42a7fc237043a3f7a95ec5870b023f42894c5830b12163c894520b8b5208426cec21f1b393f8e905858d0b1e420a7edcfdb1ada35cc23a8d7a9fb73f6c24084771c293f6e6fd84791be53d367a68dcd1fc636027a6cfdb257a3d327edc237043a3f6aa7ecdcd046a3602a7dccfb158153dea7b9290a9f33bc477a8eed03ca3bcaa7bc479090241ea12bc01104ad3f8e11b821f1b353d46326867a9b3f3d446f58d87043e367a7a8cfe31f3e08ac7a84fe3843a08dc7f154f59b9e36041438da6a9e72734170898aa9e3402483982831f01421e26084cca0f341e46e68dc507ee370a83cd08707f60ff483c54dd87265372a77c5c10b7e2b6aa76c2c7205d53ae14f92eea89f19aca2754e98f4e075a9a7c58903b9402e2e4828d00ca4d3c04847418e8213327fed00b1ff9539e7c09009050e428aa72d14313d1538e7bc8287200145ae25884cca01745ac80582831f055386144916d20153ff67fe9075050e3dd21efc77d07be4b9aa6fc503157d53760a49360a5eb135497a84d2a9b73a5481082851f4153663b3876501fe1192a6bc5bb0c813c7e79c84751e3d53562c6816f1171534e3be83c8a9a3130426954cf9cf21b0c73e54cd81d60af2a65c77d0c7d358e3ac87511ac547d68fa8ef2a9934ba495d4ea187f23a82968c77b25a14bae3bf92ea99bf0a1466f53d39f4a4f4c93e445989aa116426954c7a5fe529a22dc45b0a71530e1d59220a983175c2118410a97f1d9c3b285d904ee293403d81cca97b148439a451b8a3613e2517c2df145d47e68e989fa828b01740a247438a221d0a3b6c76d23f152ee2938738a97303dc08b54b799e20ab2a5ac51f25ed52ce16f8a2a901b2034a58c2df144952be12594ad865209129e6d3cd2531203640688fca957130426854a9848a258c95754a78b9e180aa4bc6010af152466af8018a55f1d9c3b2949b255e0852a2ccd152791513e0828468a863147439a45a5a0861302023c0470b494c7e48283a1119d01561f48054a347) (q (ReplayFast.packedGroup 6 0x5436311880caa0b0ad403b82ac81d305a4074810ea9e72c9c138807b05a50c0e3ff8302a9c31cb489847c7824e1f1c9f643f58c420fd2a4ac0c505a517b62f683d2a86717541538a56a4df1e0c95648c9871e49bc46494e0916f0e3c45b828f192d22de45b8f83053639ea469c05d00c2234a92bc6b924ad4f1e270944ea68f09a496fc6f7071947e613288caa3b7176c2738416a39f10848bb4fd980fa10942094b33915210841ea800d001e2ccc1f84da389c211a26c2c1f905a534c6884848121d534b634f952a9a270d14170889c9a0747e48f04cef8ade15dc34a4cd59076079a5d2c0671749333e23d8c34999b0ee41549432997b15249a34313a6860c4a657c46d02325492651c5710c0532062c8860698e704d435c91e1067e07e41af4c6382b6117427a4a318b1a28c2627c00f2a9530ce0e7819c9817163c61a480581da0f3c2b188048d971dd440d881d1156225ca9986ca961f071c587822317d92fde1378271002e2eaa5eac26f00f64f1a10ec21b043a36fa5dccd851fb12eae2b9857706224f5a5c4d44f13f52dc607982bc9687174c20b4b29a39e0732581c75709812ab6a869505137128d64f3839f07222ab2516c5811b450c6601381df0f4e023217cc56d07e50a661de878b0c461daa0f9c6af067507c694c864883cf313c0f38b4303e233543b38755077a333c32486371459079e5fb8c4f03ce2dc414c83bd07722ff465e81f119aa171c0f98279063207d214ccc4f038e08645fb4095804a05b404a41f58b1247f461d41e783e233541de83b917fa32f42e38bf703ce313c0e3821903e609e40f88cd505c22eaa0f3cc4f038e07cc5fb821903ce328c13c81f119aa16240ec87df11120ef41dc8bfd197a171c51a85f083e70ee462781f119aa07cca1b8b7103ea0b6c17083bd04e20a642e28bab17ed07d662781f119aa07cca1b8b710532302a0f9c1f119aa313c6198b430502302a0f8cc4f077a07d40f8943518662d0c13e89d283e307d462783b9077a07c45a185d5054e09dc5b88bf7004e071c10c827903ae1f8c3d581f305f20594511c017001e045217ccbf7004e0ef41dc8b4317fa32f4033808d01ae2ca20f9c3bd07722d0c5fe8cbd00ce09e45dc816d05be02320f8cbf704f207d41dc83bd160630cc5fe85d5054e32f413b8b7100ce2dc40138017189e071c10c8a2318e60be40eb81f30fb6001c3f381f094470ee41dd830a85f32dc41dc83bd1446071c01382f929e62ca2581c38f07720ef412682ab010e1f546398363144507d662781c719462e246198b43165200f41118bd504f20aa45b88b0303ea2fda5eacca317aa313c6518b8916860ef4619827f13a5302e1de89d297ab0ee45b8943300d92e2615294349687071c15c8c3290d70e045da412b8c3604aa411d2df1c4a05c4737476592a22b1c2878ac08e9701943c74411895213321dacc0b0a8a152c21b83b5082233340198764882331045a143b596860ed4681886b0a8e152c20884130ade476a1dac74b1a6216345c483b5045e318a1dac067076a009c41181db0fb61e3c68980ba8e971d2c67783fb00811d2e3a5886b988233323a5c5950e950ed62a4854b007a00fc1da48239a5a2f54411859118c60a3c4358cae98830ff4020482390462f56620827b18c5208e5ea882317112f566988bd51a26567cacd827900ee5684640959d0ffe0c141b09494ab3b00ac2c687db2b3a0772ad0c07704f20dc4a4acb271a592f56acf827917aa318c14894949dbb11d461a8edd1ea12f5e2c68bd71ea152565c4807700625252696cd2d0526318aacfccaf051e318a689c0ed01d6344aacec0410462318aacdc64f0c9a344e64086571a251d963b287532a961922accc0ed08f219342284561806602a20fac0652b3215842af81f504b956660ed92310fb615948d9825ca46348c40ed5597994203448bb451f82ae074428f819cab2b4eac0aa9275033a00c49b4485990b22142340c6890d0215e2ac9c3bd0c561daaac6c15f2b19564632e865f17e9563e0b086f9071155ee2c8957aab1b056c00c532ba6560f129afd35f0789562e0e284c0a617058498555898de21bd42bc55878b1a11c43858f50ab0b12c45e055838a8214f456555818102105aabfd56902de20e44328514aafb2d7c604557b8ba615e2205c5430a7e01c42e6840aaaf315cc30355638806558c5905577890a2ceaabacc2f1a3955ce9018ca4aae30a7492455698a8614fcab443018c9e0c02ab7c48f251105de2478176964314fc29e8b20aad714fc2a0864d08952c5629f85410c9a11c4ab58b15089555b60c992a8aad714fc29e870708e2144a961c53f0a8211d4326925f2586112a201c5430a7e171c201556980ce1012ab3c16f0a29113629f854101da1132ab2c4052ac720bc43043d9893e0f629b2c01503fe0c2a0f6c58f03d936ee6dd9365095d558638485850bd5557e33f868514e555761dd86af0ed54c262fb9308878f0b9c1e3555b8baa182a02bc08300ad555e21980c5238a45de0299556a0471ab436e42fb80220bea74fd177042936be43d88b30335362e811902907f636ba478ceb51d3e0fec6ab484f9b1623c4427555980ba235aaabc5af07e1362e6c98d8907ee362a9c6c3792719555631191c52a8f551c1675553a6860c32a06c58d2819554615180acaa9f199c331876aaa9b) (ReplayFast.packedGroup 6 0x160401683cc8ea748f42c7931905b107a62a28a6b2caa07a466181e906821d4c3b0875b0d0e1b723adc5472cb107a60f484fd0eb6151cb2a965914de25cc42e565994d213fc5325657a906140e281895d0a022552281c5030a1e2b4ab2ac5450a8e2bc65788a70a9bf595428694deacab255427f8950aca715dc2b88606ac93164c30344dd807a00fc26e5483ac922a2263bc00d2905195e326864f198e195c63b46a98d561aa43af930927f95946234865f0dd21ce2b27c3b90a8a1e1437791a2a3e70f4c1e8800d23e556ce27395b2ac9b2abc5d2c1e104890db62e6836d1749592e0768477089d2bc65788a6aac93250c2848a82ac8f0494a7b5645882e10b20a5c50902950f8e30b83e2931b07040dc898ca7e716449f94be180a22f82b21c0830bbe09cab20c155075230cab1fd45d082e176c39d563d819e0062b1dc09f19614b069de80e4a3bf029404e860c8297052c96091df23c52c5e2c68235162e30740ec483f81da11423e4c83f0f910dee1bd83b0ac7356241c18162ac6f1bb439b42c38c360b0a91fc075247d58d6911930aac67340c8bb8e64ac631d7c3a886dc81b302dc093805d07ba0362767cecf07814b3e02e92cf112958be1d581a0ac5b00d407d84930235468e2d391a2a31b58b48c654e5858e0abca72511da3d617bc88e8707223158b614882931d7d58ae36c868eac5300ac327940cabc3047c1d852618382498209dc46f0275190630b86409a5b1dd469654bd8dda52f20f6c02f03d936a66d491e4a94701dca5153a988ae4ea2587c02f2bc10d9e1b38b0e9b0b188c6c24a31804e28c2667c58b199d28b62c78a2cac4f1274a2442998a8a0a626efc0771bbd4a460129290a3cb17648f254a3a9464eba899c77922654ea62ba93a8a3970d3c8e540438cbe010a957c5a9255d2abe1a28aae9f1b4b2c7c653a58b0e17a20a7c14f27494cfe72a82831c790f2616f83c8a4531e1499f42c1a5c248a416047f78c2e1dec92687f705d5519ea338b5ea84f00a4a1348e18ee62382b12d5430759588e05b80dc9a8b495c268422b845635146a1562189920d7a9ffd3ff1f41587e720827f1ebd396613d82911cb158763768738ac3712dc1f956198c4e0b52b0bc77901b918f61d592948a530744294819a87bb0f7431e5615ab46334ab09c4b1009158461c483852c1f17745df560d8d9e1b543b5530580f24c12094c2810251582e32286472a8958260db81bf0a560ea40ce56078b1e16047c04fe58d5616c247cd2f90c91208e4118fe491ab23e446a560589f613d43768538900b05b440256039386247c67189c6ac0304d435c8efc87c71df41f155ffabfe378c1fd90ecabff0fe41fb8deaabfb4b540a04a8f8ef62a3a866c3fb219957ee0e79356a9931e1c956477f8efe53226efc2a32719376e6ed83f71bbd43561fc83fd21a94c4e3c386dc9773408c266421d843a2ee293cd199262649e2afcc7590e7140b61fe902cabef1abc19e511b8b76446a7f3c6ef074e3f9a363c6a1068e1b1a9aec7570e7106963bc834f034918fe173935c85d70bac31f4dff9bea37fc1fb8e16abeb543432452e98a5a12a2420c1cf01463fba362c7750d891dc64208770a58b3fec7b9828720c91dc67fd8f73050a39b21e3c77125d20f1a1b5c24d05ee0daa178c2f1258903663d780d8abe70d3c8f155f18dde1ce2182c659060957be063842cabdb1dcc06e55eb87ba4a82320c77d05c21902af4d30b0a69579e03382850b9a097a930c1c30ed504ee017858f04a204ea91ec58f2479469e3578338860b03cc1b18305234e4982af2c15507094f962a0853f08a54cf60138067267929862c485c727ca077a32ac58f0ca90db63d2882f06d924f649e8a60a3fb00842c491fd03b5578e8d99260abc3163c0ed55df8dba46563ab873687330e648ca4e538656084a115c22b046e394a6a3cd4d1a8e350aaeec6e32b713fe67fc8e6b050a3dc29fdc39b27f5576e0de81b50339576617691f4abaf0fec889517581a245d276ec58b1db957563e991d30202047a715c7811c561922ae9c56d0aea07c2952c6af06724a949eb55d1a23e4be48ac55cf8cce118aaded5bd136d237e17388de9517565c168493d874224f2530ca611279272e2888956924324844e54a5f94be2a2cae6c3951851572e3b584eb2b815726393871b0ed5571e15283b6ab8b164457555c388420bd2ae0d54f08d156fe16f898aa5570e9495555bd923a338c4de55bb896212a2133c71d10f905760ae8266ab73143c95f55b7a4ae0d52adac5dd06f209daad9c4eb0951541ea83899eab63173c2e8876aab4b56944ef55af8a1626f299ad401266956b646b82df12fd51fe2b6947eab4b33a43389494920756b4ad28902ab5b0bbc17988d6ab570b9c4b64aed87620aaa575d2690af2175416848f391c60b94479495f92be2bac6718aecab53173c2ea92e2a57b4dfca1092bca8e315bca38483f907e4a8295ed1bd059d44a632f84689f5744a495e8fab0afa3ea2ad3c67f0d0a15e2ad2c2ed133d568e9bf91bcab431ae41ad559f84e609bc2ee8388a36b0a0415c85c9236a001412e48f785b60bb447b54f38baa53caacec2a5275947e62bb91f891f30bbc16d88f8ab370bb416d88f491f30bb447c4f91818e030420a4f4f9e9e08947c8553392da0bb4474422d846208b2a95cc01015d))) (q (ReplayFast.packedGroup 6 0x4f148768de321e23c2c01083fb21ca012425890e908f22f5a9e2c6fd051e4e5c01795ff278a0ff488690f51e2a12045eb8049096243fa9e2d5ff005e35ac6f78de509022f5c02484b12a5d4d069a082d2a72f08c41178deaa03709f480d9396a03f55041a8501b84f2313c611943304fa33a40fc8609015a0bec9d58f5faca60c3a627c291051e3a4c61185d505220a3c13c8c4f05220a3ca004e598e421cfa627d6491d15308e13d828f04fa4b2c72c8c4f23ce45dc80d8c2310f60fdc80c4c4f84fa09e4627939304f9313ead4934125c50a060198cba84fb407c13c8c4f192e0a0413e82971eda2efc2b792b919650a0680f8c4f192e09e47d082811ebe2efc2b793bb2789551610a854b02aa4ef2a98c27d052e3db2a7ec01f15913d8625c83ee9c77587c13e82951c75313e80f8c4f184e21ec7b093bb04fa3dac1fe8d7e989f407c13c94fd189e09f414a8e3b1a864eb41fe800f2a96390a627d01f04f239046c3827f07fa3d7c7ca8c4f27593d867ca827d1ec153f67cf82951c99519e2b68214a03f519c149827b051e09e480f902122162efc2b794e3a572527e877935f87fa37b280fc27b051e309c43d901f26be4062a33c28f05220a4c74a82791cb24eb4007954b26e150061fe8d4ca7ab0c8ca3053c5a5723e529ddcd8707fa3e7a9b8ce8b1a9a0ff4749535f87fa36b29a2c40104294d0e3cd80aaa66b10042bc52bb8b22182a941c4dd015d49ee07c8018a4831c1c3869076a47b23fc08688cea4334864727857d1c9948662c185891d75485e9128734a3173e148c590a6a42705bc8e0cc950fc546e672593c51efd468eac484f2992b00943de87ab192922b62e3949e8f7322b43dc512d81fa04da844c2af06ee0ad2800d4e321113d467bf9007050e427a744ce891ea130de2c68c369ea34f548324f45a7d62ff2584c027161139ce14f85c703e910262e384088f533de480082851ce5000601287a900013cfe2a2830e89df13bc9304f27ab1213e278fc38304ed3c7637681629d3f03b40b7802510621ee40874d3f839a1cd41dc83b09a3f151c9de4cdd825a041a66cc61705c6225263ec52318f9057e00b815f23ae13ea60fcc1f070d332679292192575331e0e784dc9983164c5754c4196ea08bc1188e1e98170dc48e94bff839a0104a8742d98b1e0b625fdc04f0096072a5f0c1050cd628025eac64d2c952f2e012816f23a92ef61be81ca976f4f9c096846a95173c9c5458ca097632ec45db8f3f08f63c725dbc46f08e23c8a5d8cf1f1e892e5e650946106a647825c1c07f03952dd67c290a5046e37425b6c4150826176c27b4b5b81c612925abc2c729152d560e5933304712d4e8518b51a1020ff46e74b4f9cf239c41fe8d48808301045f04b3d8082468a59bc0412c152cb6020960c96530104aa94b1f80824cd2589c0412b612c3602095ca960f0104ae049a780825722497c041165122ee0209370912701045ea431380820c4a424c0412b25204e020954c8f3f01045b6479b808250023b5c0412a9d1cfe02095448caf0104a98454b80823a7a2a4c0412ab90476020811c8a8f01045e54045808201122a2c0412685137602093ba894b010490b40ff808203fa251c04126890b2e02082ca891b01044d344498082224a200c04125050ed6020873e86a3010492043198082484a11cc041238107a602091b8839b01043b541cb808207320e1c341047208eca7e41bb87264d7c93d416b8082553c66440bd808205e48e040bb80822f841f840b98cc22d5a037c29b06310106020834100dd010605c80bb17f601044978bff07f62c4a05dcb53017302f462080b903d20ed40b580bb03962dd4252835082d702f401080b900de07a41da85470a9604240b5812303762dd466080670386120c66380ed00821374a3341c38172042403780bd109205aa0ddc1e908920ed20b5c1e9076a15142a381bb08da126424b848316ea336466e912d198e47b432b80ed0fc22d44448816a837704240f483b50a8a06ec0e185470a5e14c437e816503320e3c12983ab080212345ba829f19b1123601088bb0082160c5af87e30f7a123414f8b970f3e2e0a246cd1f23aa34fa200c1e90a8a0aee61489f2817b02e40f483b5160e009c15d810908022cb424b8041017a160c59b8849169e47b414f87db0fc61f7c41787ab11122d6a200c2bb01722c1c2008c0b105a1f946028291163d0aee05c80bb160d02e60f483b50a8a151c25182bb16262cb42c7802f17622c3420083510932120c5aa8b3d01da12343f187e10f7a224405c810e891b0aec0f483b509462cb4589923d176e0102200c1e9076a120423b8b55091a2cf215dc8130082137415d81e9076a128c2a2854917622ef40e58f510b062d7c1fe87db0fc61f9442284cd03d20ed4236849909063374663865701da11443eb84010f353d461fe8bfa976307a45d883b49027204c0f483b509462cdc6208cc0817302e47a8406f83d20ed42a28549099a1264037484983d221241da565d8aea1a4ab2dc35309a5596618a965896ef16445bb56598d7a0d6ab2ac01704e94c8e0069322906320bc4228830977b2ef4016802316192ef65de801f16594c661438b00a3fb0ad4157826907611fc6149822f23f910663f8841896ef175439782a50c0927de013940c93e327c44f9850113ed1d862c68b768eb7) (q (ReplayFast.packedGroup 6 0x6fc31183bd29a21e0caa192ad0a8a4a8aa68d5cb052e564c8f381f9259a06fc956874d071a48243c5874f0c464ff40e292cb22ee5342ae5c279052e564c8f381f904960d643c386d306322f749ff55c98ba257063798578ab7732f435a85788a1f143c49f55b18aee09d25dccbb909a944461fe83fb2222445c2389112ab570de41d7559384f209b4122824b03f20a5c1ac81fd0c460ef49fe85d52aa60ebcaaec3791f29554e31183bd0bf6407aaa7c5930b6555362ae8557098644faa98c76b0951538e2818c28a923569cb1846f78dee15e29edd58927b5434e3b590cf81fe119a794c72b03990ece1bb817f07653c86790847d08fe434a790d0cf0902437278dc47b1e0935be59e83f09adb35b47908d7707f23ca26b6cd6d07fa0fdc6b74d6d9ada0fec78d533b875a0edc3948f3f2a853ed635b86b30af13cae3c086d11092569a67fc5db03990a5e14b8cfe9b074b2c8bb8d828ce311640834293909e0a4c69d4297848a0a5c7da94e504f219c431382c70eb207ec0fe80c504da038c795933b075e0edc60f809f0132524299dd5a726753ed6125824503f203141de826d04f23ed464683b7075a0d643778f94a93f1b4436b81cca8031ab40e64297848a07ec0fe824b04f23434a00859327460ef414b85d11f2950061de826d2802527a9ffd2cb22ee4ffaa4fc2790c12524e38e8f94a8030b1c3168be327ff213c13d8d8aa78b53cc16753bb8baa15e29afccbd09a54d6600b8136a6833dac13f8e4ca27f072c268892f026e44b607f84a8a1cb0ddc816c07f164d3ed612281f904960ef413692e31bbe3e5a7d1c71d0e5207327cbc3591f2b1b4c36d81cc9d8b47842694e0180f6034a6fcc7550ece19226dbc18d03a2134cadd84d48c3318640874db18c1a2fa269dd13f1a7637e41fb8e009b17362c6db902d1b6136de1fb83f91b6d02c6058860a9d0f550436e4de5abfe37948724d4b9a963a1a745c7390eae394e2d8922499772c4c4d3860a996732dc6584927ac624ff2174c5ad1ca50a5e80f8604852b07840e3854506622c4c2bc428fac0a14c2140c1e1038e072c8cf854a84fb1e0439b426d84f20a3c14a82e91d1609b413e82970502249a13ec279051e0a541748e8b04da0a04659426d852a0a3c13e8279018a32ec169826d25723b1414b89269d8b0a5413c827d018a32ec169826d25720ba41478cb29ad3084c999919f039532ee14a827d018a0ba47458077051e0ef413c8d691b0e038c7cf93bb07f63e547cb8033197535a614a827d018a0ba47458077051e0ef413c82971b2a038c7e88cb307f600cc7da8cbb815e0124029922a95d7131402442e9852a0a3c13e827910f60ba49bf8d6915d644b421c80ab015a479c8e2800d006250ccb04884f10fa0fc2575d29b19750ba614a887b051e0ba4493463b837e06dc0ce42e9852a09f417486231802191c43d828f077a09e431d80ab015a0034018884f0b5e45dc96580d128662bac0aa85fb1d8a06347d14ec5a2ee4b2c0248623077a3b141bf90f69d8b16bc9a084c509623b141cf8a7ca68331cc64c82128c7721ecaab884e85d30a5443d828f04fa09e431d8c01225a0ba4493512d8c12110421d80ab015a074429592cb01a200c4aed84dd28650ba614a827d04f218ec600860925c6038ca198c9705d13e8e89e81ca85d30ba47d150f7896e0732810c7570e9a1b72746c18d0302072a745c28f2a624ffa575c623259a2baca198155094538ee022920f0a5d32ee06295a92681325e06283bd013e05549d584dd26b22fec306912c989f4b2c21e4c239c8a0fec6a14b5b8d7a0d7a493d3bb1f2912361ce839f124d0a562468295051e325c71d85d504f239346a183fd1c86164caa58bdd2c4e0f44303800f092e191caf88b26891b09f4246937f051e325c71d85d5077a09e47cf8d8727760fec7ca8f970b2638e45ee82d329e61bbc30390430c8e2cf2246c28f1f3e12347cb83fb1b0d12361478e3b04fa0b1c1628c970baa0ef413c85af00924eec7ca859317ba330491286070c8e32f2147c293051e12341488e9504fa09e48858c2316b60314169826d29c5308e147848d0526442c13d902105223a5403b827d04f20b145ad935f21de00cc07192b91bda02bc2b6856f07f6295c87b913d09b92d6e149828f04f61234810910b05223a5413c8281293d12366118c4f16b609f413c887b091a4a6c0568cbb006247140df937f25363a2c21c448d84f209f41de8c230baa2d6c62790f5058a0a3c03b93971d1a43b42c190f12bfe4394aab85af227a584c056848d2a5e05947858479266b03b444150f58b22406c3054e8d984609f4162828f04f2313c9cb8b5b077a57fc6f295570b5e3a3459b95c49bcb43d41fe8de49d1b57fc2c780ad19760594018933507fa443478a8e8d21e94cd6aff858f1ad637bc6f28e8d8902220cb0980ed2a5d3a2e0e894929a9b56ac46c4c4f851e0a44627827d16b64714066937f25363a4c21c8d4d07f60ff47468e8b07de130c97c4c4f851e0a447498c4f16b617ec3c1827d0c460a4414783bd1a9a0fec74680490b5e2d1465e92a2a03717ec3c18b370e2a4cd2627c28f05223a4c61185d504f22f74a008e8a97bb164c3054b5b9846175413e8279203603149a08c4f10f6308c13e901b018a175414783bd04f2182430393970dfa16445ee81fb16b6) (ReplayFast.packedGroup 6 0x587c65b8d3d116e450cb4d85730ade15dc2ec81f12c164fbc3c18c8d0a8e0ebc062821106e20cfc7a683571b3a3a22b4dc4350522134c13c9143116e0d7cb4d8e8906e2478452a569b875a323c13851158866555c88a569983ce2c6c1fe8c64aa5750cc2ea8c2700ee182ca958c9725355a5e10089d4a50701dca0c8db125054456138826f0ae6445299fc87b20f145eeaab946085234cfc148887b048a09ec2198b9c8523091499f829104f609e42198ffd01c2038c8bb807729da1924b4992b9006615bc0578bbf14ae07ec26e917b01fa0062b49c27b20f14cfe148827b04f2587c45b8f5b086619142ea824522ee5a4c99f90790b262f74aa5901f001e07f49d65693886645dc323864504f609e410089d517ba41e2b25d07320d60fec6e04f799f023de41fb8f76ab8f0e7449f549384f630b41418beca76b09ec7b982831ff54cfe1ac94929eb709ec9da933f05360a247ad533f84f64cfaa49c29129254ede13c9435276d4ed613d93b4a927295499dc27b20ae39b414d8f7293ab17d42fd92251a9d22de13d88b71eea39bc14f907492eb1c742e8860a852325d412282790522275413d843310f62e768bb907893ab1e1c9d992ad04960914071835317390a464ba878704f2275414892dd276e34f465b824b048a19141a98267002a151c99d535f8efe29aa148c9d504f250d44ba8645049609141a99493076e323c1484bf18d5a04da4eac9750f0e09e48a193fd255a187c81780130496275412247418c3e4ecc3c395a723fe0ea4b1891c31d5607c45f891a90e81307e9d98b9d0ea21e0cb0583af09ba31c460f4b9d83c2071c9a287ef1a0d25d6122964b2b8e4b7413c843501c2038c4ba86470c8a2e7443e9693076d2e760f081c726bd25d6122843322ee592c07184352b8e4b7413c84d309aa5a5c4ba81e1038e2e72b4bc7830c925a5c9b587ef255d5a5e591960114315a4e04c817f013e0a02319c1970c654b1613d92c4ac975a4c32384350866587c3228245049613549af84d322ee32dc13c8359076e5804b2589faa6bf1c74200935ea76f09ec61693b716c5099e0f081c7042a099c9a25693ab8e450ab2fc27b1ff641941468e6cab8f597cae38c2710f609ecaab9078ab8f597c13c824b2d26571a9afd35f2545571e32386450baa50d4b3187cf039a32341ac95c70bf63ed2b4ac02d1d81597eb2f824b2d2703146c28358acbf09e41258df92cbe506407180e106ee072cb44d4af06b1597e21a93ef1bf2092c13c84332cc6134c26a8359026a5a4c1b8925722ee3bf4b2f8b232d115a4e138969188920eba6bec5891af9136e6de8dd109b63722b47cfb50675366603f8d98ab4356842695391a7224712b46c47f1be95a2e7da833eaa631cfca985689a3fe0eda25ec4bd03995a1e2f08578ad0b00cc254568380fe09d222dc45b0a695a06244866c8def12e421646f3871a1bcc37b567f80f210b2b3ecb130c0d48fe018923eacf70b1c12055c194320d425cec17f0132027c306829286330ee40e683192b81136e5ce84db282559e62698e6514a90b5e3c19665039909ee13d82d7144959de07f846aa457026491556638bba598ab3ac1cb01fa3cfa8cdc6f9233559ce58986faace31e0c324566f8b222cdc34a566d8f3602bab35c73f273959a62628118a6b3004c9ac5667896e134ab32cb3d07e61ac4951566386f209c2b30c76b08cd597e65b8d3d09a63bf426a84c12c9712247b1561f83720724072560da03e0d62b05c6490f060eda4b0c50312c158262818a3eabff01041f953ff97f608329a0c2930f36058a7b1c1cf03353ca60f081c70e3a1ca47338d069b0715bc1ea4d7f8eae0dd419f4d078802152a675cceb061d326624b8536965f1c7c794427f965e06dc13f429381c603840e54291965e32dc64681cf04ff1f3c2b9854a84f7341c14991e71b064b2c8bb93ff10f609ec148827f268232641fd8d7e9b070a4c6c14ea18c460ef46a8c5f50f0617ec38e8d4f9f6a0732519c75706ea0cea4c8c3bd059e0b440258e988767353c6a883fd1d410b96263804107dd0a5e04f8d6885270a5c14982e485cf14e429a848326150b9613c82e51a990a4e1498d0713224ab43c1826d04f2031464683b6852709e41368d0713224ab43c183b300ee1e2c3c382971ec60a4caa8818b14663d341734a339a0e2644956878b0f0e0ef41628a3303950a4e1de80c52aae038c0e5919f00660a4a7b1c2971a0e2644956878706ba09e41368783076657fc11d8f62abff0a5c1de929b2aae038c5fd82130ada4ae414955f18ab60732ae5c7810a9153464fd84cc93230a5c13694d10e521c7468385fb0baa1a9c1af823b0d4e0ef431181cd1f6a0a5c136838f1ec62644537929b03c22aba683c2971a0d564e1de81cd05a63ed42d68212aa871ae426954d185ca0a5c13c826d21ca0edc1d783790c1221f4a6882971ec5534631183bd018a073c94d81cb17f6084c19a88f38c8e073246fc2c5067d1a9e31183bd0f0e55040e642e784da0e3c13c88df05ce1a9c4794f6385ce236274cc4010425353e74c8e9b07f6353a722c32b03993266722827f1ec50a5e14b8c99255a564c3c592dd259610e264cd4d1052e564c8f381f903fa09b413c83af0bea554c64c4e5d88fa2ec2611cbb10902449a13dce5d04f6308c9a054d1852e564c8f381fd259a)))) (q (q (ReplayFast.packedGroup 6 0x2f92671d1e909d217fc1aa83592a761b643118fe719c52f96266853117ca382a671c2af048a2506a45801326d513a61aa894109d247a404d80a312e60d0421980e306b21e1c95693fd23d20ab4122824d2916078495781610587140c161855089d30d648f48941054e4b742fe80a10136028c4b9835506821e1c36c86d3048a07848bd81c7086651ec32292b91f2a13a418c8203260e05641498c71070913a60f081c701c6038411c854d19c613a4b6e850d0a0613bc25444e989d214d2671c1e1038e038c1498bfb0c1a04dc49e9127185125064b991e912820ad2161c86d244e0b0a4a0c35923d20d544b983410f0e1b4c21986452db65b4c981920f0a06154443692270556091412681e105870b0c6718a70858724c41618940adbb24f4879d0f31bd15b4eb6d893d2da55b6e3228cb70da61e1c8f489730a9a21040e7948126ae3e240609488adb324f461456d7a2ee0912896d58d003214d48965687a5325a1ab6ad2dd054a4ab2b69c34119f525ce1a08972a24f13f42818c630a193e9e03f82769847449c6118fa7176114362a6850cada30dfc15556cf8762464a923d2470a6943ce88283fb21e55b3607f8b068a1b1d94285850d12b95b2eada82aead6b5ad4a98501bad96406c12156cb8f0637e49f795d3124e1124ad3501b83c2071c3c185fb0bea406c74356c9869e283ab4bc78303c2071cb4b55bbab760732b63c7872ba55b1612283549e9f0e6caee4d5f9abe0c2a60fc1711105087610e8f4f1ee508b63238c1f28650876116821c97e7312c10c8bf2ad870dd418644138102104ab60c00d17f63ecc733873cad6f2fec10856af8132027c00c56ad89a6135424489faad5724b41d08a10ace70dd43cf5665813e4cca3e0c1570f81331e1db8cc7075d5896a9291f509c614baa50c133245547a611389e8943b1dfc50e4f899c7649d26f5c7590e751f060e0926102aa59ca0a1c12702860f743e04dd7a94247a24ffc9ff1bae3e7c1198dea9baf08d411f8d8693ff431c7c482371bad0f0e3bc83c2869b58941db4343869a0d0c4ff55ff89a61ae497a54438d72132a4b4c34512d14f36a2193ccab274fac7f6919aaaaf07841078401838e1002a95ccfb14150a465f48290a9bf1dfc4f95115a4ae32844fd505b967a57fa148cca127ce0fb2113d4df044e44542fd85f50f06416cb56829104f2191407180e12aae4b7452b952b0dde0034ac9555790f609ec61394f1250709ec941828329273ffc1fe8da6a5073ddc1fe8d80a22b416c113827b04f221ec88a928320f1445682d822710f65ab413d8279091a524c21986470c8a038c070887d178641e4b5b80bb07e244f425b9261277a137458996af2b121bea82dd6ad044e09ec13c8f5b2d5617ec88a905b164e003c1ea9078a0b7089cb5585fb086a5ab47ad85d50c8a0a4402286ef2a823ed482d5115ad56089c3238645276e5ab47ad82792aae44549d680450dde004cb3256ab844e10ccb568f5b0baa09ec13c8bdd10fa41e4aab96ab07e15afe184835482cf12ac0b356bdab1a13d2b5dcf9d1bd208dc8824dad850a36b2b5cce4b05123da2731c29b0506398a74fc4731d3d4f869f0891e873b0e441ce894cad6f10cc1f656af80a2347c9de84dd2d5d56cead9945ca03b0e2c0ac8f3f070d3a4680e8e91050a3e72b5ac535099214dab58c01705e937766ee8f8fa1b208dc7c755cd87da41e212ac59104aa5ac24d5c9ab138657344e356b3a10a4272b58c975293d5abe0ab924ead5b0e3ca6fc27b086a30b20f1c1e325915376a6f8ad11582141c4ab53dd8a1a26ca491c9cf135a248c3bc94dc8387070c9ee56ab80264eb2842cdcb07f6421282dc35d0f060a44458822704f636fc8318c4b09a60fec82d84b70c8a073235ac6b50b615aa682c905d20c2412482f813b1ee5403673e8f85050a403295bc9bb13464adc4db56a78772072ab52c27b1ce23ddc1428ffead47569c39b501380620472143d0131f120a1c8645601ac02134ab50d19f06b9405e80b8283219140062ee82708fdf1e7453547418bba0732113c2270f0e10cc13d82790e82038c6fc92ad0c92187c9d794f529ce3ff43f783fb20015a7e82b8f73053a41923f7d50f0fde02ea3a0c741228559d61dc837d2ce947962ca83d48e83089c3c3843504f222dc69e92ad0c9218748f2902f15ca4a5c0e7800f0e820edab4dc013041940f67578fc5050a40f24e8d2eb13a15a4697589b69ec301047b081caa047408481186569b07360c139560b84f62d8c634829f17d943be8778ded07fa442a7fad6370a71367667d8922985b4bac5354c1f870607325dec3bb026a2ef48f048c9936e33244dd448da0e637041fe9068852f23247fa4227852e53d496e969b01c2038c21a8433052230b413d8ffd04f20d5c60f92c5044e367214bd69b052209ec13c92832d3e0d7c9f78279250601dc6fc80e101c60a4413d969d0386582cb2582972d22123404f919f09b95a469f78783008a4ab4817429780ee0a4413c941914ae3044103820508920a5c246560b80ee37e49f7969106ee0dc41498339233e53b404f960aad235a4452b569f86ae536cb4ecdbf20b60fec8314c2d985a09ec7fe84d306be04d48f0963306e60a4aa7ac27b29e94a0e03b80e101c610ccaab928304e600342b983f0985b09ec6168c69050e2fb2b4dc29104f2) (q (ReplayFast.packedGroup 6 0x16c2279ca7114b229acaee893e89d3566cad644e581a6072a21ac27b1d823be414f8e2488670d2ca84422791ee089a161d08320963ddcb148eec844f236c16f898682bf10d40af4205869651da0afc4f30f0e47a410285ff086613a435783bb0892057c59193b3255a192430f96a327ae0e9c1d582270142026c07080e315f217cc8bb82112b4e0a0400a8735268252f427294d0844f47a42748b2302be13cc35782050bfe0eec2248787255a4ecc324861f2d464f5c1a0838f086634f4ad3833f0e6a45dc108800d23862eaa102d1e911c213a427986af02be0eec2198645040a028c050809b055221ec8cf833f052645dc113893d1bc9089e27484f30d5e057c8f4809b0142467c19f85fd0bee0564113932a840b13cc3c384e911c219142a4843323d217dc357815f164634f465b833f22ee140c2ba8207040a24d463e82c325f223ca49ad1e9040a520406081cf09d213cc357815f1a7a0cfc2818207196e2384322878729124d5c7c442c389d213cc0af8d3d12e607ca102c4e909e61abc0af8d3d067e10cc8bb81f306822c8c10282c32b7a449c4d542c3840a13cc0af84e91a7a07cc357833f0a06081c21981e1068232dc3c388e10c8a33ec49a920f070a0934161420589e6057c2748d3d03e61abc1a0878711c219142a486df0bc60e3c1d8920f0409140e21984e909e61abc0af8d3d067e45dc65b878711c219142a491e90bfa2c8c1dd93092b12204c26685030422003400a854707aa0454b5a450389e613a4357878711c247a42fe86450a9256242fb932b0866057c19f917703e60d0459188411abe140c57f89ab2b79140e28196d891c313a4279815f0f0e2c8c8f4843327664ab4324861f0c3a23844e0c131025a4c1c69e48e18d5e4f5c1dd833f03c2482c009804b290227041498341028e021c65882ad049a3e9c0b082c311c132c60a38087071e0ec40b094e311c3250c4ce8a892906238451549c1a8425b3c65b8389071e491c27c834129c629aa4d6c34b133926aeb25886ba72e361c11e8f9e8f93467c19d44f382be2c8c274835f1d89081667d8ce282bf26ac0af82050f0e13a41dd91e90146038404d80a1233e038c0e58101260e192423092ad2766021c2198b2310d604048e9816329161f4c27982ad2c6213f41c7834106463d34a238cfb1b3a262c4e083db135a1f249034bab99f623ce47989b69357057c10287870c9218748f492ad2ba62c8c4d58013042229167a6899493570abc18482768bd729142f548f3947e0b6c83c486b86e60df415643bf88e639748914205886613a459193a902be4fbc8f483bf013602848cf83bb05260cf40809307040a23cc43582ac91e704041be8bab1f4d21ae1df93a923d20284274809b233e0eec14983732c650efe0af84e923d24ea4b198309855e0dc415a422784164c1a0afc4e9077647a42fb82270f0e057c04d80a1233e17f47da8645052621ac0e64227a3d2057c591835f014617fc0e188f282bf10cc8f484e9044e17dc0af85fd1f6a4c4c33096270f0e4a642a493090bfe2c8c1dd91d72cde121c24c89ab061232dc69e84f5067a16bc6588de5077e595c6ee4cb1ab7a37941dfc3bf20f126ae33091e90bfe0dd418391a107610bfe10391c482bf0bfc11391e90bfa13a42fb8fb50bfe0eec32386450a8a073498491d71a7a0cf4103815e91e7536cade4309a3d217f427485f71f6a17fc1dd86470c8a15140e687c119625b4457142ffa3d2089c2fe84e90bee3ed42ff83bb05fe0ec41848375253223ca17fc3a52c65089e11384e927521e1c191929b23d217dc2ff83bb0c8a15142a491d702bf5b448e986fb02be5222113d1e9054a2c8c27493a90f0e0c8c1a085fd0bee17fc1dd8315044e03543188cb70c8a3d342a2854926120dd4b3985990762474c571801118fa3d8c1ea93f309fa26ac76a96251fb600f49cd82ff0fce0ae43ed8f6f0f2e2c3c81453a986be2c8e21984e904960d4cb728b23275247a4050809b233e4fbc19f81ff22ee521eb6a93068cd719ac59f91d2a75347a4274824b06a6521c9d456e589d2292c12556e389fa1fba591c4e904960d4ca438b22a3af0bd4091801723ad2c8e59184e904960d4c8f484332753134c92b820103fe4ea49844b2389d2092c1a994871a7a10cc9f784e904960d4c19f91772dc6134c26a95ff1646165ab71c433049613a49f78d3d067e07fc10083532dca47a4274824b06a64fbc2198d3d067e08040ff9177056a0abcb718cb70776112413483b109aa58040898f62adc75b8cb72c5792753134c9d484d4adc709ac00c96d589a611644fd5633ac66134a274c4e904965b52b70c61d0c3e5242b6fc3a704ed5b7608081caad970e3c908422181825b2a10dc1c7043608845f64bf397e6071ab6dc15905255b5627496d383862652995c7872a820c6296ec0c104ed484667d899c825300f42d08128a3532b5c9088cfa926b24d457f51a1acde12642508f62a2f70564983512792ae0e8456c44e9886a13a2671ca892906338a52eca8914ba0e546714fe792ae382e0868a6489d313a45354d5fadaa47a2671c77326551a8e3b986a3249531f68f483a529021bec63e8523022646825f2d5890cd913a68f484e90bfe338c05080a30f0610cc2a693ef276637e432480e101c6112430f83592d461b641d38a191abe470c75585792352) (ReplayFast.packedGroup 6 0x4ab44d184e920f126a6a6d821c934751ac2d584c7116108766ed804302be27446a685ff04921ddc6a5842f0b560874a6589a3137a236427480d7024a1dcc8f3826113524c424e8cddb02be353412482a723ce27426a6c22902be09246a694ca9bb70924021878b255a057c4e8c4e929951dde4e890d51bb51a2652a8e6509a10fd613d94848087057c3bb804304920fd410295f7038a471427443f5849208744ca43c782be0dd6943864880871ddc3c392b70776469cafb86af1cca06d40e286dd0cc2010c1e385ff2612140c59e84cd09421264b4f83752bb64ec424643c78eee4adc3c395f71cca04c432483f520f1010e8d387870d5e1b7433095f7038a47140da8e650492010c7f18591253215e4b67887c80871e1c35786dd0cc20eec021815f0c9207c430e86212dc25a7c34481c31342259c8918bbf2c6a4b1429789ad078e377295bc249040a532a959c719165926864d08966a1c70f9c26650d1873e4aca81fd03f21c61c2c86d50cd86fe5be27fdd58f0a5d25de3bf89769e43247404588d89e37087490849f1a0ee41d438390708baf175c90f4055826601524f3c15f09d10aee4f389f105753c26262953127051ddeb3c87769e0701ccb3f477782be092410e94cb0872134c9bf8e650eee352c78180d7256d3c0e124821d02be23623bbc15f010e1ddc46b42899cda3fec1449056931f020ca264777931e1ddcadf4055819e01526eccf211e063c6c7844741a86e1d0452b48ef8efe23ba4e8d0d1219a376246ec07d03950f1e4e88501078e23724d0c39f13415c0e37783ac8cef1d5c2d8428b822205e40208018850f19dc1458286a7bb1a0c3458578923f247c4e193dd0f395c063cd80a8adff469c10256fd8ed6118a4c7c2df131d4c3e029930ea517466c29a4d0f801a0fca4bdcd0f03b50d0e1a1897a943f16fc50f44a3a516128c93956fb9a92002c6e456f98bba1beab7bc4012d6d4ed69da9056adeb064c05645aba2ee16aab79cc23061d321e1f98fdf190d5bc60af8438858302d430b82c09ecf3d9c724828d1f8d5bbe27781caaddb3ed419e45ab9cca0fb45f485ab06795bae31680d105a9405e0e68b3d0d753e4e009816317f53d766e78d81053e3522145c28b053a3d7233ecbfb2d5d19de80b8f928ac719f42b18676add32d140e656e78c2e4b42b72c10107155a7e6118310acef09ecb4f5173a2e626e29e8c5352cee12a24e7d3d1139d5b56b6a83f293530e544d44e53aa6a28647294413ab1a104ab6ec15d00315b662c69168a76324fc1d08a7092874ec497e414b92862a0c0a58a8886e70c941b981caadab494459e56cf8e421c546a74a47831e060c0e542db85b6043452344f7ab1213dab66c18b02fe072a958c56d2561308e07e96dc976343943044abd86522d521dfcc23176211fc1df4ab3957a28f4559812b1521566e4c9959b13395b0e539842cad6b164458987150c095a9e1038fe4a9e30abca7882b4acfb1dfc4ce564b9dda11bc779466b8cd627ea6d1cc130aee368a93cc22924f113be27796ccac670d2c4ca5629898a299ab12d52514c9577608080fd2d4e0c32a77d4ef137216ec4dd55d38bae105aadcc85f1ff5448e8a18371116d3ede3c086dc97933edc5e4912299ff4a9c39f45d78bae33fa94ec279253956b63ce8a78804b009401680291c4951c6a389130ab3726847a7891aab2b1a04b1852ab839e4aaaabcd6312042572c102555399de44c2a99c8490be60b2aa8cc761209154262a48e98a9e309841d854e786120c427f1c3bb0d5e2c4a762c6d71d890b0e7f182c2a1db18047434f9f9e2a3e7c88690ff21da21dca348bd497933edc5e4847d22c9538e3c08e86a9a34b641ae5483a26258c2a3bc7810e71353e1dd8d4ea5374a6c4cf544da57a4e5a48cd58f00ad0b6e16d82ef1231511e1a589b2a0530994814540ba59649cc8ba4969869625a2893c02f224d3d5e4d982ef1585291e5238f5692bf16fc4af53f382aa3e9a161c2c314420f347c294791ee14ea621b842d272f015cac78bfca683283c995ccc914154c6683b8eeb090241a294ed64322854a6e17083451301286e0328a1aa4f3260c4dc8b231345491e4e383a1123d481e2c191d8a3f31b3c36a8b13226147a62ea9130a3af57dc10251af85de2b528d0d3b71f463d6a8c6d26905a5009673880251dd9462e73c8f81053641ca893c0291c7924de377948885b7246416d8936a24744ac23f9124a1cb1644390967ca0bb15b4abc5029840e15e274fd05f1cda41748308e9f1dd13ff67da930e994715dc6514f8d994216bc7c64fdb927e2964538839b1da93e2619185450a053dbe13d95329ea322648d7944c9dab24fc53595b914e13b163688b130d0139768c6918a9bbb09ec7a8436d85120db26cec27b29cd2e3ea0589e8873b0e745c74d5f8bea554a13fc2c504fd349e2c493188d8f1de43634d138ade47e249ac77d1269217e014885e99c709ec7fe4bf384f64a7210dc21b17e532c633496c283db09ec0f64c7d854a43925d5c4e1091615bc20b80170ae211a2200c1e108012c8e30b8d1293570ea4aca498782be10da4b9c15f1a4d1dee16f927885d71dec175497188da395a402c02b100907d614f81f4926b16fca8c426d84da53c247bcec11dbe0a1471248f384f627a2476c2ed0efd23864b882ed11d9140e2fe93092532))) (q (ReplayFast.packedGroup 6 0x180c2209395048a5184a31832b0ab62c4a9cad3950259396609682a50bc60d0430085f90e5e1ccc38e87290756110421d92cb1cb21324a904e599cb241e446a880d11f539667518fdf1a9e09141ab412d9cb21104a0088d520f232842ae855b025a55bc1af86d306aa0eec1489705085251fc651913d2e1104b62208e59280223542ad85570aba41e465085e3068210ec214835f09921b641aa9503077615d4b2795212d3e4f9c09695db230a029408d54019cb24e4c72c97212802110472c855d0ab6554cb88c24522ee5184a3193df085252bc1958ca30f82072aaa9c441280239642ad85570bc60d04122946327be0124b3584c32a430464aa95401888239643c285f90c0209147ef9393922641e27efcea328c22d146a748cba596232a72cd39308823964a0095211fbe0a9c615843b26fe548cab78048aa4309849c94fdf927a3794ab780cd9fbe033406883eea8030ef430085f908764dfc316835f203e081c1aa4e598882548472c83bd194610ec965937f0c5a0344153826103f231ec615924f24720d643c49400aa43110472c952108755b761308245127a45dc6f25521a5964dfc13081f9127a379402484c706b139661de86010bf21e1421d937f0c5a03440fe8c7b244a396439c95bb0a3a48e29c1c93d2e2202247844f8baa424272465c8cb22ee15b47c54f4f89864e0a47dcd4f06b10a2e0c2828a919f240448288cf1e9e23ea22cc4d309823ccc22c84890df600dc9f496dca78703849e15741ab462ff2620c0570859223e6208fd3111e365ab9ad7351de95cfe65b854aae7b232c650573b8aae0efab9cd27d291112f63b584bcae6f08f41188d88ae6b35d406b8e30a1cf074c0f081c7196e439ab99c19f24ea3e9ab98c1d31fdd41ee83d908308e241f2a91d2cb00ae45d2919d51d08e6548a5dbc57524662edab97c2ab0f0a155c2ae87391d361bbca448bfd00f610b4072843aae5b2ab4b58572b8c0210dc9bf862d1f2a1bb45a28b4322e95ca665b95faae4f51849d48f9706fe5952892c1fd058e407a6facdf522495c96494835eae47115c1225721848a0d4ca30571f9eee41fc11b8dc2a40307840e385752402204ab8ec0cf042955ee651947f0b2255eca53842cae3702740528018acab0c8c67a555392265494b2a512d81c2038c8968292a033328ca3f90192aa54f269e49719ae32516222bc35f08ae135267fccff0d255c6607b911381ea0a4a22bc5f90c020d64269917f1f6a0804a4b93dd08ae19b26fad11307f637d2b8bc77d03755c561958358ae274b2ca93c0c512e53c9e93f82590aea3c9a272cbfb06521392465d2cb22ee232ca9382ccae23299449e8667077d5c3e23d8f0a9e333c6423e90f09f1b0d547c6833e8cdb525c912866cae1b1b6c3c6570b8a5a58bab04c21506a60842874c1e1038d311e12283530a952586b048c4712c1439ea3f854a97d33dfc84e82371b950bd603e82f48ca70224329841685230eec1f682910cae2fa41f78575009a0e02854c325064e0e0493081caa0333b149ce4fe1877224f250dc01d1fc2406485490e721d200f450d570987020cfab83cca1041a4644025842ca61b0eec92b930d084e1512317c62f039958f6065963c89e724f4279570596263a8c0e655f994e61ad274dc7512bf130763b4858d03be30743b04e4d845639343a98e9aadfb06848c2918102264f9c1058b54adf31dfc543963514555ac63bf8afea6bb1d3c9ae50e18962134a35ac3e70d69118e23184672d6243824c2c6170c2a2612b49c401292d59fe30b88beaadf131c1af5423831205f40e54dfb801e508a317c4010c5d12f6ab784e3097a37eaa20c58d2882077ab3cc5a124615956514963514f5573e6648a78aa071804895d2250e710e060e583812d3d448625896fca23f1bb4ae750eb82da3ad2856c6cb29a5409e516858d0b0644aa6fdc76b24fd37ce6f490eb07fa441266dccdb1be50c168569027223e0c1488c49bd923a14444de4df3a24211c48954a85a2ca449423a915694fb540c6f984711bf5140653e850114ed13fe27f850b1509560653484ff14d54f869f089c29e271d3cac04b3f9dae5942333c089289e0e1c1c28667167d34c66988f12ac6b185c44e55dd82ae13d2adfc6ef1651547e8c2951f067d56be3bf89c2ab031d5c3af95baaa3f068493a8ae2a90b1a0c38a8b3d292d51363ab875f0ec656ea988c5d32b014b96aee830e9c833e74761816f1c814ade041837f04ed176e2ed9222a283291c29c4f1d830a4d0a107c20f08021bbc0f081c7041e08349ff84010026005478e5117846608fc7e54e039c06450488b83fb22550c4e2ee837f2caa0c4a86ad58909f537761de925b1895376e4db95af13652f3e3c183749397004c593450d8a1a272c56c4b8380e610b205dc429017526a69128736934701040e580bb019600624b4c07b1705140e5e787de843b03e43cf404380861e2c10e89a312d217dc12485fd13523a1caa0842f0c8a08141dd85ab0e7e140a4b4c9a3043a010c4d4842f0c8a09244b492e51fca35362d5820492d3268c12480430c8a10bc3c589a9098e087443e83ed1a9a1b74357969312d1353643e815f0b221b3c305831916264f1492d951e935309244d44d4b840a16ac83c480387da0fbc2b98802934709244d149d1898e0fba4d1c043085e08743c5815f0c92) (q (ReplayFast.packedGroup 6 0x42ae855835e9ddf359477b83fb1ddd42ae122812d0b2607840e3835906560804855860316462c4a855c35906560c8c821812d0b2619b6242866ca0874be40965027a12a3bd423c90a09e4f09640ab8f26a03307ec94f4fdfa53e08527d6c3d902593ea674d94a69f1b3e8ca3f4ed5940215d45274e599a8a0d626fec4c9088135fe0e68b238ab61e3252fc47f2e1d28b68138a2d1f5a15fc7d44a5d877e25c625a84b32ddd25867bf865520f9257e1dc830a92430ec41dc95208c970efc53244578b060f3a0b1c7212909052e25c84d2825b052c096907908ae1b6cb4c864b03a610c426389d107da195c009801501860104a3f964f0dda52040b1464b82965a6422b86db0da641e409683410c960a9c15480a311961234b908ca11e9a5c14ade86ef2e59192e0a590790c960a9446584572e4232841c78f4d2d21192e096814b091a192c21b80c7191a4ec233ac2e71279192e096961f0296115c3699079068210dc0638427191a3e8c7ca848d0dde5ac222bc14b20f204b422b843122ee24a222bc14b20f204b426984b90c960aa4051848d086e0fa49838457127a194e1dc96da8c97052c096864b0ca60a9483c88cb071e32dc2f186751f1624a48bb80c7191a2482494c24506bd248626984b1086e108427a89608ceb1ff40638421191a0b9c1d846538296192c096848d09aa5ca49d8464b825a052c6fe907888af5c8c1af428185c228a20a5c14b025a035413c828105520a94b0f8d3d196e115c32581d308625cc4072947f298e030c8218c4704220ecc4278d8b0cea3d343b4806503b61f8c3d5808d02ca0ec41aa8d7f1f29192e22b8281029604b43258653054a0aa4b898aac8ca7194c1224675909e1b64813465386a60aa465b8d3d2c3e0a94b89947f194610dc10a80c7002600542a3830f07620e348cd93470eb25912325c2a511965c845564457825a0a04154961f054a052c13c86fd0c0217e43c0872f0e3a0eacb8984570862132426386570232213c701916f0c95115e21b8457109e380c3b4864b955a409c35e8217048a076c20087e10af22244325867488af5c8421383879a9e0d52140c14b025a09e414082a70146028407180e108ae51fc6518653086251ec1c384c707da37944278aad08620fb46c58789056e4b8c66995c50ebe1d6426485572a66118ca5c8e031ada0efc52e43878f12328c122835303c245dc0e38de527925bcc80c893d070a0e1c0ac87590aae4e0a329c28108ae328c09682a7029610dc9658aad086e4b2c07080e3014609141a9972103c237940e3893d2de646ec32983870eb24f0a22bc12d05020a9c0a5892108ae2ab497186d91ac5115e490814b0f02091422b81fd0db2155ca81492185020a9c21b92cb155a115e37e8281025a028c0a586bd04f2085c122972103c2213c0e386d9204e4f2470181d91ada1f844488563083e0b844b844438a564602180c94912b22c8c4994281829604b418084570886052c1808aad06020aac0968cb704f20d044208929127a379436c9451019a131425584b10232509427a8f9f1be60efc4af82808887052c18082ab025a110c22bd7311559110e0a5812d2c3e2ab4131972a860304b412283530602110cb9890e688870c0412282ab025a110cb908de52e420d4c1228cb72c3e51fc6518437188e085406381cf002a24f418783890eb24ea2221c3530baa04b465b961f10825b7449482c7127a180c6f28f9708420334b09924f098a5812180c353048a0aac2ea812d2c3e1af413c86fd0c021e048928fdf0db25cbc4278e03086e1da4a2080c70c9629ccb93428192424f820a5c35f05020a9452f82a9025a115c13c8217048a0d648bf81f9101a0d6418a83b31b1601944278769196e587c1c780d506824064701902703b61f6c3f187e123661ffc3d58891011a05941d8836123360e3412f95e706021b7c2b4814b1fb237c485883f92155052e0b2884f204e380c1d985e301ca25cc0e9842d0a6a2d0c007801709aa045423684a91ada110c0b7867b257e052a52fc35f05020a94465812d0552587c1c784570bc6091422c9177065610c4063878d191a5c1436f8ed494bb1c14923822f1be11166465946085030d7c096845901c2038c050809b08ae51fc0519725048a078414081c7037a02f41ac901903fe4c1c0ac893d1bca45dc218912d09a9204e88c914b07ee44ba22cc35f08ae5c944068a5d05563794b928359025a34f4b0f85d5048a07fc19584590aba155cb9993b088b317543c692d909a6135440981cd00ae116252ec2ab08ae5c941ac812d196e587c13c85e306821754a28824522ee012419596130862031c255878d191a44c4b8286df2762396427e92a905ce3e7c5378a5d0b76297a72ccdf309ea595a494d30304c24cda22bc12d08ae0aa4b0f835f06b2091419581f9101a3e8a22bc35f0bf21804494880d06b20eec7da96cf134e091422b82010ab6540a6fecdfd06bd38261f384d29bfb09148bb843108ad0dee23d8752825b4e549c9939506f6396409682a52e4237f2148c29106a937f636d86d3088251fc651843b098e157489e842708520d547c6854907760e026f8cdfd1c120fdc6f8437b86f641e49ca891286f70d7ca00843b085211049ca856f1d463964096824528c2518c194832b0aba156c0e581cd2e220deaa90c1cb06f60732a00c35f1cb2) (ReplayFast.packedGroup 6 0x16a42ec81d30af213349ed907929ba5052161d16f2e961af415783412aba09e40af82c3127e29b452c9317021a5c5aba5c2af2aba32dc1d88781291a074c07282211a0d52361c78341101b057ca464269855e057c1ac937704d217644068b239d4641e2134c24506b20cac10093770b2e0abc1a0826907625d2c597962484d3165c1d3826906f22c8aba5c38f02be0ec491281cd0f0a5232ba4c5572a495d1e1df9745aa5a0792ba1c60d09995cdeb4f833eae5f0efc50b9078ae5b12d486756679f2a599a920c70b2482429ab95d09f0e124282866c545219a0732ae3d5c71dd92c8e0af8f9506b22c8c6a75729839e27aa50bc27b142d50560af94149feb3fd4298541598525052b93ca6b0a164a32b91d2ab25f55c7e13d96aa9ff74eac7fd51d9853e4762b8ec7510eb21cdab88c27b1b6953ae2c494eb187540b645b902d1eb55c3e59e83f2a8cf15d418393e69bef45b490848cd9bee5c7a346c6d50d9e2c4c466868d0c521c54596510d877a2ab4b4c44f1885a0204278926091ef1cb447b4f1f8db61b4c2168f95010244324e7c07f24c2177478f45c18b82273a9d3c3d128ce0912499d0791ada37941d9816d126650e2140c28114f51f2ea0a87cb12b224ce170893295670efc55946c98b761b225c4cb8923c10796837907120d207948364a17a74e285a80bc7150e42405a1c1c38324c11c8e391871724c15c2ea1b86d30db63e541c1c3830e8154be07f952eae07329c7d2839cacbb0d341c255b18e6a5c0c39e44199f561062278c4f1082d54be86792a72cc14ace2b6965ca21b13c4ae94419909e1da420c50f18dda105a76ed55f256537ce91294769bdf16ec5424de39be64dc4a9790f11bde3b746f150f1aa5e43c41fe8edd221943c68788471143519ae33591e086fb01fc1be95b12d3d5c2692a84c0ad6b0334a9156ab9b6a41e29bac75526e9571e77b83fd1ac954aea8790788a1f29c42878a6aa8d727e4a9552378ab21e32877c0490489329eae396aa95eb43bc9759236881b10342bc4a1fa27a10b24bccca712f2287a4f7c84f1b160a141d942d580920b54b75946a883334ec1d9900b1b15040e081841893d7057c57a49e58eae1d34b5a44ed93d627bc4f2812b13a5106604084ed083157869f595e09fa715f47e885851fa515f62c1857f0afa3f526becd7d1f0615f47c056d98f3a2a1aa0dc77f07bf28ac1ef8a868d9716ec36553a18b26181c9d1905d2a96174c00693a0a257182482e912a95eb506c07245c18b8216fc57a49cf8efe273a9a7c1dd269e5b62439ca07141e28344398a0287bf185c1ef5707a60e0392b79d28d133909ae13582692aa60ec24d7d19f09ca0cfa1c8c391073e26bab77c79d122119de39b8677135137deb9b8df6ac0f581c7bb858320fd463e8c78f80adcb4f4c7ad56dd93da09ecad656938b225a4ab6dc1f926fd5ae6aee924e9e7f0bec8fc495f92be3cfa4edc27b13b53c7605680311e392db65b684f4ad6323cc8fa56a788f611bc84d56a38f3a27cab49d6530d2559ce2c88bc30d1d23ae05a80bf11d5591e8fa95ac9e033c0425454cda99a420a424ceb51aae08dc72546b78d6e2122a7dc3bf2a5a53eaa66ceed209653347bb5645ae3a10b2a58d4b111f958fe589862ea5174a2c1d84ae18a7a15042a18ae0ac7337ec20a560b8bfe582a932d2650761582e3978dfcaa43569caa08848a3f300c408d51b5880208522d8c1cd0b625622876cc2914d52f9608883b488b714d422d8be49c03046ca08952099b7425423a90a08a1729ac532850b14e12a261628e0081130ee40448385037e05aa542ccdb15092a0e076847311051a368fc868c8a031a0c38a87212d2513fe28084ff1512141454148f78bf21c9c876422384f623da094c223025127561dd89d4845b19141164d1f9a3e31da05ec1c10179089611291b4abcf18acb5354bb8f0a52ea95bc74d2bcd1ad631486b48bbf177c95b52ab81464aaa9dbd3b72c1509fe0df827e85931764164554d89925532794c2a91e51325e04c8c96aa8b0ee4aa241298c6e04a2811d40f204527563c189d4845b0704116561d854a322205ec1b30179581603c963eabd301fcb1c439984f60e62af3c7592ce546de3c096a28c270d14b2346118c22184c3ec45018a0229e23bac775236d3c9eaf38f769d233c9c2b8927e9cc7398cb5c8e90851309ec1444e279d0205cc0b88e26a9ff38c475c84791d59361ea7f8d86abcf41a414d8e7093bb1dfc4ee55a3a666067aac0cdfb02a64d5aaa9c11302220062186c30f2dca0c32780c19d02a2055c2354e819e0243140b78e80aa4303d426053d38baa4f4c99854c7aa46563ca0554b98efe27f2141cf7f0506401a93bc31303990e5e48d8967072e264a080c30f061a040493b54858f0a1474b0e544d811627a2a20d5a32c850b2616487ce91bb4c4446e8b42a803560453253e19eb627a2731ce631d214e560fc8e648d6715d435993d6a70749a416843b583c2071c1da4af58efe2bd29a3ca71072a296292ac74f289926f64de876494fb29f492a44bd891e12f299bca6d05e623f2897d345048944b62c9920d2e1502160a98084a03b17441dc91bb203a0eec1938b12a24b57a41d850b1825a164c8584dfd825a37f4855511986a60914163936a9bfb164c6fe83d0a1cf465c8ba9706a163180c2ea887b0555)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac2a544ad86561b4c1ac4413886209148bb80af10f60df41ffc8f320f10df60e9815f055204b465b8fef048a4be429484c902be04b42c982a506b245fc100832b0de60ec4394871d0bf218ba1b2c5bb112a20541ff42bda3e6130c1b242bba4ae04d41be81ca82b724b450285071411039eb9d84a9142d02ce7e583fb1f6102be05980e301c2091415d843122ee039c057835302b6027c26483d3082607ec15e96ae8827027c1e98c7086075c7c83c415b886245dc0ad83030aae132439e931d194e3792181c15f076e3c7c67c415ba77a1e24218917702be085465893450ada583c95c8ce32d5502be07382bb0166038c1228359295e07fc149879b2cca0d649bb8245086245dc057803318e1039e12282bb0166039c3c48353014210c407180e10aae132426383d302b607ec98382bd81fe075eb9d8a6482b7057ca978ab281cf02cc05080a304f2091415d843122ee038c0708359295e4ddc0ff8293260e104c0ad80e701fe05640eb83b1127a0ab47d3856f257237920ebc6fd048a0d6418a917f042e057c2ab8a6f14da16ec15e84ad0b8a075c01580211aed075e0eb945b0fb642d418191528b8b3f147de84d914d112b685f8fd11c3a52948b442bda2ca42ec70b8f411f96007c15e42bb895a02cc122865306a60aec2d7913d08b24f7cb8582928577194c36d86d306a612b43e580b301c60384122834102be1a6c21b82bb2596502c316869c8577026404f80e302be20242e28ce32d564ae48e1856d186655140ab82ba8b8b53b42e2480981c635fa34dc6530db61b4c1a984ad0f9602cc07180e1048a057c21b869b2596502c163869dacea531a34dd3bd02be4dac2e293c319c6306cb554653895a1f2c05982450682057c1ac82c326ee0cac13d8ce3275e583c0e6878d2dc61cf2256c0b30142028c3e58245095a0d4c36986db0ca6012425884c507a63fd43254653855a026c051824502be10dc32991752a460b1c1309637039a24f48ed88088ca70ab405180e30ca6171423092af149a0b9c0b0884b276243ca2e2c0e102be17140e6465381c2057cb8e827d0b8b4ea42ef93c2895b1f2c15680b30146028413c80e301c209141a0815f06b245fca57937703fe0cac149930714de563407f86530ef2212c7d394bf0b8a15bc2ee81cd25721e3451686fd0e7a14c42368987009212ac6638aff287215542dd8871095a22ac34d869d0d9248ec33d4cc79ba616ec7cf498782be0ab49cb93c28f9702cc07180e1048a1f2c4c3805327be012491583ad076e1bbc25c84b709623e54b368b2f2d0a13524c3c7cb0166091467a83530da61b6c6638f1f1f2a18b44c34f1f8eb2377c9714cf99f2a33e4a9a4cc781c603840af8f1f075e331caa2949b0ae64f0c907921e9e3f038c65880991aff5b048764cf586b252bc9bb95ff18e335fc83c47cb871e02cc1a0815f054610dc96587cb2e4220348e647cb81660a8c0af84372596028c1c780e3010e09141a0908719ea0ec46388f1f263a4ae4242856d27d6311cb2b81470f965aca78fc38f101a41e267ac6db0da60d4c151815f086e4b2c04d80a10146038c07083a719ea43b400a8bfb04063e4c78f90f1297a422a878d5c10a4229cc9ed84cca1db057c10a936b268a15cc87893c2a10f0d640ff948699630eb49de83b70dde4d12638c0a307620a8c29a928b02c231c414940b3816622dc15a89e89013143c87942c382be0d649bb826994de5c4499540b3871e09140f0834101660bdc1918269058603147f78c8d03a60eb4891837125c65394a5c831d1012205c1e042c3816609141918cb122fe32dc16181d30f12341a161c245016645fc1918be1196209a4b9088f31a7a32dc16186db1a0e06dc6639535092e41e2161c6d3210d09a6122917f055e0b0c18483b126ca2ecc3c091190a8902ce65b824504d202cc87680c5191a0eb41a68379282b0b1c7ca50ed81660d4c1348cb7048a5c8487681d301ca09fc1a685571ec543b66bf8d3d0682057ca6f9143253a598c13f8cc70f024d1400994ed21d902ce1348d3d048a07840af835926ee0caca0a81d301ca02cc6bf8a6f2836450cb318da92be1506e4e994d713e950560af8d7f14de4cac62685bb19922a1a6bfc15f2e2109a61348d7f099209a46bf82c3274e5c84a468cb720f2125c24296b32bc2212a9d3c2af018a09841d88781297a1314b5a89729ba730a45434d7f855e09140af835926ee0cac6bf835926ee0e3c1a0815f1ba64736537941b0b7629b26e9d377071e20326bfc1d3086203944be82212be109a616182af04f209141348d7f1ba64e9cb988261076245bc0af80d5282a1e041e58b330bda47cc066841b0d5a073459796130dda5374ae88ead239a4512a0ac4372a461bb47ca4dd39ba644629d3cd7f2e420d4c1618269196e0914a0a81d317f64e9aa0ac2af2aba057c5fe90edabde10da6bfc2c304d20abc69e824502be0d649bb832b1afe25f42ec8ea308624bd26bfc24506b20cac9bb82c3055e0d040af8d7f055e0e3c65b83b117fa2cbc96b941529ba43b26bfc3a706f235faa0ac1d30f0a039411081cc85870abc69e8cb7048a057c0e78c8d1ec60eac42092ab01820884a5f97230ae6152c623832b246e0732134c597055e09141348353058607f41328261058e407c1d842c38b2e0abc1c78cb706825184161875f255e) (q (ReplayFast.packedGroup 6 0x417487293a32c3610b250bd175085a06fc0db81c51606341a4b7d0511b7a08dc7b848d391a625bc6e24987aa465a6c20b49798d6a5622005ce0f0016355a49bc2851b4d21ce32989da901b071421d860920ba3a6c50f48079c7a352411b8e788d37234c4bc8dcc8cfb33a47ad88d31b9637446c08dbd1b8611ec60e466d848a4b2c22c82150a96012c278436d8cda398c6f18e6106d919b66a38d87053636b21b6c66d07fa1d4c011903d1f7a3934a85836d1ed519b672d8a1b26e1194e53e91111509177621694c7272d171602e8a7c8a0f012421644199a7a03940628892882745cc4b640c381864b021efd37f0c5a391205ed0831ba20ff485240af815e088405e815f07be104c28381cf1fde0d4c20c905d0ca5141e11080af2646288c05e815f07be104c1a984192ca61a5c0af84190c1241741a98cb7048a49f410a8b272e2510660af812d069a0aac12285d50d36180a209c0e101c64f240bc81e90cfa09121efc15f015e088405e835312660f7c209905d039e261a209c0af017a088449983df02be0eb41a996530d2e182438e8a23196e0914336965c87bf08841a982a5048a5c4c2e2412b946a379205ec3df039e02f47f7812b044202bc20c89eb02be10c426494052e22274483c40bd87be073c057803101c202f404c81e900322fec122412b87be073c05189eb07be520411080c7098e21041a9812a87bf088405783df1f82104c0af92a911661cf465388f315e9104e057822107be0edc1d687810dde201a1efc0af27920ad405793c9044202bc991811914460d4c15793a72b6a44647cb426b82be5be2134d14313d10886110826b02be182449b835908260f7c1344443a6ba547a1efc1cf26ee057c65b8d3d048a067c5a4832b0e4e1c6cb1f4269815e288c110826b06b24ddc9d683df082624dc7ad826888270d64110826b02be182438e872926ee09140ff832b0826292a1efc93703a63fbc0af822104d618243c28431015e4174072850701821c749d68f5b08860464261971110e509a60af826884d702bc135893707be5ca408c43df84d6088449b8431048a45dc05781192a36073c7f78c7084d709ac49b88b707bd151e2ee827287bf08844f443798a4e1cf2135c9371a7a32dc057826b0a8e0de4646426b848a24dc69e8221015e0d040af826b07be0d649bb971126bd106645980ae87bf1bf406a81d30862149c3c28fef22ee4a3c459830d083109ae1db8221815e057c7d68937056a24dc057815f04d604646fd94050756520442083a507be1e3412282af04422d5c52543df815e09ac08c8937074a2104a4094051bf60914157822116ae156c525426b926e34f465b80af04d6151ca4083798182554a135ca17071e0d0413583a706b24ddc0af91a919f6203456a85bb07bd09ae0578937055e22cc2cb80af264609141ac917f04d60ec4195820106f25a042bc4a17815e24dc65b8d3d03a6072c0619731086211b413c821702be0914157822112fa45dc8de88b314961e1491b8a16949707341959344942f28b406a8d3b109e380c1d9876903b619543f187df1bea1eac44487071612447488d8ade941328145078def1419261e7f78652926f02bc01880e101c64f2405e81cb0132346a499c191279120562ab873c90133d3c268412b94a2298c533812b14491f2e3c0971d2b7e09f234ed64f07e10be617c83d48cdb53b47ca437d8ada15c4675434d8b2604b2186d6631b520732161c051026d02be1618a4b058619b4057815f048a0c34b29905d19d50c36057834d0cda0914161835902be1824b29878102020b1c369927685870d3434e835314de0c34336837d015e057c122937705860cacb8887cb0c12057cb8896e50e361c9cb82933e8f97549483c95cf2c2612a234ec245069a0c34336837d015e0d041ac815f0c1210dc34e946106051a763c094c70c5a012435684c5134e0734b0986ef29f50c36336834d015e057c2c996492ca611142e8869d14960c321b2c61706c91a76057837d069a19b40af96491c721a741a986090b2656a416192b92dc91a762e88f968cdb0d34057815f025a0914336869b06b245fc9bb887b2a9632dc00797388d37164c3fa92b92a9637cca3b800f03fa24da336c15f21610d36057815f0cda091434d86090e521c741a6832b1f46104eb828e3907fd0d36057815f0cda594c8fb869d196e3d8c122869b0826004c00a959d14020d3234ec69b015e057c33680e101c6182412287290e3a1a74a57832b2d9a59b4b8288f3006641e234ec413001a3ca234dc69b048a02bc336937706b2057c304871d282a5c4a34dc24503f602bc0af866d26ee0df421b80c502be1824071965325ca4b2c3168c7d28663e8c14993ab06b2095c5f8466d815e0a9412282a9196e057c09697130b8a08042c983230de60cac1be89eb25f2073c33683b08b8b057c0968413001a552a209d36b042a16b47c6437d815e0df42e2869b02be104c304878520ba10c40e982451966141c8bb85d10dde5924499469b82be104c218887b048a45dc1814653ae7e09122e2c0af02be0df4209905d2ca610c40e980c526ee3304122917706b2131c26490cf2e7614a683c827b13d9104e0e9815f025a21ecaa592f91fde0aac00785d504ee2bcc37794ba86fb02bc0af843106fa1824394871d20ba074c20985079fde057c1228cb72c7e) (ReplayFast.packedGroup 6 0x30940a287e904120eac939817b093e1324261855d1686048ca608fd9002610bc218905d06a20ef41dd8ba5276e322410a82430d350d465a180130ba644fc7d188dd066a0cb462282471912536c3b8869a84131574295873d2622067a0a2d45d03221cf207ac7850a5605141d58209014600c404e836d0bfe10ec07a81110942554cb1e8e9b0567540c1f5842c81eb0514104809d06da180401885f9052e03d47fe82a70bfe028c21d92cb056615741a88243116223546254351806247e40f484d10852495470040f5828a0db430085f904120acc3c281e117ca0ed40e3801501f603d41a8436d828a082404e817900620acc14b83ab0aba1e1429584df26ea1cf439d935109424acc39f86ef15c61f242e28bfb166108260a283ab056a051414b85c5028a0eac30085f9236214ac2ae819f02a22cfc0e0918505661e14104800d02260d4626892550982543cb744209828a17fc1d5852b0aba067c0a881c12302461408487850236568c26184a12976540c37483812dfa08241018aad0cf90ace2958785028a0eac221873b0dd60db43428e4526ea137c1a8855d099226ac41d8dfb052e17145a285d927fa07f413b82b301464e4a33eca6d16924efcafe45d995de0ad4051803102f21f2487393ff255a10ea2e2c24704522652221c55d099214ac4d5836d15de19fc34281450756391414b87850bfe17e438a94972a42100419c82470bc649e21b6c52b028a0eac72282970f0a1b7214bc3ab0a560a5c36c873d1166287a14bc3ab0aba1e142958297033e00c44598a1f26ea1cf439d84a126ce1bbc08d81e9055a0d7c67882c504890a5e1d5817902a218d450f82b4828b051414b815f19f10a5e0a285d90aba1e1429584c90db20a5c39c875d1cc632dc0cf4297828a10c426385d9099250141f7855d0a5626ac6fd88b303220a5c59389ee86b7587c05742978db2361c13441458bb222cc8d887850a562e940a28f6b0992131c36c94051bf63cfc12c9185052e361c2e242978e3a5c3c1ff41458a5617645d2855d0f0a0514089811109420a5c39e873502f6072cb1e8df2852f05142648de30bb20a5c2ba8ae32c420d6410093e6852f051426484a10222044c24484c30aba17647c68de30a5622cc5d28341052e594c21d8ae32c7a2d540e5801302f62c9c74d842d07b6014c221835b042e0db44748a07141e01743e3466d940e283c50686c513ad0a5e32289d506b105162ec8ba50cda1b6495981452d262cdc95141458bb237ec6f1866d0db24d9c13a92b315de46c424a866f280a3e345d28341021215743c284d1028a05ec38c83590396495c6398f9309c905162959351052e13044748a0f07e2051421787c5141a22bc364466d8bb250146fd8f8d1bc614ac4598ba523621e147cb87590dd61ba410e8275251219b42e2d14311d21714502466d8dd21bac3ac87570aba1e1429586fd0e3a46048d082d10cda10bc951867d13a216bc22183588cfb21cc83c466da0ba10ec33e8a0906a619b27cbd4051bf6378c2958ba50aba1e1439c873502f62c9c0e58f97085608742158f951f2639627cbc43b01a619142fa85fb1aa21a9c1ac4f93a59610ac5254ba5838e2e94a3a4f8d83223cfc78e84a10eba52ea6f1c3b91e3a1fa22ecc5d91bc6057c7b5ca6f13d223f413d87ae9e5300c479f80ab18ee130c60083ef1cc30fd483c4de38bb233e64f48a6f14da09ec2dd8cf88bb317646f1871d0e5e0644264855d0a5626ac6fd8b27280a131c4598785281e5c3c4f7c9ef13d1378e29588b30f0a39146f181c703c2010c123910c9bc71b742c88de29c8b1b3c9ae4de38dba2c4c87286451bc517662ae87850a5639142648dfb1356396c36786850bb239849ba8e631cf30a5c4f44e63a47e47e48898f3e8bb309d413785730bb20ef41a84e618a561e147228e5b0e32064433f8685099215744d58aef280a131c8d88e61085e5b84b4383ef08023f92730c9e92cbe58cc373ca6914b229b45a486e7034e469c0fc8a249cb7408439a4e459c8a39360c88cc31d1227a2722c7850a561cf439d8af526ea128437786eb043a13448f08dfb14aa09d414389e89c7b1574295935126ea130470ed4a1230937d63af87671d36439457a4df3a76610ea59fc7850a56122424a8b3e94fb009ca298a7c9bdf4e3416481cc9bd754a41e64de389421c54add8b2d09a1374ea13934d160137160578dbda1d209126d6c7550eba1ce23fbc0af2d420a4a27fc4ff2db9093e12787f69b5342a49724da7a4124fac9c44d878e7a4e34a9a4d7f89ba5cda5f8c2f30f5d229e8308ee91cda416482488a720cd15262a48bf0886f5bc421b4d77877a1e0c0e68045244a07f4aaa46198c9e03ac30c48ed869623b26a3c127271d346e05a861705c64b3a67cc34f21591ebe02e8779069e54fc06e43dd816e48d41ee87ae9903174c6404cf5874a4bea1b6c2970c121bf41b645478a8e0732675d6ff29b5331e65884cc8ea712043a94cb18d5a523a638c2af28be5412619c1e70caa01a260dd0590caa3dca5abd0591ee64184833847b0ca92d261a28a509653009ca74808c8e271dcc3894b0399c627a257fd0830caa3e1257ac7511bd52ace0af928685b311bc16c4a85839a0c9c5944a7d804e076a531c0cd22e929363b595bb08d51ff62ab96f10ff9287e2ff812c943731dc2c8843b0c12))) (q (ReplayFast.packedGroup 6 0x416a0a7c0f502c610c407380390f0a14ac39e8a19251e1cd41c783ab0752048c3a086ed0dd20bec7a78b07029d058e21880e70f0a14ac0de9627263a00cc1d58a19251e1cd426194bd015631dc3ae82f90bae2e0a07ac0e70f0a14ac07a81bd07560ea410d87350eba1bac07f8163263a00cc0bf843b09920a4c04c919f0fee092c45881c3258a259a0b1c52b007215740b1421bac4e03d20dec0e7007214ac0d093f70e7903fe01c855d0a560eac52b80fe81eb10ec01c855d0a5603d40ce8155037e1e14073935115ea576c0d0863d07060b440de821b22ee2ed419d8ce309da00e42ae852b033a06fc0738af526ea1e1426189711c79086e67182290482259a0dec52b007215740ce878501ce1cec37481bf26a24dd439e95db0db206f46bf8358837b039c295873d0db200e40d0855d033a0544b5781bf22ee05ae1ac92db06bd03d621d80f50756039c01c855d0a5605ac0bf81230526038404c8f61037a07de1ac94ad06bd06f63c284c9098e1b6450c87351b0e0b4488f972e82d700e42ae852b02d6066a0b1c163033503d61d580f5037a07dc3bb9177048d07de3bb91772b4a532a0dec7850246131c0de80f5075623cca8841bd8cae1c64811416b837e25ca07ac0f50875048e01c852b131903d607a84c9198503d61d483ab007214ac53280f5037a055c0a88cc32c66131c23283bf0fa61b3c19d86e7208903d61d580390aba14ac0cd80e1131a3d841ff40e781ea0db407340ff9b32066a07ac52b007205ac09180e70e5e1c741d580df01ea46c4b2980ff0992131c231864a81ff10ec4c680ff0986589207fc55d09a22024254938701c203fa0b5c12301ce037c2ae852b1b5e05fc0b1ccb70875048e073871d0756037c2ae87850a56057c32285f50bf6353c091887b1b5e4be415e81bf18fa130c26492cd06b2295412581c30ee2496c4694123807214ac4c685fb01ce1c7432287850bea1cbc07a91b1007215742958fa32b7655040b1819b037e05ac091416381ce1c743c285f50c8a17ec0af95bb1f46550439783ab01ea46c401c82fb149a048e97484d081cf03d48d880390aba14ac0d0819d037e07040aa81512866048c073815f0c8a17d4966887b02c61c5459690f51252010a0b1c7850e721ba47a7965107ea5d1a073c52b007206842ae819d02460554a198151038206fc07a91b10f0a594c6fa816325c621ec0fb935d1e9e13bc073974683ef14ac01c81a102c621ec091855d033a0554a198df525c6594c0e080df0f0a164438a8b2d0d26130c32b830282c7037c21d41238a5600e406f92950bfe10ea06fc0f5236200e42ae87850a5610bc09181a12bb6067443d81bf0382054406f8601143e17e4052933303ee086c0b186832d85086eb28868d043610b43af94aa8437014c21383e92dda1cfc80b41f78c023ea415940df807215742958123033a05440e081bf034221ec04395db086210bc07a91b10bc61e1437e965320ba37d463b8a1b26863d3c2168b0700360fcc1df84c711fe29ec537805d0b76037c6c98e1f17ae3842091c431085e03d48d880390f0a14ac1c783ab07521c74397965303ee06fc0e0815118fa082409184c327423d3a091d65325f211a41df8122841345d4b75862d21ee01220fbd653086215740cd8daf05f650cc7a78469029f0efc965812393da23fc5148a7714f6053c52d40f58072157429585d32306066c0ce8daf00f2488c1d595c3085e10c489a9078807303d409182090ba600e42189638807303d410485d32306048c2ae852b00720bd4a3d8415033e003c1d5872f11762e941dd940f276e092c4fc8ddc807303d410485d3230615743c2852b085e00e42ba96530756067ca81959128b900e607a84230842106c10485d3230622cc091855d0f0a14ac24a827907560a5c3009497033e1664043945d00f200c461286ed290a03ec93f8d4f2b76461c00c84ab038e079c10d806900722c3c3ed87910fce0f940fb8c93062e31e224ac0f50842109421788b3092a0ef40f38c8918a5125607a82090ba6460c091855d03965cb46128dfb082d0e06b9681ca841303d445983810886082447983ab01460ac21c0c0f50702110e3c280572442530c1d49272870303d43c2852b04120e04612836d26ea4d4457a85d723020ac416883f48703048c3c2852b07020db49104381892a4a24374873486db0eac479420984120db4a3284b120f10db607a87850a5630941b681912c090db661280f50aba1e14295836d033e4dd49a881532ba50db6084852b0a9a1bf4b03914302ca0e04221912706da37aa2e2ce690799110e8a18e7121023ffc7bb8b0100ca009ca14436da28611bc7be8e75200a42641b68d268703059483e909f200e374c9cf436da69a509a104d355024604243c2852b0a9a1bf439e8a190e6a064436f875d0dda1ba410e928904120d4683d96a719b508260b282090a32218443288671052222c451835106da420c84087f31ffd0db69318ccf214d0d464228e7d1ce239ac5b28e751caa39ec2c5864f282617249d286730d3e18442dd87748413059483e909f200e217c9cf4145a0ca39b4adc90588247044429580f50942122461281450fd21e140918a190e6a1d74375928f04120eac939817b02261324261855d1fb2574c0e58013026e0d4455e8e4c86a3311494e89e8824703d429584a10912) (q (ReplayFast.packedGroup 6 0x2bc12544438a8a36a21ccc6170bce0e621c8c39112d510569ac896887ff235c4ce899f0aa625fa1f5c64d0b3d0e4e49f839314b10db63fa812c86cb16440588b2c84bb0ef42fa85fb0c8a35dc78980cd0c8e4b2c9bf96b514c6502c0fe816109460ea495187330cc65782058c5d1016103c630096ed29b618042ff80f1155a532a078d4db07aa0f440078011291249f4377918729762ab4b3e40639eca30e40318fd706ca36cc010825d206a0fec81580f10b5e014cb099039015e293c1099031201e0c545b843659b66018c7eb903504960fec545902a84bb08bc8014219826a1162031cdb300c603c6078903480c740d481c8db303c20ff4031902481e30ff4b13902480c73f5c801821904f616343378c391b66008403181db015e1f6c3ee87e70f2603c481a8e5f0b1a400c13d802103b61f8c3de815f11663b8412e85930fea0f448198485179640c212ed003206e0abc1b240f1a00621ec81b90350b4228dc31b96590b85018e80a813d1dc240d41fe88b32049002600f8005846e2f5a000d05506da3f747c3827b043200048618589000a1f6c0f69179215e22cc77f400580c642dc1f58f870002430c2c4836d1fba086413d91b30fce211407890b31666514421090af202200bc2e48b6b04ba39fc0028009245a48c426b88030ace12ac22984b121710fae7c38001218616241b68fdd043209ec1f58e7f18761f8c3ef87ab11120ffc85b88ad16110ffe1b68fdd05724044a2890b308c643021f5c36d1fba0ae480882b700c642dc4c782a32c85018e00090c321823e1c20a8f8704f61e5c6ea4001800242bc22190c0800321ec7c38e7f004e0db47ee821904f60fac00090af0b1e07b466f87e320221eac04883ff00c6263c95e959c80030fac13d859311661fd497c8eff217a11b4242816f217203b400043eb81ae37521b6d05506da0bcc1f5436da1820db4857844387fa37521b6c44321860fac82a8dd501ae0db2221d0c1088642cc231c3fb1ba9110e2318b33216e110c6ea44639f0e415486082310b0609ec8578b0f0fbe22248f583f7216e473c85943eb9baa430482a827b1f0e1e5c3f187ab07fa0fac85790b70886430c43d8b091cfd110e7c390c120aa09ec3cb84158fbe222449243ff9cfe3e1c58490b687d70ff41fd90af166642ca1f4c6af1f6d0e0e270805686db21ec73f41f5987607d43ee856528f902ee0c580bb2d990d9613d8c18860756ecb8742f98f0633a217ac5d5184e4c6a16ac27b12d90ace2e485c720610a5e0e68b2d26ce068a10dc039179e110204bc21b014605140738039012e110210dc145088d08267328ca11a0505162ff8039088200e40e780a313d5039e0a280e6831b536c13540e7831a111c2ca849d01cd06f6934948a831b0eac15a83ab2a2a4c720b1d71d2ce1054ea8a803909a905160a292f8829f1d3c8ca4147807211020a2c87b2259039e05283d6812f0eacb3887670c462bd430f824b056a06340c096b7008500e63c280e7012e00e40a286850cfe07c20a2c0e7012e14ac3c293b30e6903fe09a88088073025c0af8f6b01fe039c01c855d0f0a14ac1d584df033a4d444e782ac81ff025c0738785255903d62c4897a812f039c01c855d0f0a14ac07a8431012e06840cd962f037e07040a9815701fe0f2cb138a19251e1cd4ae9938d085a0f6c0a292cb1912450c53789f506ca274a0a2c4c9098e048e1e883d30ada343a07fc0390a56157404b819b02a2055c0a981c1037e051c0d0838f2c5e1fa407a843101ce1e1407f84c9098e3b74232928f1b0e0efcae98123029e281207fc0390a56157404b819b02a2055c0e081a12c5e1fa407a843101ce1e140a284c3153e03fc8c181bd04361c640b182091911086e0e081bf143229720decac3158a2fc448541638e3244a410494f924660a5a0a2c0390a56157404b819b02a606fcb1787e901ea10c4073878502c611b466181bd0ae615bc2bb86250dd6485c930866f0d7605146088625037e1784b0c8c89253a19b20a2c0390a56157404b819b037e58bc07a843101ce0594024832b085a110c9658c89028906f623680390a56157404b819b02a2055c0df81a12c5e1fa45f380f50862039c0b280ff2306048c644814506b20d7c0de820128cd06f63c293dd242e15c47a74163807214ac04b81a12c5e1fa40738785153e27a407f9142829f1cd41df86df15862a9451e87f91215048e16a9174812f03d407380390aba1e142958163029e048c04b94c30756137c052819d0e7658140df93330dd610b41f583e92b4e4f74268409781ce14ac0de935115ea1e1401c855d033a0e0c07a851f2c0a06fc216821b09860b54264814f0cde10c415980970cd90ace01c855d0a5606f40ce80e726a21e1457a838319c5086e29580e7037a2bd407a80390f0a15740ce935107064b2c07a843105f600e40de851f0a561e14073873b0dd211a4b02816300721574295819d02aa147c07a843104350a5e5618a3d158a346c485421b991253e40f292332a5906f607a8163037a23cc2139078837b03d40a784311dba05fc17d871918ee058c2ae8785039a06f410d8297090e30941598fd92d9a04dc19a832d0486569483c42b3a2ea322483c4297829e1c643c281cd043603d476e84d084371e142ae80f502fe053c38c81bd1dba058c25989fb06b229543bb41bd896e) (ReplayFast.packedGroup 6 0x1804152830106b604b41ea800f04ee1bbca3b835e860303fc6138d3d06da03c41528dad1d36180415d85d50bc60c3c3a686ef04ee005c511879f2d1e0c04411824b15590c3e39c94770f0a092c0e18aad11910bd63e3893e84e745f42bc8201061d03fe2ea827306da0aec07f82f51446106499880f10dde51dc2ea929704e6004ca1a8781268a309c34b8e8713be33ac3f4c593114d0bd617a80ff01e217541398013286a417410a822113be3d3446442218442091a3e3ce271d023a140b68f048d2f1bbc3949345048d0bd60e982f481ff0db42ea827300fe590c96b80170f9e50d415d80f1144610641f4869703a6072cb24965301fd1a5e2f180f108320fa434b943508a51a5e4ef818c883303c4a1a85e3068202bc4ef82f503a65be21b6c41906da0eec2ea8273002603c42f182f503a6417422989df04223d344cf899d2dce25fa1b6c41907761c9c38d8733184e03c42ea86011f6a155c1b687c68833309cb0f84190c021c9c38d86970a4e125c09688f70baa176461387c79a7a5c1477e45d9a4aa176234bc55708324be409688f709a910662ea8273002e1ccc7af93d2857717540e78697028a0aec61393f304e64cc49b083a924ea126c6fd42bb8d2e0514a1a80390f8e106438d852d0576269cae594428577031401c81cf058e0aec26644198d2e0514a1a81cf0fe20ea4a1984188f8f1a5c07887c70fd11fde47996a88fe3031434b8145039e03c42ea93c11d3650cc64b82d28fd3323c0e79433192e0ea474d94948f8f1a5c0a296530e660314a1a8c8f2866027c7468fb3196a49f234bc6971082182234bc1cf0baa309c9f987c727325ccc0cc860328fe328c304834d2902092c7c885570a5e4b741dc96b71ff64c2c34b80f91cca119a3e3c5d527e6309c9cc95fa81e3164422285910baa0a9cb0f87c70496070c07891e90e2a1c840a283d1034604640e687e9281235b23f4c4272a4e3a8a078c7c70386092c5bb82a7196e34f42c885d50c060a9c2c885d50d0e1a0c28080f10fab03148c647c796ee16442ea812d29c244c41e8871510ba1404494436d8c0217541b686ef04ee003caa5812d29c50db6a3b860106da23da3b7d62702590e663b783988f8b031463d47a9944649ea3bac87b02591d8e13d88e08e9f0d043bf89008dcf1df43b98adc8dab0ad4b6f82ae8d9310843fe409181221b2479140df8c1210ec22080df015902460488d7a8813019c61d84090b8e0a7c53e850929d51b162c1883d105e1f944438b390b7e47aa048cefb012238dc7a4887b1e9618dc3628ed281233d2413d801d01ae1b5479b806701221eac3f187971da51b962c38dd68dab3d241fd8b331e591b266bd83fd1e911b161fd87f107fa3cb42e38f2316663cda35dc42128f51ad635a84c7086d1ac62e984e11826530400b8469160e15c4393864728791a6e3888b99085a1d5cac5468d8016455c1fd91368cfb12c4756466d8f1657d2331d6a5231e0fdc3d4465d90fa2f0c30593bb0ba6116496596448c7b25e4add4611945e24122ccc1e1038e50b4025804f1d19154e2cc85fb048a1914b4b824b07aa003c00685530c2207f46af83588c231e0c2ff93ad04ce4f822ecd54109a51666122864503c2071c12585fb0bea5a5cb0685ff02be16bc0fe8e608aa717fc2a9859902be02b4296887b1319154e32285ff02be02b429685fb0bea1e0c2a985790bb23e8c2d682448bb317640af87830bfe02b4296855310f6029c63b85fb0bea067431d815528664b3430896cf0e2a44ba308c52d033a18ec01c92e926ba3c0425884f10871179e3438f088bb321ec2ff815f014e02b429682fb0f06062c2ec86871dae3c222ecc15f0bfe02b40db85f50bf61e0c43d80a70072134cadd87152b6636dc21684388baf1ac49ed459f837e06dc0cd458faaa613522a9c87b014e54c214ad1e1052a3992277c1a112590e162c880530b5e0fcc25b83f128c61b5458985790cba198465e862d172d0a1e2508093023200e457d40a7806246fc277858f014e134c14380ad00d206144a5879a814f01a414380a70b1e01d40398031237e126c24480132d7a01dc250849f0986156c2ae954d0f360c941c280ad007228d4b6a8de4850f029c05680690b1e01dc01891bf09de128424f849b030a1e6c143880d0c8a070c12582d5119210bc7944287aa2a330c2a982871421163e01880aa89df13142648069094200c478e80ab088210dc0e293590c4210b4357804926263d34277437b93e24904b954367a57241e214bc04920f107b60c9873c83cf1d3c3ab875f052d01a6ab680871166079c2c7836700d207b4636837b18bd07b60f681910b1e1d743b387550ec6333469f41ed8b1e07b445985991956021c3ea8c7f1a5e1d543ae8739077a167c48980a30bad167ea1b8609187a34a4384859e8baf32ac3aa875d0e723f820f6c8b303ce0d9c04380690b1e071c0f687e3105609ec0188c3305b211b423d94111a41167e0e383b9077a0ae41b18a388b33071c0f082450b1e071c0f08d331166010a2c7c58f077608142c7947519362c941fe8cd48b1f507c99281c68aa740fc86590c50e0e432217ec27b237239dc14f909e829b1b9417e814c8a572be419f80a11a7913be1a9899489db13a40af950689bf2a1c0af89008967120ca1d44a3a51a29aa24ac07b1bdd118e057835e88a7)))) (q (q (ReplayFast.packedGroup 6 0x1a5c38787550bb603140af89730dce46bc965855504c221e41c9882125a51d762ed80c526024b8c151839310d51d560af827b0e470bbc506470f8d2e1c3c26480690bb609ec4b6973103a60314a40891d1366404c98e810d1ada131c066470f8d2e176c062827b12da5204b1995bc8d2f265417688fc8c5718ac34b815f0f0619242ff8f6e8d2f26541778a6c8c57176c311862b15b60bbc4dd462b8bb6189c31686230c5623cca4886970c0204b41e884c9086d1a5e2ed862b0c4e52441a0862311e61d6434b91b709fa0e3c1d583a70aae37dc61491ae8cf3130c4da45e18bfe59c22edc5db02be52c22edca2505c229b22e6c3530495170e4f38aac89df22dc41184ee8ad71bbc3a0454780d2118421084b3086e176c7b084b70ab64982259c421100511e621b81c108590e2e27c9656863735ac78a831b07fa3c2a18dcf15071609e416e8f171d8635ac1fd87971e1a1f7c59988891e1e249477542dd9e2a0c6c23c887b1c523bac13d8d6b01ae2ccc7878ec316121e9c16e44799e1a0fec6b5438b91e63baa18dcd6b1e160ff478a42cd84c20b4416681fb0eb20c6c8bd838a877b17fc0b143bba5aa4e3a1dcc06900665c0218dc261055509be83e8587213d09262c48583214507ae10b81eb1e99087e03482c90a8d07261378741058e30420e0cab3088106e69b7814080e3173403840eb80ce1c3a036c4c506b101a66de83bd00da072446a821f11e603ac03483b90372070412485ff2a96003ca4484971b5e0ec2124c1c900da0ef46fc88d4843f01a443d8df883930ef403681c782be2ab2075c06d00d20ef40758dbd11aa4c74b0f40eb80d21d9c3aa88f880db071c5f6831b01d61af40368c4b038e078449440eb838e31942d08bed0b0609245d3806d1896087c63694c5189200ac90287dd0f26170c3ed87e701d601a42ca81e1039206e49fb86d9163609142b58b63007a2dec471874b1861087e5f68249174e00ac03481c70b1a31942d0821f240a1f84448847918b650fc624864f077619e423f8c5f2a923b1c63493b714c227e462b43bb84922e9c1dd847f18be1af423c84b318b50eee35e8249174e071c5f68c65043e00ac90287db0ffe11e462d943f1892322c64f80eb0fc222442c6806d18960eec3b08883073659341ae4479838e2fb4632821f04922e9c01592050fc61ef43ed884500d2193423c8bd7107e475437e84d70a12059464c8c5e849322cc034406d98ca01a4036883b068231b4a07947280db2e9c09e8b1a80d35a6403481c703c20eecb6281c703c20ef412480432c3e2352034c08700d201b2147c65f185d06662ab8499099a1ff421386c90aae126425884b9096e0f9c391828f1a1206649228b2d08821c5c29790d50b224eca0ccc4990126342414783bd077606e41dc875d17421cb43988097236e50ac2f094372b3e37ec0cc47238e462e4a527c59125322cb2526c4b129391b3606b931e892312443664919949a3c5c71a81731e85023606b808c85432464939407180e24df204ac2a10b8e019c924934d01292936526817102da3ada526ce9502de441a51cd10522ca1c248b14a2f945e05c40b78e92945f43ac8824a298c9e490a50dc17102da3ae2504c70b1e8517ae2c285eb0cf5281e23691f52e9245aa502cec11dee08dc6b249f99756122c1eb800f0022368a001c00303bd1b5e36b878c93e35c648b849ef818658724e7c27b21a110262c48408892b072424a44a7806a129a4c6c58723d525ee0348f1c86271d3418944a58f0a12924a0c2c71281032e065953892f3012c544496b8eba4ada319c2a90c650d362fe834c8187057c061494b842615d42b69383041924b6623824a92270c9c7c4490b87762af2470d119049513961dd84e491bb173c80e428b80620a2a469d721049522be8d09142915b5184900487380d24f2242fd5030e79175e2ba85d686271d64189485da22e3e3a406c5912d9d202613d918a8c0b057c06191bb1f4a18123fcd6db06b11fc6377852d0752217234bd5a72a6913ce3439534894b1bb4a18449382be0ad406182aa88331b646e2436d8f060f1a0f8c68303e10c3e01a849325690aee790896c84af53fc12b809108e63aca12bc47108fe38ba07fc4711ae503c68d680f11da611cc7e440f188e211fc76540af815e0d52061c30f03a603fc06283bd057603c41b6905d2ca6330421880e50186155c8de943304ae12949768f4f08d2075a1b6c30f03a603fc1538fee861f03fc27980ff058e10641538cb7061e0db41308601018a0ef415d80f10baa25cc2ec89a70d2e538c0e194db1bed1a5e300812d07a20d7c24284c5023e5ad220cc8f308320db61b680fe88330c3c3f882a50c0203fc34b82c7083232dc06283bd01e217542ec8973134e1fe402b86ed023e51dc79947f981fe0b1c1de830f0baa18048ba85af203e536c1af85c18b82418a3f8c0ff0d2e1754b24830f08320b1c65b80c5077a0aec4b987f122ea584c3e389a7023e212c7c547f1a8a241e23e3c4b701991a5e07f937f2a4e106618780ff057603c415380e30186417420c84f3a6fe10da20cc3bd08a650cc37780e3018a0b1c10995cb09a60d7c5de436d877a03c4229430f81fe0aec30482610bc613ca07fc0ff061e18221adc24b2da50c3e18796d304960c3e07f85d506030d3430140ff984e03c42ea836d01fe) (q (ReplayFast.packedGroup 6 0x3e0414e90a2836301a44f8415980d20d94989414184f627a42ed825b26ee18e40a083588293160cb3c41418292176c420933702b20d040a0825b0bb654f43ee9347249629c20acc14904b6176c36e86968283052434b806904c606ec0ac81b1024a2064450881b0f86096c2ed86230f0e532435487dd039a178c9a386df0d461c4c0a0847f14c9098e03481bb03622064450814904b6176c26482cd0c461e1ca6486a90fba07342f19347086e1b7c38992cb26fe13f413182a5286607ecaa981a0859b1a5c0a441bb94e206c60a48039075605143c094c32a2e29ac534881f10ea30345324159903e21d43aa814902b22a7401c83ab028a1e0454b94c32a2e2a546068a9082b31dcc40f887510361f0c3aa8159120e351c2aa8a93098e2a5a0acc679029305640a4875514a105260ac82cd06de057c0dd86e70bb60c741b4834f02920c8454e8a9b277e2a4c37195f30a821a7c40f88170362500c407864286430dbc0af81bb059a1b9c12d85db0642203c40b83c506821c8a190c36f0bb6096c0fc8cd3049a0da40af81bb059a056418e8321069f1b9c12d85db12b225744a4895b12a65b6c1a789390a821a7c4a793cb102d0da61b7825b0bb60da40fc8cd304c229621b4c15914a10c760ac836f04b6176c18e8a5904c2334c0fc8a50863b0e2c18e8159059a0dbc0af81bb0dce096c2ed8369078a252440b81f924ae203c1b58cd286d30e2c18e8159059a0da41b7438b837629c21b4c14904b6176c8f1881f102e21d43e6880f0e861edc1268cd303f22a6c548876d09862a5a18ec25b0bb60d049ca8a5482b30b341b7815f03761b9c2ed825b068a0f1440d88171016203c0ac831d049a24fc52c83218f6e29c218ec5db04b60dbc1a2815f03761b9c16683c51036202c0ac8aed06de06ec16685db19a6096c0fd80a101364c1c18e85db068a057c37383c51036202c66981e106420314071806903961834533431d868a0dbc0af81bb0dce0b341e2881b1016176c66981e10642096c0ac836901ee0ec418d893f2c52382a0acc2612606334c3ac81e103f60c7417b838d02b24c1c65b42cd86de096c2ed838f059a0e4a1b4c34506de057c0dd86e70bb60f1440d88171156203c1b4937f19a6525412682610c1e0e2c35085050a362534a03894e8a37057c3db9133155114160af913315b90e2e4ad8adf0f6e2aaa1b4c1e1155e29ba0ddc369062a176c12d836f0ece0e4c0af893f14da1df45a48125078a206c3e1880b03760784557832114de299c2628e0b028106ee18a8b4902be29b43be83c5102e203c40d88ab0bb6096c3b38a5919a6525412680c30ea21d6497e8a69037644cc53741bb84b6176c3ae9535297a13f470581ba86d3176c12d836f0ece0e4c0af8a5103f21d5466994952c2a330c12680c30ebe0da44ac895b129a2a8440f881710ea203c79292fd12ae25546b384a50a3a57548e8436986de176c12d8a5103f2334c061824d0eaa330ca4a87670726057c5368a6f14b22a840a4881f102e21d44078f2506d229ac17b8d391a890dbe99b81a584b6176c31188030cca069427e836f2db607e42f08d851a26479cba081bf038a032428d85fd0a0a4ecc1c5451b80d213f47da968b23a62db4b2b878b21990dbe12d836f049514162fe866c86df200c1ac41a58cca0e4c40185db0a0a20ec43585e10e1e176c12d81f923ce093449c8817101e0694468894d12ba0174371938b2395069649c8817101e176c12d81f923ce09346c281bf2e82069452c814925fa0dbc3db8ad30dbe146c563486b9006295441d85050f16176c12d866507261de449c8819114221acb268a8d12922a7495685e327f521ae2f085da9077200c537470f84b6176c1a08e3f14a9141633288030c62176c13d870f0bc21412387c6650726096c2ed883b2c9a1c3c54b483b8cca0e4c4018cc319f5199612d85db04c24b2c21b878b255a17dc2fe862304c24c048f381bf03fa15e418c86650de5200e034825b0bb61b741a087dd0d52188c3c381cd0dbe53242f1953d14e224fc7ed93d90992299236ec0690d5253243c386230dba1cfc98481fd04851f7603494c90bfa1aa43118787039a0984ae481fd23cd1e9e1ac879380d23e523b3c3a705991d76342867f0f89178631185e08eab096c2ed83530d5e4c9c3919336859b03141664723a6f207e4b3d94948e1f5b6c21b46a58a46133234bd33711e619e642085da8c73092c12d462b807210e229bc25d087114162828ad6858f40649c0425b858e1af4a6d869704b614dc67d862b0d2e3392315c25b0d2e176c21b8441018e4b2ca4082610725096e3158697058e1af42ed890319ca03140e994db01ca5204050809b29de096c863839304c2232c3bb887b28a9096e34b862b1206176c0e982c70d7a53bc21880c501ca536c67282a3055208ec46590df137226c43bb863904b619e498e469782be1a5a315cb5b058d14de8d789b68a0b256c55586a515bd0b1e16389bb0a0a0bb448a4505858e26ec0af82ef15b50b1e31586970e1e1c8c3b380690eaa18ac34b870f0e463d342ed80c503a610c4264973122ee404c98e809b0eba5084163815f0bb60adc13d80611ada362c6f88f5109ae14dc705895912ba25442df85051c2d1d5631586970eaa1c3a391c5db02be09ec42087228ecf1c3c34b85db0eaa1d9c9bd875c8ecf) (ReplayFast.packedGroup 6 0x9644598bc117362ccc1eb42598102150429e8cb9177612c412c8acb094a2b3a117ca9b17f21c1c013829f18a22cac9c2853b0a86150401f822f07ca15945234a9b91662a5e5ec83fb16150f5e5e3829f0fd5040e040895b0206335c1eb846d152e34ac23f88b317bd2a5e04087f5238617b42b88d3500222d3468e846709620fec67b43d78102040c66b85410a7a2a6c67b8b331a160f5c6958557092e2b9c2f684b11a390f5e033808112b6150c29f8a97080a2f7c41c8035093e22141eb956b0ae255d254dc0811a6a0fec5a64a9780ce150c29f95651529040e4ad858b01022a5c67b8a9b1a3a12c40208d0b0d6211b423d94451a550106258842107de2b84081855d00812a6e0408a9719ee256c2c584750d6255ac68588850d9220a46678d2a952f02041fb8d34952333844fc8cec93bb0a7c3cb440b8a7e14f4270855715a102062058081131b0504628423599a20fec59540818102256c2c5898d0d6211ec11a88a98282318211ac95b0b1602044c686b108ea22a42a0853d046a2f342ab8acb096212f65ec83f7178108d64ad858b010226343588475046a14fc29e855715222b440a08a970c8a319c62e84bd13b92a5e54891f70c123b5c954498d931a2e341fe8b049523191c39386088103020454848a9810222a4548c14118b122a64ad840b131a08d40408a910afe2a4c4548a9b08fe332c2ab853d152e314254dca93153620e4ab44a9b95262a442bf88a90a7a219454a8ccb18a2155c54bc27b13e52a5629f853d2acd2a4e0a08b6495232e345498a911a092a4e2408cd0952333442c586b091531204358440b846a102c4798c6688170f64205882b82822ea2205c95b131a020497c846d2a96003c0068593046a38e429f853d1022102c454882b180655fc60448a98a7e14f459a957f168120ae29f8b5f0fb62114acc882b0fb620bcab4440b96fa2d745828b5f0fb620bc1fd840b16f22d842ea844504ea182c37782d6810308d44ad8a910102164c4548c6713ba3142040c5d30c16319c37e8b1d010231441ec92f9090a2ea45f7846d00123172548c23511e520ae2428cfc8d6355a441a8c348c7b1d9c31e84e72b12138c2d788ee846b050411a44b3896212ca11ac98d046a256a11fc7e510d108d65b28bef0b1a009c13c823518c220446288c050fb61f8c417882b2ad20f3462c846d08ea1ac462e4235aa0231442c992f9241a11b45d4921310ed08ce1198b11047e303a119c23504662d1a50ec47b09022f4a4eec3f718a926360a08c6710f631441fe8b1c8ebb08041ac408187fa319a03ed5c3084201f4040875d086d25de40091ab1319256e0a08c6e91df27ec4ad434383424614944970880bf0d0c477897713ba287402f80b52c2d21be02e932110de04fa546c20503e6536a544c79f1f6d2a1e5c78a6c950b13d42128b6c88c31d6423094b494fb050453dd74914c920ce41983d294ef5364935846494d329741f683c502aa4942530c78b0c91297602083ee92a32544a7c4a5b9b8a090252cc60d288925467058950949f1a5c38740e58a6e00c4072475d8aba1d72525d1b50489291e2c492ef03b51f4e1f783ed002a1f4c9f340afa04e02bc77984710121285e902934e863b07f418e49f19f8605bc76549e79b7e3dcc83380210b1a2f5c0ee905f0fc24824448951881ff494c04880ff1ae927962aa84c0936725a49c649af8c3225ba057d02708e611fc84d406980d202ba4d3c069149d0886034822083cf01a40f346b180d21ac231ec0690c790476034811c8bcf01a42f3441580d21052229c06908a5118e0348462817701a405d496980d225a2181c06906050b9603482e4934701a47c9497380d23872499c06912650c36034830c8f9701a43e5497180d22a124aec0692e1d110e034844286e701a41b943df80d20f7a4adc069142d25660348a4a92ab01a467f495380d2599a4a7c0692199253603495c0929301a4b5b493980d226ba497c0691aa116c603485b0925b01a44b8492580d25c02145c069051518be034862e923b01a489044bd80d212f2489c0692281241e0349422920701a4b8248f980d224b210ec0690439238e0348f0891a301a474648bb80d2268a189c0690625228603496f6912701a4b6a487980d24f4243ac0692cc121ae034969e907701a4ae9481980d2308a401c069148d1f7603489e48f9b01a4b6647b780d254223cfc06917611e6e03489128ee701a47d1476d80d23b123b5c0692cdd1d9e03495ba8ebb01a47b0475580d22cba3a1c0692a611cfe034966a852701a414942d780d20b5a391c0691add1c4e0348d068e1f01a474c46e380d2527a36ec06927fd1a8e03490f48d4301a480f469780d22fea33cc069197519960348d1e8caf01a45ff464380d235a2020c069008118e60348b3c8bc301a459645db80d22c7a2d2c0691625160e0348b0c8aab01a4583454b80d2269a2a2c069125d14de03488ba8a3b01a4449451b80d21e7a282c0690f35137e034876a889301a439f43c580d2195a1c6c0690a950e2e0348544870301a4224423980d208e20f4c06903d1073603481cc839701a40e5436f8c46057ca9d853729910dae03490d286d301a41c0436591e6532a1a7c46700d24a9c3b54321838a1692080c1011f490c76aa3918c859b01a4872426380d2501406988ba84b752cc26f41bb84f6))) (q (ReplayFast.packedGroup 6 0x66434d439ba61614f4553802d0cde1d1c0d487450b6a577456c817582ea255a1c1c53f0a7a2b441b4c02d09420c3c084802d0a8615041b4839b08620e0c55a439b82120da40a081ad035e21bc2a0890d061e00b41c1c1192362131c34843698282150c29f81ad035e2adc218886f121d0c3e12c830f06d205042188109005a06b40d78541070600e434884c710de24321c1c25902310da612c8119005a0964187803919de58e21b1c03902310c3e2a1853d157210840a0823f079641e20bac39b02e90966250802c84a30fdc11fc02d2c4e2632046c27b003a02320bbc4730899040e065948881e70a6c5b340818cb203cc9f24047ac4e00b201fc199005b040c549802d047e00b4040895b1d8e4c74242803f008e345c68e8d112ac60f5a023c95b2ad621343f28177008e55f46924177810230545af8d34808f2c544ad403f805a4c74763802d0102256cabb8b4d162a2d02016c1030102256c016825106c600fc236817716e6335c665847f08e22eec6628bf9008e1f6c9018d611949011e3c8882f008e100c65f404781f600c48df930509660ed465c8047184105de01f846d06c600b4081808112b611ec23a8a1d1a562e1c6888c0902ee1f6c41783f9080611520bbd2031ac232b201fc02d007e0d8c011895b06d20fe442281772ad602044ad8259061e05046354259810234ac6888259096634021b4c03f06c6008c4ad858b104a0f320bbc08112b633b41878cf6807f094401681030102256c29f853d16e6335c66587072ac632fc01f87db10c2145c0b29305015a2eec13c8176807f040c5b9895b0102335c0168ccb2ac632fc38382510a7e14f41c1851702ca4c140568bbb007e09e41b488a48707256c0408cd7005a332cab18cbf02062dcc1b1825110d2219c3f288a3007e4c140c8845e807f256c422956b198a1e440408cd7005a332cab18cbf06c62eec01f84b3197100fe2a18541007e0f942b388c686c70d8c59543698fca05da1b1c02d12b60d8c23d8b4086c700b45a08b110102256c017830f169909462058383005a040c040825116e6335c6658bbb00620d8c1b493491989117eab98bf886d3256c383853f0a7a55ac42388630a2e05944394363805a0e0c128810316e62eec07080e308da0392128c10312b609441b1847b08ea28745c38d1100624d221b1c02312b60d8c12c80e301c20c3c680854707f233b2187c58b061d09460408bdf0102040c5c88c6b04f6256c695847b00620384071853f0a82094468e91a5091205e4a408369142a117c509425192b60204695847b0046162c128956a8707102c09e840b02be00b4040895b0706335c6658c9108fe37146288cd10a8214f431b823d139a271426189c88707007c4ad8109143a162c040853f079a209442283f92b320e0c4ad858b079a20a443282591642344422acd01008233b2205c14116390d8e4ad858b020602045c88b87061f1714590402d805a26320bbc87717f100b60bb956d08161b2425e802d0aae02044ad8481061e0d8c1fc8b4d25862cea1b1c6c90102256c67b92c306c5102e016855712b6102c22a8b35178e0fe42408ce109164b0c67e448b8a8214f424184b115cd115601685410a7a09649618acb09022c2c5e683f92b09102e0408b4d07070ff469a43638aae02044ad8bc119ce33dc240830f04b23382016c023005a2c2a0bbc10316e605dc5ac810301022e44016895b090209645be8557061e4b0c5c0430f8a7e14f424184e115d10966201883524bd05de081808117222d741878b810aae05dc5be85c7080620bc443825882ef123c2708b9502ed0c3e017810301022e44961895a82ef040c5b7848f0a7e14f42708383278e05dca608b610cce2da426f83630ab22ac212cc10301022e444ad9571175a2dba11fc46d263908be0b791c103dd040e4ad8103047e00a49618a9f045e08fc4ad81030b0a1ac429e8259061e102c5e3848f15f90c3e0148585079a20a44328b21105a1f943588d0123da0c3a12cc95b020608bc11f80290b0a0f3441687e503de20a44328b2104b20c3e2058c0884b300a42c283cd1052219459086b10a7a2aa4680423f84b22634187822f0206256c245962d047e2e6c5e98707164221a443288670fca222c4518a310fe61d8418d8ba318162eba11fc95b020608bc187898d04b2122cb16823f0aca08bc081808112b6150429e8707164221a443287e5111607bc3f98beb00ae11542528aaa847f300c6808bc7164208fc0f7448b89fa27e424583d107a634142b88b350022119c1fd84b1152109664c6830f045e040c4ad825919fa55ac42688470fca218c5908d0128ae2f1c0f78c0284b32634117810312b62ccc55682592ad6213442387e510c62c8424b849f181207bc5e94aad8bda096668b8259167511565638455159d2aae5558ac0861f08bc4ad8103061e2632555c53f0a8214f4565845515a12aa62418afc861f150c400883910ca2c84442956b0a7a2aa4688830f18112aa62ab849715810c3e2a18801107a1f943d68027053e07bca258bd302ca0c3a550c27b18a12a7e0a08c5c808f150c2a08046845f08bc4548a9d8aae2a6e29e8a6a8acb150c60491ed0fb620bc4008d01166614ee6768d2507f62d021ebccfd166609661fd8ce6845f11b44ad847b08e211fc1178cc511662f32117c10312b61c1c2c28543045e) (q (ReplayFast.packedGroup 6 0x550c0af8c8106b2295424387f681cb08cc11680e10146073c0af803901ca07249b982470f3e2dfcb49424791e6589211fc27b0e7a0e3c0af8db528d63c7ca9a41c9845a028c11981cf1356038404c803909aa1e0411f817f26a20724581423f845a027c04c80392e860a4a119c22d0a5a027c04c80e114b22342116c1cf007227aa0f6c19103d9076613d900c835f297c78c417782824d020bac6230d664644021413b8c6e3d0a06cc609170a2a2426a4047808e164495c80470db2011c06c80430b2204ecb9e96330eed04ee2ea82a70d46010a06cc0470db2092a05dcf03086d011e43d815f008e31dc322878701b202ac018813b02ea02ec2ab84c70aba10bc264836b13a20efc3b19078817704ec023815f01b202ac018801b0c8a31dc43d80bb015a059417d81771e9a3b540a081ad919a3d345ba896f0c9e41e4ae3919709020c54921417786820b54b3e41758276011c43d8175086e10a4068815f24b641e20bac04702be036405580310c8a21ec17d878702ed04ee023815f01b202ac018864518ee21ec05d82fb0f0e0d4c122813b02ea05de2ab84c7099221d4325417584fe116421b80d11cc104ee0af804710f609143228c7701760d4c06c80ab00621e4c17d80ad0f0e04ec2178177099a05d446891db0ded05d63c380470c8a057c0568c7705f621ec05d879306a604ec21780d9015600c41228177099a1b4c0ba81b5035e06b421641af808e057c06c80ab00621e1c17d864518ee21ec05d8353015a09143c9813b085e05dc1a086bb11a6584caee825d077e13fa0bbd5b3098a141a0bac645099a24b41df8175097214a20bac1cb098208b422c413b8ba21ff4a3d8437098e157401c84c9026e13741b596b90c1503660af8645008e21ec60080d911a6398206cc15f008e191463b887b0176020460086d30f260d0405682fb0f0e03647a682d5027605d421783f120f105d621b8f03140e0fcc26295ae827715b435a887d12ea19e401c8ed70bce133206ccc77015a0844650887d1e0618aa05dd0210f0e092c3db80428103029c79f404782be1e1c15385fd0bee3a1c0238437098e1ff41548081099251ec2ff887b04f202ec15b80871c06213c6f2813b0e16241453a80d9150104ee6c588130e0a22646b691b300624d249b487db180a0c1205dc15f0f0e0a9c2fe85f71d0e011c21b84c70ffa0aa4040947b10f628b42ff82790176085c1b38e03109e37946c5861103b21c2c3ed83952bc6204a05dc15f0f0e0a9c2fe85f71d0e011c21b84c7010213a41b34081886e157446590ef0521011e2fe85f70f0e3a1c153842f2596011c469814119423d341a0967c808f17f40a08366808305bc779403fa29e4514a378f30805b05fc05d40078082001c016803f008e4fdc65c4047808200fc1878cf2807f02040238177081600b42a1803f035e08fc6928c9d1a2e08cc09e846f17b2128409d8d050842473c12389be8277001c2058c9d027a2f64018813b02e908fe1878046835f011c20583fd181d02060238177081602041fe8c9c810300b4040848714990206023840b01f60ff409e8bd8808f05dc205802d0a82011c6688bf9192208dc0408cc5090e12c452696131fda091c610833718ea0c5c4d24081808e33442058bf902ee324409e8bbb035e03e463a808128d22d7a0d7c02d008e2eec250823e82ef102c01681af0db2011c6688bf9007e0a1c6658bbb051e33140bb884d0fca09420d7c02d0db200fc143830f1a4a2f640d782591a2d06be60781af110a20a416c430f87fa102a147c02d04b3121c25884d084a32a843cb413381f600c495a8179030a5abc9f48133039508d60288015006205e40c288ba808301040238234847f001c8fc8007005a16e45dd4175a6d23212020c3f907ee2d1a003ca9b0aae0a3c12c8a93047e14fc29e830f000e05d40b7851510c22194422882902ee498c3ad804100fa33ca020c25919ee010468e417582ea20aa003c17504a22f64549823f0052150c29f85410a7a05bc28a886110d221943c887bf105230d42af83e5000e043a187cb4118120c3c0ba8bd3051e096411f87db108a0fe42268ced09663442187cd25152600b43cb89dd01e60a146958cad118630fa147c23f061e11f423b8d11051e14ea187c175047e2f4c2378bcd051e2a5c5e0428f8082096654e8175152608fc29f853d04b234045e3816f08fa145443288290eb6341212cca9d152655a441c886504b208fc54986b10b0205d46928a9517b109660ba823f04b22f641fe8b0a84b32a7411f847d115106be23b844c835b160c26041a98f6a4c820bac25907060c3c1e583690a7a0e0c187839925da2a9c12c8ac1021200b4337874703521d1456c8175073205041b4853d0a862ae41c1830f021206b40d792f70eb20a3caf7886f12210a3e016828f07350e661b4853d0a862ae4016839b0cbe096493f8383061e138c1e6853907ae241c1cc84bf0b2255ec94c842c87af10ac2f09258873300b41cd865f04b249fc1b485430a7a2ae41c183cd0a72065456c84fd061e241c25f813522ea10b48c48a3f0c42563c56a8aa7073237ec8c98a0a879b0e0c12c830f079746c408c439b84b20e0c1b4830f021200b42a1853d2b062ae4560839b07961c5c27d81bf03321c4421643cb82120c3c1b483830a7a0964560839b0a862ae4ac1802d0a72) (ReplayFast.packedGroup 6 0x53c03b80d9029a4cec0cf818926ba07620cfc039033e07a40e593570e361c9c2a584bb280a152426740d9829e05340fb807701ca00e40d38e9b2dea14b40c48f5b0592560481794ed238a03620d3c14d0ebe053c0fb807701ca00e41c783a90322061c0bd81a703d206ec31a81c90ee207667db94da8393173c3af827b17ee2c9c641955526fe37ec69b94db299506ee3ac8751149e081478d41a780ee05ec0c381910eb21d443af814f03ee071416481a70ee20cf410241a7859622820a7c14f01ca00e40e0414f829a07dc03b835506be1abc3c095cb0ee6152c377821d031a2754023918105fe5b920a6c1f700ee07b40a6814f030e065450c81bb22860d541af95cb0f0226cc1948258829f05341af873d01ca09f49d99270829b07dc4f4807703da58cc7444077829e06ec0a687810e5201dc6ce878329dd01de0a781a702fe062c0fb83a9037605343c0872b0f0609ec072803924e6506452b91b1182e15cc2bb8077039221aa03bd4db00ee062c1c78223058a084c0ec87cd002200cc194813508d65aa2111cf4d242107661628642834f053c0a6872903761e0472e8c4d28e60d7c744414d834e08fc0dd827b029e0ea40fb80e500720764111814d26623a846918b27002e004c2ea871d0ee6572ca798d4f0a360ba4a6d87e8829b088c0d3916f04a208fc18a81bb1cba053421a422384a206ec0a7838f007213f412341d984a2069c11f814f0376450c399822303b20c548b7814d837609ec0a783a9071e00e437e8165133a264c9708817101e093c0a68a2908fe5bca128c1a7047e0c540dd827b029e0ea40fb81651e9a0944641914303b2088c399916f17d211fc51481c3064625ba128c23f1e9a094419581c284a307dc0a783a9037608fc0d38f4d04a209ec37e81650eaa1dcc6be82fd1cba10d423f916f135d0946198851b039a22bc00b9362834f08fc0dd814f075207dc07280390316065c0bf81a704a209fc34b875f0eb2482ca9981c284ff00e407281f7029e0ea40dd823f0316065c0d3817f04fe1c74a19892f189e228213fc1bb029e065c12887351bbe0184a7a4251837609ec01c814f071e5a420a6c0011dce3dc4827858d08fe30dc44187e1029a1e62127c3a913260e3c17b91d3242a30944cd41a79e9a093c50c87350c921b7c6ef82cf1326267c0d3897e849f3d34043838f0bc6235c4c9827f278a24bc4bf9315133d08fe0dd814f071e039401c823f0eb2093c2f18251010e062c0bf8a4f1e9a09fe307827b133a235c970881f103a1ed444b863f05d6265c310899e84a307dc127814f0e6608fc3ac81bb04f60ea437e816504a209fc3878c8322de00540ec918f04460c2c2bf847f0c323fe213fc1bb04f61bf47a68355040a279c833847f1dd1094613d81651dea3dfc8508e7711720a1484a900723a6320c1aa8ceb20c1093e11f87590376053c1c78039143213f40c78183149e3d34123c27b2de508fe0dd827b029e0ea40fb80e5007208fc123824f0dd6094452242598eae598c24a82d284a306ec1288355040a3a22128c1f7029e0ea40728039031605fc52b8c4f0db9093e01c80e503ee053c1d481bb04f608fc1238735039a13f40c78183049e16b434b8212849f0e3c7a696f2848f178c38e8773048e3d349e2899d11ae267c4c9824f12fd091eaab85ad0426272c4c8423f8c921dcc2fa85fb2a8222c41ab81c32cf9053e0fb814f13d108ce0d084fd11e65a8a0a7c14f068207aeabc94da82eb09ec9da414f83d6053c13d80e5007205d41199373262e266447f88ed14f108ce0ba84fd03d609ec0fb86fd02ca08cc1af8f7320ce3ba445c905f090a0d92119d35d1d3607dc07282fb029e1e040238ed70b4a5924471417583d609ec0a781750a5a4184838835f05061fc4a19417583ee039417d814f00724dcc11981752a4a56b20bad3730a4a1c9ca2784690aaa594c0ba804706bd08ce9b9964683d709ec01c96e30341053e0a78232837707dc4f4414f83d61cf429284fd2e3a54540fb80e50072300417d80ab0066053c11f843303761cdc17c96a283771d340dd423fae3a1e040ddc55513da239caec8966829f02ac019814f2e3a338c0dd87810ad609f20ddc73d09fa058c13d8a6f11920d2cb6c95ad0b7a06ec98c41eb8e7a13f40a781f701ca00e4119808718ee27a46718077177e0e040f583fe846707dc116c8b713d107de1d583bd03190726068843c831b03940a34151a466592ca8e40e581ca072425080e503921a0c343818d046608b40708099013e073cb20886b047e0d641af81f703961f340a893512d5e07fc57c41f781ca072434381f7047f03940e482330d0e00e40e1824b29b608fcb6595da847f03940e4868729b608b405181c301c206343e6967712cd07260c68233045a038404c809f0e7a1f340e4919f00d1072611680e1031a08cc39e87cd075228649478099013e028c0af8039039215d42bb857114ae25348cf92e314aa070c12589df2cf907260c682330e7a0ea411681ed251e039423680e10132027c05181cf00721bf40b2886b0f92092c102823f20ce41247b98ee90b1a00ac30c418d845a038405181cf02be00e42f180c32ca64d5443581c9086e4b2c22988f304d606341a082050f024a920e4c22d01c2073c06193550146057cb29886b01ca08cc01c86870d164ae40af80a30f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x38419780fd064a04c41998241045221ac05c930702a6334c479969108621a7497f8366804b589c0a0818d01ca471c06a8661060e1cc439786fd004a063c0de811f02a2015c0e481e703b224fa0f3c0571cf639c472a858724be17244138889228617c20ecc16f04de401c805909e8393009477c8edf1c4a3bb42c3900a837b1cbc0de91d2831f1984183873125ae063c243944e831f1cbc0c781bd874e06ea0c7c731031a03948e38661060e4b5c0f48687034e076419386610d16054c1888017037a1cbc0c680e5055e0eb20c6c1a70e621c9439787190cc203240c6818f03920e9c57791d30622575400b81e7064e25c441d814103d21a2c0de82ae83d305444a841e78e5e07241d387312baa474c577818f031a032438c82af00ae05040a881d909e625420ecc14119863a7a0e4c72f031a03240dd83ac834f1984a1583a7196a0c1c39781a7052606ee89189e8834f50ac1d389e90e5e0634a1583712285067e2ae81d4831f19840c78311002247920c7c661033e00441d385950192063c5e8932e833f0e9c1b88361031a032437e88f32286067c5e884a712563be47128ec11dbe172493387ed1a4d067e3308595031f1274349418d819206341d380ac831b19840649416828b100410840db8efe240451580b501b503e621383ec819301dc07c4093a9b6170203bc0770e5e1c54390872d012605140c681a1230a063c1aa835f2b963f8c3438f2b2b4e5014064920b15de4f9a0c7c0770e5e1cb40c681a10b221c540a284a103ce063c33f89a70599063e03b872f031a024c0a294db03864cec4b3418d812601dc0a2818d031e536c58c8364831f051403b85910e2a011c9d185e0831b024c03b85910e4205141aa835f1fc6011c30341759efa41bc84c908d0042053614e945a8127092c0a68077028a00e447980930d0e4d020a6c077029a1644397872d02ea06847ad85d5031a19848c493bb12c620320c6c14d0baa01dc39787150e4205149d593d304ea06340e693f51bf506362ea85910ebe196c18e93ba82eb039401c8441031a01dc0a6872f008e05d40a685f500ee1914406417586b229540ba418d80ee05342c887150e42309ca1985d52a424eac33093bb03fa1adc654414d829a0632003c00710fd062600387a28307001c3d04181800e1f420bec007118105de003888082a71c9438c81cc829b0534b38414f849609143719714829b01dc0a686290c4a4f7401c809304950536125814f23f605340a280e5007227a48a1843f15c9053e0a680770e620514116414d828a01dc0728039029a1cc421f93af160505363ac8077029a189c7958d0c829b2bd40c5817f01ca09149578245295e14142724147828e5a547bb4147805e00ac7764145828a03e6072821a81934d546fd93ac80ef0324125807681cf4ecc8ff40d98f02396a064c0e5028e036406480e70bf617d407c8fb506b1039e06c83a90756039cb38862315ca09a206cc0e701b200e40a682b5116e0d04119414d81ce03640d080e524e2039c06c81a10e4e1c6c29680c9007217ec2fa815281cf063406480d900ee00e43c180e70bf617d42a9814d029e1c740a9c6450ece132a0a7c0e700ee154c9b985ff01ca0bec3c1935d0c763a6c76b96052ca201143a096b1259a276cba2414d81ce01dc07285ff18ee17d42fd87830072149438d921f0c8a1d9c6a7843914c6292a073c78302c647c432440c98192051447980e50072110407380c90da6036402381a101f319143b940e780720d04b7140c9819249bc0c640c98192039c03b878101f20d4c072803911e6054c3c993fd029e1bb4800856d02ee54540a64177848a0e3c0f08215009e012c3e6914313a627d44f982c111cd054e03b971d1432063c0c194a8829f032407388f30da61e0407c834100721e4c80094df257222ba0a6c0e7068200e467194012d45032603b83530f02036406483ab0b2e09f43e586e90dd60eac4d4971d2a2a1cf490d80f900ee0ad415680a5030233c463d82c703fa0714083891d0ced03264798eab0da601dc1a0814d029e03240fe894c829f00e4b71414d8f0203e41a080e500725b8c1a0953520021d3ca6f805d29e9032650c82cf05a603246c340f98dde4ca206cc0d903da111c06c81ed01f20534a8a827d1bf61bbc37582751cf1053606c80f9032a28649fe818c81f303640a9803900ee03640f683a9030e09141ac8d0d065214748a1817681b301dc072803901b203e40c3817b0e521c740e5968906a60914389836f088103e603b824500ee036407c80e500720d641948201120e3a6c4ea844081f301dc1ec80e5143e036401c8353029a03e42fd8440829b4d74356852d031205f4a02854481f31e0476b80390b4a181c040855306de50142669461042a4dac2ba854b068503661ec80e5143e071403b803912f606343c181c10872097406782452d2e2564133871b230101de0fb89e9029a07dc03b814f01b203e41d48191030e05ec394871d0ee608740cf81cb0976069c59394f3066a10520d3c77105a22284675419f81f20ea406c8077029a1ca410e8191029e07dc0e2819f151a1dc20cfc07b164d03e606c814f029a07dc03b80e5034e067c0e2897b038a3d6c8c0933b0baa01ec3e78727164e0b149d580f912be57dca6d41a782f20554816419f80ee07dc072819f006206140538536833f) (q (ReplayFast.packedGroup 6 0x504075907680d70d0417b846d07b6001c0488e1b229e459488480ed0056171c11b829d1106077c09c816502d21f6c3f381750ca200ec0c1818910da202c2a8831f146e3fcc0298049245e0c8c9ea84c31b8a27f468a929e807700ec035942e82eb21143ec844f0b4212ac0248ff2800f19340ba831b1bd243e488280ed16be171c00487db0fc21f6438186ff108a22442cd859d089e001c42993ed07d505d614e88c5114a1f9490188771ae901662f1846d00b2455c79c915b1c1e451487e82370056171c14e870901ea18dc0ba405980b205360489149220603ae015829d2931016638380591c0a35cc6f3802b02990166383802100b2451c0a690fe80b32d7c3ef8889046e008438381dd0fc2224433d85630ad2016478885bb04b9016614e85bb2ac100fe117849f22de125c242846d2c4e2ccc18e841b007e05dc115809101da05bc1878067047e20c414f87a501d6365c02c808e861f0504849422b828211b41ed85850e0e03bc7bd94d51de105de2f183db243205dc72380ef1ca105de0a08e7d0bc648641ed80ef1d5208ac18740ef8e0e19342e384d9117a20e44178891110a2194443867308a2112c28985e90d3e03bc6dd403fa2de178c1ed803f2432355c75a8e311d72392c7538b5f001203b432685c70fb61f9438186ff0fae211409c859b0b3a113c257885502ed00fe2f1803f1fa63f2c7668d911f9e3eec076864d0b8e019c4008839110a113c255804926fa3d5201fc03f1c36453c8b2880123ba277201fd1ed0c9a0a7c1ed87db0fc620bc42287bd100200fc8a58e071e62002441f91d513ee4bcc42c93ec845f125c24f84852c4e08bc7568f3922b63f0c0f78b33063a1f6c8a2841b171508beb13846d090a127c24b822f06220c5c5998fb91c0a3cbc14f921313b90c5eb13846d090a127c24b822f0622019c2e385e30afa45bc18b8fc913e21c1c18e841b080e20f441c882f0f5a2194443808f0a3203542a684410c6217a218ec2bd086d0c5e0a08409046e3722188ce491d6638bc6aa8b330e0e08dc5af8ea50fc2171c448825d0b76158a115c22b04250c3e5998e2c845708ac11b91770842354a185cb331f75059e0b3940c861305045f44305828239d2117cfc51d5e3cec8ab915f053e08ba17fce131af238841098e1885fb032430442f982820e4c83842eb806602b4054887b2a090ba61148dce85b33e84109910085ab0c6c3848a0882cf059c22742d3834224fa167c72103990b360a08ee8805f06fc27840238052008c0178d428597261c87342c9890241fa163d13d00590b061c7814118590ade0a0907883770d04125834129b61e1c15b93ef27665b1c49392ad0c920134102861d27ae198494c859500860514009801528da06ec18842b7a9b61e1c1a0815f01920adc2fe85f71d0e589c0218385040a41e43b58681040e13a215bc34129b61e1c06482050d5e3f8c95d93128227073c9a996af0342044cad14291824e01741ee428f8aa64f34b38427faa82152a03fd3ad0026175413886ef00fe05147a6800f0192030c613925b1236235c4b3954b01162d3a03fc24b275a004c2ea828f2c9201fc4f782710e5209fc377824516462562147c07f0e5209fc2ea93ad04e21bbc009864512b2091203fc27f0baa4eb400b807f04e21bbc0098389051e09cc122428f84fe4eb400b857105072804122427fa75a003c06185d500fe09c4377954b0192496c1aa835f033e1abc3c0865720f109be06192e284c709ec6c0818f1a92030c49b40038b1a1934ac384d9113e229442287e5000611420f2c94b1e9905f6009930e814b155c3fe94450a5e1bd431e4077904205f2026c0a5009a173411a404f82824d1c0f2404d814a011ca64815f18ee50b49fe861f04c6188430e801500260034026824504960ab44bc81ff009e16641da86d929164fcca5184dd06fa48240e892b900ed099e28596b284c7062c0bf88f8846b011ca6491c927f9089eb8d813703aa2492052d6d3008e5324b63815f014a50b4b048a44814b011c3c386490c4202942308436814b08d436c8047034e029404e87870c921884a64804d02be0dd4264855d263a098c53b973b044e41e211ac15f009a23cc83c8033263a46fc05584c900e611e20d3c78702be131c1ba40779962104202ac15f0bfe01dc056404d82be1e1c0268055034e06140bc86570eb2011c9fe41a7834e013202ac6ab04ce08d4a16404d809a011c3c3815f09920dd2028c7870d6a0d5418c851b24ad01363c3804d2a1e011c324404da63a057c0238051009a014ca1687cd11a2010c02987870db21cf413784c700a909be266855d085e147c534426997c61922133c7570d5a257212ec589186e1c1c281425987620c241db4251839a562441d424f82823e0a123c7e10ad21e62120c70714e100de0528036842700ac109423f90621e94a2542299df2426400f82288467393c71a8ebf22de084c758422d88e211cc048422989fa02bc77c90a704263e0a10dcfbf1e6a084e61b87e30f7a1f6c4228bd72b3214248ea41f79e0e113a0f4c38b29cd079e82c8f7320ce1d4c77441d9898210a419041c993f60d620dece891835069e0af9458831f09ec7ae418d82f6061c34b858e82a30504277411f9d12050460d405580aa10da072c6d9017345fc4944025831a057c0d38661060e0e3c012829301c6) (ReplayFast.packedGroup 6 0x1e3201fc009004e164c1ea800d12ea18245e1887d25320fcc25b8647039900f601e82b9029100ee2ea85b3054a154c30340098082009c2c983d5001e22cc8b792f908da000c0009627001200ec01f805b0b1a561c3858ac9114a2f5c3f28a311a8208dc719405b8122286c076810f0f761f8402d8063100a03cc26b8b431135018e6ae82371d79016e9fc920505363af201fd6271166009c02080010006002401d81a125f20b7402d803f1d2d016e2368213042e27fc6cf8049098a0d7a01dc1a10076390449f403b80c6388c0b9893e801306842c983d5001e4be4236800b0012392c7ce8ecd02da24fa004d16f07b6002416e96bb221244140768c3717ae19342c687db0fc221144489599089e0fac37093ed0d824a044284009801202448b28eb901da115a004d16f07b6163401d80ed00120f3c3dd8eb50fc22d7a01dc58d0c9a06848b78e311e820a6c518823713ee2c5c3ed8bd70d821afc8d9870100760e5402d8ee300ca097c936806f0b9601dc1e4405b8dfa030cb9a931e80770e845eb40098c9a03b48ea85e501d228bc424813916be00243ed83a3108a5034acc844f09ae4fb45a188571d4e00ec0c040418006010475688b31e72589c8ad8fc3004e164c1ea800b22ae2d7c3f187ab0afe2ccc8a2909500ce09ec046810b00b64cf2031c171127d01060208003060901060018141212e018c00188b30282023c020893e811f023c0a0802725f211b4459800302ca068477980c916be553c3f19005050a3252047c14100063df2031c141004e164c1ea80032c4e5bea013c8b300060004b13802700c645848ae8e131f8e08dc7e38eb11e7a11fc61b87e30f7a1eac02e929080c7009c00180012c4e17b4236849f00c601246cd916f0466023c7688d951faa3d64326803d01d62ccc7df40eb81da019c3ca88b4811f17b424f846d0002589c0138063000601246cd82ff028208a2031c5ed093e11b401380030002589c12780631d76356c11b823280c7589c00080270bda11b424f84ab049e45bc2618063166603ac03380ef012203b40b788310f4a017404740ef89b2019c326844b108e20dc202841b086d03ae8a89155046e086a031cd791c4203b432687b9179500fe0b7893e804f000c00096271d6e3f348b391590bda1934236849f1e86458c07680270956113c42687e516be3862013c0ed1f9a009c0248ff11b42386401e8c370fb621143a5878f2b32410403384d700ae4532001c4b1090a048a000c5e32c4e000498e83d107a617b48f9951b22de15b4006841b07e612c401f80eb000622dc0318e8f1d5e355473a8709166608dc31b80f50b8e3a92031d51b263a45bc2f6800323e6106c01f80631666050484640ebac4e000498e85ed23e6106c1e8856d07a600341f984b1007e12dc89e800f0ade15eca8d85e301d639245998429084e3ee404a80f113e23f0c49f87070fd62b1c13c8f67075209d2075d62700024c742f691f308360f442b683d3001a0fcc258803f096e44f4a8d916f166610a4213809501d60a7c03191471c0a3cbc8a289dd08fe484a075ceaf0cfa095c18840958aae1d544894063853e200441e87e50d8a07bc79d403f9f92457c7598e1513ba2ccc3ed8b8b2291000e7248fc91d963e6c59980951f710006b138001000605047c24003892e0004031830b0b8e3f2c24280030c9a11b47bf827b0c6e00fc7ce87090bd500fe24b80011efe0c742148d911f9600fc95c856d227a00ccb13802d00d606cc73383b9054603542298f69151604a47aa4063966600fc01992b90ada44f407584850002000c2bd846d2c4e0f6c18e802d0852106c03580ef0366399c6c68fbd1ef60ee415180d508a6018c54581291ea503ae242803f0002000c95c857b093e11b41ed831d083603bc6c68ec929fa3e62001c1411ef9000601f92b90ada44f40198497090a589c599831d0852000c016806b0366399c1dc8279054603542298a8b000203ac0a691571c1e425481d81291fd505361598f4d0e0e050452380211b9103ae0a0909a8003000c01f8033257215b4b13849f227a0c74214806b1cce0a8c01681b30772114c5458f4d04f2106c599857b000203ac04891790fb646cc3f3882f117a454c8499039044a3fa2075c001000600fc01992b90ada589c236849f227a0c74214806b1cce0a8c01681b30772114c5458f4d08362ccc2bd83db0e0e01640778d7100422f5a000d62708da127c24b803f257215b489e800300660c74214806b1cce0a8c01681b30772114c54580d50ae215ec00080591e8235d477a8ee302523b62035d13d005a001a02cc02b01da193401981b31cce0ee413c843110ee50343ed86bd108a07da000cb330122386c8a791650b8e03b45af87db02ea19640008307000f0a4c0cf81ca8007589c2368485093e125c01f92b9166615ec2f183db0e7a03ac02c800300d6001c0488e1b229e459400080ed16be171c32c81750fb503ae24b96270bc61cf42368485093e00fc59980eb02d209040a641699e72383c09e90d681d7178c39e8b33257215ec1ed806b000e024470d813d21b901ae12080ea8007589c2368485093e125c01f92b9063a109c599857b0066016403580eb02d20c6c14e9587000622946b887e5240505a60158ac90426085c9178d9e81d72ccc95c857b012203b407591531c1a43ec11b8c1e81d7))) (q (ReplayFast.packedGroup 6 0x38ec1a140f382be03cc7fd8e3b2d7e4a62079c0211b8637446e5847b14c903c609685f7069a55043c38a1f0c461a9c0528437259603449bf82a504c203cc1aa9029040e03c2079cc7b03fa03c626f86f104a2013a074c35b00620ad41a08141006a003c006955302f6065407440a986b600c415a82af028200d4007800d0db61b4c05495b52a560732054c141006a0034a958031056a0d6c07894f1030e05ec36d86d3055e00440f480f3019a12e40e582c501525b12079c141006a41e2078c35b00620abc0778035001e0324078826525523aacb3486d314321a8406695e71ca607f41aa40f1856a0e9c15795b529161e4a077c28706b503b62d588b081d7112460340e9855e09341d280c9071e33d4ada8bfd0aee33bc27c8067154a2afc4a183c081770f7ca4540ab9eee36041fe8f808153071446f4091855652242ea81552b9209cc1c440238eae28cc10e833a803b108c128401b8046007400d83d28047007424f916e803b008c3b48d89003a390a047c787085e0dd2046c119039e14da03fc3c1103e1ed491a9199144d01e6705831a80ef05046df407590220682038c14120e501be2ca849080d703343e78c8680cf11b4a92928906a1018e38a82ce80bf0684949893e80b301640318a552036017c621406380b21cb41f48cc280bf016439681eb028213f42ab8a6b251a1cb4399805f00c6152c0af96530192030c1ce970302020cc4020822080c7016439696311985017e02c88f71985016602c86010ffa1fd42ab8063084e1dda02cc55700ce19142fd871b0e661c9c2fa8d4f0a96495402a815f086e016426585210aa65ad40a0807f0512017a033c4370bc6110403188f30c5a09aa031c54b00b21354269849700b712dc3bb40598aae1cb47db8b85092e0504a6540418c121abc3cf83e8807f0864024403da9de2bda015c2b502a100860309558800f001c1ad4009a5b222c2003c0070012007c01991e508c500267638021000e00cc8f280090dda21eca9a846280130004015850f001100ae003803323ca028c43d8dc5028200840ab816502be22cc95c931d052615b423684850be63d3420982e90055008601991e5000e3714010801f06bd009e1b9886a804321ec01991e5000e057c00092b91d8e15bc90f93c314322bc4004c1412d65001e98e849f090a00cc01080ab10f602a40138009048a3b1c0038001257215c401e817f03160e9434b8bb3003233742698235088100f6156863b08824ecc0e0843717ea3102010c0271d8e001c0008013002e008401f80ad019223cc01e8266807f00cc113403d9d8e01e403a848509ea127c2368009000e085c01991e5015a05940648af100573bd4850909d1efe42542bf933480430024013807500e600840da8079048a3b1c003835326ee0c8c0ea84cf019202743e684852c2213d451a83f515e241c2013c001263a121426281c8800f00cc00f91c3000d008628294af26b1007e264931c800f0024019801f1a2a02a4a16807500e64c742618007295e04da00fc01f263a0024122818b02fe1a5c0c88033090a4ae42b68021295e4ddc19187cd020e58f42ed4021831605fc1228d0d0719007e17581d100660004459863b033a05ac9994009a63a588498e848510f63b1c01980010012007c054844106ea1d4405d401fa57215bc2b6887b0882062c0bf838f06824ecc5fa8437243e45d44a48222801321ec76388b300020bacaed844127de0dd43c392f4800b08b48af847f1e75000e89c915d07f6384a000c041004e002495c856d227a15ec98e846d10f63b1c01988b300060004b138b33063a10a401f800500d606cc73383b904f20a8c2298a8b005619340108fd11da236547df8f6d1eb203b400f80708043589c000800910f622cc0018033257215b489e8ec7263a11b42bd802700822ccc01f8005063a10a40358e6704f20a8c0d983b908a62a2c0158d9b05fe01640108f471df23b9401e8eda8057366c7108fd522d2429c8238ff7004200f2002c00522ce0244887817100b50016015800500ce018c76881711f99019e6bc81711c31018e01580050c9a1cf40108063142e2f5c3ed82d507462114076816680c7366c11b805322c65af4b2b403f82ca00b402d800500573e848858ded046e00fa002c02b1e8e3b446bc82d500420012015c02b1f9a53f46ca402b81da00ac4418ac922c608dc70c405b9c423f548b48091046e4cd2020c009257215b489e856f263a21ec26182bd07e6033c218855d285a31dc26e802d055a0334678403fa20e0b6418d402780060004004887b004d002600080030012125c2f692f9004f050484c4009804e164c97c83d5001a0024031805b004e164c1ea800d2c4e4be4004803f00c60c74aa788cb0006002c020800100ce01246d082451329019e0318067085e11b425b85a50c1612ac033838f07ce1884984830307161b7c037909d21423dfc5a5904e80df057c3188611257e096a01fc0270b260f540068009007e018e394871d12ba12dca878772807f009c2c983d5001a00240018001007e018c033806f00920fbc7a68245085e2ccc03b93eb2bba566a03bc893074a595a037c0270b260f54006806300ce00fc97c9627098601bc1f3831c80df0fc498486210716175c5784067a8fe180c1f984b70b49018e013859307aa003497c805b8c8e51fc1f984c3098a) (q (ReplayFast.packedGroup 6 0x672091c1a5036a030c1a081410bc6334c7a689b903663d6c1c78123117e26142188cfb131506d6048819c836705040da41a58186050482e971304223284006954b20f1067606183410bc6182407093bd2ca641740d9819d141a06940a08cd31e9a06d6b1a8964836741749de887b0c12030c1a081410c6624cc394872f0e3a54940d98f4d036a10c448f84a92a5641e43c990e0836b050439190788367050410888cb20f1067643d819c834b084496595c505a2358c21b419d818609b40a092830265064e00a93231e9d062e3238437284a14c42fd85f5031618f4265419189924be45a7418d8f02577a0c5c5fb0bea09fa0c4c119247a0b320c2c5bf07c505e6030805d11b505d60a0848c80f701ec041842c82d71d344b596d10a35053632285f50bf61e0c099839d0dde0e1a099cdc120e612341fd800120d504c6397860b0b9e1cbc12a9672824f05345a780ab050a524a092c05d1a9103f60af89b90bc6030c465813107b6030c4658ca102be0b8409285ab1cca031c21889891492049c6dd8699067a05d419c81b501fa5c1a092c2e107b6030c465815f25362604092813314924cb45478cfb10e2042442988ab233a44cc4c489bb098a0b6c051838f196504ce0af85e3086226141a489bb098e1e241f69023078a1c54a3f413187b632840988431130a16ac102889c826304c44c58617135a2272098d32d19925b9c3bf92d110e226ec1a2874910a62604afb8e65024212bc4c440f381e624fa094c41f1479044e9fa815281bf1c5c29940c5a14a0b2477b40a7842e079204ecda5047a08c46ca408da3ae536a040cf4500ad00c604e80a7006201342684031814e0274268808101c2020405380310119020606286d903da0274084834101020d4c0a086e7277e06e2040c031014e02040c2843b0a6e034404e88d502d50316053809d26e60314096809101bd031602384d0814f027405380c5009a134a062c0c50881029e06280a717ca0914b1040c5894206440c981790146044c332813100d1027604e8287018a131423180a6818b0a1c0c8819302f206140189369031204a409981cb1b8a031488a80688313027479f418398e60d6204ec0312692027401884c326d2131c0c2817923be060c0e5409d813a0624262828b2d5a0d620c4c18502f2477c0e5809d00624da426a8cb10312565cadb418986a6091446982c508b1060e1ac934906be1ae492b820103b105ae00382970062110404e843b02d613249b48775050e07b4003819103260ab4122837b1e9a263c4e38e9106a105ae26895530516033c0b54181854a0a9c2ea973282ff00640fd938082fb01ec10f417782be06920a4c3010c1100a60148148825306d409440918146024207cc5a701f105d6006817c82e715d422d416d9d363a2a0b4c1472999059e49c87c882af0504251415582821fba0a8c75f12a5053613d918e82930a343724139868233aa094c1c512e5048e170967e821f09ec793410b8ada57e2083c5d511b904065458f4c81ff533c73640f59b8a0d72079d44d11f903c602e95ed03560eea077d323006a1ea203cc079127d001649f8119000901e608c8078816722cc07796270002000c0a0824b01660084b4e8dcd0d863742077c001000605040af824b29de5a74777813d1b9902ce12581c31375017e2868764800b382c166400380761af400380011166589c0018005092e4084a9a82c10342017c538893f0a1e21740598a39123223c42be81f5056a2e3a002d6272042000c459800102820f4c5dc87810f0e1334077850b14e229ac5368a65000a1fbc2a78b49139e4d1c9d8886d0cd627a49dc93392c76489c1268a25249a23f2077c38f000b0504b9340038aae132426383d300220f442b884672c4e40842f680071166000401d953501e2000c077868d14ca29c412b80ff0a220014030805d240d03c67d78fc507f6363a077c29f1d3a3abc1fd8d5481d351c4855860881a7057ca388452807700ec2c983d107aa589c0a08485000e5bec01ec15f00ba23f201dd6270b260f443fa83d90002001c0a080b9071e00ec65b84531ec624fc01e84c9086e034c0e19690807b0504a77803d2139034e1a08cb71ec624fc0a0843124223bbcb59816f100d00ee1ec85930fea001c05c814107aa0f4424296272df60034220843b0ab6130c010824b048a00ec96580d315e6529c2e8895881a710ec2c983d5001a582c38e89a3274102e60a0882305a502a61d780c9075902460af82fc80a34b7c8cd8416806b09e40a0803500620d6c077805101220ad45d680a910b632bc57f896101d202e406940e98caa02aa069cf7721021c1c60e904a81530d6c04880512e4a03a2048c05106b600d40188011001e0034096834d02be02a41af8359048a3434100809102f6061c272842f031902a601a835b025a287c1a680510232050401a800d0152130c06940a9893612240a08035001e134c21b8f8b20f2595cae183e7234501461ad8141006a02a450f805125520464264850f1f1501461ad80a9006a04b40a0800d00a2131c069c42f07de41e2028c00f001a554c018803506b602a4077812d0bee0d34aa0815f0282004426680f101e60a940bd818701ea0d5409a81cb01a618840288a8b20f103d6469907881e704b407884cd0bee0d34aa0878705565224079824506a6238446988ad241e) (ReplayFast.packedGroup 6 0x61c122895900960444aa9963d010a242c20792511fbd012e08d8dfb282214dc54284290df64944097965b04290076022804b003a006c12281fb03fe002c064887d1786191c322843703a20e3404887c08097004c00e801b008a09140fd93ad03fe014c0258015001603245e18a010c421974216856f0b26460c02880a902550076022834d010202241ac87870d52033c00e8081001a0d341ea8359283a019400a84370992046c53d40cf8c8a0112032c0450c8a01140408089069a0d64354878700ca0076067801c80cb00341a683d5003602240058013002a05fc1d9808106b2507413c8165042e10dc3fe81d10992060408d8d8b00d6019451e884f05be2ca200ec013003610b45a1801d040616c2044c01b00a60912040c01b03fe091202acc2b14d100be9ce876d180d002e02280e5069a002c906802f006a057c0ea8239086e10a40bb9078805f006c02280e5069a17dc0058035085e057c08c84c90aba2e7c511811506b203dc7da808102cd002e02280e50bee0d3400d80e90c8e191401784c90986002c06683590f360202017c0e5008a10dc322864701d217fc1a6815f00aa1aa426286d90f260754017812d01121be443c85352cae10a40bb96b28113011407285ff0762040a017c04502be006c02a81d50db203a4262835301ca1aa402384370c8a191c2fb85ff0c62178caa58811090a0004044800d002200bc09b81cb0a1e034408396b280ab03a402a81a506b102067da81f92721002e022800b085e191432380e901ca057c261855d0102110c0df926b14ba1e6c4af4081808a191432380e50bee0d3447d80810113091400d40818016157407484c30aae011432380e50bfe191439f808110f60aa415384a9011205d2040c00b0aae011432380e50bfe191439f80e901ae12a404080112a95035e00d80450c8e039432284df0eba4c22040c01b0eae002c2ae80e90aae0114217864701ca17fc322873f069a057c254954b001e4f3c1ac84e5040252bc49095e90555002e022864701ca17fc322873f01d217dc00d815f0bc610dc02a887b2a960914006800f002225640b587571022121400084d3005e23bc04080510a1e233c00588f101ae5aca02ac0e5008a10dc32385ff0c8a1cfc07485f7069a006c2ec84d3025a4c2402a8358825b073433481730e850226044893c821707f49bf4107801a46d436f861104b6143c95f800b0d9a23c2081c93d02e903a6532804501ca17fc3b592f9284a05dc65740e582820114072801b0aa6299402280e50bf617d400d855325f2191403c81192e92062c65740e581a6329c1db817481a70114323801b17ba02442d240798346018a022c079008a1102065d5ab0f4d01e6065876f019616440228437018e32043ee879f27460544216406b9792380c6b6848108fe575c701968d1ad9019e1c781230e7101562ba82010215011602a856f029200e41a6859100ce1e142ab8739024601142648078808b01542b7814900720d34035859100ce1e142ab87390246011403c406780aa0d342b78149007201ac2c885930ae21ccc06988f3015210ec21192ed00ce29940c9952a81a701542b781490ee6006c048c4ad048901ae02a85910195015604880d300d618243c2962700aa039430293a3033a10c4137905d0162073401c839d12aa0d64261832d06561f4c6f240d38122032e6e2801a812301ac303860900721e142228055015a10ec083839d259632240798e6e80d7006c02a8775025a124c97c82ab048a37f428093f080ab006c02a806b1b8a106439780d280d704b400d824507aa0034152843b2c164b2ca3f960901d10156098801b1b8a04c430486070ba61ccc01c84452ca610ec1d692cb25da322402a92f900ce299202ac6070c121e1426485a500360d641958244808b52ec37785d10a4e3a6c9ae846d1bfa00e43c2801b042e02b4895859302460d6402281f92789011664482711eea41a4457865480370244022801b1bfa006c022876e80370d7c00d80550072024405680f30282064202ac05500360d7c2648045208501563048045948a006c217835f22ee132497c82b68037006c048844080370d7c00d80cb008a0c2408180550282191432386bd008e1b644038355064601ac49780c9029901ae0a0896f111e16945ee9607119a11eca3c8c34808b006c32386450122040c0e685a5008a259c5ee835f008e05044d081272b5604ca02ac0911e9a040c00d81410c8a01144b380cb0c8e21f421b937f00aa15bc2c9835f008e06b42628127288205f4035842c835b376c7c541038da6568202ac01b10fa1914323860b016216943c995a0808b05042fa85fb00aa03242ec82bb008a1dcc1cb8e6e819713f41a08154803700ec0488647086e07042fb834d132a3d341c3875706aa0d7c02380cb0612006c9079589036a081c2d781028037011c048843700363d3419185ff0a6a14bc0b2849b093213140d696b509d1032e2ff8af101220d7c023843700360d540e0834d0c8e17dc4ca8f4d070e1d5c2ff920f2b12081c2d7820b019652241d881651e9a0d54191835f24ba06e427481ac837300d4aa99349198d06d6048834d038217dc323838709c6139c21b863d0bfe1a9489241b38c7a1332048c15f012200ec09641a589a600046d5419d8fba1b8a091c39d0dde329a048c09102be048a048c09102be)))) (q (q (ReplayFast.packedGroup 6 0x13c04b806b0d0e046433f86850f02092c017800302be054c0e682ad0dd61bb437780df0132007c102809300321dfc67d82ef22d9026667880b880d70264661806a813301ac1a083e9169201ae035802f013e0e3c39e84fd0131027e67d806a813305043ce404f800629ac0a0804f0efd01ae0018a6a809f013c0a0806b005e000c0648cc30f0256c427e84a3071e048c13e404f80d6013c06486870006299449f8a6b17e627a2027ccc3000605040af877f013e013c56b409382323f9c166406b828229c40018a6b13d20e7c975404180064d7a017c00b049601ac02080990142026c0618003086e4b2c005824b038602c48cf802f0102536c04684ed01250266017800b010234f4016809929b608140468093014a071c13795a92bce5652052c0c3151501ae02080c3001602043bb810100d50106005824b0081024e57590788083002c001815f0282026404980410409026600581410102532a035c00b010202a2017c003170a02940af802f0c12002c0af8a88805f000c5c280a5001600bc7db86010cfe018c5398436805f0294005806b005e1d34075902080d70294005815f0b9e520a017c02d014a17841378003099a002c040815f038602c41048e65194227ec01792ab284a26f403580988163002c0408205015303f43bb40a58006135204fc77f15a902760e7800313d502664e18f57248e4a3204acd3d01120ad412c81f28123026c6384089839e520405181bf0335021686c90610c6e436a040c0b30006589c04084d5034a03d2040c0810166589c6e2834100060504b3e40818166589c6e28355000e002c0018437018e323469e8081056a0abc04283090a1e54dc42540858da61b6c8e184970a721c7c04a800f074e02ea040c9e900c2098a02ac09d27c5013e36594d28007013c001824a809f58cc001804f0862057c0a080551372290455d8061017e050c5668081244e205c44684c715b502060a092c903c607847328a9880ab0504a69881f103a210c44b80551362260caf58641136a131ca7740558282061449a8a3a800701546e282872c4e085c005800301aa02042618fab14ca021469d8d6d0766213c08691d8810b015421896d6810301546e29627028201d6877907880ab0d7c3c4804f0862057c2ab84c709921b6402a88b307a600441a78065828202bc532405586be1b642648557009e10c402a8a7d0db21324263878903a6057c08c817b05ca01d43298a6480ab0d7c26484c70aae1e24027800303a610c40af806500aa01d607d834e80ab1324532800b0db21cf426387891f8201543294065800602e2027c0032e61007e8149494800705040368431009e057c8bb8f4d1372000c1a094d31362207444b8431009e45dc7a6815f1372185444a89bb0992000c00f80a3263a06c453286d9140d007e21891771e9a000c005804f01c2074c0af801f0072027c04c84131b621f3426e839120e9007e2188003009e4ef4ab783ee800705040328003003e013c2188d591a9a01b600390788007019402784310282418c0018d4a80cb013c2188141000e41e407694ca809f092c6e2824527ee10c4027404b81920462023c3c3103622ac363404590460dec4a3403f9cf6002c07f4037871e055a017c035282100b6005824a803b00d411c401b874e4d2a00cc1191cae0b3200bc1050a35002e00580c900320074aad8593008a006c01b8c27028216442ea827106c24eb400b80130f9e2f0c43e86470c8a09144ac821514025824b3194af005e25a4087880903a210dc26984d50bba12ac258846d07fa136a00ec03f0016032400c8bc310fa01140168593253202c401b801b0c8e091400e8958807f001c016c02d005f00644f4402d801605040168031024d00b600580c900322f0c022815f003600b401782fb050500be023800b019200645e1887d005e0504022801d1eb6198c89e83f107e610bc21484b1007d00b600580c9003221f40a0801b005a049a01fc80323dd00b6025824520f200fc016404b8192579451a848c808f006c022800b0192006443e8037008e0d4c00e8215048900de00d8245006e01940274037a596006c9bf810b2db6011421780650c46006400580c9178619740178647006e1e4c36980cb0626531c15080cd0962012c0368a35249e577427e815680db38ec532814106a1019600c800b0192034a00cc019003600ec122804fa2ee0ada00cc141003100de3fc801a8033011400c8087054e011c9658045085e057c1a08a6f0ef2036a00cc00b003200dc1ec8074806f011400e90790852108400c8133001600dc21780c906824d1c0ae9553034213f40aa404badb601b406640378032011400585f7069a191c2178621003a032401b81a1230a00d49a48dfb266613342ec97092b86438c27a8319009d00de0d9852e8033011400585f7069a191c00d842f0c42007406482a5074a4b2c025801909aa0d4c3c984cd014a2f9c2cf803680a3155432540378d52188412288d3042a10b426084eb24a100660228621003a0a949658647003609144ac800b074a59541a685f7009610bc064803726660f5400c805106b252bc338405186a65824928852308ba50742544037808a007415286470036002c2fb804b007600da00cc95907aa58f400c8085239e103c37d92510e860854b04960080974b2c1d2842f0c42032401a819502f6) (q (ReplayFast.packedGroup 6 0x22c0504045805e014a018c347008d000e0a08031009a001c001800b008a41e430f8a611c1210da018c003032e001c029803100921b6426496248093001c0018197009200c4a928a6500a6130c03a835e8093000c00380c925620112001c007015a0504b038003048a21cc0a3821704f2030c060806d2a5602ac8bb84590092584c0ed831506560c8c25587db0ffe211402f815303322bec0498f8b0986595a02fd5c7017a05a46458bd520990146026866c80070504036800300a20e3c27e80870d92155c021803f009a0b9c02f89228007018406180c100e6000c05540739e9a01cc053832901a21412030c00710e601441298061258e08dc062406180c202b413c8a211b85017e1a08c2880a3001c005887324ba017c1af86db01760ec450c95350dda238c028405f812a02b41d3925d10e6001c06180bb06be013402f956f2b261194325405f80160d0402f83092c0626e4a04952502762f22001c0030ac103560018188811f000c04740d3800603ca068c003033d033e0018178819b000cb7740cb800623aa063c00312f1008600180208187000caa840c1800650b205dc0031a2902b600180ac8173000c46c40b180062392054c00311e9029600189088147000c48840a18006245204fc00311f90276001843a8137000c47440978006245a04ac00306be1324026844081274fac12283b10dda1c942da868b0d0610042064091804a3962046c02f14c102262049090810b00bc9fe40438006310a01fc03f008610bc3fe4043805e010c57a96708087010c0268783005e057c064828f2ce250b4a2c86212a1a09a4041c93f1c163bba021c043010301341af404382be00bc064942d0102010c01980e70f0600bc997859503e102063c1802f01021c649568144810300bc073406f805e0f1a035c02f27660a3ca2491fe80d300bc715405b805e4fba029c0030881013e85190a50e0e4272022c2c720f101060d284d4807f00bc1b6403b8db201ba01bc02f0c1100d66ff913b07fa575a017c141007641e4005802f22ee0004021402f805a002c0178ca10076010a017c42f0c4200bc0af800b0bc61f1c46580cd26fe175425c84b107ce465c19d864700fa073414a894f06fe17f42c896830e8205040ac81c309ea26ec01f935b057500be00585fb000200bc310804300a62d1416b402f8002002c8bb8042803b002ca64400380061d7c3ab801d029e114a00ec003005e0074b69402f8006007c35780692da5007e1af96d2803b1d7c3ab86d1029e0d7a001c01d013a00d404080030d920ada001c035003a007c0278279005e020400180d5006e00d400f80030a7100de236848302824ec4892906920ea39bc1f0906c806b007400f804f04f200bc040800301aa0104022814100d600dc01a8119022a11b46319657211e41f484f83e11ced00de00f93b1000600dc976805a80d700bc035804e808b0104017804f003a0114035d48110820304a364045808a01ac01780810b2d01ae020801d003e013c017800302be124c15794f101220ec4ada805700d6092c12286d70112483a035c01d009e00bc157801f0926096404894f12b6a057c035835f06aa1b8c295842312f901ae017801f009e124c12c94f11a7a0204001815f03862a344dc8085137a071c23681bc808b007400f806b0aea024c0418057008a1a540468097012a0814236802f0102070c08f40958aea007c3478041003a34f4027802f2d1e03bc04a4097803e15d4b15408d8aea007c3478041009e1f1413b86f9049609142d486e2808b114c0498057010601ac020801f0006057c022806908c6025c10382770df2023204bc06b0126020c022846300d215d400e8d3d0faa0cfc2ef8d190f2501162ba801d009e09e40408045040a025c3ea81c30b862d5a04bc081005e007c02794f1040a083499181c30b86079a022c041003a34f400f804f005e5a3c19e80ef040e09dc1b885c30089024e027801d005e0aba035c041005e013c00e8cb7003e15e4035865f09ee015c93282b080d70104017804f003a15e465b801f010201ac90e805705620ec4379936d01de12a2035c041003a34f400f804f005e000c0af811909260abc12c94f1012256d4035806908c60cfc046d70d0f260226211862e80d7007469e8081067601ac6ec8453040901ae040815f0502294c1a288a6806f007c0278089006d016eb2b81568083007400f804f005e000cb9491fc806f0ec405c401d809e0074151801f01460ec407080e3013602840408003006e14d4945816110320a4c983860d13820b0c34b918700d2296c1028776806f013c00e82a3003e028c1d88037009e05848cd82931382369a01bc04f003a028c00f80032cae00da00ec041009e038405180e3003a000c18d81411b8204f49af4041809e028c9d8801f803e05041a08040803f007c00184d300d6092c00f94db0102016a035c04f011a092c00f94db012e01ac049800502264fd482b93030725024e027808d0496007ca6d809700d600bc0af809302264fd4981823b137245b4551409382be046400c82cd05de5022046c24b038e092c00f94db0081007e1258003009e025c03586850d0e19fc00f9269011a071c049408d80d619fc342801f24d2092c027802f02be081404c80252abe2704156897d01190266102875f27ae16a409c40938efe024a00fc06b0d9e) (ReplayFast.packedGroup 6 0xc00489e88007000c264802d003d000e2938785005e13242618003003e000400387350dd62864a5e9239055e01ec36a400389861324293873d071e006c3c2801f002e29540a083c1103622ac00140178e7a0e3c50c928f297a165c90b8201176e005c2548121021205046618ece802f0cfc10e8017095100ae0a0888d29a600aa01bc8ab005234b45374011a8920f4c000928f143200444f2400984f200fc01b803f04f6002413c803a807f00fc064827b04f202b4092809e807f09e406480d2807b03740d580868007000c02c40198006006201dc003150d00c6001862e805f000c04e402b80062b6a014c00314d90076019835e8027000c02940099b9e004c84088b30011004e1fe90a28013428c5a880031df2010c84f80071cf605bc7c18055049200245419099090a004c23f803b214d004e02a8f83049200246e78ef9178a033c8298be1048900268328dcf027a3be2001c029003a589c01588b30002002400181410682004c017896d29be378402a8807111e28142ab8d811b9a018c842402b805e000c0098021031d00a6014814100120d043bf801d00563d3401880090682011c56b4031828200c2015c09500b600bc0018141002618c44b6803d136e10bc14c8b4f1362260c5a9828d005500f600483410efd00a60498787028201d405386212b990076004800306be00743c381410682004c01782af056a09341c783c1102e489c0538621004201fc0274009805202cc0a08009002600bc3188437083600f46e18dcf1b8e35240c789768053000c217803f0282536c1a584c7136202e414889b4801300a4210800880530adc05980090c4202140048029085e000c020835c808f05043bf87af014500a60048421056d002601791bd00260abc4f48013005e450c00491bd00ae5144009802f1d1210bc001802f011e5342004d1bd00ae10bca28802900060022014c02f011d004e00980030101004e0268013037600a413c80ac805305040018007005200846e14029828200a4236803d1442360201fc02100ed00c62178b9c8053001c014803f284a00a40d881410006536c82c82cd20c211f453240298376004e01e80768007000c009802f048a4c74014808d00a23a0a014c0130006013426a40038026001c009803f0282092c014800320f2123436485570cea004c026843720f210a40a588d0805305041258341002600a40178003006210bc5a88f8b091a1c343bf8060806310dc83c808d098603e2009c01301423432009c14104960d04009806f0f0e1dfc02f80a280270254017808d0f1610bc00982af056a0914063855d006252bc0e59089297d00c64a083770e2500ae05f8069083a0f6c7398f78802710bc01781410056004c5a98b4f0062029404d80bf051a0a7c03483db1ef100c62178141011a1ff40178b530c1e02d402e8031051a0afc0d487fa8063050401880b5011a183caf6877b06824c92018c42f14060504046860f0052085c0178631142217bc064804514322bd444380470cde0e3c3f387790b6e00c4b648bdb2736588a009c02f0026450c0368a110aae01aa036c02f0026450c04d842f005600bc0099143049605041a080cb00d900ae0a0842f005e00ac03880130496450c1a089d9016202dc0364071805605042178b4f13ae28ec0549285016e06ec036c05d2bd900ae0a0802b169e275c52180a901924a12015c141085e00bc12583410026450c4ec80b113c602dc99080450f66278440e888c80271e2c046805b005e40bc009800f07a6091424f849726d6157401594af0619004e00680131b0501a630d92a12a260afa030c0a315b2011402fc7af15ad013e05485a3014900a61258341005205046e6805f0192017404b806d005e589c027405f828200a4125893f00c24274459805e80c3092c27e83410aae055202fcef702e2018457b402980d218c41258341042e05046e6907920fe01740368f8b00be2d3c01490091f025144044405f807e000c02f809680db050427e8557019901a601781412145018e383847f00d9017e386807080b329b45338a6f14a20d1c69640359ada0ecc2ab893f02de00d2022c0590282011402f84c900ba0324019838f0c26018c40d881f0f861ed49909199035653dc09f893b12620d2ca0496db0139018e973894480bf011426484c700b20504019838f1c16017402f87b10f661f0c40e813f25ce29fa02fc05d264206ac09f87c310364b9c5364059809601a4022c2c10067012c05580530066012c005873d01924aa413e8379098e011488f81d6806700cc0258781031a408402c8738808b012c1e88593102900ce0a0804b008a1324a4284c700be0f4c41980210065017e02284c90282012c2ab80c90e7a32bc0059447019e36fa022c04b008a09f404a805280971b3c025805f2abe018a025c6d90496070c02580bd0cfe1a1434380c90f02030c39d85e1004a49a4a0480990599030e36c824b0386012c34380c90e321bbc8b694090635012e343804a817b19fc34280bd253229cc04e40bd8e2e178205dc02f1205008e3a6802280b3002c02c40ab805e058a053c02f0c91028601794c8812b00bc9d94093805e5b1a045d197059500ce01996fa810f0bcc1dd40238eb2008a03ac02f034d01ce017969280db16248f6824725e10186001807080bf00bc04e4049835e34c2023c93f141e))) (q (ReplayFast.packedGroup 4 0x4be400287850aea1ba442f865b01760ada006c001001200bc30086ed290a00342118db914e5003600094850012000c30085f900f10016000800300660044006803929b60012008c001003a003600080331a190026000803300061e1401c800925f201cc006806700922992004c001000600e4914934b0012056c17c40018002000c97c872f007205046578a648003000c00b84d10072000408c80150f0a004438c802526ce4974a0e818303fe0cac4ac8031084e0062008c0170072000c08c84a50282004453240198282020a008c0030f0a02bcba484d1096a004200ac015002f000c1b184c7009654d488f8064802b0004001802f06b2005400d84d10f0a495c986855d23a6009c21489fa802b0004001878500720244ad84001802e005400080030d110056000800300720e3c00c80d505e60f0440e889702320b34017937f008a04a466c8a6e8003092c000400d80060d8a000c001003e1c6400187850e1e00349978015232e00e406081170069007e3c287350dd61294000808b005d00060018001026a134400bc04b01b1000600b833b004a1e1439a802300061294a27824b003e0f4401783d30ada00340078211107600048ba401f867600941df80cf288e01da00bc6af0d72001e26880038006012c661802b1036130c01b8a668007) (q (ReplayFast.packedGroup 3 0x1c51240038006027a003c09f00520bcc01796db169203c2002c0290696027c176877d042e008401e4003816a0b8c30b877d00ba0bc406e877b0682078412189948003155c001800900024d2c00287850e761baca5b800100060ad400440038f0a000c0068001001217e40038417001e00bc2129605001600cc01c855d023a0bd4268800d000e000403e800b0066000c5c48a54800f00540008009005e0044a4b83e70066001a00ac0150e2a00243008001005e0044539800d001600cc001878502da10b40db80171712134200bc785000a00e4016820e802b0024008949700064be43c28639056d004600180010012) (ReplayFast.packedGroup 0 0x6004c0008a70800700144ca80290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39678 : (runProg 6 (evenMask 217) (s39678,get4 s39678 0) p39678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h76 h82 h88 h90 h96 h100 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39678 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7402 u88 88),(R u1 Z4 1)⟩,⟨Z952,Z5356,Z952,Z952⟩,⟨Z1891,(R Z6202 u82 82),Z1891,Z1891⟩,⟨Z2797,(R Z6854 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R Z7529 u88 88),(R u65 Z238 65)⟩,⟨Z1080,(R (R Z5576 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2156,Z6436,Z2156,Z2156⟩,⟨Z2994,Z6971,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4822 u26 26) u90 90),Z7721,(R u65 Z449 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5943 u116 116),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2351,Z6615,Z2351,Z2351⟩,⟨Z3184,Z7107,Z3184,Z3184⟩⟩,⟨⟨Z706,Z5209,Z706,Z706⟩,⟨Z1492,Z6079,Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7442,(R u1 Z38 1)⟩,⟨Z975,(R (R Z5418 u26 26) u90 90),Z975,Z975⟩,⟨(R u104 Z2004 104),Z6255,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),(R Z6883 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z285,Z3847,(R Z7563 u88 88),Z285⟩,⟨Z1096,Z5649,Z1096,Z1096⟩,⟨(R u108 Z2178 108),Z6486,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3025 63),(R Z7006 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z5068,(R Z7756 u116 116),Z512⟩,⟨(R Z1366 u31 31),(R Z5978 u68 68),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2380,Z6670,Z2380,Z2380⟩,⟨Z3214,(R Z7134 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z722,(R (R Z5234 u26 26) u90 90),Z722,Z722⟩,⟨(R u32 Z1516 32),Z6110,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2598 49),(R Z6775 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3342,(R Z7246 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,Z7484,(R u1 Z100 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5478 u38 38) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6336,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R Z2884 u40 40),(R Z6906 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R Z7631 u116 116),(R u79 Z328 79)⟩,⟨(R Z1154 u31 31),(R (R Z5798 u38 38) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨Z3082,(R (R Z7039 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5107 u26 26) u90 90),(R Z7795 u116 116),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1394,(R Z6015 u68 68),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7167 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5288,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z6135,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u36 Z2667 36),(R (R Z6795 u68 68) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3432,(R Z7271 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3742,(R Z7508 u88 88),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1051,(R (R Z5531 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2125,(R Z6387 u88 88),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6940,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4781,(R Z7686 u116 116),(R u104 Z383 104)⟩,⟨(R u32 Z1191 32),Z5824,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2326,Z6571,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7074,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5187,Z7842,(R u79 Z660 79)⟩,⟨Z1447,Z6043,Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R Z6732 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7192 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,Z5325,Z917,Z917⟩,⟨Z1782,Z6164,Z1782,Z1782⟩,⟨Z2750,(R Z6827 u68 68),Z2750,Z2750⟩,⟨Z3493,Z7343,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z7408 u88 88) u116 116),(R u1 Z12 1)⟩,⟨Z962,(R (R Z5385 u38 38) u102 102),Z962,Z962⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6219 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2803 u102 102),(R (R Z6860 u68 68) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z255,Z3813,(R Z7537 u88 88),Z255⟩,⟨Z1084,(R (R Z5583 u26 26) u90 90),Z1084,Z1084⟩,⟨(R u108 Z2166 108),Z6442,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3005,Z6980,Z3005,Z3005⟩⟩,⟨⟨Z459,(R (R Z4868 u38 38) u102 102),Z7729,Z459⟩,⟨Z1274,(R Z5958 u68 68),Z1274,Z1274⟩,⟨Z2358,Z6622,Z2358,Z2358⟩,⟨Z3195,Z7117,Z3195,Z3195⟩⟩,⟨⟨Z710,Z5216,Z710,Z710⟩,⟨Z1496,Z6088,Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R Z7227 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨Z979,(R (R Z5424 u26 26) u90 90),Z979,Z979⟩,⟨(R u104 Z2010 104),Z6280,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6890,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3858,Z7578,(R Z295 u102 102)⟩,⟨Z1122,(R (R Z5677 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2187,Z6510,Z2187,Z2187⟩,⟨(R u127 Z3045 127),(R Z7013 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z530 15),Z5073,(R Z7766 u116 116),(R u15 Z530 15)⟩,⟨Z1375,(R Z5990 u68 68),Z1375,Z1375⟩,⟨Z2387,Z6694,Z2387,Z2387⟩,⟨Z3218,(R Z7142 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5249 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1536,(R Z6115 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R Z6780 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,(R (R Z7254 u82 82) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z113,Z3703,(R Z7489 u88 88),Z113⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5503,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2102,(R Z6350 u88 88),Z2102,Z2102⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6911 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,Z7641,(R u79 Z340 79)⟩,⟨Z1171,(R (R Z5802 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2280 108),Z6554,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3095 u44 44),(R Z7045 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5118 u38 38) u102 102),Z7807,(R u15 Z621 15)⟩,⟨(R u12 Z1404 12),(R (R Z6020 u68 68) u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6717 u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7171 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5300,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6140,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u49 Z2707 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R Z7282 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3749,(R Z7512 u88 88),(R u1 Z206 1)⟩,⟨Z1058,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1058,Z1058⟩,⟨(R Z2134 u97 97),(R Z6394 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2956 113),Z6945,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4790 u38 38) u102 102),Z7691,(R u1 Z411 1)⟩,⟨(R u32 Z1197 32),Z5843,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2331,Z6580,Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R Z7083 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,Z5195,(R Z7852 u116 116),Z677⟩,⟨(R Z1468 u31 31),Z6051,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2518 49),(R Z6736 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),(R Z7198 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z927,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z927,Z927⟩,⟨Z1809,(R Z6174 u82 82),Z1809,Z1809⟩,⟨(R Z2774 u38 38),(R Z6835 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3500,Z7376,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7422,(R u65 Z21 65)⟩,⟨(R Z966 u81 81),(R (R Z5389 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z6224 u82 82) u116 116),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z6871 u68 68) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R (R Z7543 u88 88) u116 116),(R Z270 u38 38)⟩,⟨Z1088,(R (R Z5618 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2170,Z6455,Z2170,Z2170⟩,⟨(R Z3014 u90 90),Z6988,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z492,(R (R Z4872 u38 38) u102 102),Z7735,Z492⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5963 u68 68) u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2367,Z6659,Z2367,Z2367⟩,⟨Z3200,Z7122,Z3200,Z3200⟩⟩,⟨⟨Z714,(R (R Z5222 u26 26) u90 90),Z714,Z714⟩,⟨(R u32 Z1502 32),Z6095,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2572 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R (R Z7235 u82 82) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7462,(R u65 Z66 65)⟩,⟨Z983,Z5436,Z983,Z983⟩,⟨(R u104 Z2065 104),Z6306,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,Z6897,Z2859,Z2859⟩⟩,⟨⟨(R Z299 u102 102),Z3866,Z7597,(R Z299 u102 102)⟩,⟨(R Z1126 u88 88),Z5698,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6522 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z7025,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5088 u26 26) u90 90),(R Z7773 u116 116),(R u79 Z555 79)⟩,⟨Z1382,(R Z5996 u68 68),Z1382,Z1382⟩,⟨(R Z2396 u102 102),Z6700,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3222,Z7148,Z3222,Z3222⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R Z5277 u38 38) u102 102),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6120,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2645 u116 116),(R Z6784 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3394,(R Z7261 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R (R Z7498 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z1031,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z1031,Z1031⟩,⟨(R Z2108 u33 33),(R Z6363 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2926 49),(R Z6916 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4759 u38 38) u102 102),(R Z7649 u116 116),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R (R Z5807 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6559 u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3101,(R Z7051 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5158 u38 38) u102 102),(R Z7815 u116 116),(R u79 Z645 79)⟩,⟨(R u12 Z1414 12),(R Z6026 u68 68),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2477 u16 16) u44 44),(R Z6722 u68 68),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨(R u127 Z3250 127),(R Z7177 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5309,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6154,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z6805 u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R (R Z7290 u82 82) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R Z7518 u88 88),(R u1 Z213 1)⟩,⟨(R Z1071 u81 81),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2142,Z6406,Z2142,Z2142⟩,⟨Z2977,(R Z6949 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z424 1),Z4796,Z7696,(R u1 Z424 1)⟩,⟨Z1201,Z5861,Z1201,Z1201⟩,⟨Z2341,(R Z6590 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R Z7087 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z5201,Z690,Z690⟩,⟨Z1478,Z6062,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z6740 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z5335 u26 26) u90 90),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6182 u82 82),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2778 u38 38),(R Z6840 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3521,Z7393,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3615,Z7434,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z971,Z5408,Z971,Z971⟩,⟨(R Z1923 u97 97),(R Z6238 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2824 63),(R Z6879 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z275,Z3830,(R Z7555 u88 88),Z275⟩,⟨Z1092,(R (R Z5622 u38 38) u102 102),Z1092,Z1092⟩,⟨(R u108 Z2174 108),Z6478,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3018,Z6992,Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5058,Z7744,(R (R Z508 u76 76) u90 90)⟩,⟨Z1355,(R Z5972 u68 68),Z1355,Z1355⟩,⟨(R Z2374 u38 38),(R Z6664 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3210,Z7127,Z3210,Z3210⟩⟩,⟨⟨Z718,(R (R Z5228 u26 26) u90 90),Z718,Z718⟩,⟨Z1509,(R Z6102 u82 82),Z1509,Z1509⟩,⟨Z2594,(R Z6764 u68 68),Z2594,Z2594⟩,⟨Z3324,(R Z7240 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z7467,Z88⟩,⟨Z987,Z5453,Z987,Z987⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6318,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2874,(R Z6901 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z315 15),Z3875,Z7622,(R u15 Z315 15)⟩,⟨Z1130,(R (R Z5792 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2224 108),Z6535,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z7033,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5100,Z7785,(R u12 Z567 12)⟩,⟨Z1389,(R Z6006 u68 68),Z1389,Z1389⟩,⟨(R Z2400 u102 102),(R Z6706 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3226,Z7159,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5282 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2657 36),(R Z6791 u68 68),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3412,(R Z7266 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3735,(R Z7502 u88 88),(R u36 Z148 36)⟩,⟨(R Z1044 u17 17),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2113,(R Z6371 u88 88),Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6935,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4775 u38 38) u102 102),(R Z7682 u116 116),(R (R Z375 u16 16) u40 40)⟩,⟨Z1186,(R (R Z5813 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨(R u108 Z3113 108),Z7064,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5162 u38 38) u102 102),Z7838,(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6031,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u104 Z2494 104),(R (R Z6728 u68 68) u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3254 127),(R Z7186 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5319,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6159 u116 116),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2739 113),(R Z6819 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,(R Z7308 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3764,(R Z7522 u88 88),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z5568 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2146,Z6414,Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R (R Z6956 u88 88) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4810,Z7708,(R u65 Z440 65)⟩,⟨Z1247,Z5872,Z1247,Z1247⟩,⟨Z2345,Z6598,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7093 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z5205,Z702,Z702⟩,⟨Z1482,Z6067,Z1482,Z1482⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6746 u68 68),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7206 u82 82) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z948,(R (R Z5343 u38 38) u102 102),Z948,Z948⟩,⟨(R u36 Z1822 36),(R Z6195 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2788,(R Z6846 u68 68),Z2788,Z2788⟩,⟨Z3538,(R Z7398 u88 88),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7403 u88 88),(R u1 Z5 1)⟩,⟨Z953,(R (R Z5382 u38 38) u102 102),Z953,Z953⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6203 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2800 u102 102),(R Z6855 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R Z7530 u88 88),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5577 u26 26) u90 90),Z1081,Z1081⟩,⟨(R u108 Z2163 108),(R Z6438 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,Z6972,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4823 u26 26) u90 90),Z7722,(R u65 Z450 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5954 u68 68),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2352,Z6616,Z2352,Z2352⟩,⟨Z3188,Z7108,Z3188,Z3188⟩⟩,⟨⟨Z707,(R (R Z5213 u38 38) u102 102),Z707,Z707⟩,⟨Z1493,Z6080,Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7444,(R u1 Z39 1)⟩,⟨Z976,(R (R Z5419 u26 26) u90 90),Z976,Z976⟩,⟨(R u104 Z2006 104),Z6256,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),(R Z6884 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z287,Z3848,(R (R Z7564 u88 88) u116 116),Z287⟩,⟨Z1110,Z5651,Z1110,Z1110⟩,⟨Z2179,Z6494,Z2179,Z2179⟩,⟨(R u63 Z3035 63),Z7008,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5069,Z7758,(R u15 (R u12 Z517 12) 15)⟩,⟨Z1369,(R Z5980 u68 68),Z1369,Z1369⟩,⟨Z2381,(R Z6690 u116 116),Z2381,Z2381⟩,⟨Z3215,Z7136,Z3215,Z3215⟩⟩,⟨⟨Z723,(R (R Z5238 u38 38) u102 102),Z723,Z723⟩,⟨Z1520,Z6111,Z1520,Z1520⟩,⟨(R u49 Z2607 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3345,(R Z7248 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,(R Z7486 u116 116),(R u1 Z101 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5480 u38 38) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2083,(R Z6338 u116 116),Z2083,Z2083⟩,⟨(R Z2885 u40 40),(R Z6907 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,Z7632,(R u79 Z331 79)⟩,⟨(R Z1155 u31 31),(R (R Z5799 u38 38) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2269 108),Z6546,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3086,(R Z7042 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5111 u26 26) u90 90),Z7796,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u32 Z1399 32),(R Z6016 u68 68),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6714 u68 68) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z7168,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5294,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6136,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2669,(R (R Z6796 u68 68) u88 88),Z2669,Z2669⟩,⟨Z3434,(R Z7279 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z194,Z3745,(R (R Z7509 u88 88) u116 116),Z194⟩,⟨Z1052,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z1052,Z1052⟩,⟨(R Z2130 u97 97),(R Z6388 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2952 113),Z6942,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4782,Z7687,(R u104 Z394 104)⟩,⟨Z1192,Z5828,Z1192,Z1192⟩,⟨Z2327,Z6572,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z7078,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z5190,(R Z7849 u116 116),Z669⟩,⟨Z1452,(R Z6046 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z6733 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7193 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z922,Z5326,Z922,Z922⟩,⟨Z1785,Z6166,Z1785,Z1785⟩,⟨Z2753,(R Z6829 u68 68),Z2753,Z2753⟩,⟨Z3495,(R Z7350 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3575,(R Z7409 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z963,(R (R Z5386 u38 38) u102 102),Z963,Z963⟩,⟨(R Z1897 u33 33),(R Z6220 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2804 u102 102),(R Z6861 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z261,Z3814,(R Z7538 u88 88),Z261⟩,⟨Z1085,(R (R Z5585 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2167,Z6446,Z2167,Z2167⟩,⟨Z3008,Z6982,Z3008,Z3008⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4869 u38 38) u102 102),(R Z7730 u116 116),(R u12 Z460 12)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5959 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2360,Z6623,Z2360,Z2360⟩,⟨Z3196,Z7118,Z3196,Z3196⟩⟩,⟨⟨Z711,Z5218,Z711,Z711⟩,⟨Z1497,(R Z6090 u116 116),Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z7228 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7453,(R u1 Z43 1)⟩,⟨Z980,(R (R Z5427 u26 26) u90 90),Z980,Z980⟩,⟨(R u104 Z2013 104),Z6292,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),Z6892,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3860,Z7589,(R Z296 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5678 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7015,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5074 u26 26) u90 90),(R Z7767 u116 116),(R u15 Z531 15)⟩,⟨Z1376,(R Z5991 u68 68),Z1376,Z1376⟩,⟨Z2390,Z6695,Z2390,Z2390⟩,⟨Z3219,Z7143,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z735 15),Z5251,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1546,(R Z6116 u88 88),Z1546,Z1546⟩,⟨(R u113 Z2634 113),(R Z6781 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R Z7255 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7491 u88 88),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5504,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z2104 u33 33),(R Z6354 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2912,(R Z6913 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7642,(R u79 Z341 79)⟩,⟨Z1174,(R (R Z5803 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6555,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7047 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z5124,(R Z7812 u116 116),(R u15 Z622 15)⟩,⟨(R u32 (R u12 Z1411 12) 32),(R Z6022 u68 68),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6719 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7172,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5303,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u49 Z2713 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3452,(R (R Z7287 u82 82) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R Z7513 u88 88),(R u1 Z207 1)⟩,⟨Z1059,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z1059,Z1059⟩,⟨(R Z2135 u97 97),(R Z6395 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2958 113),(R Z6946 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4791,Z7693,(R u1 Z414 1)⟩,⟨Z1198,Z5847,Z1198,Z1198⟩,⟨Z2338,Z6586,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z7084 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,Z5196,Z678,Z678⟩,⟨(R Z1469 u31 31),Z6054,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6737 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3263 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z934,(R (R Z5332 u26 26) u90 90),Z934,Z934⟩,⟨Z1810,(R Z6175 u82 82),Z1810,Z1810⟩,⟨Z2775,(R (R Z6836 u68 68) u116 116),Z2775,Z2775⟩,⟨Z3501,Z7384,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7423,(R u65 Z24 65)⟩,⟨(R Z967 u81 81),Z5397,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6226 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2811 63),(R Z6872 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3826,(R Z7545 u88 88),(R Z271 u38 38)⟩,⟨Z1089,(R (R Z5619 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2171,Z6458,Z2171,Z2171⟩,⟨(R Z3015 u90 90),(R Z6989 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z503,(R (R Z4873 u38 38) u102 102),Z7737,Z503⟩,⟨(R Z1287 u81 81),(R (R Z5964 u68 68) u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2369 u38 38),Z6660,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,Z7124,Z3201,Z3201⟩⟩,⟨⟨Z715,(R (R Z5223 u26 26) u90 90),Z715,Z715⟩,⟨(R u32 Z1503 32),Z6098,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2573 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7236 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7464,(R u65 Z68 65)⟩,⟨Z984,Z5439,Z984,Z984⟩,⟨(R u104 Z2066 104),Z6310,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2860,(R Z6898 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z300,Z3868,Z7604,Z300⟩,⟨(R Z1127 u82 82),(R (R Z5789 u38 38) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u108 Z2218 108),Z6526,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5093 u38 38) u102 102),Z7774,(R u79 Z556 79)⟩,⟨Z1383,(R Z5998 u68 68),Z1383,Z1383⟩,⟨Z2397,(R Z6702 u116 116),Z2397,Z2397⟩,⟨Z3223,(R Z7149 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5278 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1550 u96 96),Z6122,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2652,(R Z6785 u68 68),Z2652,Z2652⟩,⟨Z3395,(R (R Z7262 u82 82) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7499 u88 88),(R u65 Z130 65)⟩,⟨Z1032,(R (R Z5514 u26 26) u90 90),Z1032,Z1032⟩,⟨(R Z2109 u33 33),(R Z6366 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2927 49),(R Z6929 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z349,Z4768,Z7651,Z349⟩,⟨(R Z1180 u88 88),(R (R Z5810 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6560 u116 116),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7052 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5159 u38 38) u102 102),(R Z7816 u116 116),(R u79 Z646 79)⟩,⟨Z1429,(R Z6027 u68 68),Z1429,Z1429⟩,⟨(R (R Z2478 u16 16) u40 40),(R Z6723 u68 68),(R (R Z2478 u16 16) u40 40),(R (R Z2478 u16 16) u40 40)⟩,⟨(R u127 Z3251 127),(R Z7180 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5313 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6155,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R Z6814 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R (R Z7291 u82 82) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R (R Z7519 u88 88) u116 116),(R u65 Z221 65)⟩,⟨(R Z1072 u81 81),(R (R Z5561 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2143,Z6410,Z2143,Z2143⟩,⟨Z2986,(R Z6950 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z4797,Z7701,(R u1 Z426 1)⟩,⟨(R u32 Z1202 32),Z5863,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2342,(R Z6591 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7089 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z5202,Z691,Z691⟩,⟨Z1479,Z6063,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6742 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7203 u82 82) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5336 u26 26) u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6186 u82 82),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2779 u38 38),(R Z6842 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3524,Z7394,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z7435,Z35⟩,⟨Z972,Z5411,Z972,Z972⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6880 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z276,Z3831,(R Z7556 u88 88),Z276⟩,⟨Z1093,(R (R Z5623 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u108 Z2175 108),(R Z6482 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3019 63),(R Z6998 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5059 u26 26) u90 90),(R Z7745 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1356,(R (R Z5974 u68 68) u88 88),Z1356,Z1356⟩,⟨Z2375,Z6666,Z2375,Z2375⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩,⟨⟨Z719,(R (R Z5230 u26 26) u90 90),Z719,Z719⟩,⟨Z1510,(R Z6103 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R (R Z6765 u68 68) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7242 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,Z7475,(R u1 Z89 1)⟩,⟨Z988,(R (R Z5473 u38 38) u102 102),Z988,Z988⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6326,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6902 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3876,(R Z7627 u116 116),(R u15 Z317 15)⟩,⟨Z1141,(R (R Z5793 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u108 Z2225 108),Z6536,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,(R Z7034 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5102 u26 26) u90 90),(R Z7791 u116 116),(R u12 Z568 12)⟩,⟨Z1390,(R Z6007 u68 68),Z1390,Z1390⟩,⟨Z2401,(R Z6708 u116 116),Z2401,Z2401⟩,⟨Z3227,(R Z7160 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5283 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6131,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R Z6792 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,(R Z7268 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3737,(R Z7503 u88 88),(R u36 (R u12 Z150 12) 36)⟩,⟨(R Z1045 u17 17),(R (R Z5525 u26 26) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2115,(R Z6378 u88 88),Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6936,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4777,Z7683,(R (R Z377 u16 16) u40 40)⟩,⟨(R u32 Z1187 32),(R (R Z5814 u38 38) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2312,Z6566,Z2312,Z2312⟩,⟨(R u108 Z3116 108),Z7066,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5163 u38 38) u102 102),Z7839,(R u79 Z657 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6034 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6729 u68 68),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3255 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z887 u17 17),Z5320,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z1765,(R Z6160 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z6820 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,(R (R Z7317 u88 88) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3765,(R Z7525 u88 88),(R u65 Z232 65)⟩,⟨Z1077,(R (R Z5569 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R Z6957 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4814 u26 26) u90 90),Z7711,(R u65 Z441 65)⟩,⟨Z1248,(R Z5887 u82 82),Z1248,Z1248⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,⟨Z3175,(R Z7094 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z703,Z5206,Z703,Z703⟩,⟨Z1483,Z6070,Z1483,Z1483⟩,⟨Z2541,(R Z6747 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z949,Z5345,Z949,Z949⟩,⟨(R u36 Z1828 36),(R Z6196 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2790,(R Z6847 u68 68),Z2790,Z2790⟩,⟨Z3542,(R Z7399 u88 88),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7405 u88 88),(R u1 Z8 1)⟩,⟨Z960,(R (R Z5383 u38 38) u102 102),Z960,Z960⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6210 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2801,(R Z6857 u68 68),Z2801,Z2801⟩⟩,⟨⟨Z244,Z3794,(R Z7535 u88 88),Z244⟩,⟨Z1082,(R (R Z5580 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2164 108),(R Z6439 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3002,Z6978,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4825 u26 26) u90 90),(R Z7727 u116 116),(R u65 Z452 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5955 u68 68),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2354,(R Z6619 u116 116),Z2354,Z2354⟩,⟨Z3189,Z7114,Z3189,Z3189⟩⟩,⟨⟨Z708,Z5214,Z708,Z708⟩,⟨Z1494,Z6086,Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7445,(R u1 Z40 1)⟩,⟨Z977,(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),Z977,Z977⟩,⟨(R u104 Z2007 104),Z6264,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),(R Z6887 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,Z3849,(R (R Z7565 u88 88) u116 116),Z290⟩,⟨Z1111,(R (R Z5673 u38 38) u102 102),Z1111,Z1111⟩,⟨Z2180,Z6495,Z2180,Z2180⟩,⟨(R u63 Z3036 63),Z7010,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5070,(R Z7763 u116 116),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1370,(R Z5982 u68 68),Z1370,Z1370⟩,⟨Z2384,(R Z6691 u116 116),Z2384,Z2384⟩,⟨Z3216,Z7137,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),Z5241,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,Z6112,Z1534,Z1534⟩,⟨(R u49 Z2610 49),(R Z6777 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7251 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7487 u116 116),(R u1 Z103 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5489,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2086,Z6342,Z2086,Z2086⟩,⟨(R u104 Z2888 104),(R Z6908 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,Z7639,(R u79 Z334 79)⟩,⟨Z1167,(R (R Z5800 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u108 Z2271 108),Z6547,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3092 u44 44),(R Z7043 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5112 u26 26) u90 90),Z7804,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R (R Z6018 u68 68) u116 116),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6715 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z7169,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5295,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z6138,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨Z2700,(R (R Z6797 u68 68) u88 88),Z2700,Z2700⟩,⟨Z3437,(R (R Z7280 u82 82) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,(R Z7510 u88 88),(R u1 Z200 1)⟩,⟨Z1053,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z1053,Z1053⟩,⟨(R Z2131 u97 97),(R (R Z6390 u88 88) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2953 113),(R Z6943 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4784,Z7688,(R (R Z400 u68 68) u88 88)⟩,⟨(R u32 Z1193 32),Z5836,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2328,Z6578,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z7080,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z671,Z5193,(R Z7850 u116 116),Z671⟩,⟨Z1464,(R Z6047 u88 88),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R (R Z6734 u68 68) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7194 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z925,(R (R Z5327 u26 26) u90 90),Z925,Z925⟩,⟨(R Z1791 u33 33),Z6168,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2755,(R Z6830 u68 68),Z2755,Z2755⟩,⟨Z3496,Z7356,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7410 u88 88),(R u65 Z19 65)⟩,⟨(R Z964 u81 81),(R (R Z5387 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1911,(R (R Z6222 u82 82) u116 116),Z1911,Z1911⟩,⟨(R Z2805 u102 102),(R Z6862 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z268,Z3816,(R Z7540 u88 88),Z268⟩,⟨Z1086,(R (R Z5589 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2168,Z6450,Z2168,Z2168⟩,⟨Z3012,Z6983,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4870 u38 38) u102 102),(R Z7731 u116 116),(R u12 Z472 12)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5960 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2361,Z6626,Z2361,Z2361⟩,⟨Z3197,Z7119,Z3197,Z3197⟩⟩,⟨⟨Z712,Z5219,Z712,Z712⟩,⟨Z1499,(R Z6091 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u96 96),(R Z7229 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7458 u116 116),(R u1 Z44 1)⟩,⟨Z981,(R (R Z5428 u26 26) u90 90),Z981,Z981⟩,⟨Z2029,(R Z6294 u88 88),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6893,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3861,Z7593,(R Z297 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5679 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),Z6519,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7023,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5079 u38 38) u102 102),Z7768,(R u79 Z550 79)⟩,⟨Z1377,(R Z5992 u68 68),Z1377,Z1377⟩,⟨Z2393,Z6696,Z2393,Z2393⟩,⟨Z3220,Z7144,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),Z5254,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6118,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6782 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z7256 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7495 u88 88),(R u65 Z127 65)⟩,⟨Z1023,Z5508,Z1023,Z1023⟩,⟨(R Z2105 u33 33),(R Z6358 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2920 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7643,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R (R Z5804 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6556,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3097 u44 44),(R Z7049 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5129 u38 38) u102 102),Z7813,(R u15 Z630 15)⟩,⟨(R u32 Z1412 32),(R Z6023 u68 68),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2454,(R Z6720 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5307,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6147,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R Z7288 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3758,(R Z7514 u88 88),(R u1 Z211 1)⟩,⟨Z1063,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z1063,Z1063⟩,⟨Z2136,(R Z6398 u88 88),Z2136,Z2136⟩,⟨Z2961,(R Z6947 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4792,(R Z7694 u116 116),(R u1 Z415 1)⟩,⟨(R u32 Z1199 32),Z5851,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2339,Z6587,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7085 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R (R Z5199 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1470 u31 31),Z6058,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),(R Z6738 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7200 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z935,(R (R Z5333 u26 26) u90 90),Z935,Z935⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6178 u82 82) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2776 u38 38),(R Z6837 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3517,Z7387,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7426,(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z5398,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6227 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),(R Z6873 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R Z7553 u88 88),(R Z272 u38 38)⟩,⟨Z1090,(R (R Z5620 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2172,Z6460,Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z6990,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4874 u38 38) u102 102),Z7739,(R (R Z506 u76 76) u90 90)⟩,⟨Z1341,(R Z5968 u68 68),Z1341,Z1341⟩,⟨(R Z2370 u38 38),(R Z6662 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3208,(R Z7125 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z716,(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),Z716,Z716⟩,⟨(R u32 Z1504 32),Z6099,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2575 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,(R Z7238 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7465 u116 116),(R u65 Z70 65)⟩,⟨Z985,(R (R Z5445 u38 38) u102 102),Z985,Z985⟩,⟨(R u104 Z2076 104),Z6312,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2870,Z6899,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7609 u116 116),(R u15 Z308 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5790 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 Z2219 108),Z6530,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),(R Z7031 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5098,Z7775,(R u79 Z557 79)⟩,⟨Z1387,(R Z5999 u68 68),Z1387,Z1387⟩,⟨(R Z2398 u102 102),(R Z6703 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,Z7150,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5279 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1551 u90 90),Z6126,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u36 Z2653 36),(R Z6789 u68 68),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3397,(R Z7263 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,(R Z7500 u88 88),(R Z139 u68 68)⟩,⟨Z1037,(R (R Z5519 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2110,(R Z6367 u88 88),Z2110,Z2110⟩,⟨(R u49 Z2929 49),(R Z6932 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z353,Z4769,(R Z7657 u116 116),Z353⟩,⟨Z1181,(R (R Z5811 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6562,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),Z7058,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5160 u38 38) u102 102),Z7817,(R u79 Z647 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6028 u68 68),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u44 44),(R Z6725 u68 68),(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R (R Z2479 u16 16) u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R Z7184 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5315,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6156,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2733 113),(R Z6817 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R Z7292 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R Z7520 u88 88),(R u65 Z225 65)⟩,⟨(R Z1074 u81 81),(R (R Z5565 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2144,Z6411,Z2144,Z2144⟩,⟨(R Z2987 u26 26),(R Z6953 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4804 u38 38) u102 102),(R Z7702 u116 116),(R u65 Z434 65)⟩,⟨Z1205,Z5869,Z1205,Z1205⟩,⟨Z2343,Z6594,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z7091 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z694 u16 16),Z5203,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1480,Z6064,Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z6744 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5337 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1817 u97 97),(R Z6190 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2781,(R Z6844 u68 68),Z2781,Z2781⟩,⟨Z3525,(R Z7395 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,Z7440,(R u1 Z36 1)⟩,⟨Z973,Z5413,Z973,Z973⟩,⟨(R Z2001 u40 40),Z6246,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R (R Z6881 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z281,Z3832,(R (R Z7561 u88 88) u116 116),Z281⟩,⟨Z1094,(R (R Z5624 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2176 108),(R Z6483 u116 116),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3023 63),Z7003,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5064 u38 38) u102 102),Z7747,(R Z510 u90 90)⟩,⟨(R Z1362 u31 31),(R (R Z5975 u68 68) u88 88),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2377,Z6667,Z2377,Z2377⟩,⟨Z3212,Z7131,Z3212,Z3212⟩⟩,⟨⟨Z720,(R (R Z5231 u26 26) u90 90),Z720,Z720⟩,⟨(R u32 Z1514 32),(R Z6104 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2596 49),(R Z6767 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7244 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z7476 u116 116),(R u1 Z91 1)⟩,⟨Z989,(R (R Z5474 u38 38) u102 102),Z989,Z989⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6334,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2882 u40 40),(R (R Z6903 u82 82) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,Z7629,(R u15 Z318 15)⟩,⟨Z1142,(R (R Z5796 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2229,Z6538,Z2229,Z2229⟩,⟨Z3071,(R Z7035 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5103 u26 26) u90 90),Z7793,(R u12 Z579 12)⟩,⟨Z1392,(R Z6008 u68 68),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6710,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,Z7161,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5284 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6132,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z6793 u68 68) u88 88),Z2665,Z2665⟩,⟨Z3418,(R (R Z7269 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3739,(R Z7504 u88 88),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1046 u17 17),(R (R Z5528 u26 26) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2116,(R Z6379 u88 88),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6937,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4779,Z7684,(R (R Z378 u16 16) u40 40)⟩,⟨Z1188,(R (R Z5815 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2318,Z6568,Z2318,Z2318⟩,⟨(R Z3119 u116 116),Z7067,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5164 u38 38) u102 102),(R Z7840 u116 116),(R u79 Z658 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6035 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6730 u68 68),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3256 127),(R Z7190 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5323,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u36 Z1770 36),Z6162,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),(R Z6825 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z7331,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3769,(R Z7527 u88 88),(R u65 Z233 65)⟩,⟨Z1078,(R (R Z5571 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2154,Z6418,Z2154,Z2154⟩,⟨(R Z2991 u26 26),(R Z6958 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),Z7719,(R u65 Z446 65)⟩,⟨Z1254,Z5911,Z1254,Z1254⟩,⟨Z2348,Z6607,Z2348,Z2348⟩,⟨Z3177,Z7105,Z3177,Z3177⟩⟩,⟨⟨Z704,Z5207,Z704,Z704⟩,⟨Z1490,Z6071,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7209 u82 82) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z950,Z5348,Z950,Z950⟩,⟨(R u36 Z1834 36),(R Z6198 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2792,(R Z6848 u68 68),Z2792,Z2792⟩,⟨Z3547,(R Z7400 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z7407 u88 88),(R u1 Z9 1)⟩,⟨Z961,(R (R Z5384 u38 38) u102 102),Z961,Z961⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6218 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2802 u102 102),(R Z6859 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z247,Z3810,(R (R Z7536 u88 88) u116 116),Z247⟩,⟨Z1083,(R (R Z5581 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u108 Z2165 108),(R Z6440 u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3003,(R Z6979 u116 116),Z3003,Z3003⟩⟩,⟨⟨Z455,(R (R Z4829 u38 38) u102 102),Z7728,Z455⟩,⟨Z1273,(R Z5956 u68 68),Z1273,Z1273⟩,⟨Z2355,(R Z6620 u116 116),Z2355,Z2355⟩,⟨Z3194,Z7116,Z3194,Z3194⟩⟩,⟨⟨Z709,Z5215,Z709,Z709⟩,⟨Z1495,Z6087,Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R Z7226 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7449,(R u1 Z41 1)⟩,⟨Z978,(R (R Z5423 u26 26) u90 90),Z978,Z978⟩,⟨(R u104 Z2009 104),Z6272,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6889,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z294,Z3854,(R Z7566 u88 88),Z294⟩,⟨Z1112,(R (R Z5676 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2182,Z6502,Z2182,Z2182⟩,⟨(R u63 Z3037 63),Z7012,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5072,Z7765,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1371,(R Z5988 u68 68),Z1371,Z1371⟩,⟨Z2386,(R Z6692 u116 116),Z2386,Z2386⟩,⟨Z3217,Z7141,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z5245,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1535,(R Z6114 u88 88),Z1535,Z1535⟩,⟨(R u113 Z2632 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z7253 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,Z7488,(R u1 Z104 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5491,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2089,Z6346,Z2089,Z2089⟩,⟨(R u104 Z2899 104),(R Z6909 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7640 u116 116),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5801 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2274 108),Z6548,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),(R Z7044 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,(R (R Z5114 u26 26) u90 90),(R Z7805 u116 116),Z618⟩,⟨(R u32 Z1401 32),(R (R Z6019 u68 68) u116 116),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6716 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7170 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5297,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6139,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u49 Z2706 49),(R (R Z6798 u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z7281 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3747,(R Z7511 u88 88),(R u1 Z201 1)⟩,⟨Z1057,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z1057,Z1057⟩,⟨(R Z2133 u97 97),(R (R Z6391 u88 88) u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2955 113),Z6944,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R (R Z4785 u26 26) u90 90),Z7689,Z406⟩,⟨(R u32 Z1196 32),Z5839,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2329,Z6579,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z7082 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,(R (R Z5194 u26 26) u90 90),Z7851,Z676⟩,⟨Z1465,Z6050,Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6735 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7196 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z926,(R (R Z5328 u26 26) u90 90),Z926,Z926⟩,⟨Z1808,(R Z6172 u82 82),Z1808,Z1808⟩,⟨Z2768,(R Z6833 u68 68),Z2768,Z2768⟩,⟨Z3498,Z7361,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7415,(R u65 Z20 65)⟩,⟨(R Z965 u81 81),(R (R Z5388 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1912,(R (R Z6223 u82 82) u116 116),Z1912,Z1912⟩,⟨Z2806,(R Z6870 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3817,(R Z7542 u88 88),(R Z269 u38 38)⟩,⟨Z1087,Z5591,Z1087,Z1087⟩,⟨Z2169,Z6454,Z2169,Z2169⟩,⟨(R Z3013 u90 90),Z6986,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4871 u38 38) u102 102),Z7732,(R Z484 u26 26)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5962 u68 68) u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,Z6628,Z2364,Z2364⟩,⟨Z3199,Z7120,Z3199,Z3199⟩⟩,⟨⟨Z713,Z5220,Z713,Z713⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R (R Z6758 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R Z7234 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7459,(R u1 Z45 1)⟩,⟨Z982,(R (R Z5430 u26 26) u90 90),Z982,Z982⟩,⟨(R u104 Z2064 104),Z6302,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,Z6895,Z2855,Z2855⟩⟩,⟨⟨(R Z298 u102 102),Z3863,Z7596,(R Z298 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5688,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6520,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7024 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5083,Z7772,(R u79 Z551 79)⟩,⟨Z1381,(R Z5994 u68 68),Z1381,Z1381⟩,⟨(R Z2395 u102 102),Z6698,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3221,Z7146,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z739 15),Z5257,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6119,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6783 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z7259 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R Z7497 u88 88),(R u65 Z128 65)⟩,⟨Z1025,(R (R Z5509 u26 26) u90 90),Z1025,Z1025⟩,⟨(R Z2107 u33 33),(R Z6362 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2921 49),(R Z6915 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4754 u26 26) u90 90),Z7648,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R (R Z5806 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6558 u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7050 u82 82) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5157 u38 38) u102 102),Z7814,(R u15 Z634 15)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R Z6024 u68 68),(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6721 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z7176 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5308,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1758,Z6148,Z1758,Z1758⟩,⟨(R u113 Z2727 113),(R (R Z6804 u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R Z7289 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3759,(R Z7516 u88 88),(R u1 Z212 1)⟩,⟨(R Z1070 u81 81),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2141,(R Z6399 u88 88),Z2141,Z2141⟩,⟨Z2965,(R Z6948 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z4795,Z7695,(R u1 Z421 1)⟩,⟨(R u32 Z1200 32),Z5853,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2340,Z6588,Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R Z7086 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z5200,Z689,Z689⟩,⟨(R Z1471 u31 31),Z6059,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),(R Z6739 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7201 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z936,(R (R Z5334 u26 26) u90 90),Z936,Z936⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6179 u82 82) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2777 u38 38),(R Z6838 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3519,(R Z7392 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7432,(R u65 Z28 65)⟩,⟨Z970,Z5400,Z970,Z970⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6230 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6878 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3829,(R (R Z7554 u88 88) u116 116),(R Z273 u38 38)⟩,⟨Z1091,(R (R Z5621 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2173 108),Z6462,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3017 u90 90),Z6991,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4875 u38 38) u102 102),Z7740,(R Z507 u76 76)⟩,⟨Z1343,(R Z5970 u68 68),Z1343,Z1343⟩,⟨Z2371,(R Z6663 u116 116),Z2371,Z2371⟩,⟨Z3209,Z7126,Z3209,Z3209⟩⟩,⟨⟨Z717,(R (R Z5227 u26 26) u90 90),Z717,Z717⟩,⟨Z1508,Z6100,Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6763 u68 68) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3323,(R Z7239 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3665,Z7466,(R (R Z87 u68 68) u82 82)⟩,⟨Z986,Z5447,Z986,Z986⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6314,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2872,Z6900,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7611,(R u15 Z309 15)⟩,⟨Z1129,(R (R Z5791 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z6534,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),Z7032,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5099,Z7783,(R Z562 u76 76)⟩,⟨Z1388,(R Z6000 u68 68),Z1388,Z1388⟩,⟨(R Z2399 u102 102),(R Z6704 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3225,Z7151,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5281 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6128,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u36 Z2655 36),(R (R Z6790 u68 68) u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3399,(R Z7264 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3724,(R Z7501 u88 88),(R u12 Z146 12)⟩,⟨Z1038,(R (R Z5520 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2112,(R Z6370 u88 88),Z2112,Z2112⟩,⟨(R u49 Z2930 49),Z6934,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z365,(R (R Z4770 u26 26) u90 90),Z7674,Z365⟩,⟨(R u32 Z1184 32),(R (R Z5812 u38 38) u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2295,Z6563,Z2295,Z2295⟩,⟨Z3110,Z7062,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5161 u38 38) u102 102),(R Z7837 u116 116),(R u79 Z648 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6030,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6727 u68 68),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3253 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5318 u38 38) u102 102),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6158 u116 116),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),(R Z6818 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7299,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R Z7521 u88 88),(R u65 Z226 65)⟩,⟨(R Z1075 u81 81),(R (R Z5567 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨(R Z2988 u26 26),(R Z6955 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4806,Z7703,(R u65 Z437 65)⟩,⟨Z1235,Z5870,Z1235,Z1235⟩,⟨Z2344,Z6595,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z695 u16 16),Z5204,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1481,Z6066,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5339 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z1821 36),(R Z6194 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2783,(R (R Z6845 u68 68) u116 116),Z2783,Z2783⟩,⟨Z3536,Z7397,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7441 u116 116),(R u1 Z37 1)⟩,⟨Z974,Z5415,Z974,Z974⟩,⟨(R Z2002 u40 40),Z6248,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6882 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3842,(R Z7562 u88 88),Z284⟩,⟨Z1095,Z5647,Z1095,Z1095⟩,⟨(R u108 Z2177 108),(R Z6484 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3024 63),Z7005,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5066,Z7755,(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),(R (R Z5976 u68 68) u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2378,Z6668,Z2378,Z2378⟩,⟨Z3213,Z7133,Z3213,Z3213⟩⟩,⟨⟨Z721,(R (R Z5232 u26 26) u90 90),Z721,Z721⟩,⟨(R u32 Z1515 32),Z6108,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2597 49),(R Z6768 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R Z7245 u82 82) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7483 u116 116),(R u1 Z92 1)⟩,⟨Z990,(R (R Z5477 u38 38) u102 102),Z990,Z990⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6335,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2883 u40 40),(R Z6905 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R Z7630 u116 116),(R u15 Z320 15)⟩,⟨(R Z1153 u31 31),(R (R Z5797 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2230,Z6539,Z2230,Z2230⟩,⟨Z3073,Z7036,Z3073,Z3073⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z7794 u116 116),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1393,(R Z6014 u68 68),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6712,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,Z7162,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z748 79),Z5285,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1617 32),Z6134,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u36 Z2666 36),(R (R Z6794 u68 68) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3420,(R Z7270 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3741,(R Z7506 u88 88),(R u36 Z160 36)⟩,⟨(R Z1048 u17 17),(R (R Z5529 u26 26) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2121,(R Z6386 u88 88),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6938,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4780,(R Z7685 u116 116),(R (R Z379 u16 16) u40 40)⟩,⟨(R u32 Z1190 32),(R (R Z5816 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2319,Z6570,Z2319,Z2319⟩,⟨Z3124,(R Z7068 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z5175,(R Z7841 u116 116),(R u79 Z659 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6042,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7191 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z5324,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u36 Z1773 36),Z6163,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2745 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,(R Z7340 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3771,(R (R Z7528 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1079,(R (R Z5574 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2155,Z6434,Z2155,Z2155⟩,⟨Z2992,Z6970,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4819 u26 26) u90 90),(R Z7720 u116 116),(R u65 Z447 65)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5915,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2349,Z6608,Z2349,Z2349⟩,⟨Z3182,Z7106,Z3182,Z3182⟩⟩,⟨⟨Z705,(R (R Z5208 u26 26) u90 90),Z705,Z705⟩,⟨Z1491,Z6078,Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7211 u82 82) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z951,Z5350,Z951,Z951⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6200 u82 82),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2794,(R Z6852 u68 68),Z2794,Z2794⟩,⟨Z3553,(R Z7401 u88 88),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39678 ok39678)
