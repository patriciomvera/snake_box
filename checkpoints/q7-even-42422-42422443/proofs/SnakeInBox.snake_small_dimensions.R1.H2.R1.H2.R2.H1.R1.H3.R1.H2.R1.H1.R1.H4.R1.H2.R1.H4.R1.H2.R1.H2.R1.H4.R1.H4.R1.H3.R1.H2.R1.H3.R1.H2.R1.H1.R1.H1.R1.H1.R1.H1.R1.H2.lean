import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 6789203550022498926628) (lf 57349)) (node (lf 1564823) (lf 105565330604086) (lf 1564823) (lf 1564823)) (node (lf 516151) (lf 1044909887320743944) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 118760544133190) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033517067) (lf 3277149) (lf 118758664863786) (lf 5033517067)) (node (lf 102816082649227) (lf 8264961094718503436332) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860593516682) (lf 122605479165972) (lf 119860593516682) (lf 119860593516682)) (node (lf 7718199347) (lf 630578721870413832) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 136349106503696) (lf 118760543928388) (lf 1187981)) (node (lf 63225878437907) (lf 9150422830154240180278) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 1004411579695415334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 1044909887589253128) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 6863008536317934354460) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922204) (lf 1004411580903374904) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050817) (lf 8117306064141126238228) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 90167201726500) (lf 1409359877)) (node (lf 10805813393) (lf 1572928) (lf 10805813393) (lf 10805813393)) (node (lf 6778593349) (lf 860285394758287372) (lf 6778593349) (lf 6778593349)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 118759202062386) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 8265042159511796252716) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181585) (lf 1044957719029415956) (lf 13893181585) (lf 13893181585)) (node (lf 16980418741) (lf 8560027915313891016712) (lf 16980418741) (lf 16980418741))) (node (node (lf 12013723795) (lf 9150404794865009737744) (lf 1044943972449714246) (lf 12013723795)) (node (lf 1089973376620322962) (lf 8043645209526441345082) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626072694811) (lf 1004400584847409194) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227553884) (lf 7305649320498383061004) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 33537051025421) (lf 9298023790048298139676) (lf 33537051025421) (lf 33537051025421)) (node (lf 136351858475188) (lf 9298276037806919712880) (lf 136351858475188) (lf 136351858475188)) (node (lf 942183) (lf 12818350140) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3342661) (lf 8560280132286187012132) (lf 1105927)) (node (lf 125356406571173) (lf 1753174) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023044231) (lf 945832893937762316) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 115455969452114) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 3375481) (lf 891813888537444408) (lf 774704907278172292)) (node (lf 16040452267) (lf 98967723868206) (lf 16040452267) (lf 16040452267)) (node (lf 7718232147) (lf 90166329376804) (lf 7718232147) (lf 7718232147)) (node (lf 16712130775) (lf 828737102790721544) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 8265123208911926280208) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 8265042170506912530496) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 105014769844266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 801717704049704972) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 102266124582956) (lf 121506840682645) (lf 121506840682645)) (node (lf 855786745484361882) (lf 860277697908342792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 122610311200828) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 118757188468756) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1140924423) (lf 3490127) (lf 891803992932794406) (lf 1140924423)) (node (lf 126455515504774) (lf 138554572243056) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125705) (lf 860278798225293332) (lf 119310502125705) (lf 119310502125705)) (node (lf 70926084186217) (lf 127556167499880) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3506559) (lf 14496071740) (lf 13892968591)) (node (lf 16174817453) (lf 9297996781644673400884) (lf 16174817453) (lf 16174817453)) (node (lf 1761367) (lf 1044940127917113380) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 909801896486141960) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642887) (lf 6862963500321660567580) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957911) (lf 131954818023496) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 122610043469874) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 76973062258700) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 1425454) (lf 778267) (lf 778267)) (node (lf 35738221977629) (lf 122604673859592) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 122609640030276) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 8560280123490093989908) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 828752495416639524) (lf 155655)) (node (lf 8191210140627507527822) (lf 117659958689846) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 860268902083624972) (lf 1564855) (lf 1564855)) (node (lf 136905372803273) (lf 1044943978019749958) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3408225) (lf 891806191956049962) (lf 13624254603)) (node (lf 1053944579064430763) (lf 8043618180232095678508) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695823) (lf 909808494965243924) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 666607516205088776) (lf 1990835) (lf 1990835))) (node (node (lf 1204243) (lf 7379472327789397770256) (lf 118761349333060) (lf 1204243)) (node (lf 11289920815357093109778) (lf 8855301946572114755638) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 123709622509769) (lf 945847187588923430) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599003) (lf 6789068428839538032652) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 4362543157) (lf 136355548954736) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922144) (lf 1004418177973239864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248952545) (lf 747678906030800916) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 990882084149559332) (lf 2483134469)) (node (lf 15100813457) (lf 131954281152576) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504854519879) (lf 1004403881369075724) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15772246187) (lf 111057922941002) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3260781) (lf 990893079265771576) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 117659287601196) (lf 11611234445) (lf 11611234445)) (node (lf 16175079625) (lf 860278799299035172) (lf 16175079625) (lf 16175079625)) (node (lf 136355684057268) (lf 972868788104249352) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 14161436819) (lf 8043618164838932889616) (lf 118761349546066) (lf 14161436819)) (node (lf 31339638579221) (lf 109963645616186) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 105014769516586) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050138345532) (lf 6272640659568023879692) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51129237020685) (lf 113260167282716) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064487979) (lf 105014501302310) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 108858027065404) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 765703203366191142) (lf 4765048839)) (node (lf 1368103) (lf 2031736) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 122610043158540) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194347) (lf 122610312216668) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3506553) (lf 8560199078488010473528) (lf 1140973575)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361344659) (lf 1004411579561197604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 972878683709046792) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966046916740) (lf 100066027552796) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622757) (lf 136352327729216) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057755) (lf 105015306321970) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 972878683977482252) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 113261241024556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 747672311309844488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 127558314950716) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 972886381095862292) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3293523) (lf 828755793951522858) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 7084333445201925619756) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906121) (lf 1004396185324437524) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657395039200723048) (lf 6051162634893771505672) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 7084252365015470014480) (lf 118760543928380) (lf 18143082815497)) (node (lf 131954281660588) (lf 9150449850652492824628) (lf 131954281660588) (lf 131954281660588)) (node (lf 12618104422856248573974) (lf 90167202013220) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018073) (lf 74774039003144) (lf 17249018073) (lf 17249018073))) (node (node (lf 3825393685) (lf 9150359765465805717532) (lf 3825393685) (lf 3825393685)) (node (lf 135802102669463) (lf 8043744296414825070664) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 1044940128856637490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 1044953870201847820) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 102266661453876) (lf 778255) (lf 778255)) (node (lf 68723839311901) (lf 909832137216704520) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 120952655151172) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 747687702123823140) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 972878685588095012) (lf 1138821)) (node (lf 4362346525) (lf 138550679928886) (lf 4362346525) (lf 4362346525)) (node (lf 70922862567481) (lf 738667311078342668) (lf 70922862567481) (lf 70922862567481)) (node (lf 1117020816129425608) (lf 122608834936902) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624369291) (lf 3514795) (lf 1044928579286925354) (lf 13624369291)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 118760074805268) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 8559955857719852957704) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 95667175669776) (lf 14496399428) (lf 3422740499)) (node (lf 102816485367955) (lf 113261912113206) (lf 102816485367955) (lf 102816485367955)) (node (lf 1117015867454570696) (lf 990896932522786854) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250203) (lf 8117234002149041668108) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 8043618171436002656284) (lf 12550627475) (lf 12550627475)) (node (lf 11511308769138242404404) (lf 8265105228598277226574) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 17248821465) (lf 122610043519032) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 765693304540315668) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 1315079681447600132) (lf 113263120072776) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12027736550504854511622) (lf 105012756250636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68727060930661) (lf 122610043732050) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720901) (lf 3375473) (lf 909828284765208632) (lf 86321394720901)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 131956429406408) (lf 860285396368900132) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147507) (lf 7305676339897124077576) (lf 8121147507) (lf 8121147507))) (node (node (lf 172051) (lf 9298023783451228373008) (lf 127557845221480) (lf 172051)) (node (lf 33538930286629) (lf 123157785346106) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733373595) (lf 945860936517435434) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946140) (lf 747674511205515276) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 127556167467103) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 115461539381308) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 909808493555843092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 828753598149492774) (lf 13355786375)) (node (lf 1324114368627269638) (lf 123159664394326) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 40136939708425) (lf 1044912086343999500) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 14496399455) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3375485) (lf 8560235107285029503032) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 7084369478396991160372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133055538421906) (lf 945860936114782244) (lf 133055538421906) (lf 133055538421906)) (node (lf 2039929) (lf 74771354583048) (lf 2039929) (lf 2039929))) (node (node (lf 188435) (lf 1277980) (lf 188435) (lf 188435)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 122607492431922) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 76970377838604) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489035404) (lf 131952938975276) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311931) (lf 860288693024784392) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 108864469516356) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 972888580119150612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900799099506311300) (lf 3359063) (lf 8560118005998136262698) (lf 900799099506311300)) (node (lf 10994736874783114616842) (lf 6862999537914772619308) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1486237360290619402) (lf 860288693830090772) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1974511) (lf 630578718649188360) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971784712) (lf 98965710602256) (lf 118761349333052) (lf 1224996691971784712)) (node (lf 131954281644176) (lf 113261777895476) (lf 131954281644176) (lf 131954281644176)) (node (lf 135804250415303) (lf 1004400584578973734) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 891787500258377736) (lf 16711884985) (lf 16711884985))) (node (node (lf 1261038684136980500) (lf 6715425576528734748700) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 7010591510958326464662) (lf 119860592590926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 105015708975160) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 1044912086612508684) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 113261777895476) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 945830694914506760) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751488355205487820872) (lf 127558314950724) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 6789167521225479897124) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 90164517371940) (lf 1204363)) (node (lf 794657) (lf 123157785346106) (lf 794657) (lf 794657)) (node (lf 11806492703664705568800) (lf 1004393985764278284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 118760812568650) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559947) (lf 3309923) (lf 1044932977064640562) (lf 15944059559947)) (node (lf 33538124898317) (lf 8855301941074556616748) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714383) (lf 990873288258060308) (lf 16040714383) (lf 16040714383)) (node (lf 16980533429) (lf 738665109706276872) (lf 16980533429) (lf 16980533429))) (node (node (lf 10134659219) (lf 8264952072126085890064) (lf 990910678565617734) (lf 10134659219)) (node (lf 837769598330101906) (lf 9150593966940080570422) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1117015867454570696) (lf 1044926379995160614) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 6272631652368769122316) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 105563585773596) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184565) (lf 9298167939321234718810) (lf 136902151184565) (lf 136902151184565)) (node (lf 843877) (lf 1044936275599810616) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 972875385979420692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8117513238520078680100) (lf 10000375941)) (node (lf 10773348927599370608644) (lf 131954818023496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 118210990497927) (lf 1004411577950584844) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144620) (lf 1044950575089516626) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 1044936275599589432) (lf 6346382602072256233604)) (node (lf 11142328850567594852366) (lf 9150593961442522431532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080987069697294480) (lf 105014366797860) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896951) (lf 6789203534629336137736) (lf 7986896951) (lf 7986896951))) (node (node (lf 172037) (lf 119856431841296) (lf 172037) (lf 172037)) (node (lf 11363464596172608782356) (lf 8855446063959214129210) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003407790235) (lf 1004423674591936554) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 7305676342096147333132) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 9298275991627431346204) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1004379691844468744) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 14496292924) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 81371108704276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 91266713354278) (lf 13355901063)) (node (lf 127005338427527) (lf 131956428636256) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270279) (lf 122604942622732) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 1044957723861254236) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3539325) (lf 8560280143281303289912) (lf 11745222795)) (node (lf 12953444497) (lf 9297978767246163886132) (lf 12953444497) (lf 12953444497)) (node (lf 5570600981) (lf 118758262431780) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259417144) (lf 118756383096840) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 136349911810076) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258023) (lf 113263120072776) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 945860937054306354) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 891789696731480076) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 100067235512366) (lf 778273) (lf 778273)) (node (lf 33539064438813) (lf 74773166522376) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 111057050353732) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 945837292856688660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1138699) (lf 3359067) (lf 990885382684377130) (lf 1138699)) (node (lf 129204361732267) (lf 9297969755648862617644) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 81370236289044) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 7748263089678137262088) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 109960827043856) (lf 14496399420) (lf 9731940489)) (node (lf 63225878454323) (lf 138550545711156) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 105014501081126) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 990910674404868104) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 101161445654584) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 738671706776043540) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 131953475846196) (lf 1269903) (lf 1269903)) (node (lf 95509714830349899516968988) (lf 122610043125768) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13282196226605860044872) (lf 909835989198389318) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3260715) (lf 972870989006585892) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 801730897652367396) (lf 90117)) (node (lf 1826967) (lf 109963377180726) (lf 1826967) (lf 1826967)) (node (lf 516143) (lf 105012488142856) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 122610043633734) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3342685) (lf 1044928579018194986) (lf 9597722763)) (node (lf 129205167055019) (lf 9150404810258172526636) (lf 129205167055019) (lf 129205167055019)) (node (lf 128656686538890) (lf 891794096455729172) (lf 128656686538890) (lf 128656686538890)) (node (lf 2023667) (lf 6051198663690790535176) (lf 2023667) (lf 2023667))) (node (node (lf 10805715081) (lf 138548129792016) (lf 990900775847247940) (lf 10805715081)) (node (lf 11289668611578937106450) (lf 9297996782744185028662) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 9076798002144061571222) (lf 909832139229970470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 6051198665889813790732) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 7084369465202851627036) (lf 3959644179) (lf 3959644179)) (node (lf 4362543159) (lf 131956428636256) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348640) (lf 909832140437930040) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249018097) (lf 8560027921910960783380) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3178813) (lf 891802890871013412) (lf 2483101701)) (node (lf 12953329821) (lf 113262583201856) (lf 12953329821) (lf 12953329821)) (node (lf 1459221259681832964) (lf 1004400582834143244) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16040943787) (lf 1044946171204460618) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3342697) (lf 101159633649720) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 9150485875051465343020) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079631) (lf 105013293449236) (lf 16175079631) (lf 16175079631)) (node (lf 138555110080740) (lf 738665112927502344) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 14161207443) (lf 7084387473004291375120) (lf 1044953874362597450) (lf 14161207443)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 860288695306485802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553852) (lf 972867688861040652) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 18143888187405) (lf 109961632350236) (lf 18143888187405) (lf 18143888187405)) (node (lf 136352328261814) (lf 105012756471820) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 6375899196) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7453313349478921994260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 990882085223497764) (lf 1543577607)) (node (lf 125355869642884) (lf 1785946) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035945575865450695) (lf 1004418175020449804) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584211023) (lf 122609640243282) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907479523460) (lf 3424633) (lf 7748542339243313807416) (lf 774704907479523460)) (node (lf 11745419407) (lf 8264952088618760306734) (lf 11745419407) (lf 11745419407)) (node (lf 7718264915) (lf 122606552907812) (lf 7718264915) (lf 7718264915)) (node (lf 16712130743) (lf 7305739390291907379208) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 9298239956233342550032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170917) (lf 9298059838636526469184) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956382669815962) (lf 122606955888682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 828739301277106188) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 105564659515436) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078634) (lf 738665112055087112) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908965) (lf 127550328660028) (lf 1908965) (lf 1908965)) (node (lf 3473689) (lf 990873288056537108) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4899020807) (lf 3162451) (lf 972892979373686822) (lf 4899020807)) (node (lf 126456052375686) (lf 138555109113976) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638143177) (lf 747678908379611156) (lf 15638143177) (lf 15638143177)) (node (lf 13577380161132323242088) (lf 127550597431391) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 120952453627964) (lf 7600842263877932630150)) (node (lf 16174653585) (lf 7379562419573154644020) (lf 16174653585) (lf 16174653585)) (node (lf 65426781003799) (lf 1044925280483532836) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456473) (lf 118756383162376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429905047) (lf 7084324429206577840156) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 136352864600136) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 990896933328093234) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 8560181039900245147660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 113261375242286) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 891817738707189768) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 14497079364) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 990873289130475540) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 828752495953510436) (lf 155659)) (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 666609717040283660) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063176) (lf 1044943972181205062) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3440993) (lf 990910676686569514) (lf 11476787339)) (node (lf 1053937981860438154) (lf 8264979109117012951084) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12322920488879339945998) (lf 945860935041040404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 7305577260705321746440) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 94567664025616) (lf 1044950569250865220) (lf 1543675923)) (node (lf 102816619602099) (lf 9150449851752004452406) (lf 102816619602099) (lf 102816619602099)) (node (lf 136904298930391) (lf 1004418176765280294) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980598971) (lf 666609714691473420) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 7379535384781250838556) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305049) (lf 118759604346936) (lf 15101305049) (lf 15101305049)) (node (lf 17248952513) (lf 972868788909555732) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 1044925280483311652) (lf 4630618117)) (node (lf 15101075617) (lf 136352327729216) (lf 15101075617) (lf 15101075617)) (node (lf 12027664488512367419398) (lf 105012756185100) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1126030764498567338) (lf 122609103372362) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720907) (lf 3309933) (lf 1044936275599523896) (lf 86321394720907)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101141137) (lf 1004393987374891044) (lf 15101141137) (lf 15101141137)) (node (lf 138554707312820) (lf 6789167505832317108232) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 7748434236364146507923) (lf 9297996761853464100880) (lf 8560280157574954451026) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 9298059835337991585850) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 93464864260138) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498287898684) (lf 747674507984289804) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 51131384569877) (lf 119857237147676) (lf 51131384569877) (lf 51131384569877)) (node (lf 67624059232307) (lf 12818571324) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 122608834625596) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 828743702544842772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 801731997700866086) (lf 9597689991)) (node (lf 30239724199943) (lf 2064508) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575865442438) (lf 990868890211549196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194343) (lf 127557845188703) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3539321) (lf 909828287046959160) (lf 3154255887)) (node (lf 131403384971431) (lf 8265069182209072152622) (lf 131403384971431) (lf 131403384971431)) (node (lf 133055538446547) (lf 909832139095752740) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577781943) (lf 8117396129536604045320) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 102265050841116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416622741) (lf 138551351017536) (lf 12416622741) (lf 12416622741)) (node (lf 53332555816989) (lf 122607492366386) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 8117396131735627300876) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084564) (lf 117659287601196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026805) (lf 1004393985495842824) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449944167) (lf 12818677820) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 8117459186528457113620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110510650499207) (lf 3342675) (lf 828755794488393770) (lf 110510650499207)) (node (lf 32438747488267) (lf 95669054717996) (lf 32438747488267) (lf 32438747488267)) (node (lf 1044953874296258696) (lf 860285395295158292) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657395039200706664) (lf 6272523563778688778248) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 85771570872336) (lf 990900775847247932) (lf 10035172900632860393480)) (node (lf 131953073684624) (lf 9298023803242437673012) (lf 131953073684624) (lf 131953073684624)) (node (lf 119311441748167) (lf 122606553235492) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018041) (lf 7453376393276635529224) (lf 17249018041) (lf 17249018041))) (node (node (lf 3825377289) (lf 9297933718055750565916) (lf 3825377289) (lf 3825377289)) (node (lf 135801968418983) (lf 8265105225299742343240) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 1044957721042681906) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 118756651925516) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 105565196386356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33538661785629) (lf 909801897895477256) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243913) (lf 122610311200836) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 8117396144929766834212) (lf 1204357)) (node (lf 6509830173) (lf 105565599039546) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 1004392886252634124) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621465800) (lf 945866978798223434) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624500363) (lf 3539297) (lf 828760191998033970) (lf 13624500363)) (node (lf 33538124898341) (lf 105564659515436) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197967) (lf 118757188689940) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 666607518889443336) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 6715425569931664982032) (lf 1044956066809086020) (lf 3422773267)) (node (lf 133603213615283) (lf 117659958689846) (lf 133603213615283) (lf 133603213615283)) (node (lf 123159866687688) (lf 990883183862710310) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 8559955859918876213260) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 9150422815860589019164) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719541) (lf 8265123242996786741326) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272225) (lf 990896933730746424) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 765693305077186580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 891802893421166628) (lf 9463472261)) (node (lf 1315106070263595045) (lf 117661166649416) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 118211393167559) (lf 76972189843468) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 990907379560972370) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 3408241) (lf 945857082321043512) (lf 95117487743109)) (node (lf 25841409253391) (lf 138550008840236) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159128375440) (lf 1004400584444756004) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147479) (lf 972870987127537672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 109960827043856) (lf 1044956067077619804) (lf 1946329107)) (node (lf 33538930286613) (lf 136351925076026) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855819) (lf 1004418177033715754) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 6789167508031340363788) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 9150593952646429409308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 12818677855) (lf 67623924883483) (lf 67623924883483)) (node (lf 133056612319460) (lf 115455096930364) (lf 133056612319460) (lf 133056612319460)) (node (lf 3326221) (lf 945837291111677972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 91264028999718) (lf 11208351879)) (node (lf 1324114369164140550) (lf 136353804124246) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259986953) (lf 1044957718492545036) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 14967046252) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3391869) (lf 990910677626093624) (lf 9731956871)) (node (lf 12953444525) (lf 100067638165556) (lf 12953444525) (lf 12953444525)) (node (lf 1089990970954113170) (lf 945846088077295652) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1693423836756623464) (lf 891787497708158984) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 188423) (lf 117658213859356) (lf 188423) (lf 188423)) (node (lf 31339772796967) (lf 9150666030031676768320) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 118756651532300) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 136350985551916) (lf 270363) (lf 270363)) (node (lf 33539064504365) (lf 828737104602660872) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 108858027065412) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 972892978165727252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109960357789828) (lf 3408215) (lf 828755797172748330) (lf 109960357789828)) (node (lf 10994736881380184383498) (lf 7084360466799689891884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1486246156383641610) (lf 1004403881905946644) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 17248952553) (lf 630578719186059272) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 100065222246416) (lf 1044950569250865212) (lf 1224996691971768328)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 860288695038050342) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 972888579313844232) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1261038683465875464) (lf 6862999529118679597084) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 123159127523406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 101161445589048) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 6272631656766815633428) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 117659824472116) (lf 1564833) (lf 1564833)) (node (lf 95507501207548606221221916) (lf 1004418174752014344) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13282196226605860044900) (lf 12818677828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 765702100633337892) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 80273610948740) (lf 3277113) (lf 118758262145060) (lf 80273610948740)) (node (lf 4362346513) (lf 136351925076026) (lf 4362346513) (lf 4362346513)) (node (lf 12953526433) (lf 860280996711710732) (lf 12953526433) (lf 12953526433)) (node (lf 7315742795) (lf 122610043666506) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3342691) (lf 945853783786160178) (lf 15944059559941)) (node (lf 59927477723179) (lf 9150449846254446313516) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582629) (lf 738665110243147784) (lf 16980582629) (lf 16980582629))) (node (node (lf 10403094675) (lf 9297969740255699828752) (lf 1044953874094161990) (lf 10403094675)) (node (lf 1089973376620331187) (lf 9150666024534118629430) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136354476007624) (lf 105014501408806) (lf 136354476007624) (lf 136354476007624)) (node (lf 68727732019261) (lf 6789140486433576091660) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 7600923335263932383260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565532897460) (lf 9150666047623862812768) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 1044957721445335096) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8560090972305744085012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 990910676283916324) (lf 11074117765)) (node (lf 99517413499013) (lf 136352864600136) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 909832137485139980) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 1044950569250971730) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 702640716170477700) (lf 3506545) (lf 101162318069816) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 9298167914032467279916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131956429357200) (lf 90166329311268) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986667575) (lf 801715504489578504) (lf 7986667575) (lf 7986667575))) (node (node (lf 434197) (lf 123154966773776) (lf 434197) (lf 434197)) (node (lf 101716973740197) (lf 9298167921729048674362) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 1044940128319766570) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 972870987395973132) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 95669054717996) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 860268901815189512) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 14967046204) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 891794094777991188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 118758396428326) (lf 13356032135)) (node (lf 127005875298439) (lf 136354475212896) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012103) (lf 860277698713649172) (lf 15638012103) (lf 15638012103)) (node (lf 8855513644349823500462) (lf 120959097733212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3359103) (lf 1044936275868319800) (lf 13892706443)) (node (lf 16174817455) (lf 7084387492795500675124) (lf 16174817455) (lf 16174817455)) (node (lf 6241689621) (lf 122610043355172) (lf 6241689621) (lf 6241689621)) (node (lf 1693423836756508728) (lf 990866690986704904) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 12282159251) (lf 138548935098396) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 1004418177570586674) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 118756651597836) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 102266258800686) (lf 221207) (lf 221207)) (node (lf 68723570860077) (lf 122604673794056) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 122609103093828) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 990910675210174484) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 1044928579018129450) (lf 2885787659)) (node (lf 102815948431499) (lf 7084369473998944649260) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410416439435) (lf 122605479100436) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 972854494452875272) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 1179664) (lf 1044956066809086012) (lf 9731940489)) (node (lf 32439284424723) (lf 8043744285419708792884) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164759) (lf 91265841004582) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1044953869933412360) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 8264952078723155656732) (lf 1946378259) (lf 1946378259)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 122607895085112) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 738671707312914452) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 136351522422836) (lf 1564827) (lf 1564827)) (node (lf 1564735) (lf 990866691188293640) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028488) (lf 909835982755938374) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309867) (lf 8117333094534983532580) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 972875387053162532) (lf 155653)) (node (lf 1564815) (lf 1490998) (lf 1564815) (lf 1564815)) (node (lf 1581247) (lf 74774039224328) (lf 1581247) (lf 1581247)) (node (lf 132506789388489) (lf 990900776048754758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3318163) (lf 93465736675370) (lf 10403029131)) (node (lf 129204361715851) (lf 7084387488397454164012) (lf 129204361715851) (lf 129204361715851)) (node (lf 128657491845258) (lf 1004411578487455764) (lf 128657491845258) (lf 128657491845258)) (node (lf 2056435) (lf 6789068426640514777096) (lf 2056435) (lf 2056435))) (node (node (lf 1187977) (lf 6862963493724590800912) (lf 108858899480644) (lf 1187977)) (node (lf 11289920815357227335731) (lf 105565330604086) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 9076798002144061472918) (lf 1004413778718703654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 6124985642184786214924) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 100066027552796) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023607) (lf 136354475212896) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 945860937456959544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 738671709997269012) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 945846087204765732) (lf 4630585349)) (node (lf 15100813469) (lf 117660629778496) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 860288693293219852) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1044957722653294666) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997286160605194) (lf 3178861) (lf 945857082320977976) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 9298059827641410191404) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101190289) (lf 81371108990996) (lf 15101190289) (lf 15101190289)) (node (lf 1135043461781422260) (lf 6789149491433807593480) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 12013756563) (lf 102264245534736) (lf 8560280153176907939914) (lf 12013756563)) (node (lf 33538930286643) (lf 9150449853951027707962) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 105014769451050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227422780) (lf 8560027917512914272268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537319477269) (lf 8265042150715703230492) (lf 33537319477269) (lf 33537319477269)) (node (lf 136352328261812) (lf 105013293342740) (lf 136352328261812) (lf 136352328261812)) (node (lf 1594336947366314084) (lf 14965833788) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3211529) (lf 972878684514353172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1044925280752042020) (lf 2617319431)) (node (lf 125356406513796) (lf 1835104) (lf 125356406513796) (lf 125356406513796)) (node (lf 963883583378350214) (lf 118760074739724) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584210991) (lf 120960776134748) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3449251) (lf 972888582535069752) (lf 1171471)) (node (lf 16040452263) (lf 9150422825756193669166) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421138) (lf 891817740586237988) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880279) (lf 7453313342881852227592) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 94568469331996) (lf 85771907383428) (lf 85771907383428)) (node (lf 12148170901) (lf 123158187999296) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 860288695843356722) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 828739301813977100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 109962706092076) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 1004392885984198664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241445) (lf 127556167467068) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 1044916484390289428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1140924421) (lf 3195219) (lf 990910676418134054) (lf 1140924421)) (node (lf 1035927981531652230) (lf 6641611587432091074604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270217) (lf 1004393986301149204) (lf 14564270217) (lf 14564270217)) (node (lf 1657386792662171752) (lf 127558314983528) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 85771570872336) (lf 127550328700988) (lf 1187857)) (node (lf 16174817425) (lf 105565196386356) (lf 16174817425) (lf 16174817425)) (node (lf 12617996332616565440534) (lf 1044957720103157796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775325369) (lf 990866690986770440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870385950048390) (lf 7379472334386467536924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 138551887888456) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 990889780932476978) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105473) (lf 891789699281633292) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 123156980039726) (lf 778263) (lf 778263)) (node (lf 35738221912093) (lf 891787499385962504) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 14496292932) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 1044916484659019796) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1161938600137375748) (lf 3195187) (lf 7305739405685070168100) (lf 1161938600137375748)) (node (lf 270365) (lf 131953610063926) (lf 270365) (lf 270365)) (node (lf 1581121) (lf 1004384090159480844) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 108864469827654) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3473761) (lf 118758665191466) (lf 13624270987)) (node (lf 1053944578930204810) (lf 9150422824656682041388) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12322920488879339913230) (lf 945837291984273428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 972858892499451912) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 8264916043329066860560) (lf 120960775323716) (lf 3422724115)) (node (lf 100617462112403) (lf 9298023804341949300790) (lf 100617462112403) (lf 100617462112403)) (node (lf 136903762043081) (lf 118760074952742) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 666609715228344332) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 102265050841116) (lf 12550643867) (lf 12550643867)) (node (lf 8120639541) (lf 138555109113976) (lf 8120639541) (lf 8120639541)) (node (lf 17248821469) (lf 118760075100216) (lf 17248821469) (lf 17248821469)) (node (lf 17248821441) (lf 747678909252026388) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 90167201792036) (lf 2483200005)) (node (lf 1008911880453062800) (lf 138551351017536) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106405347334) (lf 76972189777932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68727060930667) (lf 118761350226002) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743115) (lf 3342701) (lf 101162318004280) (lf 95117487743115)) (node (lf 11611185293) (lf 123156845821996) (lf 11611185293) (lf 11611185293)) (node (lf 16174882961) (lf 860280998322323492) (lf 16174882961) (lf 16174882961)) (node (lf 138555109966004) (lf 765686707470549000) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1044956074325377116) (lf 1220629)) (node (lf 33538661834773) (lf 113262180548666) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 122606955561002) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 7305658327697637818380) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569869) (lf 123155772080156) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064422427) (lf 12818571332) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 111063492804668) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 81368424349716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 828753594928267302) (lf 10134560903)) (node (lf 56628540203047) (lf 123159127523406) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1004423672578670604) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 127558315868264) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3187075) (lf 972892980581646392) (lf 5301739535)) (node (lf 131403384971407) (lf 9150512897748741242926) (lf 131403384971407) (lf 131403384971407)) (node (lf 119861130453138) (lf 909817291058266148) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703364) (lf 105563585773596) (lf 98966516703364) (lf 98966516703364)) (node (lf 12148056213) (lf 9298086860234290741312) (lf 12148056213) (lf 12148056213)) (node (lf 8389369947) (lf 105015306387506) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084556) (lf 119858310889516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026797) (lf 860280996443275272) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986815079) (lf 7248535612) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 7453313361573549899818) (lf 79174032212100)) (node (lf 10994520702001000833034) (lf 7600842279266732589100) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1663051) (lf 801722103908155412) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 6567671468958578475016) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224988445433233416) (lf 9297861653864642740240) (lf 1044943972181000252) (lf 1224988445433233416)) (node (lf 1080969475363537040) (lf 109963242962996) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 135804250415315) (lf 860280998456541222) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712016089) (lf 972886380290555912) (lf 16712016089) (lf 16712016089))) (node (node (lf 10330428900450144256008) (lf 6641611578635998052380) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 135801968418967) (lf 8265123239698251857992) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295900) (lf 105015306715186) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067521) (lf 8560280119092047478796) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 109963242962996) (lf 1319067) (lf 1319067)) (node (lf 68723570810925) (lf 1004413776705437704) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 127556167467076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 972868789983297572) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8560118002699601379364) (lf 1138823)) (node (lf 270353) (lf 109963645616186) (lf 270353) (lf 270353)) (node (lf 96718788228421268288241696) (lf 860278797688422412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621449416) (lf 1004418179181199434) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 972878686527619122) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 122610043224084) (lf 16040714439) (lf 16040714439)) (node (lf 16980582643) (lf 6272631650169745866760) (lf 16980582643) (lf 16980582643))) (node (node (lf 5570256915) (lf 7084360451406527102992) (lf 127550597431364) (lf 5570256915)) (node (lf 102816619585683) (lf 123157516910646) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354476007638) (lf 1004423674323501094) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 666609717912698892) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 9297996768450533867548) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297269) (lf 8265123247394833252438) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345441441) (lf 1004423675531460664) (lf 141302345441441) (lf 141302345441441)) (node (lf 3219847) (lf 765693307761541140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 972888581192892452) (lf 10000343173)) (node (lf 1315106069726666756) (lf 119860189937736) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 127007486189767) (lf 122604942295052) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293082253) (lf 3441009) (lf 118759604387896) (lf 95118293082253)) (node (lf 61026049810471) (lf 8043708252224643252268) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955221397648) (lf 860288694903832612) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147447) (lf 8560054936911655288840) (lf 8121147447) (lf 8121147447))) (node (node (lf 3557007381) (lf 113259361976336) (lf 3557007381) (lf 3557007381)) (node (lf 31339638464533) (lf 138550948364346) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 118760074985514) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 765688906493804556) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 9298167905236374257692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 860264503768612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 122609640030268) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 118757188403220) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 118758396362790) (lf 13355835527)) (node (lf 100617059360903) (lf 138552827412566) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 105012756578316) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 1044956072647655516) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3416479) (lf 1044953873154637880) (lf 11745239183)) (node (lf 11745468561) (lf 8264961099116549947444) (lf 11745468561) (lf 11745468561)) (node (lf 6241804357) (lf 1004418176631062564) (lf 6241804357) (lf 6241804357)) (node (lf 1693423836756623416) (lf 909801896486076424) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 450583) (lf 123155772080156) (lf 450583) (lf 450583)) (node (lf 65424767508531) (lf 9298239982621621616704) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 1004411580500721714) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 1044912086343712780) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 138550008840236) (lf 270359) (lf 270359)) (node (lf 33539064504349) (lf 1004403881100640264) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 122608834625604) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8117513229723985657876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109960827576454) (lf 3424599) (lf 93463052255274) (lf 109960827576454)) (node (lf 102816082665643) (lf 98967589650476) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246157188947978) (lf 81368088805396) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 17248952553) (lf 7305541231908302716936) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 102264245534736) (lf 120960775323708) (lf 9731956877)) (node (lf 32439284441139) (lf 119858847760436) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415255) (lf 1004403883113906214) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 8560199052099731406856) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261038684136980488) (lf 7084360458003596869660) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 9076653869361651925142) (lf 136353267253326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 122607895019576) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 6567779561946705330196) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 119858847760436) (lf 1826977) (lf 1826977)) (node (lf 95509714830349899919687724) (lf 118760074706952) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13282160193960349040712) (lf 7248535620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195179) (lf 765702101170208804) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 990882084149493796) (lf 1089541)) (node (lf 6509830161) (lf 138550948364346) (lf 6509830161) (lf 6509830161)) (node (lf 17248559289) (lf 765688908842614796) (lf 17248559289) (lf 17248559289)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3178857) (lf 118759201734706) (lf 24740957921293)) (node (lf 59926403964941) (lf 9298023798844391161900) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190345) (lf 1044940126843371540) (lf 15101190345) (lf 15101190345)) (node (lf 16980582581) (lf 7305649318299359805448) (lf 16980582581) (lf 16980582581))) (node (node (lf 12013707411) (lf 7084369458605781860368) (lf 118760544239686) (lf 12013707411)) (node (lf 1089971177462849682) (lf 7379562422871689527354) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1794139) (lf 122606687453222) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 738667308729532428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 9298240000213807661152) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942181) (lf 105015709368376) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 828743699323617300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 1044953871812460580) (lf 11074183301)) (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151111) (lf 909804096918732812) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 1044957723190165586) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774698310208405636) (lf 3539313) (lf 972886383511781432) (lf 774698310208405636)) (node (lf 11745452199) (lf 9298276000423524368428) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 122606552842276) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 972875385174114312) (lf 16712130803) (lf 16712130803))) (node (node (lf 3557007381) (lf 136349106503696) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740181) (lf 9298239979323086733370) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 1044928579018416170) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8560054939110678544396) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 98967589650476) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 666607518017028104) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 120959097602108) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 909808493555908628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 91266713419814) (lf 7305658333200028598407)) (node (lf 100067236438150) (lf 138553498501216) (lf 100067236438150) (lf 100067236438150)) (node (lf 13490512009) (lf 738671709124853780) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 120953527591004) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3383707) (lf 108856349327420) (lf 11745222791)) (node (lf 16174669969) (lf 7379535397975390371892) (lf 16174669969) (lf 16174669969)) (node (lf 186923151409172) (lf 990896932388569124) (lf 186923151409172) (lf 186923151409172)) (node (lf 16712130793) (lf 1044909887320457224) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642899) (lf 6641602571436743295004) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 119860189937736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 118760075051058) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 990868890010025996) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 105564793733166) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 105012487815176) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 115461539381316) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1044953870738718740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033271307) (lf 3490139) (lf 93465736609834) (lf 5033271307)) (node (lf 129205167038635) (lf 100067101294636) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461643) (lf 105013293121556) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896947) (lf 8117197971152999383048) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 119856431841296) (lf 120953527566396) (lf 10805715085)) (node (lf 63225878470707) (lf 7084387493895012302902) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 122606687125542) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 118756383490056) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378251) (lf 8855247889082935050268) (lf 1946378251) (lf 1946378251)) (node (lf 35737953558581) (lf 123159932829786) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 891817741928415288) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 7748371182666264117268) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 138550545711156) (lf 1826971) (lf 1826971)) (node (lf 532543) (lf 1004423672310235144) (lf 532543) (lf 532543)) (node (lf 136905372803303) (lf 945864779774967878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 8560054952304818077732) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 8560090981101837107236) (lf 90119)) (node (lf 1826959) (lf 113261912113206) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 122604674187272) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 1004423676470984774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3375457) (lf 8560181056392919564330) (lf 11476770955)) (node (lf 837765199746654346) (lf 102266124582956) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1053962173398212746) (lf 909832138022010900) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990867) (lf 666607515668217864) (lf 1990867) (lf 1990867))) (node (node (lf 1319057) (lf 7084324422609508073488) (lf 118760812396612) (lf 1319057)) (node (lf 11289920813158069854226) (lf 8265006136212335362102) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798001593970114710) (lf 945860936248999974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 6272559594774731063308) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 9150404801462079504412) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639543) (lf 138553498501216) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 945857083193573432) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 6789149498030877360148) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 118758262210596) (lf 1409392645)) (node (lf 12953329809) (lf 123158187999296) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 828739303625916428) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 111063493083210) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 118759604322360) (lf 9887652997285959254020)) (node (lf 11611234469) (lf 113261241024556) (lf 11611234469) (lf 11611234469)) (node (lf 16174932113) (lf 122605479493652) (lf 16174932113) (lf 16174932113)) (node (lf 138555110080692) (lf 747672308961034248) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 14161240211) (lf 7600896307069098344464) (lf 990910679370924114) (lf 14161240211)) (node (lf 31339638579237) (lf 9298023806540972556346) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825607806998102042) (lf 122606955495466) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672121417788) (lf 738667311950757900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 9298059818845317169180) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 105014367084580) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 108864469516348) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 8117396136133673811988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 765703200681836582) (lf 4764803079)) (node (lf 1026919682631049348) (lf 1966192) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035941177416278150) (lf 118756651819020) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449731119) (lf 120960775348316) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3473785) (lf 8117477220718175928376) (lf 1140973579)) (node (lf 16040452239) (lf 7600923345159537033262) (lf 16040452239) (lf 16040452239)) (node (lf 120410953375891) (lf 891802892548751396) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 7748461248061741924360) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703378) (lf 98966515908636) (lf 98966516703378) (lf 98966516703378)) (node (lf 101716973625493) (lf 131954281152576) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321755) (lf 1004403883919212594) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 7305739392490930634764) (lf 2105595) (lf 2105595))) (node (node (lf 720662262378037388) (lf 1409068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998013082) (lf 860278797419986952) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876133) (lf 127550328922172) (lf 1876133) (lf 1876133)) (node (lf 3244315) (lf 81371108769812) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4899086345) (lf 3277139) (lf 118758396756006) (lf 4899086345)) (node (lf 1400875) (lf 6715398563727063498796) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 860280997248581652) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 5460866824533992112136) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 6641530507245635469328) (lf 7248314428) (lf 9346855575561)) (node (lf 105564794618000) (lf 8265006135112823734324) (lf 105564794618000) (lf 105564794618000)) (node (lf 12618104422856248672278) (lf 105014367191076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 1044909887320522760) (lf 17249018089) (lf 17249018089))) (node (node (lf 1543675913) (lf 94568469331996) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669479) (lf 7896134315027861192776) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 1004423675128807474) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067577) (lf 990910674673303564) (lf 8658067577) (lf 8658067577))) (node (node (lf 516111) (lf 100067638165556) (lf 516111) (lf 516111)) (node (lf 68723839311917) (lf 1004411577682149384) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 14967046212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 7453313358275015016484) (lf 1106053)) (node (lf 2214830097) (lf 136351656640566) (lf 2214830097) (lf 2214830097)) (node (lf 35738222010401) (lf 860277698176778252) (lf 35738222010401) (lf 35738222010401)) (node (lf 1080992019110461640) (lf 108858899685446) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476885643) (lf 3490145) (lf 990885383758381098) (lf 11476885643)) (node (lf 1053944579064422538) (lf 9297996777246626889772) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893198023) (lf 1004418175557320724) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 8117233999950018412552) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 9297933711458680799248) (lf 127557845188676) (lf 5570207763)) (node (lf 133602945179827) (lf 8265042165009354391606) (lf 133602945179827) (lf 133602945179827)) (node (lf 136904298930377) (lf 122610043371558) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315707) (lf 972858892767887372) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 7600896313666168111132) (lf 14698127515) (lf 14698127515)) (node (lf 8120705081) (lf 8043744299713359953998) (lf 8120705081) (lf 8120705081)) (node (lf 15101304993) (lf 118759604609080) (lf 15101304993) (lf 15101304993)) (node (lf 9482761497348356702400) (lf 6789167512429386874900) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 972886382169604132) (lf 4630683653)) (node (lf 1351717) (lf 1638472) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858438) (lf 122604942229516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129722712109) (lf 118761349439570) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 95118293049483) (lf 3285391) (lf 891813885987291192) (lf 95118293049483)) (node (lf 95119165653132) (lf 131952938975276) (lf 95119165653132) (lf 95119165653132)) (node (lf 16175079569) (lf 1004396186398179364) (lf 16175079569) (lf 16175079569)) (node (lf 2023543) (lf 765686708007419912) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 9150449830861283524624) (lf 120960775454812) (lf 1946329107)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 909832139498405930) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050845) (lf 972868788372684812) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127537679366701088780) (lf 138548935098396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 14497079391) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 111057050353724) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 891794094777925652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 972878685722312742) (lf 11208302727)) (node (lf 1324114369164197927) (lf 138552290541646) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259987013) (lf 1044940126306500620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 14497079404) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3219847) (lf 8117513249515194957880) (lf 5301985295)) (node (lf 131403384938639) (lf 6863008549512073887796) (lf 131403384938639) (lf 131403384938639)) (node (lf 133055269986450) (lf 1004413778584485924) (lf 133055269986450) (lf 133055269986450)) (node (lf 9150697582724241866934) (lf 828737105475076104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 8855446067257749012544) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869853) (lf 97862910771250) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 828739304498331660) (lf 2105535) (lf 2105535))) (node (node (lf 990878240020267148) (lf 123156845821996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738222026781) (lf 860285394489851912) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 14966161468) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 891794097328144404) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900799099506311300) (lf 3490133) (lf 972878685990748202) (lf 900799099506311300)) (node (lf 10994736881380318609451) (lf 6715425585324827770924) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1486246157188972619) (lf 1004400583371014164) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784716) (lf 94567664025616) (lf 1044946171204288572) (lf 1224996691971784716)) (node (lf 131954281660560) (lf 8265042163909842763828) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 860285396503117862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712016057) (lf 8117459179931387346952) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261025489326342152) (lf 7084333436405832597532) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 135801968320663) (lf 117661569302606) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 122607492759602) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 990868891083964428) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 1474612) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 945860934235734024) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 127550328922180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 747687705345048612) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 828752498637864996) (lf 1204359)) (node (lf 532513) (lf 1523770) (lf 532513) (lf 532513)) (node (lf 11806492703664705601568) (lf 747674510333100044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 118760813355082) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3195235) (lf 118759201669170) (lf 1155085)) (node (lf 59926403964965) (lf 8265006130714777223212) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165199) (lf 990896931314827284) (lf 13893165199) (lf 13893165199)) (node (lf 16712097973) (lf 6789140484234552836104) (lf 16712097973) (lf 16712097973))) (node (node (lf 5570453523) (lf 98965710602256) (lf 972892981521170502) (lf 5570453523)) (node (lf 133603213598867) (lf 8265123229802647207990) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221000) (lf 1044940128051331110) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 6125057699778824273932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 7379562406379015110684) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184567) (lf 9150593986731289870426) (lf 136902151184567) (lf 136902151184567)) (node (lf 9445746397716005191840) (lf 1044940129259290680) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227907) (lf 6789203541226405904404) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 972892979239469092) (lf 11074084997)) (node (lf 1315106070263537668) (lf 123158724870216) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 127008023060679) (lf 891789698409218060) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630956) (lf 1004423677276291154) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049477) (lf 3457393) (lf 990893079265837112) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 9150512896649229615148) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131956429406352) (lf 1004403882979688484) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986896983) (lf 765686710691774472) (lf 7986896983) (lf 7986896983))) (node (node (lf 237589) (lf 117657408552976) (lf 237589) (lf 237589)) (node (lf 33538661720085) (lf 9298140900131284402234) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 990896932791222314) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 765688907030675468) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 9298239962830412316700) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 630578720997998600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 14497079356) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 1044916484390223892) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 1044926379994873894) (lf 11208417415)) (node (lf 127005875364007) (lf 123159932829786) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477220814650114056) (lf 76973062479884) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911023) (lf 1044956066809110620) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3506557) (lf 118759604715576) (lf 13892722831)) (node (lf 16174669997) (lf 9150404814656219037748) (lf 16174669997) (lf 16174669997)) (node (lf 6241804309) (lf 118760074936356) (lf 6241804309) (lf 6241804309)) (node (lf 1693419988264484920) (lf 945830694041911304) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 712727) (lf 131951865233436) (lf 712727) (lf 712727)) (node (lf 30239992635415) (lf 9298276011418640646208) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 909832140035276850) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 76973062193164) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 98967723868206) (lf 270351) (lf 270351)) (node (lf 68723570860085) (lf 105012487749640) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 111063492804676) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 8560235087493820203028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 109960827576452) (lf 3490135) (lf 118758664798250) (lf 109960827576452)) (node (lf 96218878664843) (lf 8264952087519248678956) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328519692063694858) (lf 105013293056020) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1974505) (lf 7453115184498247565320) (lf 1974505) (lf 1974505))) (node (node (lf 1187983) (lf 105562780467216) (lf 127557845188668) (lf 1187983)) (node (lf 63225610018867) (lf 123157382692916) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 105014501015590) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 972892977360420872) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261038684136964104) (lf 7379508363183486566428) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 9076653869361651826838) (lf 138552290541646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 105015709040696) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 6789140490831622602772) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 123157382692916) (lf 1269911) (lf 1269911)) (node (lf 95509714816837451367415836) (lf 118756383383560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282196222757368004680) (lf 14966161476) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244331) (lf 7305676355290286866468) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 872488965) (lf 3391803) (lf 1044925280483246116) (lf 872488965)) (node (lf 6510092321) (lf 109964048269376) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231119008) (lf 1004396184787566604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 990910677223440434) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 109962706092076) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932169) (lf 1044916484390510612) (lf 16174932169) (lf 16174932169)) (node (lf 16711983285) (lf 972867688592605192) (lf 16711983285) (lf 16711983285))) (node (node (lf 14161191059) (lf 100065222246416) (lf 8560280150977884684358) (lf 14161191059)) (node (lf 1089973376486105234) (lf 7600923351756606799930) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51133398278219) (lf 860285396771553322) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 738667309266403340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116998273120780468) (lf 9298276029010826690656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 122607895412792) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 828743699860488212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 738671712145571973) (lf 3293509) (lf 118758262538276) (lf 738671712145571973)) (node (lf 98967590576260) (lf 1687630) (lf 98967590576260) (lf 98967590576260)) (node (lf 127007486173319) (lf 945860934504169484) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314358828) (lf 115461539594322) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 774704907479523466) (lf 3252619) (lf 8560181064089500958776) (lf 774704907479523466)) (node (lf 11745452175) (lf 6715425586424339398702) (lf 11745452175) (lf 11745452175)) (node (lf 6107619411) (lf 105014366863396) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 828737102253850632) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622771) (lf 109964048269376) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675162) (lf 1044957720505810986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 765688909715030028) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 1004384089891045384) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 120952655151164) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 945837291111743508) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3457359) (lf 972886382303821862) (lf 1122313)) (node (lf 126456052433063) (lf 136355548954736) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906183) (lf 1004392886789505044) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 122610311331932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3441023) (lf 115454224400444) (lf 13892706439)) (node (lf 12953428113) (lf 102266661453876) (lf 12953428113) (lf 12953428113)) (node (lf 186923151294484) (lf 1004423674189283364) (lf 186923151294484) (lf 186923151294484)) (node (lf 16712130777) (lf 74774038937608) (lf 16712130777) (lf 16712130777))) (node (node (lf 12282159239) (lf 6715389547731715719196) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 118759201955890) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 1044912086343778316) (lf 1958111) (lf 1958111))) (node (node (lf 516123) (lf 109962840309806) (lf 516123) (lf 516123)) (node (lf 35738221977645) (lf 74773166587912) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 115455096930372) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 118757188796436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885902347) (lf 3178845) (lf 891806189405896746) (lf 2885902347)) (node (lf 129204227498123) (lf 7600878308063751618604) (lf 129204227498123) (lf 129204227498123)) (node (lf 128657491869899) (lf 81370236354580) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255332403) (lf 8559919828922833928200) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 123154966773776) (lf 127550597431356) (lf 10805715085)) (node (lf 63225610002451) (lf 102266795671606) (lf 63225610002451) (lf 63225610002451)) (node (lf 9076798002144061571270) (lf 891817740720455718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 8560280116893024223240) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 9297969746852769595420) (lf 3959660571) (lf 3959660571)) (node (lf 3825655861) (lf 131956025983066) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 891813887665029176) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 972867689397911572) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 102266795671606) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 1044940126038065160) (lf 516155) (lf 516155)) (node (lf 132506789404873) (lf 1004418178912763974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 765702103854563364) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p40073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107a3d4c8850f5149fe01a8072a4fb117c93dc5d9088d46262ed825e8fff46243ff527981960aea1e3c407078d49de203870b078d49d60c681cca4e718a4049828ca4e3158c25d526f8b8e0d0c123526d8b7217da935c6570ca616ca934c07b04e5499e23584950895446e88d910f08a6440288dc45508a2446a574cf4902d63c3a56bd1810f592a5654a8ae915a20e3c56b4ae987060e1c5745265807a050a931c7510e8e1be2930c7690e4945be30f916f24bf0204139483f910a20fa92ec5c70d49496e33a866f0ec5496601d823ea4af00ec12352558b5a16bc38b514f8bca453a929c13d036149463ab87530ea2095c1bc81ff05a1493e3ab875304b20b42926c4050f1a08ac20f524b8f021cc2924c6450806032c15c48b391a6235445944178ed60ff410f83e7082d491e32286330ccd49163b684148b0f15bc3ba8586a27702d4057913b00a6006a921c34d246949062df861d00f6479c13891810fbd48fe061877b0ec548f62be857b089548ee0408270901723344055239955a18cc5c35237868e48d601e8244a46704a4269435b88020d6a3d2c7a51071481e1fe9206a4630094211522f80aa0384225522d80b648ae1628260a45302242405227831e062c24052258af6455c00d81890411488e414922191ba1ffa0d7c56f0b0e06bc90fc8890f9b23543e640c38e0e1c142d940bf817e0044061521d8112120a90dc62508fe1c342d95219880a107a90bc5c30dde183290ac1dd01dd484e38485610e6148460448484a41f20c4447c891111d48362e2920b855a482601d8242a40f087c20c5205880e1c4c901c6490ec548062bc84070e2a1d8a8ffc69302520c720e8c6830b661afc35441cf839e07b40e851fd8b7608da8fdc5d3009210ba8e1c235119f01a43f087a5919e1e923c9c793238547e601980fb017547de08080bca3eb47647a451f38e161d8a8f8ca2f095229128f7c8a70fc547b601e823ea3d7210c41b51e98b4a22944668894a3cf00a41518238a3cb186c31c51e3823a006a8ebc03323ad1e7641f879d0fce08da8f0c61d053a18e28efc10500d9477607d806ca3b702e40dc81bf0411476615290a6a3af03ec05e51d5884618f48e8c83b114f22fc45347938b6a171c80890b500621e4c8e891d38fce1e7441f8422a3a3171c80890b5006216d48e88234a37b3e9419b90a68fe746f43f951d18b8e46e680891cf21ad1e4e8dc85c7202242d401890d70b6a169c226844f08aa42f47648051088e123c862861b0f2608d48e7c2a1214d46ee14b8234a373171c80890b5006216d48dc8423089a46ea8dcc5c72022435c8dc90b5006216d4428c83f0f3a1f9c11a47938fce1e7441f85c7202242d401885b50f263e944288422a393011c2164851a16a170c86a85a71b1a3644226844f08aa42f47648051088e00d424b801b2306040c03747938fce1e7441f87df0f2621442e39011216a00c42e190d50b6a169c8e490c5084611342278455217a3b240288447091211cc03e8f49239b00cc8d851c9a16a16a424284d909b6434c29490cca38b1b340b18374a37747148dd90c4a38b47148e451cb820a01c28e2c02b004a47128e4c5b50b4e01e400a85c30b8e435c86a90110c36113c8dc90bd088e122423988510f26471e3ef8234a38b3b248d98f48a37746ec85e844f2387170c86a51c18a5213428ddc5a7002a46ea8dfc851237b233441b51bb891e111a8dcc297054641bc0438f48a36f00540088070a36b214446687dea367005400891b181f601ba8d7c6910e2a0c7a8d6c6cd02c6140a8d5c851119a1eb28d4c6dd0dce1d8a8d3c6d9234b1f1444888c8a34711a403a51a18e1214fa0a6c5c50481051e0a68013028d01de04380b880eb01dc0078074a33f118c305919d8dc61bcc3b1519b8bb646661b2863f80ae098a31dc63f0b3618ea8cbd1830285465630d863ca32718a40498482a3231c4c1e1518f810e0af414551838236046410447eba3061faa8a4c57d0cb2126a7fdc29b1ff544ee0dc81bf015e082408c80bb003606e40df913a8fe30d148a447a18f421fc28c6c7ef109722144255167a2ce1fca8c5c7450cd2236c8c4c8dd1161461e466885090871e4c4215185823a05228c1c8cd1139460646687f2a2ff0a6c80c517d8646052a8bdc0190295219e30e82708f331e64433489f8b9e10b23cac795113d45e608f8144a2ef00640a248118f322042422c795108945d61a3823ea2e7171412147ed8fda233c406517188b6183a8b7c47322db215c3fd516b8c7a45a64289167919a22928b2c7690cd1458e46787eca2c319dc307515f823a052a42bc79d10ad45763b786d4a2b723343f5480f901e1fde45f87f6a2b322343dcc8b90f71455e0ae8161003545560af815b0035454e384818f0a7d454606580f0a29f016c13141e783ce077438083b70e4e207446e88d0a29b0ff420b4b2381160afc1474b21867a1ab608e831c8d4f1ab42d586a6952b0e341c4837f16152a2e54a83df07962a242a38a8a952b2c841e98a950a8e2a5a590cb230a8e2c828a5d0b509aa43328a4c11d228f1a2418e514583de07dc0e651438316063c242514183e207e40e6513f889e1154776513d8e9e1d1c0c683c4a277015c10451398072052a89bd1372272007c0118f02a27344dc74180291ccd44de0108027005a39a289ac21f0829) (q (ReplayFast.packedGroup 6 0x4d7e14e8666a6bb17dc9adc7950fc14d668a1849aa6af215c3ec53558056029a9a9c713078d4d46384855d0e614c7e1f4931ea65f0f74997534f819603ba9a6c75905a14a761f4929ca6971c041db53498eda4534393889b10554d1e43a84e8a68b019c07852f5a5ea199a9a1c21d00ce4d062c492d702e91ede3e087b6a67f1fa4420533d80ce03cc99dd1590b114ce691087b4a66f09e43155335a2aa0dda999c0cf09194cc62ab80b2a53b08442ab929ca60b1c542a140b3842602749709305111a07743dc80ee815b02cc056801aa65f1c042ab876b265b222444d8724a603190c980532b807202ea994d14d262203ba3e9c8790f951c0e3e988d8830b061438183b6a64f3cec151908ca64b06cc97480eea647013c13053218bb6098298fc76d22994c760c78540a637179422453198b7e4c5e15191e7262b47bc31e530584264c120f3c7010e4e079c468922105711cde0cc87150a8119ae09b81b08ccb19ac39b8664a6271ddc8a653118f7620c2987c21f261b1de48a6930b9062223c2c453098ef24532983c03704894c16970921f03654c0e4478806a603033424552ff8f7203c297ec5c30c214bee4578668a5f31c242a048bd906622f297bc037252d1efe3e687bea5eb4bbc2c452f38f8a20c2978d24700e14bbe44788baa5db041403a52eb8c8e0aea974c7b90f9d148e37f8522a5cf22cc39352e5a5c61c9c96ac89b11114ae6970915901e14a5e2e28244a4f3055c0b85247809601341045215a42a06ca922c1eb1131490601980b9247700540365203886614128edc0cd01e1470e01b823ea2df1dac2ab92e290432084449513b82521a4c18f5135801e005c0a550258b6e108a471c03922750b3e20582ce91c300e48ed41af842606ba46fc023238516163b8858491bb1da492348db880e4b5246ac5712571234e2059024919b1c1c90148c5810245ba45fc40324f122e69549296916f0ff4922489185464902442c61f247510661fe84188573100c15c487d843645421aec40106b90aee20182ba856f100c15b483587fa44d220ac3fd0829104e1fe84128a4b15c4292448b8aea122a3eac8350fa920ce41a8832904320d44104815906a2052404c835101107ae44881ea90df224443747d191221f42430c89110c1209e448887c8f7722443dd47c591221f12006c82700191fa641387e88f67209c3d947ab904e1eaa409c82710251e6e442879a8f6322143d84869910a21a2457c8b9116d217e45c885e900b22e4402486d918a21b243ac8c510e9213e462884e91372354469487b91aa21ea40fc8d5103d225646e88948f8f23743e3487991ba21e2438c8dd10e1216e46e885a903b237440e481791ba205a3cfc8af0f3d22064578880904b22bc412481b915e206a0c3c8bf030d215645f88548f5f22fc3d747dd919a1f723c8c8cd0f21218e46688628e8b238c3a2489991c21d1244bc8df0e89225646d87448b4b225c2d247dd912a16923edc89b0b491f6644c85a483d71f6c0f547d78fb207aa3eac7dd03d51f263eb81ea8f8f1f540f541878f8e061a3cfc7c9030d00363cf800c8f371e6c00647978f2e00323c8c79100190ed61ff83b4876f0ffc1db45278ae2149a291c5710a45139e2b984e689cb15cc27244e98ae613a2246c57509194b8e2b785848b0315bc2c045838ade160a961c21f258540a62039028a34315e48d0441f880a107a81cc40720714b8610e8586a5bf1de4903525f8c3e497a927c0dd249d48ce3499232a3cf16fc8f35191880e46428a9c56122a545d601e917485a3102c168449b8afa126a29dc5790a750dce204837286ef10241bb437988120de21e4c40707910f0e20383c28783101c1e045078af6141a282c57b0a09140e2bd850286e310241b8437588120dd227fc57b09fd14062bd85008b2f15dc2cb45438af2150a29fc5790a7d14f62bc853c8a8315e42a052438b8e490a8d6c57b2359471620491c4a5bb00d49478142a5b7170c35252d982e24b5e44587c1918a1f02916c5e5245921de4488876a5ab09d41e052d3831a071a749ce93034e3a02968c25d04be003c2d38244a59f0afc966c08b05154b2e027805b08d50b3e3b182cf04114b2602d85e508954b1e385870506414b1606e80d900354b0e2b787790b094b0650f838314054afe1f2855525754af60bf81b08fa720d43e952bb843e4a7295cc1850e0612fc29150298e160f0a812c28307853df67be90251ef6135c81445898ade162295bc57b0aee144295ac5db0c214ace00a8286a563192c32485b2a55f15bc3b885850da64ab644588c3918a230a955c56f042615542c252a9871e0e1c50052a7816a073a951d2a3254e06ac0d68e66a54f3a3c0d38e7ca54b176c30652a39d0e39c40d48edaa53f013c01a806c951b0af414449938d264a7a4b4ca8d133e264c1e68968a543062c05781c6a53f04a4267529d8ade1de42c2920f22992c9631485b2951b2c9454d83cf151901de01c82a900ed0f1620383c4a53700dc94cc04f00d91ff641387fca52f28ac1c18a0ea52b047c2685293a50a4a22948c035028a4a3e00b806ca51b15ec2bb8514a51706541e35289809e098a943c5790af6132a942c5e30bbe1d8a941c4d91dc52c961ec83e516494a0608f84cea0731c2c1e24f7da0723df426a8f80a073136c26c9038a4071df4901441f8f02) (ReplayFast.packedGroup 6 0x7cc0fd8745038e101c60a81a713120ea41d5840913060bf44af8ca9286e345c2dd9427064650ec01682390fca20941fc840b12de1f7c5d483fb1a36516c38e87dd0b96173415b4745872233bca1d944110360ea43a2481b92be0d54a138ca9286e345c2dd8323287600b411c87e5104a04dc1f94391a8f60e446834745855233b21c8c35509b233e21aad42718c20d2c204840519e64aa4205840528de2774a13834519de33cc191895f195250dc68b943b0b7608cc3f2881b07220d5467b83ab0752509c4af8ca9064650eca1b8d170b7608cc3f188a717520fec68d945b0c7219843a2543ba8e233daa1bc95f195250dca1d8ced052e346aa1dc29112be32a4a349442a86f50eca1b947f12be32a4a138323005a08e43f188a71a36516c31e547f8e3250dc67c85c309b2343468386ed28fb1a1c351547b880e1024a3cc1290d260c82a1bd43718c151de2c5851aa86f50dc6778345284d516e30e945b19d951d64538636a8cf514c051543799ee51c4a1b9466a8e7000c0028273101e0c22a38c95f19520a8468d546792be32a45e3802319ee509c191946728820aa46768d1b075216fc30e82390fbe1f948c0880b104a497c13983f307ea340c005819d0e321c7c1848d110d02341c294856aa8cf2f1c60a946728df101c2028a12a8cf257c654802319ee0ea46768b5301ca346c4af8ca9284e0c8c2df91e728b61f9c3f187b1114e02a41ee863c96a7102c202943496132d4c1c38b08901322c433447458c8a0ade15b88090e8951062038405150a51a4a20495fa8ce257aa35c5c7048551a6203840b2891518e144828712d316a4008824292bf3054a348cf328c6509c20381f303f610242028cf728d60d3463081c7034e257c4b08963070a0f444b4869d12d551b60d38944a8d70a9468d4a8395360e0c54154698692509aa33d46308161014a32c10105cd518ea13823d2416518c6308c1503e607ec1538cf7038e33b40d38cf7284e101c4a583a9068633baa31c34d284d51861569256a8bf0f3c570545d80f6029aa2dc4070816185c30d828f0126340aa2cc2a7048d515e38c86aaa8ab0ea430e9268a8a71ebc3f1545188121014a27c6f1073d51360e29138a89725d44b983d112fd51260438286a88f114c2e78047085d511622785cf24d950ae2759280a85317642245427a84e50846775427a85232a42048405284e50ac20489e6a887346c1518c14a85350ac2038409287e33bc2e3942904822b3c1538cf728830ea4676543f880e102418d83190b5650f60098244a87733e42de8d1aa8571024202839b28561014a178cf2a873345c5e394378816101408294358cee0bbaa19c687252950c68ac9400a85f0e0c4f5542d881210141cd5427864e509aa15d42119de50a4654832b19ed50a6a108cef081210149218c610652509e1cd8cf2a84b00dca11c5c7048950862038409283f1a2418d541d8812102ca0dc04f04b950663228666a82f0ffc3808894a82b1ddc994c21b26511a36348868ca8271c0439354118b1612ca9b3c0cf26cd4ef610e80cd277a1622a07c21902e21f044458588a81b066438a853ea65b1dac99640d181a2034c00d540b8f0a501a988d31108310ed638083b4a8131b2c1bc5407844a165aa02c7792801500e10e938aa80308742c4435d8d7605641ae53ff82ae1acc27353fd8246006a9fdd15500360c341ba53f98c86199a9fbc8af0f9d4fa61c393e8a7eb48e45c153f38bde29629f8c1ab035a3c3a9f7c5ef14c54fb60b18506a7d71acc36a53e982aa4d029f3c189038d048e093812304114f960e6927503160a329f1c4670c252c4e0aa815716254d063b8821926814f8637f854d24c14f7e203818d04114f760c683c6a707019c9c153a9a752108a9edd22305714c2610f9308a7b3063481c53d78d121aa29eac563044a49d29e9c21b24921ddc91088290831494e0c0854f24a518560fc92cf078d184e30985a70c29485610787bb0fa248528b7c0cd041e45bc9e8d15901dd4f3e13a83c6a6fb4df407753cd843a4cec07853cb806602e29e4c04504a54f1e0338174a78b084c8b753c38dfe1c9a9e0c03500dd4efe0ad8370a77b122c42fc85f111923662a982192659205640a88d8a777047418c53b982c61412996d32d25c52b3606680cb1599079e13481e6a5cb1dac97253b7831a072a9a3d34710b94ed60ac86bb24894ba607892e903611f263e087c8a7671c0c39245a58f2a16929abc48d0916173c9ab8474a763028c9d7c7b310814eb6139804527571e6c3fd53a98bee4e9e3ca8838a74b1d5c39853a38e2609f41e35365880e4d929d0c035248e006a9cfd24700d94e7696a92e2a7371f044168418a733063c2af81cca72f16a42d886a8a72b171c1205393847e090400885a905154e1e13d9386a723170c354538fa6224b7a9c6d14d03661f44418538b819a03ba9c4c7050d514e1e18a801aa44b09d493b40b1816248929a5c17f26954e160c4818b00354d2e1ee934aa70705540ba5381831e07329bfc68725014df63dc87d6a6f7063493b535f8c8a032c443888d24421ee4457924926be03ba9bcc7490ea21cc29bbc7b311594dd6383924326e70a3c15753718efe4dbe3858730a6db1db41e89328a6d7047c0a453698d8a1d8a9b3c64709154d9638783c50d1b1a343b153638c8e0ae29b0c22324e9))) (q (ReplayFast.packedGroup 6 0x133c268852909c2360c217861f10961f628ddc5291b252ed68dd826b293a3512135cd1105fe526ca0e8ca90812102ca50825d04be4b448dd8041002a16b42e4826b179e05ac9218c6a84d7101c205828f17c62ed4a538025080e102c202816b070e0e0c93689dd1426227417d834d0f2209ac63354a7880e102420289ff140222e434e816b069a28441e88c76a94b4aa493654a390721e541c3926c976b0a445e682ad176a00ac6018bd728aa1fce3f98422a94350745ee816b248631f2a4fc387071e29ea688c409081634425f1c44f08aa2f8a704c5c7069a091a688cd110812102c12e8c15801e090a17fce61293637b460a8d3b19523824a0e8bff08a2011c01284090816097412f91bb002a16b42e48d6905fe38842418489085a210c68d4c15854e101c204840b05123054143549ba93637b42de8e60a93b1024205834925a1526e2db85b91be50be617c9499a93216ec2dc8cbea93337b42e08ce085f30be415b549788aa49b2a4acd2905263682a49c0fb292300d4a47c46500dd52360ab93eb234b46940b8548b8cba17d2a44c529099550bea1789e6a84f00c4a138236a90f16c43525485a8a2335aa41c325197152060079445802e0522a13c7e10f2a51128ddc4070812102ca40825c8603474c11b42f9880e102420582f9060246eca139481802e0c842d7825ea8e350ec11b54278812102c12e51bb995210242058d4d1aa632c46b6825d284e16b4018840708160054027828f179e347ca1d91baa84f1024205825ea567005c1324d17880e1024a0f8d4c8603101c2048ded1ad251ec344831b068a38e426c8c9c85f332a4203840908160c046f68e0919c23984a0e8bff08a2345c6279231106e21043f491e705f2097412f80150b5a172414787dd0c3a34ea68bcca91c12114402380310812102c68b8e2104be101c20585ad0b920bfc69d8dd1810e0a3a68bcca91c1211440238031282234ec14b8ca91c121024205825f1a2e21343f482390656371268bc5ad0b924874244842c974f01ec05148778b1612ea180c87706022e9ca0e8bdc974f2e9ca0e8c02974f2e9c0188ca9283a345c5f18843089e346e41b84229a2f32a4204840b04ba097ca0e8041002a16b45f18be90906113c244889e974f00c468d846d0c362e9c68b82f90fb61fa411a4d1b9952102420585c90b9e09940278be2974f1d5c20387610812102c1488ba70b5a18ac95982649a2f00c465482390fce20fc211844f283a2f8a17cc40708120be417b8afe974f101c2058291052e0a24a0e8bcc860321dca0e8bc085ff187420384090102108c41b87dd0f220c0417f8afe90ef32a443b8dd1198a00c422a842310821fa48fe832b1b4d21de1fd8d1b197e2e9c6738d1710ee332a68bc0250b9e114c023861b084620dc68b883890ef00945d385cf08a6011c1fd9411195a1874a1388a10fb217d42fb86810cfe19f43b7865f113221dc211883710864ffc217542788a6509aa1dc4530fce509e41f92309a37173c229804719521d5c3b0820507f607ec0119427175a37cca1d8d1b0fbe1f9c3f08d2910861ea43ca9411085e01a42fa849b1bae1384072865d0c36378c3ee84b70cf61a042c58ddd0a82132aa1dd1fd28730cac6d05427a84e114c91854278046173c22980470816101442088390f561fa43ca8069046a17d407282910cba0bb2a08c407081645863148093051d346e2e780470c3a0a5c11a87df0fc2345e42187dd0f2a227c21786810cfe19f42fa85f70c864ffc3b78877113134462d3825e8b4b16942fb4d0da6b617d2683c409080a22e2681c5ad090533fe2dd935d23f933e62ba80cf03d533de24480e50cba12d2434c8690fcd33be3cd87e69953102420585e500b60992630c4090816462260ac5ad002a09925e3c5bf047247bc8ca42b7856e33e24afc06f0e8b005405d42b792be32a401885c1056e34443a28c61284e0c8c26a8d0d1a0e1a1c67b942b28e233fc11c87e7107e108c68d845128710ade15b8d1719de3434231858b22c21d1463082b71a2e33e4677943b12be32a4a1383230062170411c87e7107e34342c584631a06047c67f87b10ec2081494a84230a52114424d8bc7282200d407280fb028a30540ce80a89a0708043ae8d02a4fb1b4428d516184021d743438d038dda141c2884cef9a1a33bc15b8d1708b6172a679c5c322c133be15b8d170eae07ec6868cf324fa123c681854319dd33ce15b8d1708b634342c5875703f600546798543091e510e33b84b099e733bc681848f090133bea1d874518c2257c65494270646162c2b38cf9033a07142e08031182a08e4676c07d0fce0e163d880a6856f50ec3a28c61056e257c654942706461d5c0fd85bb2886341c686858b19f200c411c87df0fc2202c3ca834b068a33cc67b8cef022e1a04184830707520e14676944519fe1164a3785430aca51fe34e851aa8df123c8c9545b80a2472aa21cd0d2876257c6549427064616ec67c803104721f9c41f8d1b084551062e784289a371d14630844f08aa33fc5e3942b0b5e346aa1bc5292421346e226844f19fe13ac02884489753020430f84748e8b1d14686481b80fa029a3a2c7450812101437883a28e8b04b44af942719f21364683947b069d172e27583ab8b16144a1c8c6ef07450ade15b8cf686ab01448d842b7872233bc2028355025a) (q (ReplayFast.packedGroup 6 0x286c3514ad58b52396c71394371c7d286e1bd83230e320fdc0d28bb314352afe01885c1064608dc3f188a70fce20fc55f8bef09b613642e08d311a6e34d434386f115aa1a8c38c8d410c7a185c30d94371a5d2b562e080310b52170ca1b8d3b1a8234bc30d8423293a115432e94b117992afe14882a128d23502489c409080a244c6ae8abf289e351255fcc6b09b2357426d8d63066e170401882370fc61f844538795157e0a4c56a8b038e3235b456cc61d0c792b5613586a70da21bb46b485d1294a17cc567d4b3179d2afe6ac86871a3e51a46e88d6d0522185c2d48b02930b1c6431e491384d6101c0f981fb0812102c202832b130a2cdc26c84db195a0d4c55f8acf15a225c41e683d10822072c5378ad9016a158c4898ad502d6032c9e64cad8b8200c4203840528423374150861b04721f8c4538cad0c7a29c4a41c3d114e533766ce8e3f1c9e350434386f119ba3742656c61b19595086a1094111ba2385c6c185a90b62515e37886a8a84334c46918d371a6a34bc34394370de233762d486a8995b18f438c82a91a4634d459dc6f10d4d2cde2e0803118ce51a46e882911946185c2d485b104721f8c4538b03a8ae18f24c2c32b080e2312465c83311951fee5a98cbf181e26143fd948519692c0659b8b3b0a962652462c3a913d11fee65a87fb0696316a3fdc323197232d465881f303f604b458181cb19ae1bc43fd829128d22c0465647fb99ba1c64a5d8ce70b7a00bc086826b07521874a1086a30b4e16a42e18ce10ba2204c3408cd1286e332c040925f118a1fec244883f0f36108c0208049089a111c66248138612204c3ed54218d0e13646684cdd99ce337430b861d284133762de802f297d2c0e0178cb9196a136426d8cd119ba335c34386f116060a44a418cad1ba2339c30b85a90b7a1a8c38c94bfa3aa52f62269476a907101c1d48137129550fe3b986d5161b232c4198418943709ac1fd835703d620c420384051426286c585c77308312c0e2039469195a0ea44e08b018536339a57fc3e9151d26166078985196209ac1a9837b080e102465c8b0d069e2fbc65683a9160626040e28cdd0e3e339a4c2caff196209ac1a9837b080e10242028cb9161a0d3c4c2869d19a22c0458584d5079e33740e28986961b0c941358353080e10242028acf15a20ea41e68cad055229ba4c2ccb1130a0d3a57fccb129061b44658826b06a6101c2048405287e0e3c57e8aff161a26146688cb909aa0f7466e81c513052bfe6738cb10e3232e41d48985195a334457f8681022e22944058306a97732b46e894b98b5216c43514981880e10242028afd16060fa44c04aff8b7a51a46e882910c2e18f24b8c407081210145678ad1079e25c24c2cce70eae1d3c0fd811f0d0e13444c28cdd0a8250446568731080e102465c871f07522c0a4c2c1c51972101c2048405130a2c141e78afea87f32c4135835306f6101c2048c5b09b233443438cb9069e2b3c35483a90b5250866e88caca6db086c9b651b188ca01d23d0c7a1108138e612785a1060d378e07d895e96a751ec5a98bdd197e3344a10834509b2316a6c2c45b0c152f7620384090d120d0c18d42ab855651a219dc33b287d2ed68ad825096a72d4c2e085bf1be52d4e5da91b117ba36146f18b5328f6136471c54b78c3a18e2a5ac015017952ae2d785ab0c21257e019895ea553004c00c80ba9bdb0fa45094de396a632726c2d1b11b0a04046044d859bc62f745da8d8502d603e4204840517fe37b45fa4d85a8f636126f6c6ed1171378e0808c25080e1024344833f06352f768d88bb51bda30c463e8de305e6345c19f8d7702d603e45ee4de385e6101c2048d170d120cfc1908d770026005c0b58de317ba11a403751b188121fc26e8c407081637425dac4090fe24aa4018947b080e10245da8c8b181213546488c970d120c8418d8013002e0c8c19f91fd18e21f843ca94a523622eeaa52c26b0ba21024202845529492ed695494ab17690d5601983549c6701440374bb5a8f62ed46c2c4d9187d2fbe1549468976b00c48fe947b080e102426c8bb50026005c344831b067e361426d8e2d1c6652d40b58beea96b1f843ca91b184d617448d885f529671974a58c0fb0b16119425d51b1889a46c2a57c013003252b608080baa957101c2048323283d4aa617992a90646345a954c26b0ba2101c204840b25520c649dd831b003231f433d85b1005a0a3c8fe8d290fbe1f74a4ac61d1be54aa661892a904660a44a349494a55309ac2e887e10f2a30c495485f30cba0404a5452a98812101419f92a91aed52a6205840505dd529e1518234a9431154211549d8466526e8f78638a5a3187430d8d3b282238828ddc3a928e530ee60d94111875364e02794909afb51543fd87b128b9344620484050745318634384ce856f0ea4694426b856e31841354ca98b620a3a5f1c6ed0c152ed6203840905ff1a2419042f980f601f469494111bad09ae15b82f904d60bfca4e8d7685ff101c205840904be16b412e8015051e17242d78017008209ac688829105fe526ca0e8ca917c62ed49218d930b461a04a4e8d7d1a4631c46c28d7107524b4442687fd24d2497c6128d8309b646ec90852d1885e13842674d93880e102c204825f0b5a097400a828f0b9216bc00b8041195252746be8d2318e2136c26c8d931b0a) (ReplayFast.packedGroup 6 0x385470f84d51bb537c615e8264991f358c64d8c8f09aa32026e4c71f18f5366e2dd8029047135ae344811d068a0c7a69fc2a727d91e7e2e0879e99cb15e42be92289943230c44b4c539be237246298ce50b8200c472685770af614543788d9b298e0cc473282a123a608e2629cd631c7a135472c92fb1942531c9f6803d069a0a440a48147023a06740e28d6b18a63724732802b0b7a108c6be88411a7e1ecca5f8e25014d532e15693eca99301242e9842ca98f15dc2bd844d0a263932712c07d1c49531695686d8a98706740a3523d80a248f2a60c5b109a552fe2bc857d012618a424354bb8d120c7aa59c7190ad1529600a80b8a90b15dc2bc8564a46715ec2bc9232a8e715ec2bc857d088611142d68015090d513e34486aaa843033c9b153ed807a38229edc4611a614e36109931fa3e64b8a903c779240e4c6e067864727b54bee26c8d631c794a1e3bb8643043645ae8b58418a4cb1dd497091f3a5de19a28e4c7af0f2d45ae97d882ea04b11546f34e5b809e38fe01a91de9c7315ec2bc8d589bdb04749324dd18da24a326d8c4d91886358e34392869ab3047c2664d418da2145269bc6f10a2930e661c92c9183134c602884449a5f1dac3954cf78efe158ca034cdd8e2a06641e34cad80b64c6a651c56f0aa6161464bd2ad0da9322e3c186f8990f1df48f94c55a74e17d261fc123099d30ee024825098131bdc3084bb3852a3ada5d8c309101e24a25d7c7090a752eae2d68260974b18a42424ba3a6b608d259bc2bd04c12c0e2c584b09437186c4c28a1b01452b562448984814701f40514ad18aca063c2b64acf8aca15b4562c18f0a852afe33c87631513146c3608512943733dc31c49918ba20114128498580fa186c23949718b9e114c8e449298c3a0a74934491386be098a462c5d1279122662e784530bed209e00582348fdb1b349f647db802a120a3cfc03104711c7603e861b22d611ca2d0c27b032a0f021d7c11706560c241d782388a4f16842ce82330fbe460440585268b430c14a3988110fca08c21f9c34527ad0d6600c80c080133084004832b185500260048c2a8017458c3f0400987e60d6401885c104721f7c8c0880b0e3a30ec8c3915b04d630941a98009060e168c2d0867b0d02094c61f80070f3d0026135800b0012045c1298c3f0b3e1a1c3cfd2950a3a11d238ec26b0752149c1a98c2507e70d2c1f946378d0e14a494a4527860a0c0c2d1800b04e50ec600c80bc875f202c3ef424f875e1f7c11b859d0b320c1c3f6824e875f456c4058e3886af4c7c3e38828834b08449c64169820202fa040c7fb16a606946d08c2b01022fbc692408198ee13646d886871b6e372c01885c11a920cbc11b87e3114e1f9c41f87df23021fa41358409052e187431e871901020d3c37886a30b52170c1ab8dc51b5a174492f87db204a18e417e85ef141d020630e829709b236c43438db70062170419782370fc6229c3ef918723021fa45d5826b07f6102420286ab0d4e16a42e186f106ae37146b88dad0ba20d4c040888524be46543ed8ad1056a0ebc1d884730eda19f410b816919f222621abc4d909b636c4a1b8dbc834b1fec5a981f303f60d5c6188c211812071c01885c106560d6411c87df0fce1f943f187e9107e229c293834f0c6e3154405810d061219ec2d1830323022e8c13584070816069460d8c3b232a108c31c8719188a1bc435185a90b860a3c62780790bde1e441258ac48c6f0434204840b080a0ea460d8c3b0e3a31548ca83d112de18dc4c1471d875230ec1ee919518a918de17e824d84d6101c205824c8a4f09ac4b8835307e63092126c24d04961f6c3c8861700f20a3a1f9c409080a513c6224359854231521abc7fb16a60d641ab8b531a9a0cac2038bef118a34a21abcc7d005a35341958bad069e37cc2df82a1046e1f7c3f287e32302202c45383f3034b20941bd810d04d60fec1d4861d034a0c24181826f04e61c7438d867d06ae0ad4159807f113207ac106879e87e72fbc69441a5821a09ac1fd83a90c3a09bc139830907ea0fdc1818637056a0acc03f867d0cfe1ddc0d2835724890d6601885c112260c8c1a782370fce1f8c41f88a706b231ac1f98abf09b2136c6ac8d631aba1a1c378852716061a8a293c5c31ad235b430e84230c72115456743f385220a4ca348d1e86b300c42e08323046e1f8c45387e5104a1f7c40591810fd226141ac8291052651a4633435986b22fbc633435987520d64137826d0b46002c18443598752328c30e835904e6002c181435984d609341ac835705660ad41d48ba507f6187413987db00fe19fc1f9863707ea0fdc3bb821124890fce1d48a1b07e61db4135824d06b20d5c15982b50752497c6438ba5080e0fec30e871f0e3609cc3ed8c97113201fc340882703d6322c293821b0a52264454480b51251286e20384051bd91e7e1d4882507e6085c3b68419106220a40f58895022601fc37f879e930b00c42e08323046e1f843ca87e3114e1f9441287df101646041bd826b080e0fec08684d909b62afc14983a90606497c184835706b2168c2d0867b0cfe09bc13982b5056601fc50d8ad5130a1a8c2e18a1d0e3a04dc1f98217083220b441887c1118607ac0ba86d5176211542fb4ad5880e0fec202869d0de228745098baf0e3a085c9224a1b95aa286c3788e4e9437)))) (q (q (ReplayFast.packedGroup 6 0x308c6824c399b0217a41a38c39177e15dc2bd85790afa38e46ff8d152592375426a93071c0d34562f48bbf1c7237fc1a38c390aee15e467e84d5260e34526c0c57b0afa358c6ff84d929993556082929a9a03343411b4cc9869250925f3c04f179700cc8ee49138bd217242e885cf1796380c5f3923d12262c046648d011b563552680c5c90ba2173c7018be7247a244c68094cf1b01340691e94a0922717442e78e0317ce2f2c19185c91a02244ca128cc892270cbc19a8d55122636026d5c32b1b55536615692589aab15ec2be8d549c07173c2e88e03194e173c2e88bcb040615ec3ad857d0bd23604a6c8b01177e332419394cf25920ddca6dc7f119e153662e785d102d63602a67cbcb0b9e17a45808cc9066236aa5e5c5cf0ba2380c6538bcaa9433404489c04f1225511641d88a70c694f6e0e281469797173c2e88bcb1c054c1e0e285669aab35549648cf0979717442e78bcb24664c1c9ed8dff8af615f468592c91bfd4c1e2f49445177d31962e38343260d2f2e2e885cf1b0251146328bcb1a02080c3ad83750b924a242e885cf1b025114632816b17cd4f6e26c94ce979717442bd857d25924f6c0b58bca97cf15ec2be8be725922f2aa22c5e9025a1d3466485770af6144ca228031299d51162268599046e1f9c41f94cf0b32108a6c0c57b0afa36049648cf4987315ec2be8c389c9b0cf48c247a3a2b61e8a704c33d1b930474693c039029133262bd857d19913486043828a995f38e46538d89066236d2653c6f12519323e2bd857d1a61316662c83270662352a62ccd750656351a3d5c7ab10992efe6538c531c9a2efa611c5790afa02242434bbf9602317c6298c81006216ec21188410fd2537c1508c7a96032efc3a6c74d1602307e0e294d8981b113c6f34b01868e490c606474d8eaa1d343988bbf068e2c04a658c4d18b21c7c6174b01977e00f41a38e09007a1d542bb81f503fa15e415682a7189a0f1c60f81cd185e2c041d48c2318d304741a0831f0b5609125dfc347181a00ec2e38243068e0ab46064813822e1a044094347868e314c6938caf1a4252fc63485b7190200ac5df8c8f084534866298d27195e0d1ca5f8c691936320430e829d0b6e00ac5df8dc923a932be6938d21068e314c9218caf19be330c71c84d519a932bea5f8caf1986511466d54858b6e00aca5f8d33053a475438c9484a8e7039425b5445805616dc64784231cca1134227845528e62f9a647c61d053a01ec0158c8ea74f4e9c9364e11a74e108a6b7c5c7246d349e6538d21248633aa690c34718a634846938ca71c2235bc71c8e429c2315ec2be85d10b9e38426b7d4a1297e51142dd85790afa35bc30b847ea94352fca228029238f16ec8e34d6fa3021f749348681074e35ac6b74e4d977e32026a1c097055d321602288de977f2efc2278c849a4f34841a394bf288a00a462985bb294e18742bb857d0fce1f8c3d888a7174e393431c4d21868e52fca22822f012e31a46a18d21055e349ca5f896729b206b469c4d21833a00a4a5f875503fa0f1c69394a10fce479c1958d6b1a4152863d885790afa120403c80a6a88b0a8c14a8d42a5d3202c1824e2b8c3601f4647c5770af251125f6c20f25d10d1e647857929b615dca70834729422fb4715807d0c36314c2db94e50e3218f445587b1014e06742b354e5a90a323aa71c035251e05225f6ce2b18a60d1c2db8ccf294e314ca718bed1cca386aa71c7e7107e16dc6ed94c788aa48c2a50d24329b55116420883b0f66229c053863d1c7f0674a594bb187522ec2715c0290056490c6614347868e00ac6fb43479c7e301ca718e2b068e01f46299445106e21043d987e929be33ac01e94a10296067405354a182121e42a22ce3f180e314c921944519d55166a2c83c6a88b16eca508df69c7f38ac01a8347288a38fa1a3c07d1c72390c6298323298e0d1c19e8ceb1ade00a46cd81170fbe1e4402094e31c7e301aa71c57b0afa011c0228e119c224b2468e54c7864638e47218c5304061d6c6cf834d068a373c67583751ade16ec0148d9b022e1a041d787df0f220ea440580411a860c1c1a994c71a395386a6d829129c2373c14f93ed19d5528e22a94a2a9c30a94151829129b64fb465e54df8b7608d2664c5d10b9e32ac9648cc8a9bb087c3bc8419241e4b0a9d7d3af0845536ea6d8c8e977f15ec2be844d08aa11140288bbea9b707d40fe8097038e53662bb85790acd31962bd857d0ba2173c63292c91909535e23292eca7b715ec2be93daa9ab03349e654d38aee15eca68c6d108ca1462a67c57b0afa17442e794cd99fa4b246ea54c7857a0972701c57b0afa343c9648e02a5f7013c03951d3823a0c7a72cc10509713936072865d096d389668a92c91c0d323e6298c8f1c4a39346f58e590056314c6b18e3700fa15ec72f91d3097e29028e9c61b0b7215ec2bc8b7908ea13048c38857106e22943ec84230bd618e271ec7751c7a160a72cc29127da337c14f8dc09c9b38948e984d51ac638c401585b900fa15dc2bc8e6517e6115421188410f66393472c80a70aaa2df28e9cd63012e15dc0fa81fd0af2378428f8b7d0aaa07344d54e658aee15ec23285129cb301f46b185770af6147c2a78de11c9a16e401580a71c621ecc4208423089a144a726c29127da335414f8db49c7b4bbc3334e259ac6) (q (ReplayFast.packedGroup 6 0x27b4a96c135129d53163b894c4aa5718cc5a555298c662d92a93c1990791549602d8260aa471bc41d255218c66292a8d3c6b5234e4e0a3f5c5d113221fac2fa513f9df644fc7714187830e1e5aa8fc05909e6112264bc2190d6a1dc464b8588aa3b230c36a551b8ece1b52a8cc6b502aa4912a8bc7712a2b08642c454a5801e5292a89c389138554461c689bc90971fbc42591faaa1f125402d8446aa1b3a7c8138451205d542e0108e9aaa03085ca805509884e13a2a83c9bf070e274aa82c45308aa4412a81d2c3241e20d2a80c779261620d2a7fc4650b1612e2a7ec12309a55316a628588a9f70f2c54340a98de2146a052c0a9000602923d2c0250f4953e623380748f4b01a43d29230a55b4ab42c454f7831a0f12650cca10db1198e33186d929eb230c45a54f3911a22bc33142cb8596196a547d4f307c60f2c54754f3950a0f5c54e54f193aa0f444e054ef810e02f2a76cab3150e0f4454954eb87ae2a1aa74c12106391e8e0128455008a26443d18068a9cf08840e354e589224872a70ca2d07b6284aa6dc051088d315662a84228f43515c3d08990a9a728b41f8894ca9a30ea44e054cf91821b52a66c01505155276047828aa87716fca4e43af8d020eba61fcd63187d35f61528d7ca67b085499e51d58b7a4752004cb530011328e3b38ca2a83b16f4a1d48d98ed623629c1c21527054a4ea0e92929bef04946fb4d1d843a3472a53c029294d33560168cd4990f101c64354a1869650b28cac5bd232933e62018cf8a8ab0a6ca2a534f84364d3a998c3f1266116162b78584a8e31704a384867853a219aa47c02329bd51461a59450a73308949cc48d38e26234a8c7c2a9231d20d63bc8834a90b00dc8b9474d825a1d328a9c57922a551c60188422a8af16e4a63486780f6219aa13c547258549fe01a814888c30144230927ea7d716e49dcc031046d4c1e36693b8a5c3170c376846925694a6e2ea85d70ec548f6344833f0d512cde2ed8b3686b71ad41ad4fd584ea337242fd2e310be123207fc019002603fc0e180ba9cb3063c29f4e4380b2111271cc5dd088d38ae3b087590af605842828e1b80aa082270ace151f320cac7bf4e15866e0cb48024e038ba209426ffc33d039500260048c309bef07f40fd8de18d1a0c7a6edc57d01ae08226eac21702e137462f280c29b9f15547ed4db1826e04ec4ba4d9f9d3e3af41958ed89b2b12fc2a78fd486730bd419c4d418c52024c2b084849a6719442d94d1d81964f449704d1b8c661da43334cfd819a190c2464cf584561e342cb4ceb8d121a8a667c65d0971330e04885310909308e043828c981b088c90c45f3842606c2261c213036513063b893ea897b130461c89130bd2303426185b9097a0d1c5808bbf1c7217cc6248cdb1ca638c46b080310d02308c3ee8d1a9847185c30d8c231c3517ce2f484bd177e130461c8c0d1602130c2f987f106be16e466d8d910062108c42087e9046e30be1988dba98530cfc18e44c39bce130626184c11bed1a9634486a4977300cc66744c1898630e467e8cc3097a16ec6b18de10bd20d1c61a8ce51cca376c5f080230982537c1508da48983011c229861b12261f7c42187dd098210ba261c5e919ea30a42618c390b7217a425e83471cca304c6178bb900620cc4a384bb98bd233ac5dc4c29994e30a268ac5c71a170d241204c29898617a46758c289a0b0a9c1e34ceb897a0d1a657d3eb10e22302261cc39098612f46574cd5866a08da657c5b90aee15ec2f48b01177e38e466a8caf1a09130e61c84c319fa329c6758d9f1a160cc46e74d0b8b7215dc2bd8ceb1a0b3504a134cfd8bd233d625e8b0099e3171c68a44c3994e130a667c0f9291d130e2618cab8b8e482a60cc337066a35d257dc087057a0a1a261cc390bd212f426a8bbf15f6130c60c8cab1b2a0cc46e04cab864600e40e2915f18b130661918039196e337c0e28cbd02960c9408e8cb295f715dc2bc803119be4a340e285690d3a051a261c4d50b72244c6558ccf0fba16e42bd85790982130c3408afb068a30646594ccf8aee15e43ef8237260e337a655c5b90c2e186c6118ccf18333744a1345f39226080c3ad85e91a1e12f41a38b01177e30646558e390b76342c67a8ca706ee1fc4678868119fa17cc11b8d1d0fbe34143ee4cf584061d6c6538cf506ee0c9ca6d45f3805e00c45808caa897b12f42f98bb1866e36946b184d91b6917ce2bb857b0be634cc6f38d37176134ce6b185770af613647188d371bfd17ce6b184bd0b7630e42bb857b0be6136471894d1284d17ce25e802d0b76379c11b94d30fc21e542dd89130aee15f42fb85f3089a197472c44bd897a04b461c8207040607f43ad8d631bc2335468585b909b6113c2e38e371baa37fc01b804f18ca090c095837504ba006c13b920b012a34cc6d88e430c3a52126ffcd8902d62fca6eacd6309b638dc71885c7005e15e42be83491a5a091412085b1002200ec1488e43090e36c470a8e2b084512f609681f503fa13640878cc319fa379c2e384bd17620d2469682450d12369401d8d51065a30d40e38dab834e251a696c5c70692515a5d8cbe102d635ea25ec5c7097a080c0fe875b006e013c6648c65284a090c6d283751aa204ac191825d0d02006c13b920b1a5a30d45d88df69b03212c3f34d1586920912682c6170c36) (ReplayFast.packedGroup 6 0x233ab23cf7f02d64042467c023119e08dab22d02d210a0a4c8735643852643e2b20ce392c4e005c2684f2d808e01147965061808e0114830554785464c52349c6932a8d58fe0168e88a20b16fc11b505da20a532482e563d8ede56ea4cec217133958e63509638ac771d4c3a58730ac731a6469956378eea47ca261c213098558d64439633a4425082b18c17f0349405686d82a32029261e1c78986a5eb1dd410c92f4ac5f085c1c79622933b08644ce562d9eaa0a8c80f507d9eae41f414a902091971dcc4658418899b048c266562baaa217bc8f956298bde19a2b13c7590bba527caf04b19871e2c62b12c7610ebe46d22f9c1810a9617cab11c777083158862e088508ccf1ddc33352ef8b024bbc332530ba6164b7a7b1c4511ec5587e3ba92f49b9f04dc6e7561d83360822ad3d0292b4e40e2ab8c27527b91c9e380817f2ae21c9a4c3c383130d4d2e350869924d520869e2882126952c661c18b18a55b1dc495684c0ac371d2c2cb855d2c331884248847eac2f154c99648cb91961b5ab0ac93107de2452b09d13b0fd95846024825282e7019c0b9466b8ab219aab07c5dd0cb558362198506ac170f541eb89a0ac13157c98e4acb819a032c5654819900a2062b03c0330175581610b820d11d1580e7ce9093065e4022ae5c21f0b111c8644d8720aa8f04a4268492f8616572c1e249218092551a037c03300dd2476490838f070e2472490c92f0706248248dc91b07c60fa4473491b91da0f8448d5601887a0172a9dc77100ce4d0c0f1953aabff1c7c1fb4745801e1d12afec1ef06ed57ee09f81c6aaf71d4c3ac957aabf34d6c11944c382fe130aafbcf7f00523c3aafad0bd21aa113c85a55f387aa2c72af8c30b0b4156be3a9874b2b5d57be13d8094882b1ddc20a55ed806200b47e055eb8bba112a5a7c7710ee62d3a58dc04711bd2c2658d8b08abd3008c4678230a0bf011c022905eabcf43dc87084551db15796311828eab2b170caca55e380320c7aaf0c5dd0885577e114859681a7034c0af805cabbb169caee5593a1ee406cac98ed8932b0f2c1f083e313292676106899ca4cf499c2ee846aabbb16a432d55db8b7a1e929fec7610ebe1d6402e93fd0a0d57663108482a23f447c2289112a4bb1a2492e55d7810a020c10455d5801e0044071513f8d66109c89f84e8aba7188c14555d1811e0822ae7d2ef0b014abe35a92ae818306e406055cd861640e4ae5c1f706e9572622a8e7aab8f00e48bb80c0ab6f0e1cadb48d98e020f6c46c55c5871e22daae1c015088d559e2aa9566ab8306040f554f5a9ea1b5aadfc623051156ee09b95baab7b055c359958f871a563aaddc20d2b5b0e1cad655b78ece56daadcc63315f156de10681372b5956d618994f690bb08540338456909f4dec4e044e590c220c222bc42702ae4ccc42e87c1109e21d40b7845709b21392a87c5dd2a1d56ce2ea860ea89b0474a26556f8aa655baad8c4a90a2d56be2b18730aa7316bc2d8865a916f04dc10b83e90ab222dc41688310f821f44a9c55ad82aa1ad436a55ab871227ea4b0c96112ba0f3c538496187c20f2c4b055a986ea0dcc0af8260a93b0f0ca4e83c4ab4f065414555998ed604d42ab9598ab4b055c3e455738ab255caad1c4590a0d56862859306ab3f1524996559d831a0c2c1e2559b8c463482accc20d25c6222c44487c10f9a54e6a9c8170ab2f175430655958baa182aac9c023119e523a699c6551a654b5e96b816eab1b058cac687ecab230fbc4b1558f82761b52ac6c69306f1562e01c8144ab1300943d5549f8a0613fc0b084469507527c5415587837a030296cc219026e4b649555031a062114481555858bde2742ac1d1570a091cd634386a88daf1b6c39a86d6ab03063c268557f81c60822abec5531565130e2618582aab31414aac84feaaf7150c0fb8506aaf304ec4f7496d827604dc4b6557784320554ab3557582fe1f342f95347819e05649a355738e4a55c638181b0a68f109c35d9346aadf0f8ca81485f8432217aab6d3e9137d05de09b8176a393158498e51a5a392029a3dfc7bf02d91b568d286d4aad70064ab4c01701c5559e96c8582a73b058c1bc41db826a0fbc9e28557111622243e087cd02de076c2f94d2fa73a34ba273c15909cd25f609b813b12f9559609b813b12b9558e10c821511fd487e3b88a5e8987487c26147ab808e511c3d58068aac3212c61d555f8ed6154c9715347a68e123258dc38f07062c6a6edc2211bb555762ab83e92a0553ce10c94f2aab7142498346638ede198aaacc15d09a1555e1859038aaab0c2c81c81f706f114ee2a0853b0326133aaa9d2f31ba955463ba8588aa9f05540b845818eea1602aa6c55d0a8144fe0f1848ca237446c89f502388aa114c811554ba3060592aa4c6b5070e1b62a79c77529e616223e4c7c902e1551e2e98430aa8b06640c884d0904f209c61d554382c60ddaaa0c50b0df154fe46186d2976b2ed43ef553d802e01ba890cf01222a1144890485180622142a3ad4750fc554ee10e858922b203aa61dc5d3187546d609184d090a32144a38511d80520294a29823483ab4444228911c836f1bdc30941b5a36a11d20bbc1b503a606da0b9c17703aa05caa9cc1db036100060008422aa6f41147518455205954d686d8ecf08aa42eaa99d13b06f154c60268506aa5f))) (q (ReplayFast.packedGroup 6 0xde2b27c0550889593632296288fff191415d87ff2c531dbcb14513f8c8e4d9c98d82baa227190c3b785ef0cd222d445d8875227d442e88984d7221544fe430913eac931a1c26556418b5e182ab1ec6430ccd58de92682f09ffb3ff414d901ea90707e40e54a7194e2520c53c562b83e207e405a94e72bf6050406846058c4a11fa2ffc5ff0c0a030aa99c76f2c554e360b19307235a5494a99530b874a471240fc7731003087c98543b78c0617f406141d39002488440f8829076e074c989531b90c2201a984d31b261112f625e8c5299df33bc118509b8eea4e325f1c10f021a426a2eac5d517c558161e8894aabd32b44a73856c963f266c58f83dd169957964a68a2d07ba284a945c27b251557762e09668ab6b0854b02525d868649725a7c76f169d37b61a08decaa9b1c24aa6558d8d9a5632999c647266547f601191fca94f16fca5355938e1e56d28e4c7092391550e3669542aa4b1794a9254e58c425392ab6c5d52ad954c60289530ab13196432682e8aadb1a84b305555ac6e554271cc4951c7154361518ff0a5af086496b507d9e6a41f29fed5e5055d4fa69f482a3053a3fd29f4cf37052e3c7a957c951142e0f3c5104f359e323cd2836c62108fd3fce82296531ee13c66152829b05423c6279acff31e3a0a5c79a4ff385463fca7f2d0e10602406a32dc5d50cb5255e0ba92f30825075608281d48603170401883008f57254450b83d9138d075633881d4847b3f944ab41d583aa08f416a84a52a7257743a587ab0956577cad9855d2c82411e88d8a2e8f5708f43a9874b0b161cc22efc5df04bd0b2e0d38d7c847b0754165823d05be1d4c3a587590f561cc41a186990d3a15148238373255d1eae1a482cb85960754350869d2b2e040416a82af0c461eac16f832301ca51fcb35906d264f446c825ca1f071e28ea165c1d502020abc3a9874b0c461a8416a963905961a74acb87310a8a1eac16f875920961454aa192af91723f3a836d0d520223b249f490bc8f571eacb1c84b090bf0c2c81447ab8f56075408086a1055e1a6434e833f0c4658e42d982cb0bba11ac16f875907464e7428a42cb8bbe0b2a0eac1d50692217a796c5c50c1d07560ea885e8f3b186c30e906c83ab1a740ea475f854654320eac1d52c761e740808f2d05b20e4c99385452aaa1d7c4e289d113a6273c4df85ef04324aba796c79d03aa58ec0808f2d27fa55562c58fe5138d4ff6b1d854506f61d7cb254e7f943e537451b475f8a363f920ead63b0f3a04040ea82d9044e0e641c993272b2a0cfc81480f71cfe56bc2ae84a50b1658f43af911a9cff5654320965d1cfe255c89889d10bde274a0eac69d0f3a0404b2b82e91e5a041c07b86592c7612c458195af0aba07545d989c683ab1d641d19555145e07543afce39002a1d7a9f4c5bb08a6011c467534b867e0de2830ca2107062812828c9c3071e274a7f5cecf20a242ec3d190da9e5b0b04174479d8f3a217eb2c934b05d11e9e80b8f4f052a41ca3cec7a706921e7425584a1089a1eacb1d854506f6217c830932690bf1a741a4963b0a8a0dec080885f1d26273cb2589d3072655b242fc10106f658ec2a283490d3a595c19180e50c823cb442f80472c920cfc80290291ff25344ac94f2d86463cb47f98f1d05363c6242fc9d11392273cb2589d30ede0b644f080cf10bd3cb6151964e8f4f1e9c3d5c5d5242d1e9e1a496570f3a113419180e52c991e7622c8463095658ec2a2837b089a1eac830932706f658ec2a2906102021c6419180e52cae041c07b82e9081a0e641c9833f0696145489b803f09c24ff403c879d1d2626fc4e793e913a51e763ce8feb1e5a01a43d387af1fe626fc4e7809f2acf055410981372acd3fce14e82a51fe53cb67928f2d2b123c7a830c2d91f9d1eae22c8463095658ec1bd844d20c21eac993c6232b7e0cfcad347ab82020c8c07286412cae041c07b82e907320d2c28a803f09c24ff43d5818b29cd418616082d905621514080832301ca595cb258bb3264e599c8305327a08a3fbc3d1902c9d273a4cb2a4fe5a64e3fe414e8f229f9f2884a6e8a449d270a741518e9492af42347b58295207d1eae89b89572bd23f3c74987ab1ee2069c7f24fcf9eca069c7e755e9a0fa41648108edf008a57a2b35c5dd092a196a73fca3725ea28e2333c667262539d673784551e8922f673a844f1cfd199e45e8666ac97270ca6e89ce92af255497a89569e5b3c84796964aacb3089c20f56578bbe5964162822705d1583e12a83a2a22b29241c78a209fd701140238feaa0a71e7c99f9470a09711ac250960ea08f1d642ef926b2b52097a3cec023208e51c42e0879ca08f411c2dd85bf2229411e011965120a6411c82583a92cad59a62de85b92089599e2dd85bf0b824452b32c5df04c148ae2ef922aac3b174467f475f8ec21d7c00b80592c39418683088ceacc7141c28a435980260d62b30c69d0c21597e3508699256158c61e79630a63f1dd498f565d8152107ab1eca3b1472253cb1e8a02a7fb455c9fe565b888638e4b1396410a5a38aab2cc2c505d2097c1c9841eacaf08dc3f2882505260fd2b2ace6b052e39a2b27d64f052e3ca2b29c29521212ece7408bb31d45594602288cea64f0a5c993510f8b6e16f4887564f808a5922b26d13120ce40fc77e80452c9716ec46756498b7e) (q (ReplayFast.packedGroup 6 0x9ac002824d1aee0d4c119859b0a4d093600281d3022232fc159802904990ace0e9832302260a440888cbf0812101411c8391293100160e9832302260a440888cbf04d61f7c4058005056635da002c3530b46001418142b38fbe52548c081d302260a440889269049b0d2c04041d3822232fc2038d1703a6368419589e883a7345c0888cbf049a30c4014943903a5093608982a9056d074e68b81130522044465f8407081636841d48d2922c20aa46eb8df31862186c2df91e705f24c5c3f383dd0709044e0888cbf0566044c0e9824d05f200a417e8c7d1a2e09ac204832f056a0bec53742fd822232fc126802905f2044c0e982b304d6101c20493bb1a9a0ad417d8a6f064e52846bb42fb85f60bd41258cee856b10242058a6505ea299a126c2b318622d4ca3482b71a99074e15982b51a9a074c6189469056d074e1918111197e074c8f38df283a70be42028409049a29ec2058a6706460acc0888cbf080e1f7c3f19187114e0bf469492730512375c6f986170b7e261498b93c90c7250841e886ff03a50bf615a8d4d05660ea46d0424d856a35341918da105660bf417d8111197e101c2058405075234a4a3482891be630c430b85bf23ce00a498b87df0fd20f441268a68856b0ad41a28c7c856b102419189bf0812101ca3c8ddd022232fc1358b5300520be4087840b04621f7c3c8824b13750ace20389c1022736840888cbf054237ca088cbdd1a9a0cec5d6826b080e0fec204840b080a27646bb835313b630c471b82a71c4a36846f98d2915fa0c94a2a840f08220ad415987f910220c0c1828113022219fc33e92449c6f10145ee8d4d04d627646bb8353080e10244ff8a011c6e26fa4edc2ad28c927661a4942c867727644ed833b1a99276e203840b13b6102c2028e2513ba26ec71bc3cd1b4127661358409081635dc5ee8d4d06a62762712c2a7056f0adc6d04e1f804e069c0534e078b7e526ca534deb8ba217d26e0c40708120cf418c4d6786a6353269cc6ed25f933967ef911109b244a266fc647268d326e04491d6991f4ddca2e4bfd807a45ca428c85119be2ff45808deb09b2323a626c07b0f212ff672f8c9b1c3e37ac4288cdf1b824bdc5fe92330b8a16f430d92311076229c0a682450076313403e82910b7a00942bb857d0c721974a3993b0993737ac4288cdf1b824bdc5fe8025246638942e294bf19ca34e46268e5f00f616f491888370f22359c91a8c9a9b8337ac4288cdf069a358c64d84d91c6d323e6b18e3690a337ac6e085c1191e21445fe4c8f8b8200c47248dc12d6e314c48982350fc21e5464785f50cba15dc2be80fb096d323e226844f191e381ab5bce490aee15f407d84672d6d39266f596e317fa31342bb8d631c6e13641a38e4908d25b9e376851aa7634ec491856e58cee12da712c57b0afa01140238e24adc737ac6e085c110a348cc42856e1820a0baab5bc677097148ce226857b0afa11542288c532d6e381a6e0cdc10542397a6b3c10f021a359c9198e369a5f1dac69756df85b612d2b6ec5bb291e4d6c44c4bb5976a08d2b6dc22303955b66a9280e11d39483e586920f2c455b5e0c782250abe072ab6ac54d11a9494e033816e9b934f640c692751b92072a3e9c54f24a61f4c46a537d81964df2b69c6c109fd5b4643d8872ad9f102c32b8762ad6f17642214197832e5adab51c0332d455b3604684829b7f36fc6d184db18f15b2e1a183c4ad930e5c60656c786f64932b62c39324995b0e34286871cb15afe0cc930513265afab60c1992d7f1c541e256bd87d24eca901c6c10a1a480ab5dc8a5296d4ece2ac93b30cd55ae62e186a2ad6f064c00d51a7870e469ab5ac3b70ec55ace01a9178ad6307fc283530583324c12b57c70d0e2216cab56c7e9294d45de0089176ad57175c36285b2ad530af4a9244718aea15c423856a780565a748df84228c6b186cb5091690c695a9600b814488e3211c4218855106e11c40018422ad3b15d42b8969c80e700dc03956a38112006ab50c5750ae2186c23754418aea15cca20569f8b92183ab4ec07d08e15a6e08f801aad33011c21554a38fd2523a0c1d18100fe09cc0c18790860f1a0418353c98c3611d2974c5d1106e528c8ad93c8a137190c2aa909aa27f033c89f45a386a608c429387df0b464ba2841c037009e01c283fc6950d3634ca818c4090d861d8a5d2c09317493a7602d8e9c8c07180c2fe85b28763004c1d84eafa0fe420c2298eaea047078c0754e9b9d36408c818569780ce23c274ec5e5088d3a6e7508e9b089e3a72b4ac6c90a095a4e2d685a90c215a46346831a8d171a3c3458762ad1f176c131568d8d0a1a0c3b1568b843659eab44c5c70d554bae09f81412589364606792ea9b1b36446c6820890031de440056878eee2002b42c6bf0d7a16cab41c41903c620b43e093c6a707086c1c1939b27055a063c3839918194c4610d9310acff1824645567d814646ac4c25311a62203c2b3dc6b3287d4f1e10a93c6a5e74bccb1156758c0259d2b3cc7090e0a1d44286869b2ab210dc0614b0d8eea5002260c77107162c34260567788f6126ab3ac607018559ce22e8e32ace31d04334566f871e4b7ab36c1c9012e0202b34c6c10a0913262648542acc3110caf0965d8bc21d8ab2bd29b0c1559562f789f8aca749cc16854f58bde53d4b14534da69a) (ReplayFast.packedGroup 6 0x130610f84c0adfb05ac076440f843a103ab7dc30b069d5be63c58c0c81d71ed407552bd87ba4af2b7bc3c1078607b43a392188e431c8444456f58f0a165a0d2c3e903495bce1f492ba901f1a0440740d781ae126ab78c76d26215bbe2139332addb099c15756eb8eee19a2b74c211030206c2b71c1fd0ec55b26151901a82870d2c0a156bb85463d22b5bc34b02914ee62e093b8901b1b0c1b942ff86a6203417f525fa2b657ba406c80d22c657ba407c11707520c24407925ead6b06341e0569b910a4604b5d567ba1d2113c87b545f86621e7a262c5730ae2131223bc00d10b211da4cad45f132959c632e84890971599e233860e997f0c2c1b983710ea232fa797cf2f054a4152465c2171195584e2de9230ac23170411a55ff8b7a0a7431c91d1246157f6afe9218abdf174cb0855dda7da073aae8c0cb2b83087407753d1843a4f4497141e787b6079aad5c5131512141aabfc36704c5504e3199412aa9707b490c54f18a1e33d2a66c223083d45be04e916ea97f190cb0f532fa65e4f12895d0f321f61354872508f83ee07bc0e5507983e20b42821d12b09b23f827fdcffb21fa41e414b901c9ff7423c7fd9042a11f0a4c150908ea92b114c8815339a8064ce4a10514981c245226ffc3c707821d1c6ff8c0ca90f0c2c0e9522b872e1b0c204837506e6080c0af922b0ec551ee0c4813f039551ce34784caa8bf0fa4181499586062654a2f54658e121342a29c7630a663682a25cfa9217213648684195832a57baa1cc55704264b92a16c5130df150561c4837f14014fa62a98a4aa777575cabf53a7871a27aa476c3e511d934be2a98d2ea73b0d2c1d2539b8ef61be29b4c5a9290d4d7e7279347825246b298bd027206e13647bf52fd82ba401a943c68709a10236045808d0c5540b63ac874b0df140aeb3395dd205a16dc81552698d2a1a6c2d945a38f0e168a52fca5f071a27e2922c3ef164d48d60ae8502a4671b0436683a0a3e7171c1a686aaa3830a2c14391b58c4e0f128bac5e10d82112a803c6c10a053e0e7c1832d200d33ae675834ea2cf00bc2115129806e01b2866c02b212716e42e88c549e7f02bc8bb4e5f938a019c4774e4f8d9a4e72724c455274e515a722c5290d2538de13e8713079138b61a483432389389615391749c2f171491b4df38646479a081c103236d3776312852f0909375e2478e9c9b6f0f148b04da18d1613426bbc08d092612026b3c5af0b56182a6aec52f0c0934fe29881bb0acd34d633b861299af1a1c8e0448b819a08441fe85752c464a1c41895c1105e22bc41888610f761ddc10d93f90c8603342db848b01de186c04e80990c7a45a49e44c918aaa5372622c29b0c7a459c92f4bf5ac2647125f7c77b0cda5ad24edc5a90b621aaa039c07300090c0ea2589952c162622155c5d10b4901ce727840700e63574a3d8d6b1c5a1364648407380e634d415589db0ff220445f78cd706060c8ca6c43039b6e0ea41358201040a07cc0fd94d9069a0d246488d8d021a0d4c1814bef93b646043ef80731a6a16f4018829717de08e24edc2ab17ea335c205840513b52fd6155809700e634d42de822f00620a5c0408bef04721f944128bf5033a07146db8e45075257fa5fac0731a6a0a5c2de803117de08e43f188a70556025c117808100722fd48ca8e17011252b25fac2971b6e0ea438f83af24be391471686371c2d2fbe1958db6855701cc69a8c450556335c6db9455065646043ef91e68557311401580731a6a0aac6db81a724863242155cd7d1b6d01ce039802b006231141558cd680e736dc205840722c2385c2de807317de31145fa8d3f19ad353622a87a497eb01f4152861b0656479c98b87df0fce461c3d88475014e14741ee9433075e38b2039cdb70816101c8b08e17192204341968073012e0aac04040738b7a09ac62282a500fa069c05387ad0f661ec43c888410fce0104022842304722fd4226807319ad350e17a90929a5315ec9b44d178d1a0c82677c2c304c12eae27e844a83af00d4b4d40f3857a2eac8c740ed81da075c07946d98ede20b441788c3115e59c436c47d5880205543ea4cbf83ee0f120d2c76d030215440d24c7d819a5052618c4590935303e385924a975b1e1c5a9c227243129ee2d385af0d5529be12f825d0b5a5332534c7871819299e3c396c894cb038434591b490170a1c04595d08cff4ce4078467d8726550a2d1c3970a4f1b0c37c44118c8a1dd48f98b0c881f1dd49af8b0c87f714ac26543918b5a16c418f95a8870b27bc1c68a4886771a4c3f64307871e56aa182c21727350bfe08b830685fb085cb3d40098012303a17dd54b04110be679382931e7d0ade1528f1a856b53c41f383cd16690ace52485ef148d027e014823928a6027a136d0b5219a13647d2424d8b5a16a4306424b8b5a16a43054231a60e5494aa141d38d860dd2089d385038d04469f49085205a0a547b040059b42074c19181130522044465f826b080e102c0028d2922c20aa46eb8df31862186c2df91e705f200a498b87e70e321ec470f80a718fa06741ee834b068a26046b38d76800b044c1338111000a0ea46a68d4316a500162048407000a35340888cbf16a600a417c81d30646044c148826b04621f7c3f3918104da0934125879b02120bfa126c407081227fa002c1d30646044c1488111197e))))) (q (q (q (ReplayFast.packedGroup 6 0xe7660c8c43073a2c043a685f903ea07f41a481c7186a36ac6d24c4398320e74580874d0bf207d40fe84d90692358c62181c71b5636d260cc03b19e11d6e95283788eab118c309439d869217143aa81fd029a09140078013054e0f1c377839d26420b5c952439d84061d6ca5d8379073a0b843068bbf8b5e1aa25d8c2a32c4117e66378c1918e60c8ca5a88510bf22ec41a38bbf194e3584a268c488bf317e460c85770af634dc66d4c6f8b8630643778c73247a329c6b045f99ac631cc2fc8d5b1aa230643a68c7309b231ba2fcc75503fa31ec1e383230b8e17e263dc3230b8e0a9c1204c2f80320a3260ccc2f18e6351c101875b1a0a12f412483770fe230646178c731a8e1a24191875b0406341425e824906ee0c74009831b0b8e31ec1234d05985e081c10181f503fa5e946c64c7b8eaa07f46824c73985e0c8c63d832d0656352cbd48c729a97352c37792b71a96170c37782f304061d6c66d814d07420e941bc82e12549352ea5a885116022efc1a393db182531ee6178d75194e36ea62cc6ef0b864e442d79704985f30bc9218c5906520c9463d4c59864630bc62c85c5048a004c3aa81fd04820a9c1e394bb2486352c1998c6e997b003c1304c59897a30bc580832906660c8c124837b1a96171c3ad820306ee1d540fe8689063a0c6c0099458985f316425e97a5185e336a62cc37b18b23062659c5c3289d31661bd875b040609241bb837b0fe23164659832519795ebe14b8ad898335ebc60c8c73066231eabd7ccb718be0ccc65e54f9820a53e2bd6c389143d5eae103820303ea07f4bd54e178bb6183a3a6ce170e990ebe1d483aea983530424357ab9b1a2fe40b58c94af53490c65b56a5801e5a92bd3d2e928ad5e9637692b788c64adabd1c383162952d62bb94b514894e9e18393a7169152d62bc8547148501c601994b500e15e86bcf8b7d0a9a2e1abcfc5530a8e2e02bcec157281d5e66bcc979b935e15244d557998a96155c5c04c39808a011c61c5797801e52d2b83c2a929dd03ae10a80eaa6c703349b14a658cb215f42058a64a6871dac9a1492f8726542449783750e8e5c1a91dc01124755e56019939eaf271a7c34b85b2af235494983578f823a0d140a4578d99ba0c82362c6c502ba1402bc5c5c30dde1a92bc4d1ff26095e1e3d6945caf0b1dd43345783890a126a95cc0cb25715e0656c916917514ce604e9338acdb07ec0f9966caeff170c3554e1b80b2386abbec6070c0216cabbdc1990e2a50344c983c4aef34e140e45777812618a41455775890a1894398577389461294178481f871e207a852d0a9214a135485157718956145abb7c0df00355db60f18174ac2f0874b0b576b84fa5da635085b2aecf152451a5765816e02bc8ab52b9843a4ae2362c4ff260e1b1418e57638bb6176402e801a81830214060576197ea3a74aa1575f866208cabaec5b3119a182a075c0cd02ae019c43880eaaaa704ec1c481572aa6104a425c84b2bdd599e2ed85c30dce46a4b4686270b6550f62ed96668bf70d0c2fcd43d297516662fd85990bf159762ee965ca31b463461d48d5868a5b5a273c8d509cd49962af8cf49fcf155c9324f29852e0a8c7944f179e2e0a747f35049a0920a547984957842e255abadce4f07455d6630486c10a1a322ab71c1fb2dc55bae10d8418a8270f6ca0956118c8a5baa4cac40d132948ae3c3922aa41f087c90745d58b861752ae5c0312c21521e1ca948697571de4ae5468f8bc22eaa1fdc68f07f5040e232810299ab16ec66a44c9806e090a0c9c1930991370608e8dc0aa331004a8c565b8bba596a22bc64708ad1c9e1ee872683b7084c0ed466b841a19aaaccc3ef2b3153ce32194f28db71d9c36d57578d0e30fab05c3cb2c1557ee0c495fa992f0e3464b5755893e1122ba9d517070e5474445575188c633daba7c36907454d463bf9350ae9b07bc1bc534f90621eec9a74d4387960df46a1574b85de5d2608082aea37700aca2e43af8d0246ec1d7538184464e02ba3ce4f0a2945ae320916aae8b03349885743843e38f2ba0c21b2c455cfe7278516ae7b07fc16856d185ae12d246ad6d111a94f0e35d93c2ae770dcc1b887492e0d5ce63b486330e455c1633b860ca8271da4a0947bf841a1efc95e47338ca60b42395c77326211ca639587330e51552e1c98c0caa131d443a4954b078921c6213885b10e212343a09508a80b5c14a02551d8d6a5472b9bc4eb19595cd61e283c12e67189c6905731857a0ba2b97c6df0dd21d8aa22c59f2889433e26d84d9219d5cb62e885bb0bed5cae35f85e6a90707c4a41572987c626bab93c033055d180e38787130c055c9630e9723804a47525ccc54f0ab215545cc572187ba2baab8fc2130422083c496571d8a8614f4384856cae37085c209516b8eee45aab8cd7191da2114c872571988a2113c76e5717842e4bcc6ea5715a0225c4e86b829720dd5c463ba93ccae1f1dd4a07570d88a642bab85cec3089e3b32b84c45108aa42fa273c6bb09cd4c3610f83e726195c1e0f792189d273a4c5d9508788aa421ab82d15910f90d5e1fe818106ad5c0e3618376ae03152ca6e56ff87165a2ab6ac55329b94f0e27396d12da9469e3b785ef234d4b5610b9622a5871d6428344e7897e139a6ffc223031a37fa777c76b07ce4b0c96a93c29dcb3b94777844f1dfd) (q (ReplayFast.packedGroup 6 0x101c2be88cf1ddd08063ae82010a095ece3a897b2af6b42ec7678451218102c605580b0af6718acb2e57b18412048479c55278e2a549abd5c37f11e5541600a9504af53003c05e57a58d16133abcac1f508915d7e62986a90b4e1b3abaecdbb04b94ace959831cae5f14ec265571dacba15f27b1c9511eb304d44f748bd9eb222f422a8f62ae0b07d422256e59dfa444422a9130ad9f1dec61c56ab86b244e2410c9511042285ab48c38311e55a361c18a109ebf2f6c1314f599eb23d7c2298e72accf0d9c2be5617845a0e8c1b282088d8b47fc362412b8256006a777c70f0b6534a669486c90b6515262a48eee9a5f16c41464ca3886e179a5a8c2191a5d1cee10e96170e76328a583cb07070e2d42b30c49f259154a6a948efc95d32ba473d4fcd9e26399c22a8f0c9f771a2c61f49b39372154c4d94e8b9a1e111a744ce891f8a3a442288fcc9d133a2422a844f1d153a2674484531f75597636586c70b65595e312857ca5af4b5ca8a56478b621b3ab20c6e10dd615f2813d03d204e113c81755d79d3e40f422a9026aa0b00640b25443a04e3dfc26d903aa243402c80984db1eed2c863468b20a10f13d40b246f58dca1bd42be4ef1800a2f5c22a8dc49dd343d426d8fb49d6b455c7214eb1a2425414774844f1de13abe7578eb5210e3ac275ac44f08a23ad286ed71928864372ae4cf692b923d6a73ace751e99248e49183db1261561e27a846aaaff021cb9a8286a8a7178cabf48ed91da514aa94c16b1fbd53f676c94d382d63ed2a5ac0852b0d527eb8e8566a917438c7d690df89ae437a9d0c9ed07da28f24d3c9a72742265a4d3c3e707ca269aa33c1c3037a0822a2ccc1324021592476c3e711d9514e47483f11261513ea6983e507ce256aa26c3110035510e87684551da50c5e18b85b2a7bf5a145e253bb98a616ca9d0c3f116854e7e279844498ab16e462a536598be02f29a5cbdb04c94bc604480bca56f03f407a820891cf04dc09d88e6a51b52ec18d815b2519496eb57925aa53709f4315529382420592946d70306ee175c30550898dde18441d283a30bae4d2a7b2c6c1293d06d630d81b49e731a3418e4f219e423ce47b2829521113ce614b82a31e714a1633795b2a4b7189424345378a6e5b8a622c61d18891506b578540a48f0efc147523f8e12066a902c4070c0615f2101c07d040546a61509095853e3daa7fbc32f066a4252790cf2120660a747fb519f9db21144874519d879a4c3a8cbccdd0d25460e4388808a0635aacac1492f861624ba812c77f0aba165a732c4f70a5614b4729c57d03ea38e2394c5590e5138c696282d09c370af4bbb4de788b25cda6f0c5cf1c9136ee02b8053041136d60b58ede80d70134035804b11c136ae37885a70d513696aa189929b4300dca354d9b803205226c6c1b90411362604782089af7088c9694d75953e54a45b04d638d82143437c4d6188ba11942824d5bac8e3a7a6a5c6a31a961a0c6a8c685183d352eb2086a283eb07d470d4d4783ea4e7a69bc1f52f29345e0fa96669a1f07d4b2e4d0583ea5d725f7c1f517dd336e0fa972e999f07d4b484cb783ea4eea653c1f528a532560fa8da085f707d417d4c8783ea4672405c1f5101532060fa8d1698f707d4b6744cd83ea1332639c1f51bc131be0fa965698bf07d4aeb468b83ea1a2a629c1f52d1931260fa9660988707d49784c3983ea40c261ac1f52535307e0fa925a982707d46434abf83ea2afa346c1f50d19301e0fa93de824707d40914bf983ea4e825f9c1f526c92f860fa9246859f07d416748e183ea2382466c1f511992f6e0fa928497ab07d494948e383ea238a5e2c1f5247d244e0fa91a8919f07d4902485183ea467a3b1c1f5232d17e60fa91828afb07d43b1420983ea08222bdc1f50d1653f22bcd00506a63fb22bbc1f50372465a25ec1f51c36111a1a3d0390d4507d62bc81f5097a15dc2338d631c621364a5a8851192a0d1c60f8c488af3379c2bbce6503e912f62bb857d096604140fa439da8ce366a04fc1a7053e027a101d1e70052519a0fec5af0b56183a0fac20317f24a342bd820303fa07d436886ed18a612f45ed85bb2e5a301c45182a10fd25d7a101c1fd296a21442bb8579073a17e41018de70ace07147298bb1189117e60fe839d025a244cbd28c53068e233c61a439d873a15ee2bb857b089a144c101439d83fa17e418081f502d632020fec39d19b60e745e281f502d64a341ce8c5f03fa1bb462941fd873a17a409683471226304a0fac1f5194e07f2489d4b5183e2142467c5c10bf230e422a88cf01ca244a0fec1f504062fe41ce8cdb0aee15f40fe8de712265b9462949138b8217e42bb857d122647f43f08795291612da0fecde703fa12b4072820317f20e7466d85f90af615f42e096511a1e4b2423585db242d07f61018bf9073a336c2bb857d03fa17e42bb857d122630e48fe85bb119e1f840728795199e17d2101cbf9040640946294203889a080a184c68106112c0615e82ae8e9b16ac3064207804633fa101c5770afa510a0fed44318a507d61ce8cb717aa081c10185770af607d40fe8d8d0a2a1b4437680230bf2314c4898cff08aa35ea1cec74d18a65e941ce92432f551d361ce85e916021d346bd8be10bd205ac5804be1873a17a45808be10e9b358c3a684d917e51d360b584d91b11) (ReplayFast.packedGroup 6 0x15544d747218ed61c8497154fbabd24a9aa13c6c127354b661f189d49a5323349344cf99a5215f260aca9329f629d24aeca7912ba29ca538ca8f14e125ae3be870b0e620cfcbee9038909f25acac88a9c90071df439844af84be305412e44ad9d363a2419b90dc894f2a844008a90875b024424042e59b760982171c52b0ac902c60b080b085bb213c25682e505c6270cc0b880313aa1df416e8945079e0f844e089bd10be1c2caab81d503da07e4b6797cb30250b7617184ad1006275417289c305ba26ecc0b84af094e273c4e483ad137a0f2c1c489c125be4decb198828875b12b417282e31386200c4ea84af139e0eb4b37869d13a50eb617184ad100627540ea84af139e1df417289c3042e213c20488311052223c91083ad02ae272c366857d0e12509c4e64803909e12b417282e313860b744dd981707c60fa41e889bd128a2704110818d2b3a0c2c3a387530e2a1c4c1e09735139a4b3c13397cb25a649d425389cb025a15144e484bf2842200c43684dc909f12bc17184ad137e055417289c30706085c4e7877925be20c441492212daa0eb496c8944875b0b8c25682dd1376605c25389c9284233e413383ad109d5b5625682e3139e26fc17289c3070612b417182e513865b544ea582387ba2a12c10cc53272158ce133963295ff0f3c57f495d87d22572c0fc7090af92ae64008ab8b03b04fc0a0801a954b013cb954965954a0fa44b2496b87c60f844b5581785c612b425789cf095a0b941719816b0373a648298ed0b0332ab4c0bd30f1525605634492b0873b00a41ce581393a60e3c4e189d305fa272ac08c9c3070626fac07c6490c965e4aa93d40d1326549ac06c24904be2f6e1358bdaa813390ca04580b94ee200453958099c9e54943f65409aa4a502422158078a5e1592bc8d7911c9d554e10b9552a25b4194896903b2fda4432c02ca15140628d42738a3292ff3b44851816b1f5902560fb809522a925d64d0897507ce25fac01c3d912e925ce1e683e512e500260048080b00354141044e118b7238442f857a3af46289abffc5f902895ff6522855512a158c63b99630aff7298c5168a55071e0bf2bfccc530d455fde900856aafeb00bc78157f38d92179a651c6c919455f8e20382089ffb3ff41508ffd052e41ea75bcea32fc63adabf8d06920120a5c8565049a0923fbabf7c5c72f260902bf6c03121255fae14e907a9d2b5fac74a829b1d315fae14b82a11d595fa64d3818d163941f619186a69fff45541d142f9a0fa0be414c829f1ffd46a679191a91ea532f6120823f0b4e32f2bf3cf3305363d0abf2c5a70b5e1a8abf1c2931dbd5f760cc8566afb713d41b48164afb309a450b5643ac864232bebd073052642b2be4c8b92a86145aae1c627051150b614d8f36a6133ab414e8e70a40f129422150959442291451f920713c13c9e313857c9e3743e484a903e9e3339bc74b82a31d9d2ece14f8f4e96570a841518f42895b040425649df943e4c3c51b44ad93be0b7433b97c916561e0c25784ad094e0a4408282e517664e547168f1897672ecc79349df9e3604044ef4f1b8cee2cacbe48783095e12b414882dd01ee19c408393932fae3c624efc4a704ce19dcbe48b2b0f0612bc256829105ca0b7408280f70ce2041c61c862705120a2cbe58015088a3c64ae189de9e331b0c1ca942c9657040417284ad165612bc685d2c12f892cae33b8f19020a0a4425384ad095e5f2416e80f705ca19c40838d0b16565f44bea84f30d823c6c6098c07289e5f82595c29116565f32685c10505225f243c184ad094e4c24be897d50d82171c68586f8a6130b7408282912f921e0c25684a727260d2414886f90d825f5488d4f19895e12b478c9309020a0b94bec837d07361e9a1bec9ed143e0df450157d98cee2eca984cf19095e12b4253826705ba0b94bec89df93da287c51b8a3113be0f7c98457d99e32041433b81070ce20b9407b82dd2f921e0c25684a707360a44bee97d8af63101c1dc97b09e3312bc25684a71e320b741728f269fe73cd47f94f27943e28dcbed930f05260a6414d8f26afb7287c51b8a3113be58d6b1a8baa9e3312bcbed81050cee0b945d9c11117663c64bf0ca452fbf4c3c51057dbaf9212b4253829105ba041407b867705ca19c408397db2fbb570c595cb2b080e4e7c1df8cdaa73f07d49cf8208afb71e0cbec82912bce570c595834b0d3a4b4ca2757d98df2498c3ae86c11892570abebd7cb28c53cf6152829b1e795f562218445182b169c60a57d3afa60a9414c9072afa742b414e9068afa322f4757829d1d615f3e120823f0b520044241496988fe25a424057cd917a3ac415290dcaf9710240b186cd04120efc2be550d9d3e0a8c73d519d93fa0e345314f1b942e29148ce8a2097672ecc22a8ff28f4f1e9c78d829d2a193c6e78d82971e655aee86b96bb20215f2625782e529c15f1e5af92bb167d570e74d8eb1054622f2a70ca451492207c51042b585220ad4a704b4380ba4e12595c289050e16b4ae14b1d96562d0c1ed8b1c96570f9c1e68b2a93430f7c1f583ed13415f1659f880116bd23964728067129d5f0e480806714755f0631585b2af7f023c14657bd8e261c3cbbe5217986a485abddca190e022972bdcc37311715ede2e29208ad2b022424d40c1807203029a3d34723893bbe2ec9694919f))) (q (ReplayFast.packedGroup 6 0x544ac49d3953123040478d588f8b46282aac2ce5f13a6271416e95850c264352c46c6452c3d5f0e1c697c2b0bf617c51d586d8f0e61b2c45c5d90c1d62264fb88f113fa27b43b58067267a3a7c1518efcb10f0dfc501588586fe019c5088a0b14121dac0ab92d6b107544c3c38c39137a62061bf89beb0eb0dfc5068633142161ce09283c6b0db1e0c178586982420c7ac15cbad14d202faa89d51313795e6e33b82f0aedb3374908572794d20bc2b64cf4320120a8c856534d863a47fc97e5107aa42291a880cf1b138d427672f8ec897c712ac5cdc4a905e12d3e07c986e849f33241274aa5ac4610645a78b9a85d32e64bcd42e785ce0b74174424f849e10241d187bf8de201ca127c10500ea093c1788465095248ec8eb837b1e3660b2127c291020a01d422e8465089a4a3c91d87bf07460e941a8930706462a9425482ef05624e7419f8c61269a0abc15e931720a657b47e0909d20b62f8c1274fe5a202532482d4aa5a9c21efe082807508ca1efc36094f908ba5b241cd84ff251e1bac34f8aa50ce20b5ca0d9868954b1a7c082807508ba4a3ca7c987305dd1efe082807508ba48eca7c87bf0d2a1a741cd86c30d362664177867118262334c3697271549266636191068f7f04149478fe518c21bac93f807508ca0dec02f987d09521efca05859730f6082c6d888e712fa5d043bb882d26221f04bb647bf820a01d425482ef08ca4a3c93f86eb07361b0c1bd805f0a8a26643df47178dd6314c38b4999a47600ccc1580ba8f7f0abcc3a8275029e48143df899930ff04ec7da587d86f661e2c3dcfc11fa613547ed4ee99dd243827f2c34b020a01d4a7c869f072a0c8c148845d08ca1134947923b067e3184c3982ef2836127c338972b30925e4cbd78fe4b0e71a5c935964130e6189c15e972b2f2561cec3982aea213135c8845545853e3dc29f9d62d21fd441e9359106a3534fcc52d4f35aa8a082278dcf1b1e6a46a29a6c3a300662f9c1548fff269961e6510987790022912c3ac27505820af46398378b0e700cc5f38e30b0e32d14c2ecb3107a22e1a680c5bb0ba234029a6d2c526995ca601a81c10376351ab64c50d260d06560ca801a9e6b0a94b6442f99e6a0be2883d85d178926664cc8ae512f20fa457c47178e2e59024ccd10716960fbc4cc510787c25ca27f2cfe530e2420684e9109220e203c8405871a0a64c5a7aecf9b203d3c36c388f5d03563c32c38c1ad034e3f0a902c1f7240961be019923b017961b6bd7828e8f3f0cdc3cf57b38eb25ecac35c9fb070e279abe5c31f2a7231ca090c1212f95328e65180c2b0d3328c64a96af0af9619e2fc8148b0cb1d743a786f88f7f25e457c87bf15bd618e3968c34b0c31e143bf86a68a4f1e14293585f871a27b2c2ec2572e554d762dd935d0469616e4f5880113ed14de29b9590b0b3451c34497e3824a0484bf1831aacab27ecb2a89ec85670acc51758578c421212507c37f141d5446a8889d2b03f1e04c0f5657aa72314a310c6212cad615638587810af956f6520876f042a56f2c29c22125a531eeb968ba38b762e8a167cc7b23320b3ac28d6cf0735373e0a38dceb09f30e47af584d87e20f94575583d8d362f12bd7c6270c4659029b3c99b26ce25baa6dc03130794d26bd78a2895231cf49a4496592ca2a42681c48f1a06536ab8ec4092e39612eb608ba4b093576424184810e2259027b3cf67034e3f6ac23c561039d5a36b468a2c99530ee46548320b08b1b0c9fd5843942e28841e88a4ab0831454722d1c51c8a1fb2c1fc5ad0b52183a3dfc1370f7d5fd601597f4b07b00a40168f0c83ab07542f38bc4b0772e94b609160b0732ac4549881f15591d362d7874c940f281c1c18a22a23b16ec88e4aa580da2a942d95837a1c2414c80d583583e6071a97ac64525e960ce8869053207560c63a887530bcd5ebe2f78a2a8e4f083409b85590e4d5e3692a8bdaa51f004c9474f9baf1a0cdc1958f9aaf1b42641978fb6a2db1db4ba24f23abee009c7914ba9910a45b45d4546586160f0a902c1ef038d26863c1920480d70054035409f866e027a42ec64710b90d5e108835692e71c14a32496192e62582427c9a1109d25ce1ef8972af1716fcbd74c698d125e32387c03d18d10c4e387831298531a24614470d867e5e2a347c0590d1d064e386819297b709245ed582f8bc615f29dac57327694ece10693b2ad7b1db4b5e53b1804a4ec21abc57106ad57fe30e95feae87190cba1569b8b7a5a6a703c2a31c0d1f4e1ea87d2a71b1b349c6582d955a2004549582b838606f469b431783220c5a410c821148960a64f7982786fe2812c12ca27071227dac0bc66d0ce65b8ac09d15506e957a65728b3f2bd2266223fc47f09025f762d697ad802a09825abca27071e296a5a0d7ad13d92c663b88b5691bf42f4764804721ae42d47649011217a16fc22888de960f2c645834b0f961e0e0c5a05501948a54045104317862e0f1abe5c12504110c4e18983c29043208452557c18d125a22b02c9ef07c6292aaf2d6052bca0fa41e78a1cac0b256cb02894cae6b0c441e050979c2a3ed480d832f212d5c864fb8a5d07de255218bc27d062e0f12b05d72115b54916b059244a1d743ac76d56d5a2ae140ab37d2b12f8158ce047828eabd304d474450eba1f64074b6e90eaab23048c64a52e38aa6) (q (ReplayFast.packedGroup 6 0x436a5d9c025005e3a125a9d77d1657188c313891294bf3694a3c4a0fafa65f9c7a74a0dafae405a15bc2b72d922ecc80b49f1aa562d1a07ec121064103d607a80fd0bf12566178895905cd279e66e93dd0acd256607b82d0856f5b2459582b691c3040417848df82020be20fec1fd138d22ce16d952483fb07f452f48a1a91a2902332cdd10af908f62e88e48840f0e3450741fd83fa1134368823d205a498c9ca8207310643547649011291e5b743f090bd0f2a5cb4827914f0b465b3c4ac89c2840f081c4f74641a1aa3b24808859926b647f2103c1fd047a081cb3f86c3304e59fc35e865d272a113486a8ec9202216ec32082e705621fac82782bd2e25190680886410f261aaa103c23d272a498c81681fd0cca27dc4fc82071b9e22844fe94cd128e051c09b8d5b1f6a0a84a9448a18c662d441f88a69128d081e9ca86d1089a43547649011040e22842e7904f217a237c8a74665847a4e54931902d0cca22ccb678d9f282922ce33288b3304a0e245148a2d0c660fb45a848b38cca08f42d19395196519969ca90110c12190417890a7053e0f7c1f583d3066e3d244a68a131f4a03f40e28dc88c8353340a391bc8c13441c86b460785060b9a11ec1fd0bd2181c3048601141a01cc5a98d5113ee27e410c86dd047a2f142a4c6412aa908f62f486070c1227e4039860113fa18cca7989f1047a27acac4854912265abc4fa423d8c1227e44fe86332a52180411e8665116508f6039814d13ce1fc4850835320ce5a3c8c4863f057a0b0c00a82d911c208f26e7d42f13d65b3c98689fc9aa32d4c6a88389144135465a9814d1aa2367ea6681471ab60cc419a8fb49aa307f45068b5300e6181c3048601029a32cc26086658c0e182433248b380e622ca659d875207e54a419387f121412d4e506814d2371294e0438a378582574a506c1fd0c02182430385e9137a273c4e88219141a544cc4084050d86294c4de89d5146e32cc9154a378c02181c37d97bd2d5e27044e683d72b3d28364e7821903fa18244e889bd0c02181c2f480730dba28344e18a3714a753345e2907f128a426c4e44a3793aa56645348944941b01cc4e8895922d62f124acc9cf137a55bc4ea48dfa72a168c36182e72cfe0af41788101047923767fc829b203522ce3008607098119963a9922b0d1249ac5d682ea87234c8400b83908b0349ac17344c18dce1b74bb341fd83fa35440fe89bd0982544cc4085a3029a22cc6cf44c1938a3b243c98e5f00ce090416e8ec9138a62243c9860f0bb2237a0fec1fd16a6151426089fb13ee27b410c8581274e16144ac888d05ba1ee447882db00ce45444eb44c183fa4e545a984c114a616060398793312e184ca5592db0c2219d4c3144c1b0be28ec51b879320221dc410c84c114664f5c7fb41fd83fa60545a98545272a19948169263141a27dc10c858105ba1e0c4788c3900ce50bc2c182db111a275c419c7b922a116062a289f90b02223444988af106623744788067310a3a7a46ec8dd13fa5b3c5d6942e941b60540fe8665272a498c8168a0d05ba1e0c61c94152f565334694c0bf1e3528361c4837f311e498c8168d290b4628345d688f30eea4cf404b8f1a9a5308641c494152d9e624a332c1fd16a615142f485c30cca27dcc4a807311e20b74ad989f912264bbc39695b88ccb07f4694981483fb60545a0866503fa168a332d88713d907f6c0a8b41080a2d4c2e189ed146e0dfc10c8a0303fa17f4996872d0cc907f620281fc96a7373c5a98d51aa2256147644b539b9e297e1c2981494a7256416e93952f8635424acc95913f627dcb2a89f90ee20864a8a953311161d04a9f495992b24e9c202838d14be283c52d86cd2a864c1c9a391c50432543ca5d95511112223444d88af2e7261548ce4959a74e0e3452f8a5b14a608643ba81572aa22224446889b115e5ce48ce8781299a256409a92d716a65f0a7fbd1c51fee56b450144c1843228ec3b889ed0f261304a468a1f2a5a3fdca6686a4a13b46b48a784ff0a02178c31f4dcf9b9e62644e248a180465cb402285d1113a22848ad87a904a2103c0344dcf9b9e625cc4c8dcf313a0b7484e589d8b86373c30785d931373b2485e8451216962666e79814b12f3b24c44d0d508aa42d2c0ad39523715d9e5e28c532efd4e86202840b05cd105e41984169b9f01cc4598dcf168223e44e289ed146e08741bf8a030b46170c0fe85fd265a0edc332ca3d27421992996c5c31226605491546658df65abcbb3932c83fb170c2f489ed2b6607f43078a391226176c37d880d0cca4a343858a3c9b9f22cc9ca8dcf137a27dc47880671d3e625493198850f061cc4c44588580ce6212c4ac067137a4e5474f8677310b27e43ba8efd05464cf26e7c8b3272a34a481692631b9e620ab9cc3ed2e72346a6e7d263205a558c1c4837f311e373cbd5941531261e0c61c57ab8f0e168c37c97ab0d82019cc4283351d3d624e51683ed3125367e72f8d509a5322cc6944d519d3e0cc476c4d298dba01cc9ca8d9f0bfa34a42e180731aa21aaa6cfc5c300e656cc0fe860f12261aac2ed870b251a367c40680672f55237616e89f911ba105c4eb82d913d5373e1bf96cf282a53346e78948b11f623c5135893945228b4aa886331112587c44d97398e7a5ce2459d893312919961f686332e7222cc3325895975a) (ReplayFast.packedGroup 6 0x4a2ca2683c2a04f409c33b94050ebe0b5ca77952505c2528c9935027a80a1d7c16b95250cee197414895f521aa3b2486b90b5217a009488790272022507411a5027854e0ab481354f3802a3772a77c783205a498c61c980ca947501433b875f08d6526e16b9524a8c74aa489c5235864251e491a5405a80a518c3c18677205a498c61c875f05c24182a3ac58322b25052a31d4050ebe50be1709114a82b5704a0180cb13c550163af86770cba41da9ebca45144232444a850778522435483b8ec921ae413c85a85d1055a443c22a85f52022528c4515347816e02bc99a532f948a28844a89701148528d64069206834b28d44a78a1f034a28f2986c5bf293608e2977c68b09954b6e62996b884ff09fc05d519fa33e4382103c20730d54a1609f88e284ff022413f862aa45f291451088fb13c2019ca025207a82a50ba8faca5b144e0e2c4fb503fa8ea08d2813d0b51d92435c7a495ff20dd373e85a96212021259e851962120111d7e3af89c68fa7242c5548967155629d4543820f0fa52ff6080919c8ebf40fc005878517fa1be436086bf0a4e48bc3af8d9f28d64e54bf78343249a003c34e82e70892234c8fa8b1d2582429a3afc75f1b9e40fc005878517fa1be436086bf0a4e48bc926902705e2481c8fa475f9b9e40fc005878517fa1be436086bf0a4e48bc25184430ebe409e92692c1056d373e0058dcf020258da6e7d03f00161e145fe86f90d821afc293922f05ba128c05f924d088633dc6e795e71d620a848134dcfa582287c51e83e7214d2ff696d922f001640fc3c292ef029a5edc8b98bfd0b8a1a7400892850cee0bc4c1f860f0452577cb4285db1b9e0a3496997f6a5df4b6c33b989105e14b6e926800aa45f002c9268be28ebf3ac43af88bca4132f6c1725015a02a3d328faceb1261a22f28cec1c5017d40fe005924d222a40fa2f0ce9d0bc140fe8ce91f50016493417382b1141e0af481f519d820246728fad19d00160b742558612a3b3048418e519d80164934178865d0cee467488a91d8a33b002c8ce924d05e21e24a03855f0cee0b9c3278225094612a49d083b1037a32548fa88b9209646b4b82911aa3eb4674005924d05e21e249d082e70c9e33dc3c997f8a3b3002c92682e7141e0af483b519d80164934178919d095202fc005924d1e364e5488a800b249a0b9c50782bd25b5473eaf38a2ea33b002c926979aa2a33e44785829d1f7141e675882a121b9419e12a82e6850b0a141684f5b8cb2452407096529e5f273c4a289d5265e2702005c00b138d353680890532169190629b82088c13037c99041fd986a16ca005c1fd001646f47ad82988017002c32081fd1a9a1a743048f5b1e5e419a6a6cd4d1eb6454478d4f5b8c82002c470d82b11c1353686b91f5241a473c80845e1aa86110c72185e106ed3436a668168801707f40059209245e03946868d4d20ce3434005922f01ca3534797d10f1e5e41e48ec8f5b08aa46726a6cec921aa435c85a904f008a443c6a6522f83fa3434005864105d60ac4904903f245e419eb729066a45f48bc83c91d908aa3d6a833d1311dfa444483385b9233948be88790791e5e47644c887ef107e48c47adcf5b054a43828ecce7b054a3b628ced2e9246141e67b482a521ed40fe76490d5216a1e84827400b9b3e3c6c686810103fa48bc32082eb05620bc40fe832320f244c477e9067207e47f40058990a0f302fca6691069a1b3434bdb907922a32ff4a948ae9054a53f283ccf4923b2435a686cf1b02021904178874d017e5334b5c4a3b8cb2343246cca4b148a236450b4641947619dc64586c30d821afc0fe869f24c6603c3c186d100e60c8c83c984f233a453c12f800f22360b6c12192c10c8141e651d867719161b0c36086bf03fa1a7c977865d1e36090c00790790892446c83b829925820b6c8a852ef8cee28ec6cf81fd19161b0c36086bf0da20c8c9a3864105ba4f5c88d8449002a4bba9ebd2c12d0202fa320c65d312e19029a3c2dd2f2e41e27b5c6c1089128ee0fe8f6b147648268de829894773dac33b8a3b03fa482414c92db8cba41dc96d932dab925b94986c2a52bcd4b6e82582db28c624bc50150779d92435485a845520ed48267b582990cee28ec2268f6b0cba07f483b911505b6518c49790cd949242361c38a04a0ef413c86a8f49219a42d27b5ca3b24121e4c96d91149e770b7405f42999e763dac846829921f13dae152829d20ed3cee79d8f6b05363d4a51dca3b03fa48be8de88dd91ba590c150829720ed237646e903e947728ec78d4d0d81c20b4251dd2db05ce193c68681fd0cee28ec82588b92236550c91782d1010e4bbc2d68cbf18454bbe16e97a9089128eec4b97c4920324041c788f69407280c1c38a3aa5b70b743c5922b981a02fa686c67703fa0c8c6868f1b0cf219c423582dd017e303417388b92a8648bc1688cbf245548beaa181ff245e1b2c1bb522b85ba308ca7785ad001e41e2686c44d0cba3b24808904f0cee43542dd91fd0ba234328a8d4630cf219c42e3834322a2233a8dec2bd14de0b9c49782892fba0a1a8ced66108d545ae16882e6a2a3518ca8482e6a1430a8c74b507988d6127c2254c6998d20d3a537c2bd14dd1b3e2be8d0f0d9d3fdeb2e83729b9f25643c38bad243241e41754d9f8b8e48226a8c29b05423fc2659c5b90b7a)))) (q (q (ReplayFast.packedGroup 6 0x14dc2834ff99ff21a4aac2c1cf24ea474a9bec463036d40d622a96209ff3337489d4adf88064df24bccaf912f20f7456f480fa06e3fe481a880f200954ae232952b049d559e3f2882507f155067bc96211f5954fe3a887590eba33e2a96d7e3063954ae16f8074aa5328ec8a79148a32f465ca3c54ed81260eec1475303944229144f08a3f17564c0c6c854658e265192312c6252439525e0df9364a82b070c0de8cb6a3a3474431c523f84be2f6c385824904d6097c12e975d17b6005400b923ea80b0c941988cb093d727a44a383cf13d54fa699397e0985f189c1dd8c2f19014f5eb57854289cf29f45548a8709ce2aaa9e1d77308854d6e9f48a44a68f1c242b352d98ab22552917ca21148a292c94e8950a2d7292c2ac8950a1430b9c33882d0a04f11e4b2e48e991d20732804c4790acd12f60fa8209097a036c00d4d8994ea2ac44858aa92dfe2a4a4d3c08b1b11217608e8c72834b1b04aa0400b8016069416b9027134e142c80484a305ba21720d2c00b0cee06948b5844d2142128c9179061138e1784be6504d8d122032804c50f145d2d0622184450fb716b43ed49a7a14248bc88a41a58016409c25181a5089a025c16e89a70a1641324d3c9a705c2069422690092141269e4d382dd034a11340058097204e142c251904c934f002c16e80bf214244543c48c0c834b002c25484a3012e428433b87890ce2269c1708b412582412c34e869f0d864d1c2f08c39034a5cacb5749a785ba02fc33893a1181a0b9c5a092c120962034b8186c30bc21a7c346830b03fe5cac2d989870e6525964d38964a143002c16e92d921420b5c813850b22d6128c42eca4111f628fc42e89e0a1434b6433b800b05ba45ac226953520ee625c251850b088a003c00a80bd1cea1134bea90a085fb28845178a490a120bf45205077a0ee5c24b8550a191f6271c03390a0a5b3002c25182dd22d648bc47d8a491442501451f522fa49a002a8b5ca2f0952002a826ca2f148223ec0758a3ea0135f248134f6b91f6019c51749cd89da329a474d141168523664df89d5138227349e189ca8e1f282c1bf89f6847b3ac475782971d35002e7b5870f047a1b0c406878311b25c0c0ad94bb1d6e1a243388c390776002cb4482ae80171c3c11e880d0cee1e0c36188d92e06056ca5d800b03de48647b5867124020b5c1488eb70df21b4416e8097268e0ab44ce856d148a5e642c1888d0f7223a49178b4091d30b7424f8459282a23a48754f6b8e1e08f43c1880d11b25c0c0ad94bb03de48640ff878305ce19c416883bb18711fae35f8f6a847b2364c14800b91b219dc387800b0d862034b81815b29763adc34496890da21974361880d0f065c0c0ad94bb1d6e07bc90c823d05224c9c3f54eb7a2de304a4fec493041125fe65a832b1a891fae851904d1d7e42ac80485d1291e4d6ca4b423d85ce25fc15890a31d7e42ac22a87ea80171c3c3688677047a002c46c902713fa45bc9ca924305c20ab466d872d039e4f5a11ec23d000927f600588d90cee1c3c32e916b0f06197416d82e1181a49649c98a0f128a3adc4ea83ef13f9002e46c800b30f145be324864b24d145ae9938eb692ff45bc4de92d91385002e3878783080a0b6c170800b181a25fc36f86950d364ac466d8c132b8628344df89cf2ace25124bfc70f0f063034170865d0cee3adc4fe89c707da292a46cc8d90e1e1b4433b8323101a1e0c3618343068a1a74b8181ef24320c2cc0781f703fe45acaf294ed0df2550c289844d12fd45ae90c81c7268e261c8b5423d84d62f4411e8d96aa2b10d421d8512aa1f2784bec882095772a744008aba91b32364a84d06130f153be48188f707a223d2a76d0ab2146413475f900917661154b0e5445ad82159275bd0ab21463afc22a94449b6b254404e88fa91b31c3cb4082e10d3a36d475b88d91e5d3ade170800b0e1e144c36f869f0cee0b74c078783119e5fcc21d84b29d2b3a5475b4db58e1e002c36f869f0cee0b74c0787832d021a7422c849f2e56233c6da8f2e93431e0c4d08c72a9ab5a4447b499f8c4248420b0c161133d528eaa18512a69f1874986518d81065a52793c1c52655267e06f960092374634a6448e9923658544744987a8d23c9c6114983930e260c1c3899e921b241c400890ca0ef42e4b868ec08e1f1c3c9a782e120ee22e4aa18519204d41de33b934f0e1e197428d9076a80b1dcc0339744a69f1c3c28d800aa3a347442115339a69e5baa993d60514411c3e38782e129c102560ff809493fb26f499389fc8fd742ac85185b90fd548ae52e8801145945bea028a2d07be27f26daca3f11f629144a8916f14951eae9ee8cdd0c091c3e99c922b0e1e60e414c94a3141d1c3e33c9219181a07bc4e382f9141e43341c28371125e1c3c3d58db492631dc4a6a492392460f9c4985339893e19e4a708c0d138e0b6c13382dd147e278447d8a4526722542a51c8b92a861452498c931079a24aaa26c2b529d951168558ebf214641340129092a45719e491547eba1563afc3f5904ca80b0fb41f389eaa457409c28a82dd2a86501491588b898ab108ca228c54a80b5014c3c541d941a60b2a02c2dd24554c2651083cb142d36d68a88db522a205ac984497f92fe0c0474c816b1ef14c9e1f889469aa300940188e96941b28346a897f0a5170fb41ef8b4aa21f) (q (ReplayFast.packedGroup 6 0x5c069cd86aaadc75dfc3968912accf0abc81ec2672c69262e4c5903ca247343c22449978a8a3f3a4c5c20322450f3e1e7899707c2262ab1aca2113c228fcb1a8a44a55b4ab451555f3abe628bab19c34f13d514e61a989fe8123024429c96e2abe729245238a41222628fa8c8d19113c1491e04796e30c4e491aaf0d70115d9543e0fd86a712ee1cc42d4870b2c654d2603e93c8a35346a49a454c1ac660aba36bc5ef0dad0cee19d91c4a74b2efc13043bf877e5b8a8ecc72f0e5a5b8a1dfc3bf130d437e26d90de92975f5c4a598291289464651f8a0519be290285bd0b7219e3e9a899c2a51d3114e629c8484a24f3a4c08884551fe52efe2d38bbea24b1c2429d509f8ada5032697c2c52ccd0ee604783b91a5e61a2845d53f0a0d4216090908a932f57cc4cb4313a3220c4a4bac74f2749257614982a12109213e427897512b9422e8ec95391e713e0ea8789c69e433a4c08884511e413d767cd8f831eb92a1629883ac92c72a141ea896294ef2b9c53b83e512f5410665682d11476578229ac1270a6926264c497c88a6b024429a94c0875f422c87a909f225e40ec893861d075d3db67b690412266080c89246d98bde1b62189c3130b6546a640091a89e4b0a947924ca9841204846544e37878a38dcbcc492d842e085449652ddae524b722bdc3d307da2872269c57b2ad6134aa16d20106c65b0283ac29720e92b7e10a8ade9ec350b47b05475843a51d2362d3070d895f6605f81c326c95e3620297d892eb61344ba4f39af1a3ce2a4bc0bf0072525a539ca7329ba29da498caad154e242c4988ab092970fac1e9894aa167135c85952e38fd2537a5c8c56f0ae615d45c852d9a5c64b6452e58538aae24fa7cbcf7d2c060cac7cb58458d865fc2c1cc6972ef92cbe38086ff165d2e6612d93fa82574e1409542e997320ba2c17c25f0bbe4954c175801851e58cc0459800b06315f42f396aeb03f2b94a818af69e7f2bdc2a98af89e4f3cfc793579d8eea5e724dcc76f0ed226e2b75d07f096d57e62dd95f90bed50168099621216d15de0fd8576875f0a4c1d74eeb8e8a3baa3d5d1930f5525fea02897e9953023c6544d0388ba340a593c3953089080e1518202951f2c9c54742c980a60b2232ac6552dd553b631494eca6fb19dc9be41a58f0a0692142c405303d036606c8284aeeb02d4c2942cd8c460b32946c6892519460e3219182aa3b0e1ca8e54fb816a53eabafc7492ebd42262e19088a64b083c9924d4b8b86352a2bbc1ed0aed5af60449774a76b10049da43af86560eba4d8c2172d790ba617489b0ae7b28dc6174d599ab216ac940430f861e59741bb926b2e7929b6c4694bf14d92b5ebfb81ad03563c22138c07b28ba2b5c1385589880a10741699588b0530f544e05827a70a07324c4c3eb12c20f4c4c4517b802245ea593c3df07a60fb45935815863a61cc18d5803839606240c784d2afef3e7485481a91e851ab608e86acaca7471428a46ad8d5a594c18c57f1812a0dd2bf3ca5b2fc70e1c50544fd89fa0822beec3b1017e4dec1904c2f985e15f2becc40b05d94c2e985839eafaf251c4de89e987b227a2be9c45922915f3618e831b024a49dabe4c96115b6600c53957c3813a29d2166c2cd25995ede01c83b102912d0e8a0914516860732471c24904d6238abd5d70b096d54fe3a4953eaf535334177579b88b6126a32cc659096d0c5e18e831706355c4e235849d0895582e0908318995f453c8a4960a89d31acc0ab8caf09d1153e2a78b809ab335640c7971285930b2412e567bacf64382bccd8310b655cfeb9f839e8f1f16443c7553d802654f2320c4ef09da1902bc6c40706315e26028845d1c713bd611281c69dd74aa4b514ee19dd63bd42278ee0a813393ca04576faf120c6abb3c00f252d5d1e0a091572d913c4e975970c973f1cf471e4b359e2606a40d68fb6936726cc2aa8559173d263659a898cae8b328c67c57399346153c5ae5285867a5b0289cc1cd24ea58ca407c80f20353a0e012802f1d052b8e05780b700352b76124826b250903d689c80f528c525deb2b86a8879f2b7457183cf12ed5cb61e5894aae274a046ac85af0a8116862d09642986330c425b570d83f207c40e35245892e11aa721cd9b0292455408e83789893102422194091892390c22285af00aa0ef24d7c36106c60ef4b718208932b109467e4303935e0c0c4ca9244ac17549412e85df00a6126a4d7c9952c160c0a4c6c9af07ae263259ac3ef07aa2cd2b85c0db2edd262e1e5898aae130b7c1d2570582423202b80cb3f07c2268a840d837101e414c84056ffae7e0e82b75c43b2fe5278e322864313c527f666189fc8327064c18c56e58a160e92b64c1c103760822b4ace4f1ff246b26cdc0111b355a4625582eeacc35cfc1d156538d224f721dec209077a61a2b21d15506f151ce3849472a7df4a8c9f78f0d08aa3f84b1bc1a71ed94e0e3b6938299471d4c651561daf1a0982b0ac51702c3058425a4fcd835606b47e653ef9db6438c22a90fa94c34fbc530475bacba1d6ab02d01d20a6438a8d7d1af1cb12bd657a854715ed580616882eeab331d24acc55ff85aa12eaaefca23043252faae1c18f0a7926d6ba383a2936326d42a689b0ab7354a425b55b3ad4a0972acfc44d097556663a8875919f15626a92825f2eba177c2f181f703f2) (ReplayFast.packedGroup 6 0x30fe71882ea955730fc1d04a8782aa2b7a4aecffd22560a4c84848e992ba522a42ec0b10ac604040e746d78d42145c22080c2823300cc07d8c4281a349ac17640c1953a0822058c0b119ee164c3bf8563242625d43989379133e1c1c8a181cc816302c436b80af0072046406880c1299a47243bf85632b5e25d439893792866314c38591d33026199236bc11901a202c406094cd239233dc2c9877f0ac64f548a281cd03f60624a1995af26f231cc1ba86659172429498489ee82e7145ca9f85071c72199208cc0b10ac633dc2c98119039a062c0a09827228a4f54068877f0e621a841a6870701860abc14782d704b2535c4748459088210fcaf94119816233dc2c9856328f6050406880c10efe02d40dc80af15ba006cad789750e624de43508bf903ea030c00585e72ea25852068c69d0ac61dfc05887310e0e33dc36f89750b2637246b58d9b0a1e142c06094cd01a235ac9218119016a00e40dc9813195e5b44bae4119a28a0abc0e982bd300103461b98a0513de285c6a18a20818333dc1a586f119ee164c2b180c1039a00e44ba9379177e05248c281190bf20e841bc82c305c9030667b877f0ac607dc0fd818b03720634ad7937910ba4e5c6298d2d055e0e8414782bd06f102c605880c101a205cc0808563314e0e920b9ccf70de20302068c0d103ee02c467b85930ac65edc0e640d199ee03040588d9b01a21bc49cb828d177e4724a1994812f6e4fb41bd812d150e145c67b856326f20be42838a9f12162ac45c6817309461f1455788c90dad2a1e67b8509093a5edc068837b025a164c2b181cd05f205e45438aab12162a9c55483ff0ae2085406695a481a3101ca4b93d48183533405893ed19ee164c2b180d11b3637246b586df0d362e6c4ba80c1228a0be40e98a7515262a1c6a18a7c8183030469397b7182b046495b4b9b851a0a1c2d6862308162f12068d4cd01624fb467b91c90efe158c398963b12ea50cc385870710ba03448e28d9b152a0a348528a0d182903466cd8517051a12acbdb82f91b1102c667b80b106965334068869d1736145a068ccf709561a7428b40b199ee47242c9856328f650cc0a0978d01a262a467b85930ac64de44ba850701624512c54ccf70b26158ca3d80d10efe13cc39889750d420824061844127095e362b198a92c7633dc28481410b2651ec25a970b093613cc21e98272f1a525ac54ccf70a124724a1984a3069662aca6698a8b15717843f658a9869633dc285850927da22e433b82e729ae002c15e914f141a41dc54f568380fa4eba676c02919da621a9e9d3d323754ffea2e93d3a6ee2b629e6d229075a07225f9c6cd07451d8e2028bf30ec54d0e1b69704a623050401f52cd83f2063496649af935e54b297fc45d097530fe6038c3e90f70924135983c90eb36843af420189fe08042be852b2b211486360872d0af912ce16e8074896312cc25841158ed604549a143b3911a078c97f41878ee24d0408ac1e3279901fe1c7876f0d66191406582150806055c2b9962f27a620b441888290f8221d40f5889502ea4ffc03f8521022a0ecc0308065030d21ce10a80670ee60e3cb4193108f6b03348ed88710f69077e35986ff097e4ffc439887510f6225c0ef8522957b1dc43b58abcb14f2fcc1138405314e619abcec2dd2f39629e8a08146aee35dc428a58a5895628bac50c34b3141487e16e97eb14b329643ba921e94b329643b78a5ab14310145f982273141628e0e280f4b143052407b85f8af3b5e744e5589d99ee051aa7ac9c513a60b74a7a89d097e70b7c20e803905b200f40088227313a03dcc5082f903ee0a1cae991c117e60cf41b0952cb143089c07b989d05be00e416c803d00220be41438c070696051abcec9d12f3a273ac4fc2f9138d627616f89c6b1330e5c127589786e61a242d9589594420e244f758938c3a09ca51aca35274d4ebe01593af26a93c0e7838f15052e3c0abfad4db2fe9504610c82171689360e6128cb51b3a50441018d82a2970a443af50d3a296434ac48c0750ebd623e0918cd6b113157ca035887805208d2c42c71f0c792c0e2c58b0309670b742594d4b8dda118c6a547558cee1d526d2cda5232d620e15e91bd272562062798164b0eb012c071587386ce097aba9c7712ea561ae11293e4b0c7453c65789cd0a0d608e6dd9452a20f441c4e355a38a36568c28a57eb937e274cba989ceaf935fac87f57b3a0b21e848735781a352262aa7bc39329c15026a048517208d5026a929408a98b5cf48e053f18b52120a9a5c28b050e189ca7b4f698c4e0a2a7b3c57d06ce4d2a66fd14524ea202a579c221039a04fc0a0979895e35ecc1bc4ad395a64fc47b34ad39f6a3d4c0d490f495832b4c5788af319be2b02263c4c70ad51d063a094c4971b111c284844a82cb01640b2498ba262262c7b44b89a40a202c9028c0695370d8454d4ab99c9e058c54dc3b90411262655c8a9a92c72e343198b8892c325844c489632f9130fec348378953b13bc61f498db0462a724bcc98d12f1540e54995031559147e28f978084a7174412942478026091a813d0272f65617e37698558e9a4e42c26caf71e7e4aec5725829af8e5e7c5af57d7a99a0b9aa22d3d928895e6606896c8a35346a4be254c185aa530206cd72b01b25e4a966d7bf05a146d696691b51015551e2df9547294d))) (q (ReplayFast.packedGroup 6 0xbbc15f82772b2e1834126985511d2050409f91452ec5235633b94a911a92a1e0b982af04ce19dc0fe860d0bb2565c12680b104420b7c16a91391a82035c88a909483fb1dec4ba8173055e2aa454380e505aa1a7434a94811b362cdc555840704fa1c2c0fe4aab8dde35ac1478a351656351465a8d710656360a554c6ef29992a1e33b817329520abc177827905825a145e286010cee25de05884ba92eb05cc4ba8977055e2a1ca73977516565302543c9750dde05cc157897512ee19dc05894cd05de09e416093df0c0212ea4bad2052e1a611c0b986770162183495295970bb20abc9f18ba5007e126c02e938529ce12da0b9c67702e64bdc34e93e282e719dc0b98a8712e905ce9219297001e004c0b94a878bb245c20b9c977308e4a1c0b9497783f660d20b9c67730aa1bbca6686950dba073c396872f30be48142be8c3524d649a499086232e0660540b94975a48608ec33b89750d3a4a924bac1cf240a5c3433b805d022607cc4aec72f0e5a1a7461a860c924b0ea429c48e98e5e1cb462981fc91ab61541a581cf0e5e1cb490b470588125144c06800a8daf00b44ae456383f20624bb140eb8ce203aa172c2dd038606f41728d370015096603a800a81d719dc17080b105ae03ac2d385a924d2096438593a70cca134c005952517ea097a12cc0eb0b4e16a4934877d05c202c439882590afa158c3668665a74e14543c9456385c21df407585a70b5249a416b980d152a002c269d4d70f2509662a28409152a3f3a075c77d05c202c40758259272e1aa4b8e8c530d122a546b8897f30b509669c480eb8efa0b5c90982e105ba1a54075872d2d9e603400582650afa096435f831684cb535cc32425999b615f436084cb2e5205ce51a826c81d70b5c4ba9379119a304c07581cf055e366c14740eb8efa4de437c8975178a2334398869505ae484c17080b1242202dc05780eb08b2127cb958249260503ae60980b1096203ac6e88caf0936604c0fc81f123a6072a075c2dd001638cc2f340b18e32158c67b877f0b2602c412c84a3095223a40b9850b0de21a7436f8695299a45bc07582912426073c05b80af05ae0ab49e684cb039637dcc099207214a134c5bc8f9681d705cc34d869d0482096425180b10ac633dc0b9850b05ba23a437686df095259b446681cf012e5e5c611844500de03aa12dce9d001505ce12d8259095233dc0b988e909460b7405885930ac6535c13297d707420e8c1a484052db6073c847880b02f2025c5358f6b1d29099612c84a919ee145c47484a304ca5d848e298ab11aa1a4a132c259095233dc28b85630b2602c416e825b124a05cc132833f2dae4a1cc0442658162158c13281ce89a72b04576426584b20b7412d9797095201bc67b85170ac6164c058892502e6128c5df9397088e48748e492870fda0e84132800a81d703ac11e8a2e84b7158c67b877f0b2602c412c82dd094605cc90995af039607e44ba825b18a6134a12dccf704b212a428b877f19ee164c12c88e92b5e02c42b1908f12ea1cc49bc81cb03f2073c05b938504b612a40b982e10a0e602436b83a10cc9096e62998692e0a1a8419f80c304b60dda269c64109a505ce12c82d704b2193c25482dd081602c467b85930efe158c49287050d425b5c0e7908f03961cc49bc92872f2e07e41df870702e60b424aec5bf207d03ae54f8aa7121603ac554470584b20b74254895d00e2496467b864f09465b7c05885930efe158c33b81cb26f207e41df82d11d3a4e9c4bb8a0d2dca1c124bbc9bd095a2a7a382c705047a36224aec0b10ac6073a492c013002e0ec4bbc48e98efe158c9b742598162158c12c81ce8e0b2cfc4998b5b2d162d8a21fcbbf0b8e4eea17ed0412291096612c849d016233dc2c9877f0ac61c1417e92132b5e02dc0e587312d7a07e49c28707093610fc21e92690a2d21761598f5c8e0b158c4ba42fd8ac658ec12c80b12dae1dfcb5e8cf70b26072c0fc849b094a423c9b2803b0e621c149bc83bf031a0ec424e84d105fa28ec8208dd10a161a842e18df71efa0acc7cd895d14e90bf612c84a505d5096667b885d0a1209643bf856328e61cc212cc85d19ee143c3bf856304b20bf428fc731177e171c06142fd90ba33dc12c850f089a0e1417e885d19ee164c3bf856304b237240589153279a25dc28785090956113416981cf26f258ec4c3851f124a23a452495bd148d147e2b1963b0efe33dc2c98dc901624de40e789872ea240ac226871914ea04ec28f425992ee217467b84590efe5d4422680b10b26158c19186a1276e073c0e5873126f258ec06185e704b24e1405b803b130e271c474cf7d060223a24bbc85d2ea212ac3bf8cf712ee158c34c80b10a12164cc0193792c761134b6b93cd150e40ac0e5924706461c640ce82ef081a0bac7be82910a3e00b482982392ace522a543c563016232ac0e7497790ba33dc28785090efe113405885930ac61c64543824904d62aac14892132b5e4f3497781cb2a1e25dc2da85c72af2147e7be96211f863f1c7de8fbf0a3e3e4a5bcd121219e00b419b90b1178e42ea555c85d09560baa543c56326f2217425597a910ba33dc2c985630a1e02c4b4884052496423c0e5870503f22aaa492c917126e249449c84bf02760f4c7d94a7d8ae615c45bc4a6b92162a9c53e8a6b0aea2a1a42ec85d0969) (q (ReplayFast.packedGroup 6 0x4514921986b2f1e0dc483082b7305941c69b08ae1051930fe65a8c0d2df21d2c61f4cb5a1420bc2575d141146e49cc146849b0c4e2b841789061056e200c549890b154e45b45594ae18b6216a4a668a690d450996132810529525ca2132d24305ba01d491d972908161d7420393a1014a0abc14785a90b621a8cb3f86ed04c92b6e2de9884951f54f4037851b2b16013402582251b1929e6aca85c30d0e4ac2538cc232f7e071a1e6ca8f14e22bac53c83cd15c129c638c8a7107b60f9c56d46ad831a1ab41e046038c06498a32dc2c10cb532161358cb517a2526464244fd89fa15f2514c2dd145126bec50909713791a3634689ae9e633cc415182a11e5541660cb84d09e63416414f8f30a0d70a7c1959052a07f00a414a8ba6a02f18748f494b6878f08241e393430af9079e322863303cd403e350965c945328a4aef8a26a01b19dc805c5c51c2d3fc6a8289a69f7f1d443a48bdb30e527e647889f713f234744eb4f398e920d8c79c4fbd8e0e4dca71fd263205a613a053d1e70fce1ec43ef91870052186c03e84752632029c28e8e3e9f670af415497769f2f5e5ca0a80be9f27566427f4f4f8c264ad40054f4d88b23a727a3c04f23993d1622c8dd69e672b74ac54e75872a074a718c4230eca20ea701c10902953726bb3932099ef118c3af4c098b8a622a555c105234525de257800a907b0ac470147f78a522e923d7c5c50bb2117c6044577a26a012c0078577037e2f823b2c07b0fee1ebc4538929014e0f7456c473599f2448a30cc5c30dda23a4b5c442db0ae006464a40eb8afa336c9cb81d0814b33dc21690bb014a1d9407587e905220ab4ae5901681d72104a3882ad202d029667b842d21763d3c015817321b62aac148819d014a03ac42087b30fd246ec9aa907300fa0a9c86590171a82523c0e794e31d9d03ae67b8173085a42ec6598d9d21b61cd455580b128ae108c767844d089e50948608a890a3603ac25c97892a2a60f2052d0bb005632cc07280a50f6621040829535084510b667b8aab02e60a4438c819d085a42e42db86191e8a3724153900b107a039488e483d885a33dc30c819d0e322aac0b990b90b6e372415380eb107a11344bb4dc99e8a0a44157906b284a37249ff483d955633dc39a842d0c3220f4a668df781625f1241ecf4502e642e42db82910e32067441e863d15b218ec2cf861b20d619848588d41054e119422c81cf20163b04857812d223a523c07496dd008e1f7c421948d085d20f67a28291033a22ac45687b10fd220f4157906b284a51746e4c01f1d8120f614882a7310e402a30cc17319ee10b485c87350e321d9430c85b705220ab41548465201641ac7608ad923de523a216ccf70e6a10b43b28619055a1c641489621055211947f897251d2d186605a8cf7155653340588b3f16be24cc907861916c11d9605a8aab0162113425d8619855a03aa216ccf702e632cc39a829101621c640ce8df71e9a00ac6e490c927fe41c46a0963b039e43647188837108220f441d88430f66220445380a7014a18f4003859f0c3239d45d2817321b21c640ce851d22a6484cb61855b28561d949de842d217d39d639a80b1089a146c3bd9213174938c60158d970846135422690d10a3650cc3848cda9bef33dc0b98cb315560a4438c8df7055e50947188e6f1cea5c947994e3185221c640ce802b1c6218f48ea88ab08aa1ec48dd8eaa9c630a440ce86170f3a18747558455275e01e49219847090937de67b817319661cd41488719033a3d1c31e88ab107e515c6fb8dc929ae39ba6fbcf471c6233dc0e78f93286637dc5d284d521853e4e39a8aab2902366c67b817305221c648a996c326d6075ca15801d20ee47527a3c6190c36167c67b817319661cd455582910e32067471881cf1bee366ca4084d51f262e9428e9153031e484cb61937f26d6075c0e687652856138400e803d20ee082c2118837108220f441d88430f661fa444088a70ab618ecaa8888d0f723e5c7a394471cdd3e5e9d780a5000e031c07893bd0862523c8064f93a39250cc8614e3199ee1cd41488d411f261f9c153900f291e38c27c9ccf70e6a20fca2b8e31a9ae3b126fbc73519ee2aac0b98291039e431c0498ba52902454cb61936b03ae50ac01e907728091cd667b8aab0522435c85a85bd0e6a38c47a48df7039e4dfc8694e31816a33dc85a90d715560a440588719055a0aa4075901120de00c430e959f23a91cd60b98793284e38c40b99427216a435c2de879305223d246fb9379228a1cd42814e31816e02bc9cb86a903a21a1cb6a4df78e3206746e490c51a824f4c8374dc980fa46549bb935497eb550ca928bf49b13366c9504d83a9ae002a6a2c48f08d530c661884ba9a871c1c99b4cf795565334c4a4b79816a505259bd76524092cae08297291583535c0394aab8d3a533405894e09553200410e92ac950f22e43c94665874a19924bac0ef2b8224b20b9c17312ea19dc05a80b7295202c40e2963b150e2aa42e192a530aa0d2ca6684b72e162352554c13f30a925d633b8173016a52a40588975150f1b743bd84bb096e59d483f857c92eb19dc0b980b5016e52a42e180af049a184cacb860d254a23a484784670ac6072c0f8822311ab0aa4b0041fd874a555c1d141738b8619dc0fe93e30cee05cc54394a9055e07f44ba88d5299a) (ReplayFast.packedGroup 6 0x612c939517f88c628ba849c48f243931162de8c449edf11548494f579eae06ac0d38f6e9eaf3d5c0d490fca2e30264030800c94c3298451e5133a26606ac0d48f54a26758dc87d4b0b85de2c2c16851138446071a842c77527a12c2e15382f0842308445855075806e01448ef4ff58a5258642164f35a96a4adcbec4f07820a46dc6814ea3889a01d26c8cfb726fa3ed268dc24f044e01d25c4c105247529b68a8829b054a3c1a1b2c3652eb9274eb868b88911f223c1509074911f45fc7fa485d93a6089c10c82dd148e0b644f084a1147e0b7c4e3885d0202223ca108267272a0be242ec85d13a7089c2558a4490bb21744e9965907265d4c502488f900e223caa849d3844e128416c82df05ba08648838a4713c6587a4e5c26719b9217642e8a488fff0b7c11387ff2cb20e4c42e84ab243d1ffe4e582df044e12ac25082d90ffe08644e749cb85be26be16e91068fff1ffc53689ce8fff0b744e842278ffe089a134cd1b0c661da4973422784d2089c5d648bb9cd244cc751476394ea0fbc559422785be345413486f105b21014113878705ba1d8c07b8397210a040478d82df135d1ffe42e8269a2e228bc626876305b20b7c4f1826913a627244dd876f2c52444c06788b513961ffc46182492a9226fc33e951129e909a616c89e1145e313416c876313c645c452496291162488445d8861116a230c3b780f7044e0b742028a3f2be6552499994211b22281421282690492058c3f68a172b1a3cd28b8c2dd0565313616e8a4690bb0e645d6476385be0b6425289c710ba0b745239521044e1d8c8b8841e8ec70b7c16c84a5138e089c16e8a4513c2291c322821910ba5484aaa841f05660e643b189ee90bb0b7452289e125ea291a3b1c37b05be0b6425289c70202089c16e840505f21d8c3a995bf2ba61944a4e89a7314229145238c4d029e3d8cb87476385be0b64bbb841d01ee040411384050d1a035c42e8763314e366c0dd91c090bb107407b822705ba101424a91710d1a2174378909690bb34d442e517185be3452626c22727ce4b4ca5d41a38c8a0aea085d2af2fc1039e0618730808701ec2de861d0346067c00f91d521a648c49d88769106e039c8c088670c8a19a445d81eb0216010c626516d855202fa8a1c74523b9046e08d958aa28315843495139a5fa46b418e51358b1a1cbc2b650d18ce212ea60ac4651a6d046e08d8c15255114de0fd85369b831d648684b219b822c820dac5bf0369196e311865a8aef0a0c2bb51218b7a479217ec0e105f91d763ae9822a23b0a0ca4b43bd8eae0ef2035c28300d53ce63ac8f3890eb345443a4cef80a633ba86dc0db2ced06460c89734925b086449640b9807202e46c6c1bf0506363213fc27f017d31562db8c54954b4b7c55244c18b8613021c8c391231126662048998a1b3170c94649cd939a5e92869c5bd23a114de0f68536a1a31d74baf43bd8d220ef207ac28301e9432e2769488a19300a498643b387664d02863cdb5138d277e86e89de95af2b5cbfb8f4b034e3e9a861d65905cd4306c4a869d222936ae198830083cf1da40f345af8b5e36aa85fc2a9259d42ee033890c92eb087499d8974971742ec3bb876d171542ee5a38769169542e6a1895c0a163498c816862a81ff50dc29485b11aee134407f8122a15f11642478b028f4b00ec08082ad25e1198602280250b7a515c22a85d1106e424c3d28e4922b6198410a95ad118942861539882a0e711542dc907299ef33dc70b41b580fa529c0da861b054633b42a89546a12b4b8c42c50738f4a001c9d85071806659ca820c2e1049d3bc6b5688589c6f00cc9784d61855a00ec8fb4193a3fe5dbc98281929a87142cb344abf8c9a2afa562d57b158a126c3a896b09a6f01bc4af804b009a519a683c24904d61d14029805728cd32160e7894495d70d2c054814701622cea570c68715392b066568a3b2c9e4102487c923121d0dc60af83709557493428a4a878c3a1c7c8ea4a63ab461fee92284ba8e9f194c6a14705a54a09347fb460394220e1c53142f585ea3aea141d4cb0e0a528430182828e0b4e84a50860304d609243b08205080a002c46a4603a7421c143a78d070c061a7419180e504d6101c20280b52bca03e465c8ef117ae5264b28474f8c0652840728d9727420a4400280f9190a11545e84705a74202d40a3460380e61d5c3a7840b080a025c55594510dda1c1400287fb0c2661542e0844d06460bbc1358409080a0394b2888b917a1134e9688e6085074a44132c035020a01d40368265274201ac141426584ca490c15781bf037209f65608d3684cb00d41548265020a451403a929f2476117413e860309a65e3c1b8460385524d84169828e89a71fc41548265020a53e4a6b8075253e48ec22e827d09a60bbc14786710cf2101c0c683c518a6180c5438e3689a70aa4132810500ea4a7c22e827d05ae09d4082923b051e0b042058265228a4a7c6b5837100ea11748a094d729f22b8424d8ba515d64dfc6b092032a7e22e42694aeb9cb21d443a39263150e60c2570c265228a041494f8d6b06e2535c25b939920c250cc869427d855245148a0826704f218a4311827d15c20bbc24d8d6b09520dc48309094850700d4082806d00a248ec947929f04ca45148a0924300be30fc83882e720e60a0c6b5837115d541ce8a08c3f20e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3edc6c88f9d22fe534a202cfb90b7a48c441c8795106e456c1bf84051ef114e61bf8cab1ef110162e892e9118a49b47ce83510da20d241d0425186fe3de47dc8251214232ac53642519f12094426984051f6d134e0128f6e880b3e24128829106fe3de402f814d00161d7c2318a3884a30114148837f1ef23ee42de84050cba48c441b915b09a63e74bd38fb71f6a171417582b104a2118cb4f44d3808a0a44202814d1f6e20f4175437f86fe3edca2b88390f2a115418083231f72134c14b8f9105222ec47858025080a19847c482bd231e0bac32e8c550b321c64368936889a70dfc81a8fb686ff0dfc7da440b80be1d7a204c00530410dfe204805f0cee4df42318f9d0b861bb467b860b1f1217647d7845128e20c0441b837f24bd1026148840900ce5882204cfb50812176422f8d3888130a447dc85bd1f5e114458d440585ba3eb40828e87080a101c0808f0b1f7216f40728409276245448508f89008a576a204c0e51f72001caed4407889a11542288fb718123eba202c1051d0e3eb4203844d08aa11447db8faf0b861012203cfb902023c2c7bc8bb11f59101616e988a87af5864248855d09610efe376875e873b430c175430585ce217417542cb86620c941998f748507019c3e287bb20464f1a135c21525e64f1a102d0e121f22ec480d42038ce259aa0fdd76d055d07ce1a49258814f001405388fb016a03e405589c724b21d7c37586e111ba28dc1df92b6814f27bc07280a703e62914058932730fd029e4f780a714ce0ec492c9147212d07cec4a81df90022882053c2e1148e029c0ef82d313c20aa415682e1016a0a440fd81f283bf0b8452382d313c219140588a4b0ed249341bd878d016a23ec1118a49040608540ef92652dae142409688a083bf001405a80b11496290c2b8854d03be290424e97650a12165c0de9467282a005c02a8e2b192a1402101ca490162292c5238a2f0566593445a88c30db507ee00280b11496493405a80b704460e641cb89ef07ae285c0c696b527ba1ab40e591d10d2254b418e94e92efe005c5bc849d092e12b451741f3a49a23ec0f9839913de04ec0fd8a2f00ea019c7438aeb1db107ee002924d07321134a7898a32a8107ce52380b114961da492686450806292435396c5140a0cfc1a586b52d6a5b5ca8e8b2f148615c444b40a7816a23ec52280a71496025c16989e10aa63472053c0b511f6025c0588781148a484c1698a4313c2151c68e40818c9e1962039c3051ba900262dc93a8800b4e846d3800504d60a4404081f31b8a39845ff85bd004a011400482ad054e2f746278d3b1ad201ec6be8765033a069c3cb8c9d021200f41a6814a8013001473085bd09a637141488407081600246708097055e551c8b080730e3e388472a8ced0b160fbc05341f381020a44002826b0492101c205840503f6002404b82af22c20a0c00581f3040a0bbc6b580e520e62f045eb8be912fe080a141c7bf1a2108162dc820508aa515cb1088411972316c66587b300fa387a102cbc117ae2eec1ce8be883f72f744ec82a7055a19ec153829103f62f4410280e520e507ee13597a7179a2f5c0fd8bce83e709ac60197a71b3902066d380050102490c5ee8cc903e507ee1d4840883e70a9c15681f31a76313c6e28e61193a35a401582ca83e707cc0fd82ad038e00dc15382910b7219ec01582830a721d846e545398522101c202853918d635b40d393ff0e32579229cc3a9081236741658c70881309ac20384090a7119ee1358407081230ac6108c1b124a3092141c26b0812349468f8c671a460d4c0d389488103101412780731b4e001414894990012102c2038097055e458404082831b9635c465c8dad18ee06d419a867b1b790a0e0028da729320024203840905060c8ca0f897e8507101c232810508120a0c344953d06410e760d38cec850707cc0fd80970522102c20382af22c202040e384052c65020620384051ad6093c0408d9d1cc2339c6e58e271ada0cc4835807d089e0e740398e0d01ca0a0a040c405049e101c6b580811ae232e46d68d49064e06d46de80730cf7162c0534081880a093c2038d6b04d625fc33d808125a233847108d97263233b41a98719033a0f744c0467b806a32c46ab9053040633b422680e5033a54f40a2408184d617440158081199601f430d8105198a108c8ea93af106e0f748c387dd10264f2433d8cd10a3a4a52662c44f00e63314141c0512921020601a906b089a113c040820319da03940ce96a527810206a2d8df88013002414180808ec3041430e826b0ba200ac203840908161014177865d0c72405c86988a50cf6113422791812a7a38cc6a94205805609ac1248761040a10147b7865d1615369e0398d838dda1d526a9c3211b4e51546a947578c3a434a081c687285502a62c584590a2611645818497092a42bc2c584eb09e613c421d8ad1293e146c05486e90eae0824a338ddb19b6088c25d872d28b215949eb87110b8e1a7c54683cd02060be4c0c4a8da936360a081c28d151a040c00547578152146ca4f840b081207cc2038757159e0294a3f9269283e18aca3491c11b36071a568d1d915a147762758c60a3a7474c15082931f29474e7c2829b1ee5223e4479644829b0d240a64f579eae3ee478a81ad1fc54746127841b1a8d328620086b51941468e14292aea313) (q (ReplayFast.packedGroup 6 0x57fa58dcb1b1896136c6194b1b986613646208c470d0e162c7458c5108c6170c65486ed0e5a1cbc288888509da2c6a745c58b0d0e02a461b844f2882211c42a8c572d4230f466b8529291200642b284ed0e5e307a743c19d0ab539962ba85732d313636026804b1b19398622c85349cab21144904e53855205a271fc1c50235305607d8c149c5703fc70c4e2781f23baa710c58b1bc9387e2b9856f16f524862ba857312412e4622890528a6b13ac2478445172214d42c981f49c1b11646f24df98546523a6edcdc51b39030629680c09bab37bc2298bde9b97385c67d4dc5a3d651026dec44f288136ee4c29169224136b60158d9c9b4f119c8e54d9d8b7a108a6cbc5750ae6011c228842a9b03173c2ba8573009208d46c084309b2315d47788984877b1d441de83748d175a4ca5596b90b864e44ab688e889f70dbc1b4800a840319e4338868b05ba163c6c88d9d05ae365c0ff84f909f608026cec3b1017e62244c64d97919a365c4c6956917dd365e2af852d0e8a28e26c8c4cb099e157c95447b785ae28e20b7c0670e2e1edc0b74d7da40e074c9d34d71895201d26b6c467097535a61bd911520c21b0cb3f4d57a7ea4c3c4f84d539d82588474b4d1d9a3a1a9a6a5d2110b5a4844b23899e9a230ab43388d109a9313547ec4cfd8ea65394b0444e5ae82139467e4d47a49a0bba1bfc9db06fd228601981bd11412cfe5ac8b3f16ca24cc54f80cd0eda0f9c9944bd79f6a43c426c90e08f7f5f943df8bd7223534ee0fa84449a6f0a1419d417580ce0854445888d0f821ee40ba8d2f83c61c5a313c62715fd34965d38bcc9a4718cc71e4d1f85aa1d7a68ed8550efa102268bc6770dde184a688c97f069d2f762c98bdc9a1f16fc98a82349a0b4de42f380e699f30adc56b894499ef3c0c14e82a31ee5296e0588146945728ac4008a5a800b00147fa4c15800a30521b2c00506c933b60028f3481ff001407f4ce7800a474207ec00501f90f1e00283c695c300145704ce1800a376a27ec00509f92afe0028abe99bf0014c334cdb800a5ffa668c0051fe12a3e0028a8e999f001469b42e5800a0b92665c0051f2d269e00289a6887f001421f40eb800a03aa474c00511d1148600285208e6b001439a4119800a046230cc0050c312576002895c998b00147c94cb9800a38fa216c005085932de0028cde93a700144e94af3800a2bca658c005298932a60028d4a994f00148914a9b800a2a6a346c0050d192ae60028ab8993b0014c474c97800a618a64ac0051ecd321e0029798877300141dc4a9d800a2a72640c0052dc531e60028d2e98ef0014b054c75800a4b72639c005195131c6002973c985f00146174c6f800a60ba635c00530011906002864098cf0014ba34c5f800a5b2262dc0052e09273600289cc98a70014ba249fd800a27f2627c005242d268600289a0933f00144cf4c43800a4b6a61ac00528cd12f600284bc9857001490446cf800a1b3a260c0050981309600297a498430014c344c1f800a615a090c0050241306e00297ae98130014be541d5800a0752310c0050c41300e002965697ff0014c244bf9800a613a5f7c0052b212fa60028cf897c30014bfc4bdd800a4e7a5ebc0052f292f460029616979f00147454bcd800a3d7a5e2c0052c811bd600286f497830014bae4bbb800a39925d3c0051b752e660028e5296f3001495b41f5800a07d25a9c0051a8d2d060028d16965f00146874b1b800a3412582c00517dd2bfe0028cda94db00146674a39800a32da4ecc005194d26360028c9485f7001417d4981800a321a405c005101525fe0028c80899b00142664925800a31ca489c00518dd23360028c5e8d17001434548b5800a314a450c005188522160028c3490a3001460f4123800a048a41ec00517f120d60028be0903300144664813800a2f12404c005122517e600285f88afb00142be4209800a08223f9c0051f75030600280c08f9f175400285910e1230d42e188508f9700140dc981d037e07d23dfd4ab2d711ebe1a2915e8f2f00145a94761a3da0d2490c4757800a54e434547418de2486238bc21526891bae12b82e68db733749a89399128a2bfc4c646918bc62e6233dc0052902038cc33411b800a046a334d23b2c0d1966106954e8c5f00140fc82bf23691546a868efc8a9b106c1d24547aa6617bc3a04539828e148e1f584e3826a0bda20ac415106a2e0a263c6992ed1101e64b8b04880b131c28143f780561d5a1c0c48f16810cae00284eb2ead09ce3438d2c80070ea419585bf0e3e18741fb8823104a46043f28273000608e21bfc0050e2e1a9a17bc0e91f5909462de87f3110903a60748e8729ae3ed20acc5d3009200c42de94712fda0024b108301106e18bc14b884322b61f7444f842f187657bca10838105ee056440c835a81d3017c1bf8f7901d2113422884551f5e3ed47db87af201a002c20340e99f7216f429c8f0b246220ec45388410f6620dc8c3884304a2009463a8c79080a3ec430d807d130a028c890919508ea4ebc066864301d21da42a881810dfe06c43e587cf10b621e43e38895115e33f429184e3288e19a2202cfb90b7a14e478592311076229c42087b3106e210c8c0825106fe3de4012846d080a3e248508f9110ce47845d38ad90562032c322913f0ed2549415d8faf244225c44044405880a) (ReplayFast.packedGroup 6 0x114c4cd8b4d163e55ca229c1d126a215d45bb873f0aea07844d889a887af051c0e880b113b6366c24141d18aea15bc0e88b7287571fb47a691ac83a3387c1c085710ade124424781d1075650cc3f68b168757387c096874303b2079439c856f162a1fb498391c50a662bfc1bd86d51709074624784911c3e04b42b781d1286614cc86d83ab07921b044049583006a351488d8b5e879315bc5c281d90e7256b21d5c12d03b21ce42b7845283a3123c2488e1f025a076439c856f0792436c0e885070d8214c20e8c1d10ade04b470f83ab06a207640f281e90e7207dc0f7815d107a468465495ad170a14343788b5f20ee05bcbd1885d12750f262b8856f16f90eae2b881d90e7215bc27f96d30a021d440fb853f2b5a2e5a0e8c3810c6e0f242488493091e0eac24e8c27090e163445a858b0cc238bc66c8e011abe045c0e8886b1c961fa46f983d6890f0eac2c58e50875715cc2b78b7b090e0f2424783ab0c6e04b40ec87390ade5b4c58a8531ab5a2e12243c3c909220eac096857103b21ce42b78b7d162a14bc229d5ad15fe2e121e4c5750ade2dcc09683810c6e0f242299193075615d40ec87390b165b4c28081ff184e0be41578a7f2b5a2ada1e4c4531aba2a145b6858f0b1a0f246bb961909f90f2654291931aba0f2439f857503c2076439c855f0aba26a45968b7708ef0f74ab943ab8c6e0eac22991ad215e1fb2229c5750ae62dba1d5c637091e1fb42298e1f14fa113431b848f0fda14bc1d584790a6212442c7858d0aba12944fe8c3902be4f043df44538c6e123c3f6857316b618dc24787ed0ae615bc24e8b7a870315cc2b787f1068a35ac1c084530c6e46140088477090e123c24e87ed16f5141657f86a6890f2a14241919326a511de31b85750ae611dc5b38b03235911de31b85710ae615bc24787ed16d22dac2af814688a71fc46b58381068a15c42b9978f002211dc282940d090e114c5b444778fe235acbc78011068a1a2423b92810d9a220c3368b6d11071fc43448d6b068a5e3c00884772502058c366811d025a079439c856f0922127490189d90d4e1e048fa8073144111de2b885730ade5034243848f093a220a1c0c44d070211da441c7ed1729121e2ba85710ae615bc2438b93171e4e5c28591ac88ef35ac3f884770a0b1414008978e8a0b0d14344811d0fe24a0436681631106124424789d90a0a1644374851a910712c4336c48330c2188223bc5750ae2503453e8b7108a7123c3f64381889a0d1434487f10c6e461401a83d708a602a48d6838088a711343f683ab22350f5ebbf939107ae32020e8c66100c600ac2278dda83530fec65340a19c32364472840638352198403180a11bde37a433b85c3089a385c67d8da31bea302c43f888310861fa44908dd30bb2529c7968cc08143018c6f486611bea16dc6d181ad0e3e0a94605888311021fa44548ad91a56529c66082a727da3212031cdf503521134330806305ba02842298cc1005216fc15181d117be46dc23b84912bb111de16e844d236e37747838dd308ee37bc6c086791bca33ec2be83ab0d9a2f5223bc5c30ce62024442861088a719840d4806301420b7422681d117be420c67d8cc91af200dca128c652a7a38cc1918d4f19ae374c17f8dde83a311340e88def0cda19cc45a8de50c3216b469c41d188a637948578dd2814319742ba8dd9130a186c8c388a50cee37bc2db8da3054a18e2031c1a900c611345818de480c706a433085750ae2074407289a51bb201f44c2861b1b22216466087b3020a2f7c00f80632cfa028423b8291025e4fb463f49a5894a11342488de50a362bfc396980683a306a42268e21097506a63308bb718fe06a44d28aef161e10cc6e98df51bca1194286846317be2c6c6f7884d0fd205ac6fc8d791982171c1a48273240a4e5c0e8960c961f2c3c5b6c5750ade2dca587c661176e06a457785750ae212740e48b7095df31fc2ba8aef093a2c3c4d44aef8ade2c3c4d649a5835215cc2b78b7b0aea15cc24e8b6e835315cc0d48b5a8393157c0c78225039106a65db8c7f0cc22bbc4d28de90352268a4d2ce2115de15bc5db8c7f0cc22694587c1a71b452bbe5db8c7f0ae215bc6198c1d1c422db42b08de5195237bc28d8dd3288221343f4856f0de235e409d8cd515de3304b408e2d161d30ce2b78b5f176e15c411281c9031e2d72616d69d2356206a608c1a71b712ede3308bb71821309e1a6803d0b1e337a5dbcbb7183b02a46f24c11a48633043308bb71bd230446fa8c1d036a376260ec575182f123c5184c118cc238345dbcbb71ba5302e2b8856f035a1c7c2ad4bb7976e304442687e9181637d2608c5750ae639942158bdf008200d46d34c0ba486529c6604bb79bde510442687e91bea302c5db8bde981737bc2db9243198200a41518d811cb633ea5dbcdf92486330258dd4411cca3002330c66118652bde2ec845b19e5045e340811709891986623866129ae2eda330cc4716362bdc6548c5118ae515c3308837182e210c8c38d972d4230dc7a28c3c95ef2c6c6058c1115ee15c42b78a5b16f92bde2ba856f0e124d445b98af720fe2bfa57bc56f15ee1d0c0ec81e50e72563c5c24c118e32315c58d8c0b06460d2c1a68345184e304461682a128be414c3ef87e3089a461c45396a12f1618ec61e8c1d0cba2e948c4983b26a2))) (q (ReplayFast.packedGroup 6 0x3304696816b1af1078611c8da3054237d20e8c337066633046968d78839302846f280df18fe135c6f4811710ca21140d3c58b00c615cc60a8bdf1cca511c22696e71bdd037e0508de500c6069c08b8865108a248467d81c901be2f7a0e4c5750ae6011c7329447086211346f785c91a71069e0968d4f023a05160318c7f007205241a28d4e8143018c26c84d50142324c71f8e468143135426c8145022e219442280a0828b05146cb8843106e515c03181a71c7e395c6b285c30dda0fca0d3cc9f1932118c3769476828b072403181a700c603ec232953d028907260318bbd1c7e2fea0d3cc1519310516031803315d609940a240a19b7a248403180a1034e1bb423492e1020a2a3c63141a780c6327c68c80df81f6364a050c9211b2e2f240508c01089e2c6a050c5c308c61bb495a40739e8e3462031c06300e60744050858b01be136464940df81be02840e8858f034e162c71741a78a5235dc64e416f8dda3d3a050c06302de136c72384d91c6a072470280a1034e395a050c06302de136c72384d91c6a072470281d10b22037c330802b08c61bb405081e1108620dc6ce845117f629e4082953d139907866cb892117f64b84689416f80e6018c64c8c9309aa32340e48c83034e327c0b7887f1086365c4908bbd25c2318a0e4ce6101bd069e03185b90cc200ac2278dc5084505be0398c99192615c42b78ca90e32156c0b78dbe81bf037c0398063034e387426d8c88834f037c0d381d10b26198406f969d230e20dc039806303d2326426a8c8d0392327c2dc94572d4e2ef4226844f03ce320a0e4c0df03a207241c081e083d3037c0e880630ae2136c26c8e3503d2395c65481c9016204dc4d541e983a2164c06f80630b72515c8b38bfb089a113c70281e789d634c424b832a83931a1c2c885c31952118c376954d0e12449448984ed302d069e0398063032f391c26d8c9281bf074403980630b16037c6498e19032e136471741978cc25a748c3883703a2162c2c6852b032e392c33b81a6832f14ac29681d10b1601cc64981c90b1a163c03185b928ae459c5fb844d089e20d47008ca72f12065a0d3c66100c65a748c38837005622147288d9d1b2211347968cd881bf07442c585750ae2069c5b884a3093a12945bf89ab24e2037c5c041a7833a15ac039806303a2162c0f480e90cc21c640d38ca5054a079a0f4cc110cc1079e039866100c600ac2ba8c892cfa32920d3c1d100e6018c33085750ae202745b8849d16ba10840f381a719121c7465241e78aea373438e8dae83c301cc0318661191232942de96a683a315bc52241978a5613dc89a857c82df01cc33081a7035a326206fc66100c600ac7288e190c6630b206dc6790af9035e2278e62814301cc0318ca509b63972039c1970d0e4a04229807303a215d42b78b7301b61cdc05092f9239207e406f849b01ae13dc8d140df8d0e0f5a06bc1f90aea15bc5b98687093650ac6dc40a180e615bc22981d101b61cdc598812d0e7e07840ec8739170e11dc0cb868723e6036c039856f0aea2dcc940845303a204b40ec81e503d24c743a387530142126c86d80d701be13fcc0e893b19522cec353816f1ac62d7a050c1970d0e4a0403985750ade2dcc229818f01b60744330942b09f210ec21e843319c215045af93c10b860284aeb40db80e615bc2ba8b73032e1a1c94084530a56121c2b681e701be036c24c84ff303a14120f3c1970d0e4a0403985750ade2dcc22984870ada47cc5c3854503a204b462f84f902c6452424d87f1162a2b24699864d2d820f245c18b310d3e079c6cd93fd155913fe0ff80df01b6125cc0e96690d4d121e0cb84530a5601cc2b7857516e61a1c94081d1025a1cbc8e483d70afa1b0436683c916290f5e69986a1028d065e229807303a204b433085750ade387c5b9848709fe1cb42a181f9032e02a4abd849a832f07dc2b7857516e6140421e8197007a0f5a27fc12d03a201cc229856f090e15d45b98e1f0cc22b3c2b68685158a47cc05483d6890f4c142b78b310e7e07840ec8739175e570c5c3847788ee26b2229c5710ade01cc5be43d781423362039c1d100c619842ba85710ae601cc226849d09562dbc5b889350a120f5c39b939919ea051c4d492af06460d3404e845287af15d42b88b710e7e07842ae855f16ee051c1eb89a880e71cfc2b881e100e62d74243855f0aba051c4d183d716c9121e039857516b21294499857116ba074403186610e6e4e640a389a306460d2c1a6809d249a4abc229d053197501ce0e8812d0aea15cc1c08073094a2dbc2298737273235ac0a3834b249a47149578a21090e2c42229c575094a1cfc0f0858b0abe15746dc814713522ddc1f887ff13622882039c12d07021cfc0f081d903ca07a40b780730abe15740a388eb127e0f5e1a589b1249a2882039c573126e074409681e50e721cdc6b59399028e0d2c8e2924d123e28841c18072870315d42b881d903ca07a45b884a502de24e20e8c12d0ae207640f281e903a20f5c24e84a5070224e40b78b5c870307449cc81d107ae123c24e84a50702018c33081472d4a4f04191834b069a4934b6092af1b5232ec6e68bd905462e421ebc1d107ae0d3427f939908a513fe2ba8571174a0be41578ab4890f0e0c6b9445387020f5cb6081d126a20d2c926812d0e7e15d40f081d90e72) (q (ReplayFast.packedGroup 6 0x2ec705819708aa069c663806301fe383c0e48dfa81af000405d8d7f1c16065c22a81a7198e0c040d380010176331c1988da88177035c0cb81a700c6051409480bb1b1e3364717816b192600e40e88e47038a4f6c3d783231abe4ee4434811683a3135471740bb8252051405480bb1cae135471d40bb815211640948145032e15d422a8c1703a2387405d8e5c83a3115426a8e1301763902094c145032e069c2b9812919b207446714129828a035c0cb85730252363c6cc81d188b213ac22a8a32825305140cb812923ba392c22a81e9060104a60a28197023e04a40e8830108aa05ac64f41d1866a0c9c636414581ae15cc6f28d79028a377c27591dd1bce264c67d93bf1a9e0d4c50441459bde065c0d38cc101ae35e40b58c7f028a04746a78327022e21a48fe414581ae35e40d38cc1028a0cc46d141459bde065c0d38cc123fa1f7c43181170289035e06b8de50de211640548aeb1bd231fc0e884d71bbd074605484590d0e13ac8ee85350996005c09392f92fca112206bc19700c6078472580d71c5e1364649834b09aa4f6c72340d780c6035c649803903a1035e22a84db01ae02ec72841e188b22bac05486f103c2079426c84d51931079664684db1c69078622c84eb0a2d065e00081e1032e07945fb8be508b202a45758bfb09b62ef20f2c1e500c6000470080fb2361065e0008063032e2f4c0b08d7e832f0784000819717ee2f940548bfb09aa136c5f881031779065e0f081a703ce33640cb88590fd24ee40f4c3311b71065e03180011c02065c70c96a11ca1079e000806303ca079c64194931b1a5a920f3c00103c2079403184db182a38120f2c16100c50786000806317be05846e941a79956018a0cbc0891a05058607d9070821f0a5ca4740bbac2646fcb50406f8b8617646c2404180b2005c01c81b9037e12f2010d1b32c0e36349e0400180420104717806f034e0104212911b0176043c0b085450001058605d8041032d043e0378041084a069c343846b00c600e4940936b22f20d2c0dc810f22ae2de40b0410f80c601bc0d38041084a446c58d80bb0112043a0b0c11f0072028400d800b02c1074608f96b6834f069c0318033017601bc02080211c5e392c6498dbd2996213466c87e926d60c8c9f541a7817601bc02080211c5e392c22784db0003035c0008e50821f386442388550aea15c4238859b08dd01be03780411ca101be02080211c5e01bc082806308ce257c0828467021e54f4630410f88ce04148db80630066170c020842523ae560c81881730d8252e2037c0bb00822fdc03785bd1b2e210c41b923081af018c7158e46817701046f240a18072047c99588e3017901ce011823480df01046f2804108a22fda020c041089a01bc0398ca90e32028422880bb03a22fac2de96a101ae214c72a8bc88177018c01980fb236e02f40d380ba81af1bb42e192e10bb62fac305865d0c6902860378dd9008211340398df50b865a8442988450cee24846e540738082035c03780731bb2028442388552d4101ce031804103c201bc226844f1c465a844298845124201ca037c06f0082113408781d703c3375422784511801075e03186870dda4e4465481d705ba092ca3f93512421075e65486ed00c6075c05f81d98162146a0ebcca90d0e018ca7281a7255213444e693510ce612ea0e8cdf500821144602410f80c6022402080fb1dd6475c0d3810f01af035c6fa410f80de043c03180ff1bd202248eb829101f63bac0ce80330f4a5c1ca958cc11a56368c0018d4f0252369402796a2821f018c04491d7052201bc07d8eeb034e00cc2368041089e16f408787a52e0e54ac6718d3d1b8e366430e945f23de6212037c0410042018c6ef844f08a238ec5f892e1006603ec7208d091242211c42a96a11c263bac0d392f0800315d42b985bd2d4211c48c3842b106e0002020c0210082377c031806f1c2639040e48cab19a50726b5091bf28e101be01080411bbe018c04487a519a601bc5f891d7052254ac6d98d870662414a037c0210082377c03187a519a600c42e081011b2e21343f48235046e0a44191813b0762349c6464041808201bc5ef8e65108e2154421889d109a1fa4031874303b2079439c8df52d4237643d28cc10b7e07246f791fd2b1e22620e4c5710ade118c654867716ba1f3c5af406f80c603ec23291b700661a1c05d81c90b2601bca9e958110690726232856f16bd069e0b98ca88083072403180410b7236f490581a68083008403180411092211c421888110aa20dca3881d103ae338c64f803b069a4daa0ebc1d128e21a1c2b8856f0dda118c65493910e32079c2de96a103c23a1c0eb41e7994a0d3467441e1a8e2108c00e81e1199a490c64441e180c615d42b7808916be2d6425280ba83af1d0c39c84dd10de23243698b6283a315d42b891670b3616f426d846f00c638a407f8e5c821f018c0878e228083018c2ba8573085601045dc85750ae610a42e48b1b08c634e20e4c0630aea15cc2da85c30b8e069c58d842b08ca01048e641a780c615bc421883728e248c48b38bc318ba11948d996b303ae06e45af82251069043e07f8e5681bf0a843cf40a1924233ec03185751bde25c45f38bde804302846f2806301be31fc08784d71bd2368c0e48d4f0d12074460a81a717be213442480210fd21e64262859d03c2) (ReplayFast.packedGroup 6 0x11bc19080a50efa1cb42be86cd01a202c4238c515220111be009801700da002a236c36b0bc6098c00b897e878f4dbc6b581ce86db10e43be80d101620db49bc880308da4dbc6b5908f29060f1ca0f9479258e0cfc00c80a518e24a3c65a875f229e598a1e3c36d08721df49b78d6b211e1a249bc80e708da0344354833f06ee0294375436d8d1210e4958877d01a21cb40e1923d0d5215f41e3836d061a0dac61a88cd0016012c019801a878f070c0de877d1a4a002c01988a12e0e5f741e382d7015e127cc3a446d81a2088c3c0923d243111a68ac8b0c8873034434484390d51114e06589748887246499c8ac288730cfca6680a505e10efe24a8442873b10f421c84b085f70344354426d83ea45d2075c2c12b7d034634a869b0d3a1dec136870b26f6034437886df01d6029475b926b146e566c1758d9b0442274a068c26d26f61c2c06882a9010e475c51b8bc50ebd03463bd921304da4f64349869d0d2a44e49bd870b0d3602c406887f1230a5204b6792b1006a41fc32d9267096103461368695031a1c2c34d80b129ce03445e2907f256212da068c26d031a539c889877b0d3a1a549b7937b0e161a6c05280d12736181cb42426d88a602941df826d0ebd034636e885101a23202136c469077e114c3bd869d299a0e7417d920524264a3c94394bb1afa09b2234c3bf08a60414052875e877f114c3bd869d0d361a54a66839d05f6073c39680a50b0203aa17dd243073a1a6c17d83bf0d3a366c5cd82f908a6533405881e085f70efc6b5877b24261a6c34e87510eb21b04b4293790d8606ec0e0948105f607fc3178d770c550efe22980a4873b0e745f38453299a029408083be873b11a422994cd0d2a1a6c23680a5077e0b741ce926b12b10efe1df811705e111b62348453014a03e401991d70762020c61f446988a61a5434d869d0ef60aa4a248c23010e49ac38380eb23ae1d7a229c6ef0dc21dec34a869b0d3a114c234811708da49ac2be8813130e1cb4237839b04ae2562237c77b24265af40588a6705b256e2236c6ef08d2045c229830488d3114c34e869b04821bc488044538dc21a5434d869d0ef6114c234926b05a615f4409839b0e5a095c237446988a61a7423492431b360abc60d828e88d3114c37886ef0dc21a5434d869d0162073cb8692050e5a2f1483f92b1096e0b7c1108105073612c49c69267259630841bc44538de21bbc370877b24261a5434d869d0162025c05a80b7015e518408b846908a65b541cd941f28660b4c84b8af513f111a63778117016a02c423496eb178911a63bd92132c921bbc34e869b28c240ac05782a9022e02dc05a86f101621cb4061847108d2088c533941f075e2bd4236909688e31d4c15480af016e02d4169924f0736006c12b9251023a520c46a446f839e45146b5837888db538c66f87fb0cf511a6396869d05ce11a41778117039e490c6cd8fbc88d31cb434e8221254e02d46c4937488a755640b1938d235a49ac349857d1ba20de2000c0011941010e00080428877000456f443180021f22215c001231510a600087d488430004a8c43d78002505a1e4c001112d0e0600087d683d700040f5432b80021f1a132c001112907a64398a9683cf478cc09404d809a4f020f2cba704c5078653a8aad15260e2440041d9892e08220ebc1d90d4d074616d982b2e661bc40e4c8dd138d069e1e695e73051045e16e869d022e5edc16e869b0d2a4ac43c180d70dc2304c08b89870d3a495c37883b12976065e84b88dd137904a684b985a822f1a6c34a82e1055a0a4495880d70dc22f143848c130de21cb41bd869d0da2093c0948117223637dc1e7973921d5045e34d82dd0d2a4ac409480d70de21a743708c1305ae0b841cd938d06f6065c08b84a30e8a111208bc2dd0d3a1a6c34a80d706f61bc437092b1178a1cb415682e10736304c16b938d032e40aca3982a9022d065e058987882531a6c16e86952562035c5e286f10d3a1b8460982d705c20e6c9c69473049e0aa4156872d093e12a423592c92056045c05780b722aa390c0534117a5525ff4a5d83ae81af1a7406b92630e16045c15682e1151a535c05281290952042a094c14702520bdc86e952e82530f3c25689ea822f035c16e869b01861a54958811717ce41c4b9541178d36035c061800b022e095cc1582e6822f0b7434d80d701861e0c34a92b124c6002c2f2870b0ea2261c34e92570e121cb438c8f3b016253341d89287022e143490390a5141a29d454584e6822f0b7432e84b1022e46340948145807202f2094c37d1d5e3a6c11e8e891d62187436b4117a0ee03fe50684a681af1e0c34d82dd0d2a4ac457f857d18721afcb4280ff022e18ac1548087294a4f2c06b411785ba02fc77582d704be002a07fc783256215f435f8c3901fe59bc05282dd1c6e1d7a07fc6bf05ba0aa4043979723ae035e6f8800a81773b8c77c84db1d19018e2e188b50b6500060008af700c5000603180011c02118c3768dd30176331c9218c8309b6035a05dc00100c6380437684630176035e3458e04817700040318dd3006238042318e0f0dda170c05d8dfd0d0e075cb5c86a91bf61c641918bc7054236a205dc00109aa374a031c0010176374c00080bb00c6035c07f8c83007238fc1a58e0526d613546fe40ff800202ec26c8dfd01fe136c70240ff8002)))) (q (q (ReplayFast.packedGroup 6 0x276c677825f04c2126c36195a9002e341c3a2921113b246ba028c7712171010616e84a900a2010405f82e130f901060288041067e020a020c04105c2014401083a4810712a416e804105c2116449680b7015e01441bd802129360b5c51583a32f22590c357943f144a23dc5548a26808301440f980510952010416d987c8083014433c8671008212a424f84590042020c16e9797014e112c2d68d210391029e173841b05ba5e5c0718097014e082460381792892237453583932719029e173841b03ee1a3c8478163196213f446e80d681070144a9286790ce20b741d880410952127c22c845d0042020c0438085196a106c0e588dd119a1a3c2be80a702c6035e4e797eb0e5a2af2053c16508ee0e4c84b89ee80a31174005845929361d7a020c45908ba0b7401c804100160144a4d80bc80a30b74028949b017d0146057875e8083127c22c811b037e00e416e80411b3602f416b867a8083532c0df81c5089a0c8c3e5833d010e0224466804111ba4202020c4f91ab1008616e80510072008422c849f00821d149549175028659fa020c021093e11640288039037e06e413681f52cfe0d2c02081ff19bd010616e87b72239008616e878300a2008402080a701ae06fc0dc8129001632b474e84f303b104a616e81292f6e0ec488e8395310104a601c82e1015e526c3e58e430735035e08d8050814f19dc3c182dd00a2010428080210072532c645811706964f6ca3181bf0372502c5cc81f521a212c424b97070bf21a3457196b503a24dacae181a680831afc27b80410e89014616e805107620584053949b0de2002a053c0510032058416e83b12936002c05392a900260b5c00b8b2705c20cfc06b95090cee05843c182dd094614b40718eb51869035e028816105ba0ec4a4d800b06f60b842549878814f0b7400b816107620b84a4d800b07360db49af8a7b2eaa112a028c67705c604a402880a701ae2b8c92c84a90402065c46e81e085c701440948ae3014e035c10087831c7213dc2be8501022e29ec22484470946125c16e8355022e536429888b3213a0b8c9438737079a473a298ccb5032f168c8a381968253014405380d704021e0c16e80bf0a6213dc64594d92936045c53d837b0892111cb4a84a3228e04a2298c2dd017e014405380d70402127c8ba967f022e29ec22582e129365a541cd420185ba45b4043801b0f0602dc100849f22ea59fc08b89db14f6308c145844b0c9e0b6c15e839b0afa0eec7274201810e006c05b87831c7213dc2be898719165ccc385871514f60b6c4c6839b235a112206bc0a70f06014422c8e3902c2080427b86f10f06140416e845902c2002c06b8cad1166526c65597370152276c0d280bf2b86463c0f08a0d304a5e7c7fd4505b12a28340f042018f0613dc2fe927b0dee2684a14951f0016471464b40a78cee029c0b0878300a213dc71c820100161a7465685e51166526c34f81a5088b233ca2697e084031bc433b878300a2029c27b850106461b4416e8c8b0d3a0cfc1a48355073214142518447088a17242968201200e07dc2989765262e33945eb82a1138d14c605f8e5305220f0440795e52bda579c9ae90f68a5b501cb7a80bf03da0aa41e08a2f0a534abcaf3450580a21e0c05384f719160e548a7839906aa1412053c05108b6116424f84a922ea322c1bd839930f1014602c82dd0e8a015461a878300a2016c00580a70de2501cbcb82e10a0b002c1ca9508814f0b7402c805100b61d1400586f1014d04a617081288a03188484944ffa936002a27bc7510d82329a273ce811cd20a84738404da36e01349e0804b017113762be96af183d135e011963e898b23acc29893a897b4e1451c424b8dda17541258d670c3104860758925003207f409044ad8e160f0c160857c89331a6c34a926b2d9d121e7ad82ea844f12ac113436193d60d844a683d514250d861f0972c862b0cfc54d9858824b217419f83a5067e1a2434d86e109320e6c1b08315090e004c092824516f20aba243c33f062a1a2434d86e109320e6c1af86f12d2a1dec0688487049e52ec385857d1a6604041578245001e499caf5911b028e57a45768b5b2bc2554a18ac33f0d121a6c370849907360d7c16a80d1028e1dec12782a718360aa42d9803f062a52ec3859387165e034a18ac019062a0a3a24cc77b09320d7c173926b01aa30e4168870b2bc62e6a24cc31d2f9a006463844878dde0e9223bc3610ebd11beb70875e88db164c116443989e21b3a1b6c1170d862c1218fc5c3110a183a18dcbdb04c107f615f8286831302c4344836d0b52170c35085c703fa0c7c00c81890636029414683b105f2078218dc36d0b861a840fe818901a20e920c4c68906360c7c0ad8189002e0064009913b1ad6034405882230f02486488981cb18420d8c673872d0afa0ec416382e114c6038a1e3d0df05ed07f69bd836d0d42034434483c703fa1fc49bd836d0d42170c2d480d101621a242a68361180e4b3c85f82bf2b0a45043f8836306c2047493f8149273a57541708a6283fb0634385937b06da1a842d480d10d120f1c0fe83a1249635ec1b090bf18690f1ea6680b1014a199417882e7057a002caa1928f06390db6068868906da48f435494cd06860f1c18580a511720adc4e343c781a21a2421c877d06da0f1c354834325621cb42be923d08da) (q (ReplayFast.packedGroup 6 0x3ddc1ba8089010e043c7d18f8f0cba479414d8f9c821f01c45d98e8501f63ea422a8d9d106e461c22280731e1201e404480871f463e3c3ce8473021e12247bb8101055a12dc2c5875e85cb0b94a6f437580e6358478440fb80e63c2490686771eee01cc784844502023e741509621089a21dc7d24071888a01cc78480fb00e23ea42338cce80e301cc78485e901f60ef421682ad00e1092e22e8f0680e701cc74294f900e63a141ba8f771f3a0a9401584451f52092c226844f1f423e947838fa300fa186c84a847309120414703865d29fd092e1ba8f771f3a0a94b10407386ea3ddc7ce82a500e640d47d44073888a092c7d1807308a23e848578fa480e70dd47bb805f00e5092e1ba8f770cee3e7415285bd00fa186c1259053275e0fbcb91424b888a11341258fa486eb00ac1c18e8529f23ea422383751b410e0e7ce82a50056111402f838308923ea42e286770c1e17647d0845106ea092c3af4449854a00ac2238375138911162248f091f3e00ac7d585bd1f3a0a942248f091f4e11147ce8ad7039e1c7c4a293ff054e3e3a222c4451f42133c2ec84771a723e92267c4491e123e7c2678f771f52140481a8e848a03041423b8074888b11dc2248f09099e11147cf8f7708a25882267cf7705463eaa23bcfab089a3ddc2248f0917623e7a224c449077a3e7c224844d1f5611dc0398f7688ef11247d38f9f1f56367c2268291055a0aa47bb8f9d1f1e00c454344499f4a11247d48cab1eee04047cf8fab085a3a1422a82e52c4110b67d480332ce63d1c7d0844f085911263768d34888f11542278e8520ea3e82222d2ed1d0901ce2de8e85246221043f48f9d054201ca216cfab1f0e3ea40ac8f76877b11947d2410f88aa00946ce933f021d0e0e2268f9f17660dd47ce8d9f089a3e7c5d98fab1b3a20dc8ad883b0b7a0dd43af8e851e121d947c790a11f0e002c1c182b106090e0e4c884631f510dd614882ad054e3eac7ce8f091f1e0db62de8e3086ab16fc03942fb84464eda172c2a11f390b8e36e862100c509fe56b895080db01b4100825986865f02036c06d1b3e09649f6920484b30dec8e296f903a614545f1851680db0dec8e296f9055a0964036815f03a609b6ad8851484b30dec01e823b240a35f2036c2a7055a0b7403682d706f60804005825904c21d4492a83752fe214bc8a2425985ae002c33c831a84671de43b58b18840303441bd94cd222907ee396872f0af90786007801520ce4cd20ecc157042a019c3da41d18a6610b20d3c27505e1065ea42875e82cb1dd484281dd035d052e74692831ded050e01e85c7069a47cc17d814a82530e0c4ff4117ab9e5e12071c2dd0ea61d2c18f40d7892212c2042c4ef0a25008601080e305c219dc06b4083aa5e0bda010c0e3055219dc0418c8b0d7a498c04286c3302a0b84156802105ba045c226829108d600cc03692070aee42d4808909720a5045e33b808319161afc07182d70d86097c16e82588107038c1708677010a0b748d8800b010612a408b93e881c719dc07182dd2f2e008409491cd208d04a6071802108d60b74c3740e38de20b74c37800b0cee0214bcb811701c629ec13040e385b619dc16e986f00165e5c079808524b20084282850f032e28ba042c67701c60b7404280bf2d025e5c010878305ce04a465c82dd01c6021405f968105ce008409491bd1b3e045c04b986f028605942518b3f032f08f44e3416582860b7404280e3301e1b7c01080bf2d020b9c09491bd0d3e367c3c183b12f2e12c48c69149303a137460f825718d1050e16e808501c61b7c05f968105ce008409491bd1b3e12a40a1825720c250720a1c69f022e1e0c16e980f017e5a042224129b01e002c06c91d6810b04a407186770d3a0b5c156867105c20a4419180210f061b4416e865d012e40ac34f81430016020c22684a92eb211ac36f8aff010a097c13088cf2d5e56a468396491ad63df411987e10f2a166489594ef30e25e7ca3a4085825219c416b80e30cee050c0058021055a020c2358aff0c4a5d6425486970d3a059400a8019010a02bc8bb825d099e527c29e834f061649520b2c5c905ae038c33b814300160ab404197590952113434b902b0d3a0aa4170829106461b4416e865d02ca1d14954856d023652b412e84cf069e00741858f7d04721f843ca85f12bca44aa0b2c5c905220c8c05b8add0d220d3c12e91971a0e3df4afc90612895050e33b812905ae0aa433880e305ba01d4232967f0d7e498cbac80330f060b74bc990b104fe48a41728e59251e3092094c0e305ba127c04182588233126c8a4860881c719dc1cc80d7849e1bc4010911b08d628ba053c255164d020e33b82d70cf219c408b8083014e29ec677825f04c2149c61c80570b260ef2053c677022e0ab417082a905ae0a4401082dd0cba0c8c05380d7016e4bec5178e891d623a6c757802d269d035e053874504ba4734b7d95e521ba28ba053cadd0235020e33b8117055a0b5c01086790ce20b74258918d0106029c1a78add2655029e16e86710cf2008433b82d7022e12c4041834501ae1b0c05340d7855a0aa433c825f04ba32bc2d6801703f63442053c67705ba19c433c802105ae045c2588083068a1a7c8c682ad05c25bec18680d7093607e40f8805302322b8c05340d789ba1a4401980b7014f57944ef408394f6) (ReplayFast.packedGroup 6 0xa6c3b24757883656223a1c40d15490b3e1678c2a8e7f5ec462d47398b8623a22b1c18b0ac51cde1bd8a348e2f2bcca7346f799024e42320c6410fe51bce0ff8ae0877307b41dc46ed83de2a72375c6eb1fc23f1426a8fd68dd7442c26d90428dc75f0c48b46cb92c62ac2333ca910ccd1b1eae6885f0d961b1cbb5426b80ce5bc40f1826a8daf5a5c4f6454f92a215642a746d5816e2b740df8cde84270fc410985570c66348c39e94388da7063418588da8c1318244a8466592a2051c3324609828e182235ed3d905ba0622342c2dd12d606249ec467b8e3e4532339c1051a3d19be8c684b68cdb4d6c7e742959d261e9c0b582948cd349acb3246659eb201c2330cad312a1139e6808f2a853f139c45d82a3053e3b7a32fc48f09622a146ae858f0b1a07d45e7465b81f219a2074c335066203a2325d2af306d18de2d385ad04ae3fda094c129142518d61818275055d18be33780628c4b051c06889da8c331a1cb974611abee00b47914027afea536c78f80271ef5182e327864b0c9a5eb4aec46099eb20bda089c011002a366c08946078d864cd22fec75709a117c616f875e8bab55ac09145c18c9e1934ab545b5835a2542194c67905e1076e3b585b503b621740ba88ee83b716d40ed832911de0ed616e830486530b6447741db8b6a1dac0339401267a076c443888d012e251440e87b90e2e07740f192d7025a0ca41998d7b076a27022dac76b064616d4a8981748b6b0c8ca8985b52d0e270a2dad56f15320b74483417582ea50022cecaaf05ba242a27bc77b09ee21ea00dd15700365c2c21e92c30935166e35080e68b33464c31489fc8b030d248e1457780ee021c0dc81bf23c6006cabf82bf0bf115d681688b88ae733ac3534571820a4bfa2b7c6e90e5e51f22adc2f72c060cd419490028a9b4fcc2a195452089150e1508f248a833f1c1508f7a8287047c343814288bf176422f43818702201415c453f839e4a8c4a8453585a64dca299c1ef03fe451466d44ff9b620bda228c1472a5e01c2205c1471b6201c21b6d56504a3051c0384161a1ae114485a879306da3b240b0840b09924044018804f020a0bac15882bd20de5c5427f8033239a4bc42268251218913fe3c9836d1d92058420584c9020a114417582bd2e2a41bc15890d7287a435485a901100623d244339181238d114616e836d1d920584205804f0cee19e465c84ff0066624416e849f0952114227fc40b06da3b2402781610f26132433b86791972435c16e865d216a40440189673239657d424f84a908a203cc97897150f3a434a228c79306da3b240b084c92d7624c2205c40b20220db476494f921aa435c8278451089a117485a8159217911461b68ec9020a14fa205c16106da3b243c984c882c3102c808836d1d92058401980f921ae16fc27f865d216a1144b3986772bea2f9c2a1416186da3b2408290a706da3b240b08ea30a81058627f865d0a6a102c808853321ae16fc7a480290a9a150c703861b218a05848c9454d86da4a647644543a1aa102c8088291209e2e8c6f5454188164044148836d1d9200d46a6833700e114fe1b680751d9114d61b694f91d9114ce1b68ec9020a41bc2998f4921ae18742058e07202114ce32e84fe88170db476494f921ae0db4764879320ea482c7a490b52bea16f40158d9d081620ec148854089ff13fc226836d1d9212d4a7c8161a16a1144244829121aa57d424790c521ae0db47649075202242544c281611e9113fe299836d1d9213fc24e92ec89ff42d4228853305220db476484b508ce435c65984ff0846186c42091d50f6614d483782a7055235347a490a707de206a29ad0b508a20a4412882b11a8d13fe29990b50a6a16f422884231076229c41c8795106e210c148836d1d92362c862853f096a464c233845d20de435485e861d15b2173c32f87dd09fe17da29fc36d1d921e4c244848f093a42f4a64904f1c2e013c86a82b30f0a32e229ac5bd08a2108c41d88a705222d84a5b912120de431424e919288a300ac01884508a670db47648d6d21ae43543c990b50b724bfcafa82910a66482c1538f4920de429c0158e308a670db47648d6d25fe57d429a44519e920ab4808440b854e41ba1b6c40b21aa0db4906805f2372114420590d506da48346e7436d8a660db402f84511b9d0db602f914b21ae017c3af8f49003e017c153845120de429c1b690b48817017c228853f216a102c14890d70b6e0094a2b883b055a0a9c7a4906f0a831d94853453f88160a4486b9011291e1f9c41f9613216914f6020846a8a6b0a446e7453380be452a27fc6b10dfa1d9c13294ce88a311343af8ec9216a114429984ff217914ce3c9845108aa42f4c4590d48a6342dc86790b28a5b08ecb444505a9f21d7a22fc45f2a3d14062ed84c11a39137691382252dae48a40e344cf80623a0a1d6c02f005a542a046d21b075a1204836808d041111de92a888488e71bcc37184dc88931da421544478ee61db45d0429599ee3c0c7c282951f291116270937e84fb03e413e442d930218421ffca49077b21cc5104127824e560214bc297269d0e0ec2883a486eb2214597846a85cb10041fe83ff15f909e65e0818f18dd043e178827905dd03ee794904880e7323ca5b40719f3e3eac2de80731e1201c47428bb301f63ea422a8d9d108220ec3f488a705ca))) (q (ReplayFast.packedGroup 6 0x175c1d7824f07460bbc17880ab03fe1dac1688277007e590a1d7c6ef0b8618341d797e48d170a4469443af883a313c62c83930dde170c30685d90bae172412695970e9a4a9419f80030fae360c4ae82850e16556426594f92ffa3be487a903b225e419482f8023054216fc1d78bb5056231aa2b1c2152715116e1a483a488630a4405f829e8007316437784310d16116c16e843125da1bbc2e192b52d260d2c19f8349033a360c847908904460b8417d8a710005116e377861308630d2c2189205067e0d2437785c329f219dc01f860d0156158c88983a2886319dc37785c30c1a10c405897e488630404377824d0b86565c306845b06960cfc25b8431108e2574bf24847a11e5b6c05583a28c5f170cbf294b90c5e1832422c72f0d4d20f68e982f68a6314c403848398c36343a1d6c3ad1ef520d606689748e1b04943864811a8660d3a407c36b069d201619f89b48fff4de440c47fb82de118c0b0416f82c2170c0b747f9876e20223f6d7bd24c509a632182688fc30abc17544e79e3a139c7aa47dd81425aaa004c5d10011044e1cc81128faf106c11647d58142051a33ac9610e16213a317c6750c5d138e1f784e28f9f126c0028506834f069c51d45fd8116024c24d443183f24d6218cc9f711e201444eb42f58f0e17f206dc4bb21a2036a0edc1f903e22d4a0bcc9cf137a27540ed89c48227291c0108a4705c20bd453396f906f605e4111878305b6044c21893950632274c17c4319937a04ec18c44318faa47b4096837b050e0be418cc545063105e6b7c837b05b6299c170822305ba00840e681cf196e05e409691ed05f226ec4e788ef137e100c065821d02aa10c22bdc22305f6028493a4319939e55dc4df42f5948e49341cb82dd095201d405882db05c2088c3c187cf13de15ec18c8f6b142e0bd45024319863229b23e7c7830f9e366c3eac6ad2ba62c849a5457b8af653ac4ea47cf80424b4a3e5ca6914911f261cb924c8f8f02dc0578b2682ef156404e81768b83003c00a825526690c6618c85c118ed0146065805082432034b818343077607bc09047bf9e36308c46e47b7a5221d7a091c209024641623dad4fd214d1e9e95d92e5169a52fc5aa47a5839e09fa3cfcbf30a291e7630084c08eb7157c3ad4799870e19623c9d27501424eda371c6e312a117f6b4286f88bab17542fe4779a38632f4005475ba49a12be111818f270202840e5444b883a093a136c8bf275a0ae20a2c0cb05b626ea05ec8b907460582055c24d0eb50286080826d014202ac170939c815702ac0a240a184da02ac05081c5037e00e405e844b19ea165c1d283a30e92393456e9642889712bc05581bf037209f40508039096e12ec23592450f96337a136c4af037e06e413e80a1089611ac05081c504d9112e05580a1037206fc01c87cb03ea349c66f936b092e4bf422580d114f512be37784ae8ee3452418244af895e19dc3b8839330a91dc61a583a0895f02ac0df81b900720e947ff813f04124b14a1a40ab8ef206fc46684af233602ac04380af0142071433b86130f261dc425b4779837e2334257919b015e02ac04380a1038a502c0108793096d12be25781bf037209f4050853d0ef11e4e51d83048ef302ac3bc84b7010e02240578d9b0f260e4ca9483048f2702ac05782f08ef312bc05780a1038a1dc667a8be2895f02bc05594cb010e06fc0dc827d014207140ce80391c9a000a136d40b004212ea001c8dd1cbe3bf474f8ef91d7a3acc0018ed882bb008413640a1814206fc01c86f10a2e14540ae834b19be052425783a505a61274ab544af8de20d2c6cd8039017a0576bb880a1814205741a58d26814302840dc8b79223902860dc81bf00725d9405a82090ef2382405087930a161e6409f970b095e1dc425a479987425bfcb6c87ec8f271de405a84bb1c121de4170877081435d943bc81bf0372082401c811f2e1612c405797651c1202d405081bf0372082401c811f2e161de428584af2cc11de601c8509016a06fc0dc976504121e6417087790f251e6601c8e4d0a1a0e9409f88e32eb51e4e01c8e4d0a1a142405a81bf03725d9410482e105a660241d0813f2f551de608f97aa8ee300841d28add2cc112be17084b487975f9413140fd8d1203f21d4c1890d4d0c263c09212853727bc50b8a4514420f2c987426fa1ba3a6c1989076840b08147a9401d86920c8c6cf865d0ebe002c8de829b28d60d0c921869d00260074184826f05620b9c189c4af238a2aaa184d1bd20520c2479b8f511e823d84a6843098e320c240b58f148613115432e8c5485370d24005829b05b612bcb7c892f249a3e0a14dc349001646f41918d9f0cba0b9c15885c728d60d0c921801304de0a6c0b582f68537513418996b504ae513cc08426f9ce63a047388e6b1cda399c30e829b0752043426d969b04de39f473b87f919ae20441848e788ebb0a94a3641e183c24fea1efc3e107be2512167c75d059d150e2a1962c8c4b18949cb47138e264a6a256c78109590d960fb83648ac707dc2b140918c4202422eec0f9248114de0fc8536888f1ddc22343bf8bba0efa0fec08b03f9135e01884d6832f05340cb43b983f20ee2376c1ff0dd9170616e85c08edb0d2c0a38b3b0de202c428a92332a460e840b18781242650ccad1442d88c610b2290c77b0a411dae46a82f08ecb) (q (ReplayFast.packedGroup 6 0x15f2118c19d1c05065603d93ab10cd06468878cdd032218140ca420b8d461cbc3968ca682df26242538547152e588c36c898882b735d42f786ca81a74abc17b40ad806a5a948ef406f858230ba034c2d3083628e2031c6290e650096094844d015a53e4031867700de170c95280031b060584069820b004a01a48178d5b1fda0fcc8028579064a0bfc4258445206d01a6094844d1b0653e4001816101a6082c33b85c300c64a9403780ad004a08c4011905f02b61f9c3d4806901ca02b40b7943484633b8c77e8e9f054258820b7d4f91b06000c2e180630cee4a940b0820b00de02b4094844d01a60094158816f1dc63bf47548e9f1dda00c415085bf104d05bea7c8d830006170c0318677254a0584105806f015a04a422680d3004a05bc7f68dab20b505be2e180630cee4a940378d83056253e40018161041602b4094844d01a600940b7823122b630ec0b58fc8846305843ef815b1ab505be2e180631b06000c0b080ad07e605ba0adc33100464ee48829110804b3b6482a90f921c243a482f85d3004a16f480d820502b605ac08082b105ee2ed4148919c841702b40318231274d056e102816b02020bdc79382ec81a7360c00181610252113405680630cee01bc2e192a50bd2034c100815b26e226749d38cbf1612260c58385552136555488c90650c8a246a0adc0d326f2360c0018161015a170c0318677254a082c54a837306ee056ca5d420b9b06000c0b080ad29f2018c33b85c3254a08c4105834502dd08c6056834302dd082e0b0834f14be082a069c5c31b06000c03180ad04620584069816e8463360c00185c300c605842b980ad00c649740b7420b817605acc3d40ad815a018c31780630b8619dc3068d830006107c2eb9597050a08c492681f1049a09dc39c806f096e46342fe82af2486082a13bc0630cee09342e1959700de5e0c25b42318006360c08285f08417073c33041a7839e33e20b7c67700c6000c2e18705117104a60318d34815b000c6c1850480c719dc03140aba0fe204a04ad889028d018e03182d9015a025409480ab02de1b9c001921903da49345348a470e1e255434e983914ba4e8c3b48a192f7605fc1ee93b282df018c16c86e7015a000c90c81ef249a02540558d830b8617a4307831f1dde1bec523870f14162794528869d0802191435d844914b9018e04a8129000602b416f924d0976180437380ad000648640f8820b012a1b742f48a4702de1524031416f8bd218840b789e32aa905be328979a818b04dc09d897a815b0d1c055c09502521b74373800301561804ad486890f2e5df405680c505de12840b793a303ee5c0c6e4974a82df30241c8815b06ed031636e80030dce0314afe41298006360c23740c58dba1b9c0018d8326460e443af921903da4e8a056c6e70dba000c05580950c0256a4344977d0c421e5c6c182310b860d0c34e9465061a31840568bad14d2486417581ed03de0abc9eb97030e8a5872056c0950dba000c05586012b520d0c34487972e960b9a055c0030dba360c04a86e70b864bb470b875f101a0ddc0fb81ef02be056c055830b068a486417780ad29ce000c6c192af0f6902ae00185c31c2e183c40686e7063e43643858a7a812b1b740018d830b860314055809525da385c3af8d1f101a0ddc16981ff16160b443b5827704ea4cd46b5803e812b170c00180c5012a02ae93582c52099025606280950006360c36e85c117961d7c1698291241a170c30080ab089a20243f696af0f3a0c8c3e3856b255e153cb024095818a53e430081290006360c3af80950b861a243cb977d24d60abc38985fa812b000c6c1875f0c0204a42e186dd01561b9c1b981d3058a2d0404a88b50a5a0aba094c6dd0dce000c2e182e30c420b14c4b40c58006360c0b780c52f7a202416382c5034e04a416985048253481c16c40c5a9f2360c001858d0dce1d7c06282c516825a3c45a8017064214041578f33069d03162e186dd02de1804055858d0dce000c6c18477018a07fc07082bf058e202445a84c10df65abc0948503246a2042094cd83000619cc3af82af05a6025c17285e90b4204a4b468a47140e53543b4864326da10ac51286bb1401168600187fa88ef000c6c1875f05a605bc0d3920702c1069e34b98390f2e1cca0b7c0031b064bb43af82d30b86347c70b816f034e12d20b7c0031b064bb43af82d30b86183c2ec8d1f1c2e1b9c0b790d90d3a11dc2d085ff258105be0018d8325da1d7c16985c31a3e385c0b785c30c1e17643738d8325821cdc34e84770bff467caf2988909751686001816e8b1b360c43a82d3068f418416cc0031b060582127c5ff1005034e1a286a481571a5493588128007000c06984a91a2d000e06980030dde360c2e19597049a02ac16c8cf5273a1982055cd830b861bbc95280d32b2e093c1a38cf5074a0e8c3b5833f03fe02aa1a3c5c30dde0934069959705b3163439c8c42849f034c2558d1681a71bbc0698349029a116c170985481a7345c22680030dde360c2e1824f05ba041438692a50c1a175c2ec82d905225c2416f832306960e8c05580d302b602b401f85a10c950b6612786ef0b860b74acb824d0e9a4a943868d830fae0b641d180ab03ee440416e82d912b20d1c61147d7876a093e33b824e875f2374a248f1a849f31641a5833f0dde170c952860d2b2e) (ReplayFast.packedGroup 6 0x60b41588feb0c6648ac05ac69d29c1016603c869d0f3e568a00dc0b50036073c2a2885d00f253ec1008fce8037006c42e80792fc1006e012834b10ba02d411080a5003649d4c21401b820a045c067801b014a02d40c880f710ba01e462f814104f660748aa80592236342a0a0c85d3085006e08280b5032203dc11095fb05aa01e404285130e2e301c4d3818f22c250cc00d84b0822f217416a82dd069a5d2a067c85d00f2033c06894e0819f033c42e8140819f128416a885d05ba075406781730bd2128442e82d500f20a9c1a096b530e24d6c16e8a4713c6045a067c105016a064442e82212bf60b5403c82dd08d6033c28a821f06920a9c1a080a502de5ad48e2878f190e09e45a1421f89420b5442e82dd03ab5d2c13380792c69033e42e80ce832308ec98840cf820a033c068846b028302d4250962b00f253ec0a081d5073a6074c21827b0321075603c94fb016a0884250984324ea564c3d5856525024c1206ac07905ba03520e9c4f319a1053e100941c826b053c250885d0269053e25080790d3a053c0e983e702e229720e9c14f0942217403c8a2882e30b7410f83e7148e52fc527414f852226ba067c4a1020e040442e807905ba053c96986f102e2271c34e82b5019e04d20b8c0a529f5053e28684a10202217403c812d044e053c0ea8294829f089c096850d10ba01e41a483410d3a05c4bce82a72d6a074c0a78e751625074e16e8b8b00f2503cc3881d282e3089c2508101141e464c0b842278942217403c820104520d04113885d00f20a9cbf096b5308508a6250810110ba01e4114825b138d0a56bce825b85aa599a114c2010522128442e8079044d05c614884a110ba01e40b881d50402089e16e8a4526b628845238a3f220e5d0a0eac4630d3e0a4422c810110ba01e416e82b711be1b94b9881d50cd905c62868141025a1164083810110ba01e4082834906821a740b88a0f214220345a18b13288a0ad40e94171820221740b890a1308a41820b8c85d101a41820b7c50d02c605040a7812d0202217403c82dd282222e40b887c1105a222c29987430a8a2d242c28b44810b050407b810102de0214299416f80f212c20abd88d297e2b1a09ac07905ba291c514930f149a085cb1e4129a06655847f7412190ba01e4c1640e3826a254206ad819019f0a446ab40c1820201e416e8f1b02de01e416e80e5055e0b548d4983b1315027e06084d080f3629403c80d50956089c252810505ba038c83091150bc2568404f90c10a4e162c7588b8b148e288451f89e11482292c10b80cf084e055c22b918310e21154414867b2205027e03c84ab044e418416e8d83013e184a07dc5ef1491038ec52807901aa12ac11384a505ba288452392d5106220bc43088af147e2784b7796111482058428582b281b3412c0b0409f804a149a03cc0030956036411480e32dea03ecc5286c10f0a03540808227094a041416e911b180601e45dd84f92cb64a1c94a85210a6e539c2024079a236572436080e5235a3d94803839b165e07dc1a4869d0696539c01f902b2bae579c2b596d50e2a01e404f80d281f7000c11480d901c61e1406a84ab094a0414517911b23220e5462440e38de2036611383a506460d2406c939d0b160b74255861301aa040425280e5039e0c141579193056625447b691331669036611384ab0202035417383a506920c8c16e8613094a039415791930566262a06ac229020a040406a84ab01b234d407d80e305aa089c25281210ebe162c2c886410a2e62ac45c82dd0a620acc9f6901482430364071822901aa12ac11384a50746048428b816304b50486080822701b20e941a48f1b01f5036607d810502020b5406c8d1f1a2a3c6a06cc6f10f0a08a406a80e30a161fcc2c582d50956089c25280d92faa04a409092430a6104868509061024230e2094c0fb01c6041408082d50956089c16e895920160446be88a2e81b31bc4071858b01f6041408084ab044e129416e82d5045203543c2850b0fe6044401f8531052a4184c4a81292e62178406c8606822304b416e8a471442290451781572e2e4184c4a85e10d863c84b98834506e503ee16a89c681c7041408082b105aa12ac11380e501c60b1432b865305820a6c4e38ff31d2604443d1904901f63c5a14dcd15248621d4bf7858b222a1e9212dc5910de2548c32083a30a2e0cfc36683ab06f1075e27a820882df05bc4e841d385ba50440b887c1105a10545a2970f168d02162529477010a03442b2408598be1294289816309e6041442e808528ee151456284910a5e11ec37a898118ce481c83b8e7e8317074c110825b08b20b9c06a81d70a2613cc603820903160b7c21e981d05350b7e22c84b084b721740e9c76d03ae116428d851309e6034423097270cba0084921800b2d5222cc8a781d305f20d14a89859d153e397c55681151565075e0eb876d24990786050924c83af116411281d703c25dcc69d41e183ae0b9c11284610a12142c279820925d60e9412d41d785ce062c0c6845905be142c0eb96e507460cf4c0e82551c9d075e0c5818d0376116416f84eb09e2142c05881d70282078445c944d21490b7e1738ac1051a16b49e141d78a12142c0eb425b85ce0354070825b05e10b66b7c82db2b650936043824c84ef107420d8c2f057e0e4c54d424d8552294c1738f69083a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c22695e721ba1bc471c816e808701ec2de8043275d035e0148cc92155027e7aa90e5013e035a03bc0a100ed027e01490ab00365c1c01c809f05ed035e01490ab21fe306480f8ffd01ae0bdc13d80d705ee00bc83d84d921e643dc05480f906463fe47cd40f9a1fe0a5c829865d2962437206bc0292156028408d40a38b7a210442c88ad1b5a1134082402981ae43dc65580a30b16006c01484bb09663dac76e402980520bdc232816b1db9035e87290ff0b7a00a417b802f0036407c19a80f91eaa028c2a191e720a61f7c3f387e3089a13648c387b1114e43cc87b80a914361a1c2c58b0321de522437680d70976124c27686790f9d03e687b80b921f600a417b901f066a43941bd801b01f20c0405490dc81f31194a5891b7043e581a05cc02905ee136c87240a380520bdc89981cf12a101ae2268dd721b9014e02995e68053089c87f92430052439487b8e3f009a44ac029c10321b9013680f962100a60c0201ac03501f2013403591de80a7014c7fe40299eaa04b480f90ff0a9a00a48728bb10146092ca6b967a81474374af390af020644aa014d4a70fc6229c3f387b10fbe461c2df802921de06d403e861b0146206c4c291e50c7a4f2410781810c8606c49fb916480a7150c043901f05220c8c13c80390fba42ac193909923c60ee43f8815f16f201dc05c8189259e014c303936884f3150c80f82f71eba0a4419a90ab0646439413c828e852b306c9cb428f862a07bc03c827b89b643ea13cc689259e16a460d86a8849b00e42bb423b974e03ca0fec2bd1f7e093204fc01b055243941d880bf09b6136487d90f721e64a1c0e186f10d0e027c2b0852b297218540fe4227a9ae43da10fc21f047507565c281d51275087e10f822684b74e9c90392631871095610e938f23b508ee259822988ca0582113c4b32df235a2110c2dd009e44a472d82d717ce48ec1a7932328360abc2d6830b051d087e23284b283ab2b2c39541b798c214c20c8c2dd1ae105ce1a587dc82e300d43d7416f908a055e9cb843e82a70d94923820882831dfc2cd412588060e02091cee5223e1154a4a41178ab60b2c0388337065a4002083c15102a61e6a082c01b130a59c48f2410180360bba03cc01b186a02fa02cc677036d006e42e801b312a016442e80790cd903de5cf8720819f0c0c17b405980b2006c067970901a2006c0a380cf024a0dec42e807901ee151408082f70ace5b049574101818a53746d840f781a2006c3bd885d0e621c2c9578608819f006c42e80cf274e0164052801b0cc9033e02c80a510ba006c03c9895019e039640080e48183568c2814059818203dc068805910ba006c03c895102020e24c1292bf14e9040606080f701a2254402c885d003601e464881010c1103de02c807901ee61da080c3df14ed03de02c801b060d03960a380c500e1035628c816080b3016403c885d1689016642e801b15ca030408b80d1022e03043bd801b10ba01642a281471b621cc433a82f680b3313408b80d500b20864060871910ba006c2c3888b110e21b4910885b01ca19d41e983eb2d9e41fc24c8db109be266c0ab896f26ce3114a1040e590ba006c0a384fe81ab217406a84071691035642e801b0736217400d92070182217400d80cf81a2102a060c85d003601e406780d501ca609442e82dd0182006c572928b13e22d42072c0cf00360e2457c80d507ce033c1c4885d003601e4c2640d58036033c02c838914e9033e42e801b019e213c30440cf90ba01e416e80cf2822039406a854501ee53744f88b4b168e2e7c97240f7968a03dc5c340d582022174067810700f203540e690fd031e5e8207bd4dd17064fd433340e5819e217403c8aad2afa540a067c1070202033c42e801b00f20f3493a85452516592a067c0e510ba006c03c8f3f019d039600d8a74819f607c57283e715f1030642e8a2c816b113432f911a8037033c1a4801b2e9202d434e885d000604941bd807902020b54c1d80e5094240f2042c13501a5006e42e80cf000602d4092834906f61a7400d832300f2267404284a128fe0302042c101019e02d434e83a3019e0d240428105007e01e405a81250d321a7416e80f7020e0c142388e4f02c60eac12a8122826b04dc4a84085816a0d2cb2c808481cb0c8c03c82dd01ca146cbc041219b5a48c473740cf824202d4b2c80ce82431a7405ac01b12a2292c05a85572de62174510411790ba033e03c94e0816b01e4522405990ba270a00dc2dd0036217402c910710ba021603c80b480b3033c080808506961a6490294e7024e016467240cf819e0884042879300f20404969833d2889033e042837b003601e4a269500810b033c100801b135e0b7400d8305022e08640a0854501ee040442e80cf0402006c110810505ba347c0908a4725a6301cb0f94bf010a1cf425087a7139205c4510411781ee040442e80cf0402006c1108079020a045c68f816f139e2d5c9698c07026a02120a0c0cf00360804110810124ea05040b7c85d00f20b74523944d144e297410b935b0ccd0506110810124ea033c100801b02432174a2697de819f033c00d8101141e0482067c01b044201e408282dd019e217407b81171a3e0b0415e84630eaa291cc1697c5307e1a74966922b041218cc22f97b4822f006c1da40cf803601e408282dd01ca291c42e83052e62) (q (ReplayFast.packedGroup 6 0x1134655801b2f2e09cc12697b71d2a0c8cc0d427384ee0bdc1398ed084ef0bdc768801b017e0ec413b8561250e136476b4277a20e3b7a139c4db1db506960d286f11db106960d28e99055a06946cf8e98834b009413b827303661134010801b096a12ec24b8495034a4934656876a84f3135476b427780420a444704273ac423b42129c65f1da901261a9804904a5093e00d82f08477490c17b41b3ae323b4a0d3d4ed3075054e15e8fbf05de0e4c20d841d0592177c0a9414f8b76523cc438e70813f027c43a814e813f535c04f8051138e0be48de800a813f1df46c1804500a24fb46d0946b0016003c04f8bcd0e5a073c0d3894515062b5a0d3c00b237a011402882dd141e24744c1809d0039027e1a18da1001601141738257098e1ffc2c59652803b00747b88f3d013d011602282e105b6069c3bc8da110ea002c34e83430625069e16d82e1008a533402881b30ebe069c34e86df1d6e051c40c828905f255944a582f6834f0b8402281b30ebe0b6c92680510efa08ecb2f947f1556116400591bd05f2093cc0682d92a0e1cb40d3424f8d9a34da11dc2e1008a06cc3af82db249a5334028877d272e145403a82b705f2081c14582892a860054385831a8367535c170814f80a24402022c2e11a2a014433b82db138e106c0a7834b05f2274c8de854d05ba19744a8813705ee150402283d909a6285c2188d710d09053e0288d1505f2053c3be8295259e0a2434695a6829f192407582cd062a569a03ad51106d9014633b80510066053c16e914280a3014411d853d004212a417081b30016201411d81b305c201d4338872d0706002a0d9c77d04760b5c0a782dd00a21d1403a84a9268e0c6a06dca4528ea23ea028c23b0552014403a82e109462c0c010814f05ba1d148e6877d05ae151404b80db0366002c3968bcf22360cfc814894f1492287cb188a1483671cb418d40db874a002c9d3949b22361142028c14f05ba1d140a780750ace014411d82dd0efa0b8415480210962473416b870901b60c6c350800b204e0e8a028c77d00420b748e68a2f04760b5c028870901b60c6c00583a10d9a1444653911a80a308ec16e82e100420b5c04b81b3049e09cc513805111ed09ce1c58a48849f0c644fd41b384760b74170802105ae01d42a28097036627ec12794dd0ee6110a127cae700a224520d9c23b05ba0b840a780750a8a025c0d988f705ba025c0a7802104760b8403a854505ae06cc5138051949201444ee41b3a9ba2554a6e971f07c2104c41887d1242a06cc0c089408477053c79d415d8bba1d7a0a7c075037a070c13e8075029e0294170837b0162265a0a7c0210ce2053c0ae82db06f601d416e8d9f01621af404b867703f608ec28d83af030e29244e7953b11dd08ee16e83b12f2e127c020846b2fb6332a0aec67700420b9c327814f00ea02c40ae853d0962038461a83a309f607ea0aec07505ba5e5c0a782e70c9e00840ae80b1031226d20aed45303f5053e03a8d9f016206f40e194cd001608ec0a7407590061ffc385807502ba02c4a668201014a367c611941c82bb0b743a28bcb05ba1d141278273008202fc16b807510061c24005853d04ba0cec0ae427385ba1d1412780bf004209cc03a82e1239a002ca4d8a2f20ee446ca3f93a6849f01d4401824f0b860edc8e68f4e84e7009403a819105ba02fc17088030e1612a4005949b049728bc118d2af21b901d6401870905ba19dc0108075255202fc32d82d704620cfc943824b0952128c1399809281109ce16e8075017e0b8401083a284970b7403a88030e1202fc170837b265d08c616e8075017e0b8401083a480eb01d417080b10042538203ac0a1211e0b740c480b10cee008440187090ffe1c2c9bc83b118462d3c118824b00ea4a1cad1853c84970b6c16e979707424e941bc423190061c2c3ff8c2305ba062401082e703d30e941d19251098d02ee385880280eb51fc16e807506920d2c46e82e11cbe02ea0dac92d1312243485d81b503d1061e0c38aa0844f3bf415282a11cf6367c74f41b58766545a0c3c01b12122a8c72f818683633adc1e7415f803623e2099c5bb0b6e4082097c9cb0571020e0a38082821b02c4068851a82133c447a5816b1cf9035e1d280a48173006c25d404d803612d2022cf8d054a3c12021d80715fd00a626c8ed704e63b62006c2271dba027c04b90ff001a150c80f80b921f643941aa804d0fd2579c86e858b215e028c877400d805242ac664804320ae00a48558349017243ec87f809f21ca00ac76e804501ae579c86e858b215e43bc03e810901461ecc006881b033a051c09982f6821300a48558105869203e6148939481af010c82b8edd008a00a4855834921fe027c872802b003636b441b80f90f22042406b82912f9247b411f939304820bdc00882c10b520434146909907763ce413b83290af9035e04f8edd21ca43fc6d6804320ae03e441b802b008a1e442de80d7025e4eba07cd0e5013e43fc6d68837108601f403d90ef20f6464ca378489299243b206bc0292156027c17b80d700f6389483d40d785ee00f4872809f005242ac87f8dad106e010c82b8045069200ac2de93af04621e42021c02921560d2405c90fb008648dc2d38cef2332317c0a3404381ae3b7404f90a120f600a485597c9069202e487d90e521fe370c17b8cf1001e) (ReplayFast.packedGroup 6 0x1a634e86990e5e53dc367405586ce0e4c185404b8096008c05480b10d321a84001805100aa093c1828781044649ac03483b301c206f439681fb186a02e427e958680d301441d740558152008c19f86990d420d2c59b80b7015e0aa403491530256005c0a08055087a110461a9229018616ccb1d862a8283454c84585070e0e1d649bc862b186a5c2c9144069815202c4011869d0d320d2c09380692db65382034c0a9016e008c1a58b370d32070c2b08c3509a2005c03484ed03f60b1cb1c837680d3008c34c80a90ac2134400b833f0e5a049c39781c3059e393c1a58b37186a014400180b100961a741d18069248a02e2025c0a900460cfc34c834b169e00cc5c48b370096049c18f404b806604aca98804b186a4de2054c65b00461a64a5780a926a213441a486a106961c640a0872d03d20b7c0a585b30c2e05a40cd82911a1e4c5a16fc0a90b16050214acc79179907a60118699295e02a49a884d1069605042c58ce48337133c26b83ac82c7136483194c9222d052e3bf85ad165e162c6624141804602a43bf81691ca6000c02881410e6216b407a839319ea1d5c2848655009903d619f869d03d20402054c14b004605a405494af067e1a7434c86a100a2040414a8e4f02c608b41618257119a0b7c2d9819b01ea1d3a14ac14b00461a741d1414b804605a472982b50d42000c028839305a609740a582952496328c05c429580a207ecb1c814e829701443a8875926f254fc2b3862b01eb11e40a740a980460cfc07a402380461c2c02880f503121a24a578169063a0aa493b81f906be02a4b1d924b061502a601180f5031252bc344831d02d20aa466e81631e724a1c8d680a90a0d03d638583c327b2394a011c051076a04043c083b5052a0ec4a5794bb01ea0ad4148800300a2306420d865b24660edcbc8923f07420ee483f8023250e40940a740238da25b4c0a593172c4e008c2268f631fba31ec7c543b98d36000c40981fb0caa165c0a743b7a4661bc41d08e4f301259941db43b5876a0e6c1698294876f0a1494343b5852a0ec4a5794bb05a6058c9859523200e25cc24c43b181a206241d882d326150ec606880510742062472781012f22602418485af250e005c130429580a205a405883b10ac2054c908814f052a10cc3b843b187620eceb1d81690142520c05880510766126c21980b8876705a4028824f083a12bcb5e43b180a205a41d7c0b1029d054e06893968037006c0a940db8036036a0dac01b036901de00d807683ab006c0ea43ab803610c21d4c01b0d150e7600d883480d3006c034439180361b5a0edc01b03b50e2e00d87e08707006c3374381803617521bcc01b0f6d0dde00d84bc86e7006c472436d803655aa1b2c01b0dc5043e00d810e86ab006c2434189803606221a9c01b08d90d4600d8452868f006c59f433d803661b2197c01b218d0cb600d95b48653006c868408180360202193c01b16150c7e00d8ce68637006c4ba4319803621da189c01b121d0c3600d90ba8617006c3b54307803630c2181c01b31210c0600d8c7485ff006c26242f1803636d2177c01b2f2d0bb600d890c85d7006c3e942e580363daa171c01b12010b7e00d8bd085bb006c47642d98036239a16ac01b12450b3600d932a8597006c72f42c980360ec215ac01b0e890a6e00d9562852b006c938428f803612e2116c01b04590a2e00d88fa8513006c479427b8036241a13cc01b120909de00d892a84a7006c47a424d8036244211dc01b124d08be00d89348367006c49e41a9803623fa0d2c01b1205056e00d8942829f006c25b412d8036242a05fc01b11f9014e42786750e6101266118623130d010689e8c0c80534b2474e843717190016768800500a63a640148d6f05ed00a6002805300523a62002ced9009202fc096858b00a63a64012800d0b72010473881a505ee136476b85c70ade1a1c0ad80051dbe459c76a807d029d069602992431d3104b60298e991db6136c26a82f702863b5a05fc0531d3208ec0ce804900a63a64012800d0b720104738812d039e136476b8687017e171c2b780052d063b52002d0cb0009056e22690dd23ba13ac00b81a8829f186c41b883b230e229c23a91950a3a52ca05fc44d0b964372024c0411ce20124756829d1dbd01261488ebf00a63a6400d90a11d4e002c76c804908b202fc24b84950976164c2c8858b0c8209e476d40bf88b20132024c025001a014c74c80411ce200ac2dc8ed321ba108c41b915b009257bc75d835124de0d0c009914680a70104117829f0082009405f8edb09aa14fcb1080531dad02fe76c8041004a00340a787e91ce2162c76f8bb10146113412990dc8083010414880bf089a3b4465596211d3102fe0d28025001a0acc020865d1dbe0aa4756861d052232ac74c80bf064650ea05fc04105c2069405f93a71d7d02fe02082e1034a0e92020ccab1d32069400d8041064602fc0ad801b2f2e01041918cab034a1f741268ebf1d2a54420adc2f7065e0ea475d404184ee010476f8cab034a0094006801b017e12ec058815b1aea27440d98e9484ef197465580411dbe3a6451781b31d5a3a54139c61d287506ce01281b300365e5c1268ed12bce0bdc26d80a91db50106012800d19563a642dd844d04e6197402880411da6173c13b85f511461fa49dc8ed084ef0c8c0d286a684e7))) (q (ReplayFast.packedGroup 6 0x114083830325da528ca9280e90d8630e401085130676471490090db0e2209645fa9793007e1a42074d24d01d1041e9268107024e47145348345028d049e07482e10171041e08382e1249a12cc0d74107a49a02e2074c51b0605038609380d1974e6072055ccc313fa5b3410440839a6a446a040c6450196100c10e95512e22103cc46841103f2221c449806100ca488492488bf0c3a01ec041818301025e1a041c4290656231408387ee8103032c0bf817b04d9014e51d8100807700940408053010602ac02980810d3a020c60785a3283e33d41d8803b01a21b84b1d8285212e3d8c4fa89f7128e152c7ed40aba4c6492a041c05301061bc492680b900760ec412386df0ef61a6c02980ab0de2493440980e92a2a020418781f1050a126c4cf91370b922bfc06886d1089a1434a3980e081d3014c378924d03610386bfe80e9029502ae3a980530102492a029c3b1010203440fa870b01c21a6c0fa808100a60ec401d80830d2a1a74378850f0a1651cc29880ab0202481c2f0899881571c1c384870b0ea602ac5918ba50936164c6e88c210e6d02ae12782af01560bf408041f5810207d2029c0530363020c0a740538362020c34e80d100a602e20d8c0810ef61cc438483b10106020434e80d10ef608b40808a651ec661ea01dc69b0d3a00ec12240e7a7de3f341e3403b8ef6020434d8695002600f401d80e70b92091c06886d10e621c2426886eb0a7e39244a88f0d2915020e34a869b25621fe40228247010203443bd86d101061cc4073870b0b925ff4957800d000a3924871408383621a5434d92b10ff2011412380810d3a034425493710a52020a0d8c6950d364ac43fc8045048e020434e80d10dbe1bc40298aff1826002c6e881b10462020a0d8c6950d364ac457f82470de21fe434e80d1008a014c0058dd10dbe0204bfe812303625f1a123d4d7010258ec068869d004a091c0a38bc519921decc4c870b14da4bb4040844d2cf251cc7748ce5262e61ec70a82a13066414c88442478d3a020434a869b26f25c02040c69d01020344304408181021a6c34a8247062e1a740688147256249ac080869b0d2a34cc2ae906d02764ac4935869d0ef61b44012924d04561bc41cb825b07023f7c7ee8fd10bbe3e647e985b7009a186c7c58681089a0aaa18bc69d13dd096ebe6831d29d20db463940818102091e3968bc515fe058418b869d01a2096c0a3877b0e5a011434d857d2d0a1afc57f8c390d2a1c641238951178a49344048aff064a04dc7ef8fdd0b6e053c24484790c563f44729871d1e1d0c9614883a930560d948e18ae882cb02740b243178d3a03440a3877b0e5a15f436086bf15fe30e434a869b0766091e1998331064a3e647bf831d062e091a1d9d6490d3a03440a38f6313e63f4c25f89f484b71a74396877b10122bfc5e2825b02c10ec634e80d1028d0ebe3bc830482b3113c0ac402980b600a21d6c2a914a50df60f786f286a315fc1a8431b8afe0c6a1bbc5e509ed0d7e1ff828a86a701948b84073853a01ca19ac4390af90c3e3bd87408507085414142df861e3fda16cc45917b90b3e24f8abe822b019c08a420b95965bc20ffc6272f2507e623495c0835f144c3af40e586a60822067c1af03ba4f42062c6c12b05014e28780530ada1b7c28781fb010341fc8b7814e80a71ba4378845908c6143c02980c5019e1aac04088b4819f1a544cc920701ca102a062c14708ca1164231850f2ffa033ca0882d9018a36c44b681f90b05033e3688fcb1f863a3c6f08fe080a7051c37486f108ca1164231850d0a1e113436885ab0b8e1a6c0cd805303fe033cbbd82e909963f2c0748fe10b9e052a0ffc2d9018a36c44b68bab03f3223440087b902d621f2029c50f2822119422c84630a1a1b440fc80c503fe0b5c029860883ff36c416c897d2aa24c3c907888d109e18d43dc80972df907e606781f900a60bda0fcc29104ea549c1748fcb1d1e3f84b6e8f8083eb1dec39841e9a12e42020e1c2d10201054e59b850682973df467f86ea8283445413f40f58aca48440a9856681d303a407a90130666407207ac337066a42a2074cfc31f0203a40384083a6e202c4041895115da0f5459440ab816249346f182b50efe02249a896bd242248a460f85ad272e1b7c36180f50d2a1a6c83f80ab0dee1fac88d412ba422267c9cb86e10d86493407ac37d08a1030eb8981f508d5012e02a869d0096145405bc0550096000c02880b10efe0ad40b482a9018602dca29857d01ea0e4c169825c81eb1c1c07a40b78006012c02a869d0d42145c22c80b6818702c415a86990d4219a4b1c95eb016f1dfc2c58069ac76341202ac0690162196c03480b1056a1dfc9a8869d0d321a841a5804b0006014405b80c3025646340a08c1f1a96124c02a414180d24d4405880c3093a000c025834b0d421a6434e82b50256446cb9c8051016e1dfc19f849b229207e40f881ff2072165c3968c951ca62bc4c02412b893a02c4105937119ea03869578ee8818701a405881690522012c34c935109960cfc1a4832300a20134914844d0552420205bd2672c720132034c6990d42000c034803300a2053c2b88d33231a47e45f3831f089606f4682406980961a64350834b0692000c0288719033602e40a78d4508d634cc21a80c30b66185c03486192886339477482a11a1d) (q (ReplayFast.packedGroup 6 0x45cc2e281970016004430585db24b610b201ec11f001625a48c9801d002e00f4258924d0db600740358a9e807b047c005860b12d200f43af80a72f9e007400b84a90192503407f95dd1e5d032608f800b0c1619e425497cf003a3574064856d01ff00ec04f40c9adf260b48288c393021029e33c89cc807b004c00c93f10485007600b80c905f20a446d0939505220074008946a803b0a4407f810702221d7c005860b02420b9c00b8f4501925f44507801d0486029c2d48483093e4b0200ec10702220a443af800b0c1604843c180c9002e283c007803d17f237740e7801c8243176c8b985c5002211ca088c0c901fe041c00b9115141d041e064801705f2032414880170b020d240a6810681ff032414880170cee03fc17c85810692041e120823f0b520044241849f091e044207fc0c9002e0be416d829101fe127c083811f899216a45c48482820f0a4416d878b075e30340648017141e19dc00ec291002e0bc400e40ffa5da00fc4bb40c9a3260a449398ba50e2a032424f92ed06f61d7c25182ce81930a44bbb82db1442464c2519876815f005c15740a3b01a53cc12e4051819203c2018c03b1495005e00b80a3002e2e2482091d6802f19dc00b4021852a0b4200bc02100a214f400b865d05ca00147718efd18323a7c01882a1138e0b8415483a51d660c8c14b4051802e0dec07f84a930f2005c07f84a9093e025c16d82e102d20144257854501b5014607f84a900a25e8402880ff05c20b6c0b48017095215942bd82230142423c4058d9f00423fec05740ff804203fc28d4103a0f23a6a07fc021002e03fc6cf82e108b503fe2c58593145e005c01080ff0142520c8478c0702060b6c1af410380420d7c1709449138e0b9474a40ff945e00840b482e106bd03cea3d8ae2815f014404b89cf025a051455e93d080530c4c16a827907a209ea00bc021015e5be400b80290952127c079941100a2025c82882e316ae08cc2c4839d1126288c20b8a4e81e7005c005802905de03cc2548d9f283900a600b875f001619dc6cf8051012e03fc92684a300520b9c15e834720ee08f482840ff815e5be488a801700160b9c15e8d9f000e03fc506830c815f05a400bc01705c20b5c0288097015e412c24f84a905c62d5c119831b073a0d440818ac6815f002ca4d8677055a0aa4148865d1d5e3ac474d826f04e5005e01282ad0016526c83b829112ce005c17082d700a25f94353825f2df6014451784a914422004c3840178cee002ca4d82e1055a0b5c00b8cef04c21b54b524017a0ee0a444b3800b0bc602bc00a801711c60b32057c03904ba079c057917b2be24aba070c71f10020382081cacd103e2b2a074c64726664c6c15c40e1944206a45c3803b10e62e1206fc24d284208ba06ac10d0962601c16740a3843e196a03dc00700e708a497640079d823b3c06a9243000e0354a658e97000a0a8401c80731d96135407081611d8e04842d08103023e41dc471917d20a501ce051807b00e5028e06a814300f6001e74b800701d101ce0b085a100e63b14737802b01aa16f42c580df089a41dc00282a501461ecc40d819d020e1c6438e84891e9a002c14741078b423b34763861b00fa15a484f851d1ad64f2475c918710ae1a0445287d90bd64792039c07328de168483b80df81be0012074ce6f1d2e002c2d094a717621f7c2269077230e03a402640df9cde0a946a9924301ab01c406a8ec100e201ec26d8eca80f73b0403d8ec709b238fc038407b9c7e168476085bd00e2058403d916710821fa46558e9701be0012070cec10b42041c07081271d95038626d84d500e2058476380392b8e1a1c1be81bf26d6233407041278b423b045fe807102c21364763807b20a60cdc00241218b42041e752800b1d823b346558e971aa2041c14882a929be001475587df0fc6187442188a715b63b2c0b0858b0632053c22684590912532476141079d4a3b346558e970ebe041cae3818b02b23b0a083c071020e136426d80131d8e3b2c94381690ac2441a083c07102c2136426d8ec71d960df467640e98912123c4c28ec481ab01cc7378ec1005616f426c84db02c23b1c76585a10d0e01ec21188371086461c06a84e109d63b0c8fd8ea5000e428474b40d58996522428e93491d8901ee22690770b160352039ce6f1d8216f475585a100e6136426d81611d8e3b2c2c5807b0242113483b80d589d603541fd83bf15fd01ee01585bd10761d9400240739d8239bc755829d0b4216f403987ad106e22948dd812115b2156483b80e91d9605843fe90af0b16028c762407380e239bc755807b053a460403940e980e23aac737829d00f601cec4983a71ad63ae4a2a8004800f39bc03980250cba0a8c1248ec1005616f476680e90846414c41b88412302210c3d981071d560af4b5481011d860014926833700e2049c9d78007113e12240a741278646530a083c2a310ce40fc8dd80cb0346083c33f40e99de2113483b8dd71d3a2b5476240739cde03a478c8ec101d23a5c0398eab005616f4b5481070c7618e438c859f0b423b3483b8e1120a61b4483e41079d8222ac41f94713136360c83b4073805616f40398297033a0c8c09e825081d33b0401585bd21423aac14e861d23c2434c452844d2302219c1589525201a41da01fd24d01720b8492680b9249a1e2c258864d05b6) (ReplayFast.packedGroup 6 0x4e5c661872d17b622d40fd806b055e2c046db836b256501ae3978011242600ec02281570e5a2f6c9cb8cc303f6386c17c801500ea0d9c20d81e4802b002c127401180ca1cbc01d804502ae4e5c66181fb0a8a03d45d284850ace0abc17c8011002a00640c4814928a60804889811714e5019601d9397008a07ec397872d17b6163c055836f0c7d01160058491008a586200bc72f0b1e586c00b405f8f0201a2022c55d029d00ce019865b037a0c7a01fc00b017100f60058519212e0e44b2a8efa8063002c0a7401d8a760ba200bc8b502ae00ecb44400b8062254401e803f0162128c005837b0cba28fc1458a4b019a005c08996f11441005e01e84a30062254401f82250f12005c25492ed003a28bc1af8b0305b60b8429f8cb7138e1d84749403f89520b9201ec03d008a00fc525805f148a002c1bd828b0e76292202fc03d05c20b6c005841b008a00c44a8801700be271c1ed89ef06920be44e98cb7142e4a142b2405f807a0b841f689c6807f00f4005803112a21974089403d9442002c1bd9876806300f401f8a2100160dec45b803080b73244522403f807a0674005804505c20e64304876307e20fac57c403d801600f402d804505c200fc02f86a70692271c00b8465053d017e22682e1008a271c35382e1001601140ce8677002e1974191834907260be4537828b065e292c03283f109cd016e02d800b06f6005c22d8a2100be016c510800b06f60f94b8d88310f760a440ce800b06f60a2c1979403050647c201ec00b002e00f422d8f1b0016016c01e8a2108b60dec00b805f938e0b5cb76848900be06cc06f92230421017e52489e10422488c9b1403d80160b6c17089c7002e3c6c14c83492725007697682e5003a0b840028227138d007617292ed0016007400b845b074a1544191803c80b7017c02d800b14420dec03584a330f101ae5ac822f10e62dd202fc03f00b7127c51f403f85c2002c022819d25da0b9400289c707d60eac1f8834915f100f600b865d1dfa39ec7798e9f0c364322005c05b001600f417082db008a127c02f803e80b75be401e403fa5b20cbc06d403d80be2884c3b803f007a1b0c01d86710cf2288402f8017148a6254987922f308651648a29486807f4454510880100be291201eca2100be4184c3b400b8cee007401e800b00be12c46578329007e28bc172806b195a4714a928007002e0b5cb5489c7224e445402d837704b101ae24480170cba452408c8ee1117a3ac417389850522461c6dd88a51dce16dc8f2405f807a002c251924d09523a740538a2f222a4184ad08a3f05160764520403d843e064403592ed093e119402f803d05ae288403d803b1ad2027c0d4820b170d027e051895080f7087c4a8806b144200f416b92ed093e064402f807b013e0754051d4dd2aba0bfc12a8b76813f01ac97684651ad101ee035803d05ae4bb424f821f0322017c03d85450176042a03dca2100da53740ea406d91724e9c363810a807b00f403592ed093e11940c8805f002e35a403d403d80d60b9c15e806b25da127c232819100be005c01e806d10ea0ada01ec267013e00ec6d0803c813f087c035819111724e9c65f809f104101ee507806c80d70b8416d92ed08ca005c0358073171243341c280ff125e0a1c14c406b9b420b6c3c592ed08ce119437c807b008a00f6976844d08ca119c10f81910cba4b642b6912c803b19dc01e84a3015e127c976864d003a002c07086790222446c0358107022a0b5c06a811f014615b4722803b0a21047e00b88bd0b6a048a06ac03d093e193497684a301c2446c00b80d5059e2a24289914503a2141a08aceb1002e22f488d907700160b9c70d951305623abc19188911d364fb4a358e8900261d744e692052b55041e057803d093e4bb400580e1002e22f400e82e1020e5be44a281ad0245044601e849f145d041e057803d093e1e2c16d803f01450386247803c815f02bc33b803d093e4bb4247911b022902be083811105ae00f432686f5034e03840888349015d045608380e1073200f4251837b093e5f12088c10701c20e641ca803d09460dec24f801d094e0bb401d8abb022a2a5c9c18a8081c300f4251849f003a0384088804502f1044600e803d093e128c08380e107360dec1cb8a2f05960bb401d980b1576045454b96f107c6078c4ab40e1807a19dc24784a306f6127c97682e1022228bc09190dd1d620384510411185c20e6c083803b007a19343c184a3300e30e2083c03d020e127c5178a4905c2128c1bd8a21100221cc0d44107807a128c1bd801d020e06d402289cf157a05d40964107807a127c251801d06f6061a07fd42f138d029e172800680f7178c991406d955a28840968255154d00f601e801d138d00f601e9193015d00f601e83492f9e0b8401e834900da00445ff83a480db33c401ec06d09022e2401e806d05ae11fc005406da32600f403d800b293619dc1708cdd05ae03fc053806d049612a4a17803b2bca5f82036c017273201b423584b081ff097c3ed825c814f01ec33b8017232600f466e82e1003a002c510949b20ee029c95780a52732617417081de814f03fc851407b80be029c03d40ff802e19748348f4307ee42b2053c03d05c2464c66e80a7006e3194a1188b9044203261b891de814f4bb4232821f032200ec2b692d9255e43d201ec03d290a)))) (q (q (ReplayFast.packedGroup 6 0x2c44a8803b0032005c4e3852313dd005e148800b0b16005c0588f63093a11342ae858f0efe1c641d282d3017233947e08f0f1fa200ac30d91d48033002c2c580b1056a196c5df80232e25002600492ec802f0044005c03b26e20064052800b26a202c4a579287015203241bd8951041a04d43048073148252346ca876f002d006601d877f0e62002c28f80c9014a000c9b8935100be023414880b11f7a006494389511efa2b4ca6b80e70c125884786400b81920294001877f0e621c1c9b8805f011a00ec05886a1098e0d2405b8fbd055e023c045800b00d22544569845905b2195428b40c9814a03161a58a5a814b4934051805fa6a20294046877f01621cc4383805f0d42131c06280c9295e0ab408d834f258e095c16f40c9818a1dfc398870700be131c052924d011a00ec05882af24860d0c13f8637117103169b880a5249a023401d80b10552050495791152866429202fc03b00be029601d877f014a0d2428f40a5811a00ec16980a5055e012c1d240a5811a0b4c3bf800326f200ec15482bd074a1a8419f834b00d202942cb974d074502960019371007602c422c80d312a201ac899408d814a023403d40a599ea0052046c03b0efe02c42c98755011a029439886a10e0e0054b62924d02d20d244e382f9237a0afcbdf828d00d2074c10440a5981e0052046d37129ae02c40b48a5b0a7e0b949a88a5b01621424175860912a2148c4f4407393f60f54599405f8162037a01bc18f0abe08940e696d715ba33f4975808c805f19147f3401d812e06841578267024900260048cc900e500266648c65001200dc6aa80c88013423401b942300121a745244009999202943e58cc9014a49342b684651992171c6d080a5004a0a9c926800914920bd407090b08013119401b8cc90b8e36841569243284602940128d5520ea2e2400e844d14920314b24987b0dd64194886802f001100769268545039e017c174854513661a5c17a9263018a038400e40a59b42119401b8cc903b6508c2e38d55054e028c01280a50e660b7c2ba40e188f200c206fc3850cc9036e00a801126f258ec184878104465af404881cc81b30a4400a40d581f6034200dc29100f5002e005801a81a3002c52340bb80160e0a05cc00b070102d60058446815f002c08740ab80160d52053c00b14c102960058326813f002c18c408d80160c2a041c00b060d01e60058a5880db002c883406b80160aca032c00b02b5018e0058b3880a7002c4db404d80160132022c00b1739009e0058b3c802f002c5bf40118016011400880270aba2e946bb82d1002e0e2c02980270b1615743979229091e1274031401780a6009c2c58349002d018e058803b1bc602dc041812a80a7009c926800b008a0044013855d1aee2e940e140278016009400880450076053c2478079004e014c05280650a2a6104bf984c7028e081c7b1807080a7002c013807900d6018c0a78493008a07ec01d808d013e145427a80e4804f002c03c806b029e123c05c802700da027c0538052813f15846a082af009603d2036c00b004e018c0a7848f008a07ec01d809f2071014e005802700c6053c249804503f600ec116974f0411009e005807900d6018c0a7848f0172009c81c80a5014e002c0318027207201e4035814f0172004402281fb00a618a4154803b089a02ac80780bc804f002c03c806b029e123c05c803b0312009c053806d02c102ae1b0820480a7002c02940a7804a0b4c8b082af1c4e11aa013c00b00f20a440358063029e123c24480b9089a0094008803b074e49dc91287f70552028c206816114920e3423581890e3205c48158205004e0fd4411882510861f947f2823502c63dfa051c00b020101e60058079049d027e19f83630d8a370203cc00b00c6053c249848f002201140fd8079083608241b4809f00160cfc1aa91892051027e01d83a080f301e40358d0d220101e6005806b00c6053c249848f008a07ec01d8079002a02346869841138e081c15b408d8836075c28a40798016018c0128011008a07ec397803b0d42093c005814f092602e4022851518a613d4032807918be444a035c00b00c6053c2478011008a1cb401d806b02de5b2c1aa406b8016171c0a780110e5e011445a872d00760a9c51d806b1a5a0294080806517d22aaa035c00b029e00441538a3b008a1cbc01d815706920d0c080973b219a0582031c00b00d607b40fb8599008a1cbc0a78cc30022124c031807b055e00ec0ab806506923034080407b80160c12035c00b198607dc0a78493186a0192008c00b0e5e1cb45ed8011098e011445a86a1164a01ac0c480b1029e11f403d808d069e012c157989e811b34fc0e080d080f7002c1a48c0d014a093a035c00b0076004435092a50e5e1cb45ed84c700ca162c03d849d00d60d24976924d016a0362035c72f0e5a2f6c00884c700ca01ec23e8045116a07ec3508b2500d60abc15a82cd0096203c131407b8016162c2c7855d0076004402281fb0d424a94397872d17b6131c026808d06de1a3c944846a80d7002c397872d17b6011445a80110d422c940b482f9098e01942c5803b254a127497680b5153d01960059009029d0046005872f0022484c032814f091e02e401d804508121cb45ed81fb00d63ecca5782b51c4e11ac4f3892528a601d6b29826280d71cbc01d804502ae) (q (ReplayFast.packedGroup 6 0x16403b80670b16164c16e9275005101de00182bf009e1b441488b1d12ca5fa41408ef5044a49d4039cc670a2d016602c899122b61f7c8fe87a12031012600182b1052201241e6813300b226443f7883f298e01ca024c04f0da20e7c03b80490a2d01de02786d1073e00241b1973e80b300247988fe880930b0415f800905224c2c55c83bb0b2a15f201ec087057e4bb40098077012e0b0402786d100120a4400a841d08360064024828d062a1abc3a880590726393c9b48003007901661488015083a22d41bd804f0da2002419a8f5b00b203448ae88c90f7628c42b1815e8027013c36880090522005492685192a86020c01a80191846004c07e85b104460d641904083809e1b4415b854d01aa280a03ad27d009d0046004801080e740647a882a321cd017e00c8d7a809f00fc14880150043005c5244011947612c2004c0090022008417c40098012010e14880151a2a4932010c291057a01ea004c011008600842f28cef245a0024041829880875aa4010c009052200c48a4807a802332ac00881fd11ba0044148801500420e4c1cc804300060bbc1e54043852201ec16182c50012020a010c291002205cc65589ef03fa04ec41e40118522036400c8afb0021004e1a7811713dd004606c8cab17ce0a4401a806a801f3a5444784551ffa003484882932a6d00261488e1b002a01ec16282c30012345420e82f9011205a41779453004201cc60f400980860024148807b058a005470d924d009e4fb49ca8d9f28d60d0c007801300be00449268075083e2aac9bc8285250e07bc0604075afca01d2008c0110ad9017e9268c0d039e444c3a48ad0809f0a4417c8a0d193600d474a816b1079010e148887500f60b0c16280151c360be40448c9b02d20bbc01a875f0446514c20e8021012237740e54009852201ec16182c5002a009470d833d0012010c0278bc508360e6437082f90fba0244044816904123774847404f8ebe013c65c404380120a4400a8e1b0de20a44c1582f880130a4400a8017067a00ec03d82c51c36002443a93ed272a367c68a946b00865a0450780130a7e273496c816b00be042415282f680e73774257405f9fc635247e34035806a1f74b55803994d253343534035ab8e02845348c0d027e1d2c03d81b903c202841118039258a00d4104875f0a2a062c05d91568033006402f95c70072088c0508a69008207840e2851500f604748c28dff258a021c8ab8c0680d30b4403d405f9b3e00640b482fb0b1601cc0b482fb00f601a400c82c905de017c2b2407382d20bec0c68223003201cc232819b089a01a4534924d181a0104a5c807b1b061a9c3a382b120565f94191959d062218540f28c350a2a6204270803100da122409482370fbe1f9c421883f0846417202fc41b083a017a039c01902d2027c17d405980e601640814073a49a12c200cc019031a05a200cc0190ebe01cc111827c80e7057400cc169003253644f7808b0142088c03983a1011a2a6c84b408d857e01ea00cc0a100d20b2419f96c1250e0062045cc19039101ce00b878700e60e5c1cc808d044615ec04782c90115023e03d83ad057e1cfca22408d80e60e643ee94d913de0e5c3c38359011601ec20d83ad057e1cfc84b408b872e30a41e040738f0e30340ae406b907a28340b58e9480d305a40c493d880bf337438a8199075a0afc2be942d210e082202bd3c51112226c2ab870107ba498202ac225031a3f5446d93cf0da609d434983110ea21d4c02a8c0705a2015c8a7929315c6054c1a082ae80ab03745718f12809b005c023c0030d4d00ce359951a80570334321877704360ff44188829105e1eec43088af23b612349fc80610b9e18c431685a50bee1bf444e826510861adc2174023961a222c461915c803f5d0441888612602186c00f84e5008e03340ca8271175205441ab848a802f493401194f1002d008e1cb83990f1a000c00b849d0a1e008c0158095028e1fc40198d9b0faa1894921837f0a6a03acc4f4033837600941cc8545072e1ab413383c50df611ac212804d05a6271c0198a4b01a209a451f404d8516278451f80cb01d100ce52583ed13dd00ae00b849d072e0e64001802b0ad618244bc96c119ba464c0c9402b804a5b5c01180170a1e0e5c1cc822b0f1a000c23589db14f600ac1bf88b5031a35ec061934d2d6a0aa485f8bef003100ae10182c705a6006434396248047005c287849d089a0e5c1cc822b000600240198b890602117401189510eb64b4c9028ef52e1a137463b8d43099a276c29a97bf05f207a2011ca4b09c627ba00cc06d19c9005e17292ed07321f2400180052af20dec525828b140a27bc10a815507da05b44e382d30f8620cc4f0400bad8a000c5258a4914860a2c0688a050ece1bfc20086b5234e547451783c9093a190c51f400380060314001800b0b1662740588379002e1dfc92680ad1c7e1cb4921837500320aba00bc77f0016000c2c5989d01620de492696a51c7e1a8402680110e5a490cb1c82af015e028c39a9148800702c4005858b0006005c02a801106921c641d48611026a3f447ef88391efd006605784c6802f005c0588134802f00ec03882f700064934058895114424abc1f288b90d8e4142001c019000602c47b1803b0016162c00b806b1fb9005e00b80198076493400c93a700e100660588f62802f) (ReplayFast.packedGroup 6 0x6e510800f07d22542007c0031495001e14580a3004e001400780070abe03445108a49006a0054b17882b1136000c158801b1486007c9f08055264d003e00780051492009c01a80150006501c3a3849d01460ac4ab88a4b003f2884068962f105e22bc41888610f7620a41c78217103a0344510877701b228fcc218a17019a190c98091db00624fe463e83d700fa186c2f6801f0d6206149ab400f81a200145108a49004e00d40ce800f0a12278403f8a40806b29245108873145d009e0018a4b14422924ae2895080371274002400794922884068962f106221844398005000628f4bfd8509093a02f452789952ab5001651080d9000600144f78a451496271cc3c929d20c22544003984326b64aea003c6d3000d0026133827524922782002ca21071261e2001c003004e27bc0028a21006e0e2402d8950800b009c4f7801b01c6000c002803f006a00244e34035804e006c0028169065e051c787401b800600b4a66802700760e844e3807b0446006c07c89ef11ba3c6c15f8a9b0142425a013c003007a1e0401d8079004e5334aa58349000a5fac00d804b1e3500b61698006804f00f40138005805a0b4c002402d80062912013c003004e255401589ce804f0cbc0b4803b000200d44a88027002600b478d4027800600ec03c8027025900f6001803b29c100e616989e0806f00ec06b8014806b010c4e2403380aa028a016c29110e900ae0218013052221d40ce829102d2010c0098f1a804f155409b80ce804320c43dd882d0f82086c010802704d500a60158030804f05ac098813901e203b40288026801b1efc00c8f1a800f2914002c0d1051602044f040018066113469a8035000a034407d8a490002288400382e31195001e0198035000a113469a80d101f629241de800181a21dbc22680430596000c169924d001a5b141bd8067034a0a2412686b50c8a000438d8662800b2924019800506f6493488a4005805200d4191844d25da34d4021800706920d2c7808ea1000a3a442df802d04721f944128efb297a3bfc38f81ab11960fe201ac0470067113401f400f8006143c3538035069649345f180030a1e1a9c01a834b249a0d34019844d001e0abc13a91153086259a01ac50f0b16164401980350b16000c019800f039e00dc4a2806d1ead00de2c58033039e0b4c1578275010900d600186a70b8e49741a486a317c2073c926827f0d060b14bdc40338a1e000c0198a21016a142401a832d222a106441687c1026a49e452040358a1200d401980030a1e1a9c01b9649044a162ca3d80f308b24454232803d214a028401c403d806600d428780030d4e0154c21403981ba445484781b72c1e017201ac01500670b4c00c8035249a143c2848003001e1a9c1c981692dae2362007c013001d00c63219164804f031c8d24021842a34bc9294011801a0044002401385220054004c031004215fc28a8025002600ec3c38291003200842bf80310036002423286f10dbe48640f681ef2e06009c2b482e900665bdc1e287530072051c0ff84590bcd00e6178810880670a4412c87f100d601bc03d402785223374b6096bf00de5dda009c013007600842bf80388027008400d8291043201ec00980272abe154c444889b01a218cca0994bf04764cc44c74027804e256c01983d91439009e0298065004e155404e83d9098500ce3ba8555255602cc4448277026e55d2010c0330042291201cc0310a290086010803901a218cc026803d07e21ca43818176807b1d9cadb8727051224bc129403981a208340108017000600c43b7804d14aa04dcb628603291900ce018801b089a00e400b96c71492005c001829100f60ac40688953009a256c4dc80332d8a18cc46088c7129213a440b88af06ba4fe448d403980362552018c01b12a20834286801b006200e452481370aaa161444587c10f3203440b282888073002433e853913dd00c6284850d026e00c4524829100f600241f589ef0cfa0fc41ec97e31416055432c87bd0f8a205c464835b05e600e40318045095a234c36484c680731ad48ae40318a1204dc018803900e20a4401a8f43013a06a201cc76d05ed00c6284850d00120decaa197e6803700e40188349181a1d1c926801b2d02088c01e80410092013c0e681c70412145463384ef01262b3a027c0392d0200f4148818d29725efa024c041007200c41a48c0d0e9600241488068808300e400d82911e2601ea018c01b05220be4046801b05f200e4b408223007a0a44a5c803100be29c2018c01b04460a4417c80392d0200f4a5c93e500120d142fc834b18be5cec020924d310202ac01840438522003c03d401b803600e601c803d1675006e00d968105220064009803100171d6c005403d8522043406d800300f65f4c0184013801e00241488a3b24e65f4a008c0092f65003e1488015145e013c3688d350022346c01e8013020a003a01ec04f145e00a40088d1b0da234d40068291265a07cc89882a12bad004602786d11a6a0a44926801100260c0a014c6d101a9004e02786d10a36010c15f804f0da2004c014841b007a012428b403d809e1b44014803d0a9a01d400180a7057e4bb4009841b053e0ac4191805907b60fc406a8373142a49d4969828100e50126004829115720e82014c03d0a9a4bb414f82bf0026013c368851b05620a4400180490646))) (q (ReplayFast.packedGroup 4 0x7c50c80212e4224bc505815508424ed421d801d149229441a48787004a358a010c0d105361bfc00f80cb00564c9404c809b0042008c46892608047032c3228403244221e419592490a4a054430f826c803f032c00f400981960a6c068800914325eec00fc3dd003e008609b8bec803f0f7406584030ed2007c46b8724803f1f440f581672579002606580d10c8a067414d8cdd04ce0024092880702aa1f44505892f2e4219aa00dc0cb000e067414d8001089a03440c0817b02fa05fc52b8a192d823374004880724421eec45880ef01e2506404d819f034201841a9879105ee21043ef8ded1b5a529c80c4017833a4b6200ac2d30009002e22680d100ae00e49e2888d115e1ee444392210aae1da4322802f25725744065924928320aec2db85d112521fd48b18795118a17dc1c386b50045001e00280152d8a005c52480030016001c068876f2b762842005c005002a005c0058950802b01340024007ab6e2812000c005007e005c0008a2e800b034406c8a21042e0014003828b0036067400780152626007c0688021145d007e41788af0da20344226849d005228fa00ac0033086001400d80151442003c1f1803313dd006e0018a4b01b2288410b801b138e2544068931310621f44051801f026e5ba495e8a431faa285a00fc00322d5) (q (ReplayFast.packedGroup 3 0x5a0401289ef0b460fb409d8a0b0e1e004450c97bb06722054391401180f60ac4111818d0032017c0e68b2b0021002e0078553001e001c14d80d1000601b407b40098006292c0ce80070536000422680050006034400481a905fe002c02b825305a627842018645263e38f400a80d10c6218b49e288870ed20fbc38d89ef04ca24bc2e682892ea61ae42d2401581a2001c004800b000a04dc001819d05fe0a6c0d48769255622243e692bd04a60b4c4f08645110e488433585f303ba04bc05f400b83520344109812c801300ac4e380d10ed20674003829b00020014001800b002a278432280cb002e006c0048a570dfe) (ReplayFast.packedGroup 1 0x1000e00b40024001800e000400280030016273c009800910ea52e400640098002001c00589cf002603440019239001225540078769000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40073 : (runProg 6 (evenMask 217) (s40073,get4 s40073 0) p40073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h84 h88 h94 h98 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s40073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z7215,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R Z5236 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6019,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,(R Z6583 u44 44),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R (R Z7448 u44 44) u98 98),(R u1 Z213 1)⟩,⟨Z1063,Z5348,Z1063,Z1063⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6132 u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6729 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4782 u20 20) u84 84),(R (R Z7736 u44 44) u98 98),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1254,Z5596,Z1254,Z1254⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R Z6881 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5115,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1398,(R (R Z5810 u38 38) u102 102),Z1398,Z1398⟩,⟨(R (R Z2475 u40 40) u44 44),Z6460,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3294 127),Z7049,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R (R Z7246 u94 94) u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z1726 42),Z6050,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3799,(R (R Z7625 u44 44) u118 118),(R Z269 u38 38)⟩,⟨Z1094,Z5378,Z1094,Z1094⟩,⟨(R u104 Z2063 104),Z6160,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 Z3009 122),Z6761,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R Z7794 u118 118),(R u65 Z446 65)⟩,⟨(R Z1287 u81 81),Z5658,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2314,Z6300,Z2314,Z2314⟩,⟨(R Z3198 u58 58),Z6908,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z679,Z5147,Z679,Z679⟩,⟨(R (R Z1444 u76 76) u84 84),Z5872,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),(R (R Z6494 u94 94) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7287,Z88⟩,⟨(R (R Z912 u81 81) u84 84),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1811,Z6079,Z1811,Z1811⟩,⟨Z2806,(R Z6667 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z298 u102 102),Z3858,(R Z7658 u118 118),(R Z298 u102 102)⟩,⟨(R u88 Z1159 88),(R (R Z5422 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2086 42),(R Z6195 u98 98),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3050 127),(R Z6819 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z502,Z4894,Z502,Z502⟩,⟨Z1322,Z5713,Z1322,Z1322⟩,⟨Z2345,(R Z6342 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z6961 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R (R Z5196 u20 20) u84 84),Z710,Z710⟩,⟨(R Z1494 u94 94),Z5962,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6520 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R (R Z7132 u44 44) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3686,(R Z7368 u118 118),(R u12 Z146 12)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5311 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1853,Z6106,Z1853,Z1853⟩,⟨Z2870,(R Z6702 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R (R (R Z7692 u44 44) u94 94) u98 98),(R u79 Z346 79)⟩,⟨(R u88 Z1223 88),Z5531,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2189,Z6222,Z2189,Z2189⟩,⟨(R u122 Z3101 122),(R Z6840 u98 98),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z556 79),Z5076,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1370,(R (R Z5758 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2384,(R Z6432 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R (R Z6999 u98 98) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1512,(R Z5992 u98 98),Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R Z6548 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7167,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R Z7227 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R (R Z5241 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2690,Z6590,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7459 u118 118),(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),Z5358,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1977,Z6139,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6738 u98 98),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z406,Z4789,(R (R Z7754 u44 44) u98 98),Z406⟩,⟨(R Z1260 u17 17),Z5605,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2273,Z6271,Z2273,Z2273⟩,⟨(R u127 Z3153 127),Z6889,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5127,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u12 Z1406 12),(R (R Z5814 u38 38) u102 102),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6472,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3298 127),(R Z7057 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z7253 u98 98),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),(R (R Z5265 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1786 u33 33),Z6056,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2745 113),(R Z6623 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3814,(R Z7639 u94 94),(R Z273 u38 38)⟩,⟨(R u88 Z1105 88),(R (R Z5384 u38 38) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2073 104),Z6170,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6774 u44 44),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4844,(R (R Z7835 u44 44) u118 118),(R u65 Z452 65)⟩,⟨Z1291,(R (R Z5663 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2326,(R Z6310 u98 98),Z2326,Z2326⟩,⟨(R Z3202 u58 58),Z6917,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z689,(R (R Z5157 u38 38) u102 102),Z689,Z689⟩,⟨Z1452,Z5891,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6499 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7115,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7305 u118 118),(R u1 Z104 1)⟩,⟨Z917,(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102),Z917,Z917⟩,⟨(R Z1815 u97 97),(R Z6084 u44 44),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2834 127),(R Z6676 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,Z7664,(R u15 Z305 15)⟩,⟨Z1167,(R (R Z5477 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2128,Z6200,Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z6824 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5060 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u122 Z1329 122),(R (R Z5723 u38 38) u102 102),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2351,(R Z6406 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6977 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,(R (R Z5200 u20 20) u84 84),Z719,Z719⟩,⟨Z1499,Z5967,Z1499,Z1499⟩,⟨Z2594,(R Z6524 u94 94),Z2594,Z2594⟩,⟨Z3446,(R Z7140 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3704,(R Z7423 u94 94),(R Z164 u20 20)⟩,⟨Z1025,Z5316,Z1025,Z1025⟩,⟨Z1864,Z6112,Z1864,Z1864⟩,⟨(R (R Z2884 u24 24) u40 40),Z6714,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z4757,(R (R Z7700 u44 44) u94 94),Z364⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5540,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2214 u44 44),(R Z6227 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u122 Z3109 122),(R (R Z6846 u98 98) u118 118),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u12 Z568 12),Z5086,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1377,Z5774,Z1377,Z1377⟩,⟨(R Z2397 u106 106),Z6438,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7028 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5223 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1516,Z5998,Z1516,Z1516⟩,⟨Z2647,(R Z6555 u98 98),Z2647,Z2647⟩,⟨Z3496,(R Z7177 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7233 u44 44),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z5246 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1619,Z6035,Z1619,Z1619⟩,⟨(R Z2697 u84 84),(R Z6596 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R Z7486 u118 118),(R u65 Z238 65)⟩,⟨Z1076,Z5363,Z1076,Z1076⟩,⟨(R u104 Z2006 104),(R Z6150 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),Z6745,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4804 u38 38) u102 102),(R (R (R Z7761 u44 44) u98 98) u118 118),(R u1 Z420 1)⟩,⟨Z1267,(R (R Z5617 u38 38) u102 102),Z1267,Z1267⟩,⟨(R Z2289 u106 106),Z6278,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3164 127),Z6897,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5133,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1416 u20 20),Z5824,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u104 Z2497 104),(R Z6476 u44 44),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3317,(R Z7071 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z7262,(R u1 Z45 1)⟩,⟨(R (R Z885 u17 17) u20 20),(R (R Z5269 u20 20) u84 84),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨(R Z1791 u33 33),(R Z6062 u98 98),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2764,(R Z6656 u44 44),Z2764,Z2764⟩⟩,⟨⟨Z284,Z3826,(R Z7644 u98 98),Z284⟩,⟨Z1129,(R (R Z5388 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6182,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3019 63),Z6784,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4858,(R (R Z7846 u44 44) u118 118),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1299,(R (R Z5676 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6930 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z694,Z5183,Z694,Z694⟩,⟨Z1465,Z5943,Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6510 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7120 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7341 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5299 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1822,Z6091,Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R (R Z6683 u44 44) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,Z7675,(R u79 Z328 79)⟩,⟨Z1181,Z5510,Z1181,Z1181⟩,⟨(R (R Z2134 u97 97) u106 106),Z6210,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3071,(R (R Z6829 u94 94) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1341,Z5748,Z1341,Z1341⟩,⟨Z2358,(R Z6412 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z6982 u94 94) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5205 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1504,Z5982,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6534 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7147 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3716,Z7431,(R Z190 u84 84)⟩,⟨(R Z1046 u17 17),Z5328,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6122,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6720 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4770 u20 20) u84 84),(R (R Z7718 u44 44) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5551 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2223,Z6244,Z2223,Z2223⟩,⟨(R u122 Z3113 122),(R Z6854 u118 118),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5102,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1388,(R (R Z5791 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6450 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7034 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5227 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,Z6007,Z1520,Z1520⟩,⟨Z2668,(R Z6560 u98 98),Z2668,Z2668⟩,⟨Z3506,Z7190,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,(R (R Z7238 u94 94) u98 98),(R u65 Z28 65)⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z5254 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1631 u24 24),Z6040,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6611 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z249,Z3773,(R Z7585 u94 94),Z249⟩,⟨Z1084,Z5370,Z1084,Z1084⟩,⟨(R u104 Z2013 104),Z6155,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 Z2998 122),(R Z6753 u94 94),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4822,(R Z7787 u44 44),(R u65 Z434 65)⟩,⟨(R Z1282 u81 81),Z5648,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2293 u76 76),Z6283,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3177,Z6902,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5139 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1433,Z5865,Z1433,Z1433⟩,⟨(R u49 Z2509 49),Z6483,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7102 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7279,(R u65 Z66 65)⟩,⟨(R Z889 u17 17),(R (R Z5274 u20 20) u84 84),(R Z889 u17 17),(R Z889 u17 17)⟩,⟨Z1800,Z6068,Z1800,Z1800⟩,⟨(R Z2776 u38 38),Z6662,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z294,Z3830,(R Z7649 u98 98),Z294⟩,⟨(R Z1153 u24 24),Z5413,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2081 104),(R Z6190 u94 94),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3031 63),Z6806,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R (R Z4871 u38 38) u102 102),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R Z1311 u58 58),Z5702,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2341,Z6336,Z2341,Z2341⟩,⟨(R u63 Z3235 63),Z6937,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z5192,Z702,Z702⟩,⟨Z1490,Z5956,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R Z7126 u94 94) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R (R Z7351 u94 94) u118 118),(R u65 Z129 65)⟩,⟨Z962,(R (R Z5307 u20 20) u84 84),Z962,Z962⟩,⟨(R u104 Z1849 104),(R Z6096 u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2852 127),Z6692,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,Z7682,(R u79 Z340 79)⟩,⟨(R u88 Z1216 88),Z5520,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2145 42),(R Z6215 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3096 u44 44),(R (R Z6834 u44 44) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5071 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1356,(R (R Z5753 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u42 Z2367 42),Z6426,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3257 127),(R Z6992 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5209 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1508,(R Z5987 u94 94),Z1508,Z1508⟩,⟨(R u113 Z2623 113),(R Z6539 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R Z7161 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z194,Z3733,(R Z7440 u94 94),Z194⟩,⟨Z1053,Z5339,Z1053,Z1053⟩,⟨Z1911,(R Z6127 u94 94),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6725,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4774 u20 20) u84 84),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u88 Z391 88)⟩,⟨Z1242,(R (R Z5558 u38 38) u102 102),Z1242,Z1242⟩,⟨Z2230,(R Z6254 u98 98),Z2230,Z2230⟩,⟨Z3122,(R Z6874 u44 44),Z3122,Z3122⟩⟩,⟨⟨Z618,(R (R Z5106 u38 38) u102 102),Z618,Z618⟩,⟨Z1393,(R (R Z5802 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6455 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7042 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5232 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1526,(R Z6012 u44 44),Z1526,Z1526⟩,⟨(R Z2672 u20 20),Z6570,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3522,(R Z7197 u44 44),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R Z7216 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z5237 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,(R Z6584 u44 44),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z221 65),Z3749,(R Z7450 u98 98),(R u65 Z221 65)⟩,⟨Z1064,Z5350,Z1064,Z1064⟩,⟨(R (R Z1920 u97 97) u102 102),Z6135,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6731,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4783 u20 20) u84 84),(R Z7737 u98 98),(R u104 Z397 104)⟩,⟨(R Z1256 u17 17),Z5597,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2238,Z6262,Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z6884,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5116,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u12 Z1400 12),(R (R Z5811 u38 38) u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6462,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3295 127),Z7050,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R Z7248 u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R (R Z5260 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6052,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2739 113),Z6619,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3800,(R (R Z7633 u94 94) u98 98),(R Z270 u38 38)⟩,⟨Z1095,Z5380,Z1095,Z1095⟩,⟨(R u104 Z2064 104),(R Z6162 u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6762 u118 118),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4838,(R Z7809 u44 44),(R u65 Z447 65)⟩,⟨Z1288,Z5659,Z1288,Z1288⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨(R Z3199 u58 58),(R Z6912 u44 44),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z682,(R (R Z5148 u38 38) u102 102),Z682,Z682⟩,⟨(R (R Z1445 u76 76) u84 84),Z5879,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R (R Z6495 u94 94) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7110,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z7288 u118 118),(R u1 Z90 1)⟩,⟨(R (R Z913 u81 81) u84 84),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R Z1812 u97 97),Z6080,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2814 63),(R Z6668 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3860,Z7661,(R Z299 u102 102)⟩,⟨(R u88 Z1161 88),Z5427,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2089 42),(R Z6196 u98 98),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3051 127),Z6820,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4902,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u122 Z1323 122),Z5716,(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2347,(R Z6344 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z6971 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,(R (R Z5197 u20 20) u84 84),Z712,Z712⟩,⟨(R Z1495 u94 94),Z5963,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6521 u94 94),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3436,(R Z7133 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3697,(R Z7383 u44 44),(R u12 Z150 12)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5312 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z1861 104),Z6107,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2880 u40 40),(R Z6703 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3886,(R (R Z7693 u94 94) u98 98),Z349⟩,⟨(R u88 Z1224 88),Z5532,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2205,Z6223,Z2205,Z2205⟩,⟨Z3105,(R (R Z6843 u44 44) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z557 79),Z5077,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,(R (R Z5759 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2390,Z6434,Z2390,Z2390⟩,⟨(R u127 Z3263 127),Z7006,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5214 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,Z5994,Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R (R Z6550 u44 44) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7168 u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7228 u98 98),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5243 u20 20) u84 84),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6031,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2694,Z6591,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7479 u44 44),(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),Z5359,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2001 u40 40),Z6146,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z6739,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4790 u38 38) u102 102),(R Z7756 u98 98),(R u1 Z408 1)⟩,⟨Z1262,Z5606,Z1262,Z1262⟩,⟨Z2274,Z6272,Z2274,Z2274⟩,⟨(R u127 Z3154 127),(R Z6890 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5128,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1407,(R (R Z5815 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u104 Z2491 104),(R Z6473 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3299 127),(R Z7063 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7254 u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z5266 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1787 u33 33),(R Z6058 u94 94),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2750 u118 118),(R Z6624 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z275,Z3816,(R Z7640 u94 94),Z275⟩,⟨Z1108,(R (R Z5385 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u104 Z2074 104),Z6172,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z6781,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z455,Z4848,Z7837,Z455⟩,⟨Z1293,Z5671,Z1293,Z1293⟩,⟨Z2327,(R Z6311 u98 98),Z2327,Z2327⟩,⟨(R Z3203 u58 58),(R Z6921 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z690,(R (R Z5160 u38 38) u102 102),Z690,Z690⟩,⟨Z1454,(R Z5911 u94 94),Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6500 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7116 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7322 u98 98),(R u65 Z115 65)⟩,⟨Z934,(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),Z934,Z934⟩,⟨(R Z1817 u97 97),Z6087,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2837 127),(R Z6679 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7665 u118 118),(R u15 Z308 15)⟩,⟨Z1168,Z5484,Z1168,Z1168⟩,⟨(R (R Z2130 u97 97) u106 106),Z6202,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z6825,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5061 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u122 Z1330 122),(R (R Z5724 u38 38) u102 102),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2352,(R Z6408 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6978,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5202 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1501,Z5968,Z1501,Z1501⟩,⟨(R u49 Z2595 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z174,Z3706,(R Z7424 u98 98),Z174⟩,⟨Z1037,(R (R Z5318 u38 38) u102 102),Z1037,Z1037⟩,⟨(R Z1868 u98 98),Z6118,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6716,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4759 u38 38) u102 102),(R Z7701 u94 94),(R Z375 u40 40)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5541,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2217,(R Z6228 u118 118),Z2217,Z2217⟩,⟨(R u122 Z3110 122),Z6848,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u12 Z579 12),Z5087,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1382,Z5775,Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),Z6440,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7029 u44 44) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5224 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1517,Z5999,Z1517,Z1517⟩,⟨Z2653,(R Z6556 u98 98),Z2653,Z2653⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7234,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R Z5247 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),Z6036,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2698 u84 84),Z6607,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7567 u94 94),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5364 u38 38) u102 102),Z1081,Z1081⟩,⟨(R u104 Z2007 104),(R Z6151 u44 44),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z6746 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4813,(R Z7763 u98 98),(R u1 Z423 1)⟩,⟨Z1268,(R (R Z5619 u38 38) u102 102),Z1268,Z1268⟩,⟨(R (R Z2290 u76 76) u106 106),Z6279,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),Z6898,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5136,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1421,Z5828,Z1421,Z1421⟩,⟨(R u104 Z2498 104),Z6478,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3318,(R Z7072 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7263 u118 118),(R u65 Z62 65)⟩,⟨(R (R Z886 u17 17) u20 20),(R (R Z5271 u20 20) u84 84),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨Z1796,(R Z6063 u98 98),Z1796,Z1796⟩,⟨Z2768,Z6658,Z2768,Z2768⟩⟩,⟨⟨Z285,Z3827,(R Z7646 u98 98),Z285⟩,⟨Z1141,(R (R Z5389 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6184,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3024 63),(R Z6788 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4859 u38 38) u102 102),(R Z7849 u118 118),(R u42 Z466 42)⟩,⟨Z1300,(R (R Z5678 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2338,Z6328,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6934,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,Z5188,Z695,Z695⟩,⟨Z1467,(R Z5947 u118 118),Z1467,Z1467⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6511 u94 94),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3380,(R Z7122 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R (R Z7343 u94 94) u98 98),(R u65 Z126 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5301 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R (R Z6684 u44 44) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R Z7678 u44 44),(R u79 Z331 79)⟩,⟨(R u88 Z1210 88),(R (R Z5512 u38 38) u102 102),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2135 u97 97),Z6211,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6830 u94 94),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5067 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1343,Z5750,Z1343,Z1343⟩,⟨(R u42 Z2360 42),Z6414,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3254 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5206 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1505,Z5983,Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R Z6535 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7158 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3718,(R Z7432 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1048 u17 17),Z5329,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6124,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u104 Z2902 104),(R Z6721 u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4771 u20 20) u84 84),(R Z7720 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5553 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨Z3114,(R Z6858 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5103,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1389,(R (R Z5792 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6451 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7038,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5229 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1521,Z6008,Z1521,Z1521⟩,⟨(R Z2669 u20 20),(R (R Z6562 u98 98) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,(R Z7191 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3585,(R (R Z7243 u44 44) u94 94),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z766 15),(R (R Z5256 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1649 88),Z6042,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2706 49),(R Z6612 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3774,(R Z7591 u98 98),Z258⟩,⟨Z1085,Z5371,Z1085,Z1085⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨(R u122 Z3002 122),(R Z6754 u98 98),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4825,(R Z7788 u44 44),(R u65 Z437 65)⟩,⟨(R Z1283 u81 81),Z5650,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6286 u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3186,Z6905,Z3186,Z3186⟩⟩,⟨⟨Z669,Z5140,Z669,Z669⟩,⟨(R (R Z1441 u76 76) u84 84),Z5869,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6484,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7283 u44 44),(R u65 Z67 65)⟩,⟨Z907,(R (R Z5275 u20 20) u84 84),Z907,Z907⟩,⟨Z1808,Z6070,Z1808,Z1808⟩,⟨(R Z2777 u38 38),Z6663,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R (R Z7650 u98 98) u118 118),(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),Z5414,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6191 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6807 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z4872 u38 38) u102 102),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1316,Z5704,Z1316,Z1316⟩,⟨Z2342,Z6338,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z6941 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z5193 u20 20) u84 84),Z704,Z704⟩,⟨Z1491,Z5958,Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7128 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z7357 u44 44) u98 98),(R u65 Z130 65)⟩,⟨Z963,(R (R Z5308 u20 20) u84 84),Z963,Z963⟩,⟨(R u104 Z1850 104),Z6102,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2855,(R Z6694 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R Z7685 u118 118),(R u79 Z341 79)⟩,⟨(R u88 Z1217 88),Z5521,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2154 42),(R Z6216 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6835 u94 94),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5072 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R (R Z5755 u38 38) u102 102),Z1364,Z1364⟩,⟨(R Z2372 u38 38),Z6428,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3258 127),(R (R Z6996 u44 44) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5210 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1509,(R Z5988 u94 94),Z1509,Z1509⟩,⟨(R u113 Z2624 113),(R Z6540 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7163 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,(R Z7441 u94 94),(R u1 Z200 1)⟩,⟨Z1057,Z5341,Z1057,Z1057⟩,⟨Z1912,(R Z6128 u94 94),Z1912,Z1912⟩,⟨Z2912,(R Z6726 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R Z7727 u94 94),(R u104 Z392 104)⟩,⟨Z1247,Z5572,Z1247,Z1247⟩,⟨Z2231,(R Z6255 u98 98),Z2231,Z2231⟩,⟨Z3124,(R Z6875 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),Z5111,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1394,(R (R Z5803 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6456 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7043 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5233 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1553,Z6015,Z1553,Z1553⟩,⟨(R Z2673 u20 20),Z6571,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R Z7222 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2685,Z6587,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R (R Z7451 u98 98) u118 118),(R u65 Z225 65)⟩,⟨Z1065,Z5352,Z1065,Z1065⟩,⟨(R (R Z1922 u97 97) u102 102),Z6136,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6736,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4787,(R (R Z7739 u98 98) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1257 u17 17),(R (R Z5599 u38 38) u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R u127 Z3151 127),Z6885,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5118 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1401,(R (R Z5812 u38 38) u102 102),Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z6470,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7051 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R Z7251 u98 98),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z5262 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6620,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3810,(R Z7637 u94 94),(R Z271 u38 38)⟩,⟨Z1096,Z5381,Z1096,Z1096⟩,⟨(R u104 Z2065 104),(R Z6163 u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 Z3013 122),Z6767,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4840 u38 38) u102 102),Z7812,(R u65 Z449 65)⟩,⟨Z1289,Z5661,Z1289,Z1289⟩,⟨Z2319,(R Z6306 u94 94),Z2319,Z2319⟩,⟨(R Z3200 u58 58),Z6914,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z683,Z5153,Z683,Z683⟩,⟨(R (R Z1446 u76 76) u84 84),Z5883,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z6496 u94 94) u98 98),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3352,(R Z7113 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7290 u118 118),(R u1 Z91 1)⟩,⟨(R (R Z914 u81 81) u84 84),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨(R Z1813 u97 97),(R Z6082 u44 44),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2815 63),(R Z6674 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3861,(R Z7662 u44 44),Z300⟩,⟨(R u88 Z1162 88),Z5452,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2109 u33 33),Z6198,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3056 127),Z6821,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5057 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u122 Z1324 122),(R (R Z5721 u38 38) u102 102),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z6972 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,(R (R Z5198 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1496 u94 94),Z5964,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2571 113),(R Z6522 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3437,(R Z7134 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3699,(R Z7388 u44 44),(R u12 Z152 12)⟩,⟨(R Z969 u81 81),Z5313,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z1862 104),Z6108,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6704 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,(R (R Z4751 u20 20) u84 84),(R (R Z7694 u94 94) u98 98),Z353⟩,⟨(R u88 Z1228 88),(R (R Z5533 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2211 u44 44),Z6224,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3107,(R Z6844 u98 98),Z3107,Z3107⟩⟩,⟨⟨(R Z562 u76 76),Z5078,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1375,(R (R Z5760 u38 38) u102 102),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6435,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3264,(R Z7007 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5218 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1514,Z5995,Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R (R Z6551 u44 44) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7170 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3555,Z7229,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 (R u12 Z759 12) 15),(R (R Z5244 u20 20) u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R Z2695 u84 84),(R Z6594 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R (R Z7481 u44 44) u118 118),(R u65 Z233 65)⟩,⟨(R Z1074 u81 81),Z5361,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2002 u40 40),Z6147,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6743 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4795,(R (R Z7759 u44 44) u98 98),(R u1 Z414 1)⟩,⟨Z1264,Z5607,Z1264,Z1264⟩,⟨Z2276,(R Z6274 u44 44),Z2276,Z2276⟩,⟨(R u127 Z3162 127),(R Z6891 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5129 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u12 Z1410 12),(R (R Z5816 u38 38) u102 102),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u104 Z2494 104),(R Z6474 u44 44),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3300 127),(R Z7066 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R Z7255 u98 98) u118 118),(R u1 Z43 1)⟩,⟨(R Z810 u76 76),(R (R Z5267 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1788 u33 33),(R Z6059 u94 94),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2755,(R Z6654 u44 44),Z2755,Z2755⟩⟩,⟨⟨Z276,Z3817,(R (R Z7641 u94 94) u118 118),Z276⟩,⟨(R u88 Z1114 88),(R (R Z5386 u38 38) u102 102),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u104 Z2075 104),Z6174,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6782 u94 94),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨Z459,Z4855,(R Z7843 u44 44),Z459⟩,⟨Z1294,(R (R Z5672 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2328,(R Z6312 u98 98),Z2328,Z2328⟩,⟨(R u122 Z3209 122),Z6923,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z691,(R (R Z5161 u38 38) u102 102),Z691,Z691⟩,⟨Z1455,(R Z5915 u98 98),Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R Z6502 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R Z7118 u94 94) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7332 u94 94),(R u65 Z116 65)⟩,⟨Z935,(R (R Z5288 u20 20) u84 84),Z935,Z935⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z6680 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R Z7673 u44 44),(R u15 Z309 15)⟩,⟨Z1171,Z5486,Z1171,Z1171⟩,⟨(R (R Z2131 u97 97) u106 106),Z6203,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z6826,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5062 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u122 Z1334 122),Z5731,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u42 Z2354 42),(R Z6410 u98 98),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5203 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1502,Z5970,Z1502,Z1502⟩,⟨(R u49 Z2596 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3710,Z7426,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1044 u17 17),Z5319,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1871,Z6119,Z1871,Z1871⟩,⟨(R u104 Z2891 104),Z6718,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4767,(R Z7702 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1232 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2218,Z6234,Z2218,Z2218⟩,⟨(R u122 Z3111 122),(R Z6851 u44 44),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u12 Z586 12),Z5088,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1383,Z5779,Z1383,Z1383⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6442 u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z7031,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5225 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,Z6000,Z1518,Z1518⟩,⟨Z2658,(R Z6558 u98 98),Z2658,Z2658⟩,⟨Z3500,(R Z7183 u44 44),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7235,(R u65 Z24 65)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R Z5248 u20 20) u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1629,Z6038,Z1629,Z1629⟩,⟨(R Z2699 u84 84),Z6608,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z244,Z3765,(R Z7573 u44 44),Z244⟩,⟨Z1082,Z5368,Z1082,Z1082⟩,⟨(R u104 Z2009 104),(R Z6152 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2992 122),Z6749,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z424 1),Z4815,(R (R Z7766 u98 98) u118 118),(R u1 Z424 1)⟩,⟨Z1273,(R (R Z5621 u38 38) u102 102),Z1273,Z1273⟩,⟨(R (R Z2291 u76 76) u106 106),Z6280,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6899 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5137,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1424,Z5853,Z1424,Z1424⟩,⟨Z2499,Z6480,Z2499,Z2499⟩,⟨Z3320,(R Z7080 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7267 u44 44),(R u65 Z63 65)⟩,⟨(R (R Z887 u17 17) u20 20),(R (R Z5272 u20 20) u84 84),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨Z1797,(R Z6064 u98 98),Z1797,Z1797⟩,⟨(R Z2774 u38 38),Z6659,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z287,Z3828,(R (R Z7647 u44 44) u98 98),Z287⟩,⟨Z1142,Z5392,Z1142,Z1142⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6186,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z6790,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4868 u38 38) u102 102),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1302,(R (R Z5679 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2339,(R Z6330 u44 44),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z6935 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,Z5189,Z696,Z696⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨Z2541,(R Z6512 u94 94),Z2541,Z2541⟩,⟨Z3392,(R (R Z7123 u44 44) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R (R Z7348 u44 44) u94 94),(R u65 Z127 65)⟩,⟨Z960,(R (R Z5302 u20 20) u84 84),Z960,Z960⟩,⟨Z1834,(R Z6094 u118 118),Z1834,Z1834⟩,⟨(R u127 Z2849 127),Z6690,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R Z7679 u44 44),(R u79 Z334 79)⟩,⟨(R u88 Z1211 88),Z5517,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u42 Z2141 42),Z6212,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6831 u94 94),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5069 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1345,Z5751,Z1345,Z1345⟩,⟨(R u42 Z2361 42),Z6416,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3255 127),(R Z6989 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5207 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1506,Z5984,Z1506,Z1506⟩,⟨(R u113 Z2621 113),(R Z6536 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7159,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3719,(R (R Z7434 u94 94) u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,(R (R Z5331 u38 38) u102 102),Z1051,Z1051⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6125 u94 94),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u88 Z2903 88),Z6722,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4772 u20 20) u84 84),(R (R Z7723 u44 44) u94 94),(R u88 Z382 88)⟩,⟨Z1236,(R (R Z5554 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2225,Z6248,Z2225,Z2225⟩,⟨Z3116,Z6860,Z3116,Z3116⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5104,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1390,(R (R Z5794 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7040,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5230 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1522,(R Z6010 u44 44),Z1522,Z1522⟩,⟨(R Z2670 u20 20),(R (R Z6563 u98 98) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3519,(R Z7192 u98 98),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,(R Z7244 u94 94),Z35⟩,⟨(R u15 Z767 15),(R (R Z5257 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u88 Z1650 88),Z6043,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3793,(R (R Z7592 u44 44) u98 98),Z261⟩,⟨Z1086,Z5372,Z1086,Z1086⟩,⟨(R u104 Z2061 104),Z6158,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 Z3004 122),Z6755,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4827,(R (R Z7789 u44 44) u118 118),(R u65 Z440 65)⟩,⟨(R Z1285 u81 81),Z5653,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2295,(R Z6288 u118 118),Z2295,Z2295⟩,⟨Z3192,(R Z6906 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z671,Z5144,Z671,Z671⟩,⟨(R Z1442 u84 84),Z5870,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2511 49),(R Z6486 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7107 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z7284 u44 44),(R u65 Z69 65)⟩,⟨Z908,(R (R Z5276 u20 20) u84 84),Z908,Z908⟩,⟨Z1809,Z6071,Z1809,Z1809⟩,⟨(R Z2778 u38 38),Z6664,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3832,(R Z7655 u44 44),(R Z296 u102 102)⟩,⟨(R u88 Z1156 88),Z5417,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z6192 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6813 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4874 u38 38) u102 102),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1317,Z5706,Z1317,Z1317⟩,⟨Z2343,Z6339,Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z6943,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R (R Z5194 u20 20) u84 84),Z706,Z706⟩,⟨Z1492,Z5959,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6518 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R Z7129 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3683,(R (R Z7360 u98 98) u118 118),Z139⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5309 u20 20) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z1851 104),Z6103,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2859,(R Z6695 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R (R Z7688 u94 94) u98 98),(R u79 Z343 79)⟩,⟨(R u88 Z1218 88),Z5522,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),Z6218,(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u122 Z3099 122),(R Z6836 u94 94),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z551 79),Z5074,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,(R (R Z5756 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2377,(R Z6430 u44 44),Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R Z6997 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5211 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,(R Z5990 u98 98),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z6546 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z7164 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,(R (R Z7442 u94 94) u118 118),(R u1 Z201 1)⟩,⟨Z1058,(R (R Z5343 u38 38) u102 102),Z1058,Z1058⟩,⟨Z1913,(R Z6130 u98 98),Z1913,Z1913⟩,⟨(R u49 Z2927 49),Z6727,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4779 u20 20) u84 84),(R (R Z7728 u94 94) u118 118),(R u88 Z393 88)⟩,⟨Z1248,Z5587,Z1248,Z1248⟩,⟨Z2235,(R Z6256 u98 98),Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z620 15),Z5112,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1395,(R (R Z5807 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6458,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z7047,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5234 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6016,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2678,Z6579,Z2678,Z2678⟩,⟨Z3525,Z7199,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,Z7224,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R (R Z5239 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6588,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7458,(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),(R (R Z5354 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1923 u97 97),Z6138,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6737 u94 94),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4788,(R (R Z7743 u44 44) u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1259 u17 17),Z5604,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6886,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,Z5125,Z643,Z643⟩,⟨(R u12 Z1404 12),(R (R Z5813 u38 38) u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2478 u40 40),Z6471,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3297 127),Z7056,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7252 u44 44) u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z5264 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1770,Z6055,Z1770,Z1770⟩,⟨(R u113 Z2744 113),(R Z6622 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3813,(R (R Z7638 u44 44) u94 94),(R Z272 u38 38)⟩,⟨(R u88 Z1103 88),(R (R Z5382 u38 38) u102 102),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u104 Z2066 104),(R Z6164 u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6768 u94 94),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4841,(R Z7833 u44 44),(R u65 Z450 65)⟩,⟨Z1290,Z5662,Z1290,Z1290⟩,⟨Z2321,(R Z6308 u94 94),Z2321,Z2321⟩,⟨Z3201,(R Z6915 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z688,Z5156,Z688,Z688⟩,⟨Z1447,Z5887,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6498 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7297 u98 98),(R u1 Z92 1)⟩,⟨(R Z915 u81 81),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R Z915 u81 81),(R Z915 u81 81)⟩,⟨(R Z1814 u97 97),(R Z6083 u44 44),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2826 63),(R Z6675 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3862,Z7663,(R u15 Z302 15)⟩,⟨(R u88 Z1165 88),Z5456,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2122,Z6199,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z6823,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5059 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1328,(R (R Z5722 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u42 Z2349 42),Z6404,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),Z6973,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1497 u94 94),Z5966,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6523 u94 94),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3445,(R (R Z7135 u98 98) u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3703,(R (R Z7390 u44 44) u118 118),(R u12 Z159 12)⟩,⟨Z1023,Z5314,Z1023,Z1023⟩,⟨(R u104 Z1863 104),Z6110,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6713,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z4754,(R (R (R Z7695 u94 94) u98 98) u118 118),Z354⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5538,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2212 u44 44),(R Z6226 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u122 Z3108 122),(R Z6845 u98 98),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5079 u38 38) u102 102),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1376,Z5762,Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),Z6436,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R Z7027 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5222 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨Z2645,(R (R Z6552 u44 44) u98 98),Z2645,Z2645⟩,⟨Z3495,Z7173,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z7230,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z5245 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1618,Z6034,Z1618,Z1618⟩,⟨(R Z2696 u84 84),(R Z6595 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7484 u118 118),(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),Z5362,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2004 104),Z6148,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z6744,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4798,(R (R Z7760 u44 44) u98 98),(R u1 Z415 1)⟩,⟨Z1265,Z5613,Z1265,Z1265⟩,⟨Z2285,(R Z6276 u44 44),Z2285,Z2285⟩,⟨(R u127 Z3163 127),(R Z6896 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5130,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u12 Z1413 12),Z5823,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u104 Z2495 104),(R Z6475 u44 44),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3316,Z7070,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z7260 u44 44),(R u1 Z44 1)⟩,⟨Z864,(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),Z864,Z864⟩,⟨(R Z1789 u33 33),(R Z6060 u94 94),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2757,(R Z6655 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z281,Z3823,(R Z7643 u98 98),Z281⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5387 u38 38) u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 Z2076 104),Z6176,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3018,(R Z6783 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z460 12),Z4857,(R (R Z7844 u44 44) u118 118),(R u12 Z460 12)⟩,⟨Z1296,(R (R Z5675 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2329,Z6318,Z2329,Z2329⟩,⟨(R u122 Z3215 122),(R Z6927 u44 44),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z693,(R (R Z5164 u38 38) u102 102),Z693,Z693⟩,⟨Z1464,(R Z5935 u44 44),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z6503 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7119 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R Z7338 u44 44),(R u65 Z117 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5291 u20 20) u84 84),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1821,Z6090,Z1821,Z1821⟩,⟨(R u127 Z2841 127),(R (R Z6682 u44 44) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,Z7674,(R u15 Z320 15)⟩,⟨Z1174,Z5509,Z1174,Z1174⟩,⟨(R (R Z2133 u97 97) u106 106),Z6204,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3068,(R Z6827 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z512,(R (R Z5063 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1335 u94 94),Z5747,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2355 42),(R Z6411 u98 98),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3252 127),(R Z6980 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5204 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1503,Z5978,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7143 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3713,(R Z7429 u44 44),(R Z189 u76 76)⟩,⟨(R Z1045 u17 17),Z5327,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6120,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4768 u20 20) u84 84),(R Z7709 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5547,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2219,Z6242,Z2219,Z2219⟩,⟨(R u122 Z3112 122),Z6852,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5091,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1387,(R (R Z5790 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7032 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,Z6006,Z1519,Z1519⟩,⟨Z2664,(R Z6559 u98 98),Z2664,Z2664⟩,⟨Z3505,(R Z7186 u118 118),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7236 u118 118),(R u65 Z25 65)⟩,⟨(R u15 (R u12 Z764 12) 15),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1630 u24 24),Z6039,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R Z6610 u44 44),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3767,(R (R Z7583 u44 44) u94 94),Z247⟩,⟨Z1083,Z5369,Z1083,Z1083⟩,⟨(R u104 Z2010 104),Z6154,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z2995 122),Z6752,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4817 u38 38) u102 102),(R Z7782 u44 44),(R u1 Z426 1)⟩,⟨Z1280,Z5643,Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u106 106),Z6282,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,Z6901,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z5138,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1427,Z5864,Z1427,Z1427⟩,⟨Z2503,Z6482,Z2503,Z2503⟩,⟨Z3321,Z7095,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7278 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z5273 u20 20) u84 84),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1799,Z6067,Z1799,Z1799⟩,⟨Z2775,Z6660,Z2775,Z2775⟩⟩,⟨⟨Z290,Z3829,(R Z7648 u98 98),Z290⟩,⟨(R Z1151 u24 24),Z5395,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6188,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3030 63),(R Z6791 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z4870 u38 38) u102 102),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1305,Z5701,Z1305,Z1305⟩,⟨Z2340,Z6334,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z6936 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,Z5191,Z697,Z697⟩,⟨Z1471,Z5955,Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,(R Z7125 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R Z7350 u94 94),(R u65 Z128 65)⟩,⟨Z961,(R (R Z5303 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6095 u118 118),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),Z6691,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R (R Z7680 u44 44) u118 118),(R u79 Z335 79)⟩,⟨(R u88 Z1212 88),Z5519,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u42 Z2143 42),(R Z6214 u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6833 u94 94),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5070 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1355,Z5752,Z1355,Z1355⟩,⟨Z2364,Z6418,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z6990 u94 94) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5208 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1507,(R Z5986 u94 94),Z1507,Z1507⟩,⟨(R u113 Z2622 113),(R Z6538 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,Z7160,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3722,(R (R Z7439 u44 44) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1052,Z5336,Z1052,Z1052⟩,⟨(R Z1897 u33 33),(R Z6126 u94 94),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6723,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4773 u20 20) u84 84),(R (R Z7724 u44 44) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1239,(R (R Z5555 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2229,(R Z6250 u94 94),Z2229,Z2229⟩,⟨Z3117,(R Z6869 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5105,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1392,(R (R Z5795 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6454 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7041,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5231 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1525,(R Z6011 u44 44),Z1525,Z1525⟩,⟨(R Z2671 u20 20),(R (R Z6564 u98 98) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3521,Z7193,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7245 u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R (R Z5258 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1655 u94 94),Z6044,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z268,Z3794,(R Z7623 u44 44),Z268⟩,⟨Z1093,(R (R Z5373 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u104 Z2062 104),Z6159,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 Z3006 122),(R Z6759 u44 44),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4829 u38 38) u102 102),Z7791,(R u65 Z441 65)⟩,⟨(R Z1286 u81 81),Z5655,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2300,Z6298,Z2300,Z2300⟩,⟨Z3197,(R Z6907 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨(R Z1443 u76 76),Z5871,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2514 49),(R Z6488 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7108 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3639,(R (R Z7285 u44 44) u118 118),(R Z87 u98 98)⟩,⟨(R (R Z911 u81 81) u84 84),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨Z1810,Z6078,Z1810,Z1810⟩,⟨(R Z2779 u38 38),(R Z6666 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z297 u102 102),Z3854,Z7657,(R Z297 u102 102)⟩,⟨(R u88 Z1158 88),Z5418,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2084 42),(R Z6194 u98 98),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3049 127),(R Z6818 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z491,(R (R Z4875 u38 38) u102 102),Z491,Z491⟩,⟨(R u122 Z1318 122),(R (R Z5708 u38 38) u102 102),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6944 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R (R Z5195 u20 20) u84 84),Z708,Z708⟩,⟨Z1493,Z5960,Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z6519 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,(R Z7131 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z7365 u44 44),Z141⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5310 u20 20) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1852,Z6104,Z1852,Z1852⟩,⟨Z2860,(R Z6696 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R (R Z7691 u94 94) u98 98),(R u79 Z344 79)⟩,⟨(R u88 Z1222 88),(R (R Z5523 u38 38) u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),Z6220,(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u122 Z3100 122),(R (R Z6837 u94 94) u118 118),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z555 79),Z5075,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,(R (R Z5757 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2378,(R Z6431 u44 44),Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z6998 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5212 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1511,(R Z5991 u98 98),Z1511,Z1511⟩,⟨(R u113 Z2633 113),(R Z6547 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z7165 u44 44) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3742,(R Z7444 u98 98),(R u1 Z211 1)⟩,⟨Z1059,Z5344,Z1059,Z1059⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6131 u98 98),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2930 49),Z6728,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4780 u20 20) u84 84),(R (R Z7730 u94 94) u118 118),(R u104 Z394 104)⟩,⟨Z1251,(R (R Z5589 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2236,Z6258,Z2236,Z2236⟩,⟨(R u63 Z3127 63),Z6878,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5114,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u12 Z1397 12),(R (R Z5808 u38 38) u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2454,Z6459,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7048 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5235 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6018,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2679,Z6580,Z2679,Z2679⟩,⟨Z3536,(R Z7200 u118 118),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40073 ok40073)
