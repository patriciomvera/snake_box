import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s25662 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13086605328) (lf 155655) (lf 155655)) (node (lf 1351139265865949226) (lf 8265060165114212745244) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 102762089264516544363790356) (lf 122610311200806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 8707773011286746021908) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 113262784528430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33539064487979) (lf 117653516222508) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 7969903260431649685546) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 136352529055856) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821735768159698950) (lf 900818889037381684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 13288128520) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 107764756545596) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730837) (lf 112155823800336) (lf 121508719730837) (lf 121508719730837)) (node (lf 121509793849541) (lf 981894677446475848) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307833233612) (lf 8117450174931155845132) (lf 130307833233612) (lf 130307833233612)) (node (lf 3178841) (lf 115462277578826) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 918841536836894748) (lf 4630618117) (lf 4630618117)) (node (lf 133603213615283) (lf 9150593952646429409308) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 1062972119552196658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 8707854076080038838292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113259295359110) (lf 927848737836482614) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064504349) (lf 98961684070446) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241820749) (lf 1062926485121237000) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 7969876243231931924530) (lf 3162371) (lf 3162371))) (node (node (lf 5973155849) (lf 102258474057744) (lf 5973155849) (lf 5973155849)) (node (lf 40136939708425) (lf 9150593965840568942644) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 1098997064119549960) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 9002956967253887303740) (lf 3227955) (lf 3227955))) (node (node (lf 516119) (lf 819740897712635932) (lf 516119) (lf 516119)) (node (lf 61028197556295) (lf 981902372551442516) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 972854492306014220) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 120960775323736) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4899020807) (lf 98960543219756) (lf 4899020807) (lf 4899020807)) (node (lf 64325255864341) (lf 918833285130780716) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 14966882372) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 13153894438) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 112155823800366) (lf 516143) (lf 516143)) (node (lf 794719) (lf 118753161691144) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 972880879511109688) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 136347495284752) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 963870383332311094) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044872) (lf 765688905285812236) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3547567) (lf 8707773037675025088580) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 927827290380156956) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 6375653384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 7969759133148945661972) (lf 16846315731) (lf 16846315731)) (node (lf 3506545) (lf 1098993765584797778) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624270987) (lf 117653516083244) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1116994970222805036) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 14966997074) (lf 1794139) (lf 1794139)) (node (lf 14020102023849557327932) (lf 1062970465587003430) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 46732801187861) (lf 119859854393428) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 1117015860944044078) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764448) (lf 458760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 1062960569982206008) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 1008906378532012048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478226456770) (lf 9150566947541339553850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 846753699786588172) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 9003002007648207601732) (lf 3260747) (lf 3260747))) (node (node (lf 10847144912192639614982) (lf 7379535384781250838556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045651) (lf 9396019212) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498612) (lf 9002857866071852417044) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 13086916624) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1004406082405629994) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 9932963860) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771370446980) (lf 7516569635) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916399648939) (lf 136347495596076) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1099000919389798492) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 129753781469226) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 819740897712504848) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 9150503893848021368884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1089999768121016514) (lf 13556596744) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309867) (lf 9002893916859104002108) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 123151745450000) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 130305886871693) (lf 981896874993287244) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 891789699013197836) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 134153975529546) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 981891931620196380) (lf 13221601413) (lf 13221601413)) (node (lf 1089971177462849682) (lf 102258474074156) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798001593970114710) (lf 778296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 882798990016725030) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224988445433233416) (lf 1008913531129298998) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094124061) (lf 100061195714606) (lf 4094124061) (lf 4094124061)) (node (lf 105180088500219139439820828) (lf 846758097832804360) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3227907) (lf 8707755013380910923826) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028833030733832) (lf 117653515894800) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 57730333745221) (lf 837769593765707830) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 134148204068872) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 9002983988851651575868) (lf 3375413) (lf 3375413))) (node (node (lf 1319067) (lf 927827290380140572) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 1008926169741606996) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1062926485121990668) (lf 7852679251) (lf 7852679251)) (node (lf 3342691) (lf 14764802140) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205138888510980100) (lf 107214597963820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716799950764785684) (lf 98963563118636) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120901705) (lf 1062972120760156228) (lf 8120901705) (lf 8120901705)) (node (lf 1130536563082215610) (lf 1098986069003108390) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14161240211) (lf 112163272949836) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1008919572671741998) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 11408850952) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 1098981670956531768) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 918833285130780688) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 900822185693216826) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 9395552268) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 129755526299716) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 1116978477548290076) (lf 6509830161) (lf 6509830161)) (node (lf 120410953375891) (lf 122608700391432) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 8117369114535909539860) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 9003074076237361938520) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7453250302387237781643) (lf 123151745310764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 963880277192015916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 7231925411090868355114) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 136352529055828) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115943859833552900) (lf 8043600170231632674868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 12616957960) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 852024) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 927843783054671888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058124478159274122) (lf 918844280784126024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742765) (lf 9395699724) (lf 7315742765) (lf 7315742765)) (node (lf 3490127) (lf 118760544075846) (lf 3490127) (lf 3490127))) (node (node (lf 90068884478223274941366282) (lf 8043618171436002656284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 1004423672578670604) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885383860) (lf 7748515297854340235284) (lf 136355885383860) (lf 136355885383860)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 13087146000) (lf 1597575) (lf 1597575)) (node (lf 32439284424723) (lf 1008892084881096732) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748167) (lf 11409285162) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 8117513229723985657876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 112160656171140) (lf 136347495456814) (lf 112160656171140) (lf 112160656171140)) (node (lf 138001394393259) (lf 1008926169741606956) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869901) (lf 882782497342062600) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 11945836594) (lf 1056881) (lf 1056881))) (node (node (lf 1543675913) (lf 927827290380009488) (lf 1543675913) (lf 1543675913)) (node (lf 8486466157489772093634) (lf 963869282075836468) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258181) (lf 14764703752) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 9002902924058358759484) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 117655261069328) (lf 270363) (lf 270363)) (node (lf 130306960629901) (lf 8265123241897275113548) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 8707773006888699510796) (lf 16040943823) (lf 16040943823)) (node (lf 3318163) (lf 8707854105766852788298) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 107212853608476) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286643) (lf 5637521452) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 129757338239032) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200461528) (lf 103358120001574) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 900822184887795758) (lf 4094009373) (lf 4094009373)) (node (lf 123709890863261) (lf 945837291111350280) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326211) (lf 134152364916786) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 136347495268368) (lf 3959660571) (lf 3959660571)) (node (lf 12101460469257547055112) (lf 900819988549009462) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 7231790286609372577804) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 9003074060844199149628) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 1008892084880769052) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 1117015860944044116) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 9932423188) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 16375513192) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2885804043) (lf 109964249595948) (lf 2885804043) (lf 2885804043)) (node (lf 16443154611) (lf 963870381587218476) (lf 16443154611) (lf 16443154611)) (node (lf 136903762043081) (lf 1004421477447696454) (lf 136903762043081) (lf 136903762043081)) (node (lf 8657936477) (lf 14496235558) (lf 8657936477) (lf 8657936477))) (node (node (lf 1946329107) (lf 112163273179212) (lf 1946329107) (lf 1946329107)) (node (lf 680003) (lf 123151745450030) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 97860293378056) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 972885277557686328) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 98963563118608) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 918836586081779770) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 6567806579146423091212) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 945863680867319876) (lf 3211591) (lf 3211591))) (node (node (lf 319523) (lf 810733700471226396) (lf 319523) (lf 319523)) (node (lf 1089988771729391762) (lf 134155384815624) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131061) (lf 9932570644) (lf 8121131061) (lf 8121131061)) (node (lf 3424633) (lf 1099008059235991656) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957888523) (lf 136347495268387) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252212596886) (lf 1117002666804314156) (lf 135252212596886) (lf 135252212596886)) (node (lf 121510733373595) (lf 15838576735) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 972870983906426922) (lf 1007727) (lf 1007727))) (node (node (lf 810733704834072708) (lf 1008926176385433690) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 918844288368394372) (lf 837768492375031860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942115) (lf 891820483057057800) (lf 942115) (lf 942115)) (node (lf 3473695) (lf 990907372917112888) (lf 3473695) (lf 3473695))) (node (node (lf 103914386186381) (lf 102262098051088) (lf 103914386186381) (lf 103914386186381)) (node (lf 42336231399437) (lf 981894675970031688) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1098955282677432332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 134153707094086) (lf 3342675) (lf 3342675))) (node (node (lf 15704875146) (lf 7527172387765978988572) (lf 15704875146) (lf 15704875146)) (node (lf 64327403610181) (lf 1004406080929234964) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 8707745989688981749780) (lf 8121147479) (lf 8121147479)) (lf 3441023)))) (node (node (node (node (lf 873778601320824964) (lf 107212853067804) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 92487031319406406267060242) (lf 963856089681149980) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441649815) (lf 1004423674591936554) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 972858890352525332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 107214463991860) (lf 5301739535) (lf 5301739535)) (node (lf 1126003273486450842) (lf 1117015860944044076) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555767837) (lf 945832893064773640) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969249) (lf 7969840214434912895026) (lf 8657969249) (lf 8657969249))) (node (node (lf 3825377289) (lf 1116978477548142608) (lf 3825377289) (lf 3825377289)) (node (lf 8486466157489704943750) (lf 1116991671688134708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 990907372917112840) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 120958896275516) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 1117015860944044048) (lf 221207) (lf 221207)) (node (lf 1062970472097464460) (lf 113257214541902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473761) (lf 120960372670546) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 3087368227) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 7516569644) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287332425) (lf 972880879511134268) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 972880879511109670) (lf 1007707) (lf 1007707))) (node (node (lf 5570453523) (lf 1116999922454822970) (lf 5570453523) (lf 5570453523)) (node (lf 12685058205) (lf 1116994970222805038) (lf 12685058205) (lf 12685058205)) (node (lf 1008927827197264028) (lf 1098959680723648520) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293449) (lf 882808885621522488) (lf 3293449) (lf 3293449))) (node (node (lf 3959644171) (lf 109955994992656) (lf 3959644171) (lf 3959644171)) (node (lf 118760746303684) (lf 1008906378532257846) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642313) (lf 7969660049559096819724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 9002902928456405270596) (lf 3391803) (lf 3391803))) (node (node (lf 1826967) (lf 819740897712652316) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1098959680723795988) (lf 16443662547) (lf 16443662547)) (node (lf 3408241) (lf 990907373722501202) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10403029131) (lf 113254932701228) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460757) (lf 900822184887795756) (lf 134702859460757) (lf 134702859460757)) (node (lf 136354476007638) (lf 1004421477716131914) (lf 136354476007638) (lf 136354476007638)) (node (lf 7852499005) (lf 16375513126) (lf 7852499005) (lf 7852499005))) (node (node (lf 1946329093) (lf 981897981551394894) (lf 1946329093) (lf 1946329093)) (node (lf 1728707) (lf 117655261069358) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 972875381952888840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 13288128568) (lf 3473689) (lf 3473689))) (node (node (lf 51129237020685) (lf 927841584031383568) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 102262098264122) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 801717703244398604) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 8707836088069808390212) (lf 3424585) (lf 3424585))) (node (node (lf 1876149) (lf 9150395794262824747036) (lf 1876149) (lf 1876149)) (node (lf 48933972369477) (lf 122604942196748) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 1062930883168108564) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 107214597963822) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 1117004865827602476) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 16376389748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 103365502009386) (lf 2105591) (lf 2105591))) (node (node (lf 188423) (lf 123152819290179) (lf 188423) (lf 188423)) (node (lf 47834058006599) (lf 7600959377255090946100) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 972885277557686280) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 1098999263142838328) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638221) (lf 109956800512016) (lf 103914654638221) (lf 103914654638221)) (node (lf 59929625468997) (lf 8265105225299742343240) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307833233612) (lf 7453367388276404027404) (lf 130307833233612) (lf 130307833233612)) (node (lf 3359063) (lf 9003002008747719229510) (lf 3359063) (lf 3359063))) (node (node (lf 59927477723179) (lf 900805694897848348) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 1062972117538930708) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 891794097059708948) (lf 7986667575) (lf 7986667575)) (lf 107212852920336))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 918820093407363100) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632852) (lf 129757338239014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 115458653700116) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000834017453136196747268) (lf 13086916654) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 67623924949019) (lf 119852807913516) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555817045) (lf 1004423677678944344) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 115460130095146) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 85764859985936) (lf 5838921751) (lf 5838921751)) (node (lf 118211393167559) (lf 918833285667848244) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 972886377069330440) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7969876248729490063420) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730829) (lf 112157702848528) (lf 121508719730829) (lf 121508719730829)) (node (lf 130305886871749) (lf 1008916275210747976) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906668748) (lf 882782499758440460) (lf 15906668748) (lf 15906668748)) (node (lf 3211609) (lf 120959835799626) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630683653) (lf 927848736091652124) (lf 4630683653) (lf 4630683653)) (node (lf 133603213598867) (lf 1116978477548830748) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 1099000916571226162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 9003001981259928535060) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9346855575561) (lf 107214598209590) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124085) (lf 1008905279020367918) (lf 4094124085) (lf 4094124085)) (node (lf 51132995575837) (lf 1098955282677071880) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 882803390479368242) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638220111880) (lf 109955994976272) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 57730333745223) (lf 1116991671688364084) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876165) (lf 1062970465587003400) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 8117540273311982485564) (lf 3277107) (lf 3277107))) (node (node (lf 778263) (lf 837755296490553372) (lf 778263) (lf 778263)) (node (lf 43435743043599) (lf 1008923970718318676) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 9002983962463372509196) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195235) (lf 14496366680) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1140924421) (lf 107214463729708) (lf 1140924421) (lf 1140924421)) (node (lf 64325524299797) (lf 927840484519739436) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769417) (lf 1004418178778546244) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250203) (lf 945863679390810150) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 109964249923656) (lf 12013723795) (lf 12013723795)) (node (lf 1548449) (lf 112157702848558) (lf 1548449) (lf 1548449)) (node (lf 778331) (lf 129749620146184) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 990895278289027128) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 819754091852234768) (lf 14698127515) (lf 14698127515)) (node (lf 58829174317131) (lf 1008906379606097974) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860028488) (lf 76969572352012) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178821) (lf 118760409858116) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 85767544487964) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 122606955347976) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 8117333085738890510356) (lf 16846315699) (lf 16846315699)) (node (lf 3539313) (lf 9003002018643323879512) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11476885643) (lf 117660831105068) (lf 11476885643) (lf 11476885643)) (node (lf 65424767508519) (lf 918844280247222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 14496292952) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102023849020457020) (lf 1098999263142838310) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 83418980840616371454885892) (lf 123158389325908) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115943860034904130) (lf 136347495825454) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397716005191840) (lf 134148203675656) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440925) (lf 14093533240) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280084) (lf 100063074762768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8043708269824413548682) (lf 1008908578629353530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 882782497342423052) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 1062957271447568452) (lf 3359055) (lf 3359055))) (node (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 14966423564) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498548) (lf 7305793440084505690132) (lf 136355885498548) (lf 136355885498548)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 119859854393360) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 927827292662120476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 1004410480452206634) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 129752305074196) (lf 16577650871) (lf 16577650871))) (node (node (lf 112159649513604) (lf 7516741678) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399648923) (lf 1008923970718318636) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 1099008066416705644) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058960071049438) (lf 134151828045866) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14429642887) (lf 837755296490422288) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 927840484922605620) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1062960569982205960) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 108864268189756) (lf 3391789) (lf 3391789))) (node (node (lf 8117414157133615939724) (lf 7516880912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130306960629957) (lf 1008918473160163404) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960527) (lf 9002902897670079692812) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 7969939306820854759498) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1220741) (lf 1008892084880695324) (lf 1220741) (lf 1220741)) (node (lf 1089973376486105234) (lf 109955994992684) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1777753) (lf 1826872) (lf 1777753) (lf 1777753)) (node (lf 140754200477940) (lf 891806189405683750) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971784716) (lf 107214598438966) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661785629) (lf 1008906378532012078) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890977997) (lf 882786895388639240) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260675) (lf 120958225186866) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 119852807585808) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 7527172402059630149686) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1099008059235991560) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 990895279094595644) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 85767544471580) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 119854284357716) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1098955282677825548) (lf 7852679219) (lf 7852679219)) (node (lf 3178857) (lf 129757136912476) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1138699) (lf 107214866432044) (lf 1138699) (lf 1138699)) (node (lf 12685058227) (lf 1116991671687872556) (lf 12685058227) (lf 12685058227)) (node (lf 103972048137830297584173128) (lf 1099000917779185732) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255348845) (lf 13288128550) (lf 8255348845) (lf 8255348845))) (node (node (lf 14161436819) (lf 963882483530252364) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 1117005965339246638) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 972870983906312200) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 909834881834975288) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 927840484519739408) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 8265042167208377647162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 76972793577484) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 134153572876356) (lf 3293509) (lf 3293509))) (node (node (lf 1319069) (lf 7379508363183486566428) (lf 1319069) (lf 1319069)) (node (lf 133605092909203) (lf 778248) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679253) (lf 8707664924895688933396) (lf 7852679253) (lf 7852679253)) (node (lf 3252619) (lf 1062970465587101788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 123158389325868) (lf 1155085) (lf 1155085)) (node (lf 135801968418967) (lf 981894675969933356) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439179) (lf 852063) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 7305712387385840779306) (lf 1056879) (lf 1056879))) (node (node (lf 85771907383428) (lf 981902379597906006) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 8264961099116549947444) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 972880879511109640) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 15838576696) (lf 3359007) (lf 3359007))) (node (node (lf 86322065875085) (lf 102260219002896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 918844282663174216) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 972854491232010252) (lf 62129722662957) (lf 62129722662957)) (node (lf 3539279) (lf 120959567364166) (lf 3539279) (lf 3539279))) (node (node (lf 90068884532266470469812234) (lf 8264979100320919928860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076869) (lf 76972793782284) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 7969876226739257507860) (lf 2023543) (lf 2023543)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 85764860043292) (lf 1204363) (lf 1204363)) (node (lf 92487031319406406334308386) (lf 85769423847452) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 14966669354) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 945837292588253204) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 136352529055790) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 119854284357676) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 891789696731021320) (lf 6241869853) (lf 6241869853)) (node (lf 1056865) (lf 1062947375842525234) (lf 1056865) (lf 1056865))) (node (node (lf 3825393685) (lf 85767544340496) (lf 3825393685) (lf 3825393685)) (node (lf 7896134315035445444742) (lf 981883680853753908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 851976) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 111063291478076) (lf 3408175) (lf 3408175))) (node (node (lf 270359) (lf 1117010363385823248) (lf 270359) (lf 270359)) (node (lf 1062970472097464516) (lf 1008918474234003532) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 118756651761676) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 9003002010946742485066) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 1116978477548199964) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579221) (lf 117653515911212) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 134155384815672) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 129749620293670) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 107214866645050) (lf 3422724115) (lf 3422724115)) (node (lf 12685107381) (lf 102260219002926) (lf 12685107381) (lf 12685107381)) (node (lf 123160135155916) (lf 990873288056143880) (lf 123160135155916) (lf 123160135155916)) (node (lf 3350935) (lf 8707854092572713254962) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 98959536537616) (lf 6107144219) (lf 6107144219)) (node (lf 119310502125765) (lf 918834385179476022) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255904018630) (lf 7453151215494289850380) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522871) (lf 108864805060676) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 85769423519772) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 136347495825492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 945837291111497748) (lf 7718199347) (lf 7718199347)) (node (lf 3260781) (lf 134156257230956) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2885902347) (lf 112155286667299) (lf 2885902347) (lf 2885902347)) (node (lf 134702322573461) (lf 1008906378532012076) (lf 134702322573461) (lf 134702322573461)) (node (lf 136904298930377) (lf 13556768842) (lf 136904298930377) (lf 136904298930377)) (node (lf 8657936445) (lf 14764703782) (lf 8657936445) (lf 8657936445))) (node (node (lf 5704425491) (lf 1117004870861127756) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 7516880942) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 882803388063301640) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375385) (lf 990899676335603768) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 1116991671687872528) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 9150503897146556252218) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 765688906225369100) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 9002956971651933814852) (lf 3227975) (lf 3227975))) (node (node (lf 352291) (lf 8043591149838238384156) (lf 352291) (lf 352291)) (node (lf 1089990970752647314) (lf 1004384090159480844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 945837291111645204) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 136347495456812) (lf 15944059559941) (lf 15944059559941)) (node (lf 16510279830) (lf 112155823800364) (lf 16510279830) (lf 16510279830)) (node (lf 138003407855819) (lf 15839518828) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 990885382684344362) (lf 974959) (lf 974959))) (node (node (lf 98966516703364) (lf 119859854573658) (lf 98966516703364) (lf 98966516703364)) (node (lf 1026930679425286276) (lf 8264979113515059462196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 909834881834975240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1062964968028782648) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730843) (lf 1116994970222805008) (lf 121508719730843) (lf 121508719730843)) (node (lf 59929625469003) (lf 1008916274136907848) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315693613) (lf 103363488743436) (lf 7315693613) (lf 7315693613)) (node (lf 3375445) (lf 8117513257211776352326) (lf 3375445) (lf 3375445))) (node (node (lf 128655344099466) (lf 7600959364060951412764) (lf 128655344099466) (lf 128655344099466)) (node (lf 48933972254741) (lf 9932890132) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 9002893894868871446548) (lf 8121147447) (lf 8121147447)) (lf 3473791)))) (node (node (node (node (lf 872488965) (lf 878301993364799516) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 8265123215508996046876) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 1099000916034355242) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 8707836061681529323540) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 1126003273486385306) (lf 136347495825452) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510321741) (lf 972854491231649800) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 8117414167024857743410) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972860937) (lf 3087368208) (lf 5972860937) (lf 5972860937)) (node (lf 1646665) (lf 8265123228703135580212) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1098993765584617480) (lf 15906676933) (lf 15906676933)) (node (lf 3522863) (lf 12617318460) (lf 3522863) (lf 3522863))) (node (node (lf 221199) (lf 136347495825424) (lf 221199) (lf 221199)) (node (lf 8707854107422429315212) (lf 1117005965339295822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 134149814779916) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490145) (lf 14093713490) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 4496670764) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 136347495284780) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769429) (lf 1099000917242314812) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 990895278289027110) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 109964249694280) (lf 10134659219) (lf 10134659219)) (node (lf 103916332548252) (lf 109956800512046) (lf 103916332548252) (lf 103916332548252)) (node (lf 121510666272924) (lf 93461307244552) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178765) (lf 891816085010481208) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 5637521424) (lf 6107389979) (lf 6107389979)) (node (lf 14497161414) (lf 100063075008566) (lf 14497161414) (lf 14497161414)) (node (lf 108807751488355205487820872) (lf 666609717644263436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506491) (lf 111063828348996) (lf 3506491) (lf 3506491))) (node (node (lf 999887088542466190) (lf 837755296490569756) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 50033618231379) (lf 1008926170815397978) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 6567806583544469602324) (lf 16443662515) (lf 16443662515)) (node (lf 3441009) (lf 8707854110164899299410) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11476770955) (lf 5637505059) (lf 11476770955) (lf 11476770955)) (node (lf 16443154581) (lf 102260219002924) (lf 16443154581) (lf 16443154581)) (node (lf 136354006221000) (lf 1062972121162809418) (lf 136354006221000) (lf 136354006221000)) (node (lf 7315628093) (lf 1098993765584617510) (lf 7315628093) (lf 7315628093))) (node (node (lf 3557007381) (lf 1008919579315667022) (lf 3557007381) (lf 3557007381)) (node (lf 1613893) (lf 1117010363385823278) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450662432) (lf 97863514603528) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490073) (lf 1062958370958917688) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569877) (lf 100061195714576) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 1116994970223018042) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 7305712370893166362636) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 9002983993249698086980) (lf 3162443) (lf 3162443))) (node (node (lf 15302295684) (lf 819740899725983772) (lf 15302295684) (lf 15302295684)) (node (lf 64327403610195) (lf 1004406080392364044) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641320629) (lf 1098959680723943444) (lf 136905641320629) (lf 136905641320629)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 107214866432046) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 113255335444524) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1004421478253002834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 107763548586026) (lf 2105583) (lf 2105583))) (node (node (lf 450583) (lf 123158389456992) (lf 450583) (lf 450583)) (node (lf 98531217821735768226848834) (lf 900818887158333492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 990899676335603720) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 129749620686904) (lf 3227943) (lf 3227943))) (node (node (lf 121508719763613) (lf 1008916274136809488) (lf 121508719763613) (lf 121508719763613)) (node (lf 51132458639373) (lf 963880278936961096) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906717924) (lf 107761535320076) (lf 15906717924) (lf 15906717924)) (node (lf 3408215) (lf 1062958370959196230) (lf 3408215) (lf 3408215))) (node (node (lf 59926403964941) (lf 9150485866255372320796) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 8707754996888236507156) (lf 16712130803) (lf 16712130803)) (lf 2953076752))))) (node (node (node (node (node (lf 1106053) (lf 107214866432016) (lf 1106053) (lf 1106053)) (node (lf 1351139265865949196) (lf 9150503880653881835548) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 102762974726248130400518164) (lf 134155384815654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 118757188632596) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093899) (lf 117660831105070) (lf 112710479093899) (lf 112710479093899)) (node (lf 94905178124558541550665754) (lf 123151745450028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 1062972122102333528) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023663) (lf 120957688315946) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 85764994203664) (lf 12282159251) (lf 12282159251)) (node (lf 127007486189767) (lf 8265060178308352278580) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 1062958370958917640) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 882808888037507132) (lf 3195179) (lf 3195179))) (node (node (lf 6936696433977169445004) (lf 113255335444496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 130306960629963) (lf 9150593976835685220424) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 13556842570) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 107212853379100) (lf 10000375941) (lf 10000375941)) (node (lf 837769598330101906) (lf 98959536537644) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9076798002144061571222) (lf 122608700391480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 1062930883168501780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035172900632860393480) (lf 963877534855512118) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064438813) (lf 98963563118638) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241820701) (lf 81366410756104) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8707746006181656166450) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028833030750228) (lf 112155286667280) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 48933166964745) (lf 7379535399074901999670) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1098999263142838280) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 972880880585080892) (lf 3309875) (lf 3309875))) (node (node (lf 516111) (lf 900805692213264412) (lf 516111) (lf 516111)) (node (lf 12322920488879339945998) (lf 117655261069396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 8707854071681992327180) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 129756868477016) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4899020805) (lf 100059182366755) (lf 4899020805) (lf 4899020805)) (node (lf 11363716799950966136882) (lf 98961684070444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510288969) (lf 1004421477313478724) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 972885277557686310) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 1117002671837872200) (lf 14161207443) (lf 14161207443)) (node (lf 2105533) (lf 1117004865827602478) (lf 2105533) (lf 2105533)) (node (lf 778327) (lf 801734195516096520) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 103361072824376) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 837768490630152208) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 9150593966940080570422) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 846753699786440716) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 120959433146436) (lf 3195205) (lf 3195205))) (node (node (lf 270353) (lf 1008892084880785436) (lf 270353) (lf 270353)) (node (lf 102158438020455122562727954) (lf 97862910623752) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 765693307493105684) (lf 16309182643) (lf 16309182643)) (node (lf 3178869) (lf 1062968266563846232) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13624369291) (lf 119859854393388) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 927851479636181036) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 14967046232) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020074998952721350716) (lf 129749620686886) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 99516339626131) (lf 7516880931) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681079912863791333380) (lf 819754093865517108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 882808885621522440) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 14496235576) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634004080183119200394) (lf 9150593969139103825978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 891789696731381772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440975) (lf 1098986069003403332) (lf 3440975) (lf 3440975))) (node (node (lf 32438747504683) (lf 837755298235498524) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 1004418175020449804) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498612) (lf 7453367392674450538516) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 123151745048592) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 963856087936303132) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1004411579963850794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 134150351650836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112160656171146) (lf 13087146030) (lf 112160656171146) (lf 112160656171146)) (node (lf 138001394393267) (lf 117655261069356) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869909) (lf 76968364179464) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9003001993354556440618) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 900805692213133328) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 8043708256622689763380) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 14093533192) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 7969885255928744820796) (lf 3457325) (lf 3457325))) (node (node (lf 8117414155484147122316) (lf 136347495596048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 121509793800333) (lf 112157702914124) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 111060070252556) (lf 7449927727) (lf 7449927727)) (node (lf 3539291) (lf 8707836091368343273546) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 1008892084880957468) (lf 13221666949) (lf 13221666949)) (node (lf 1089973376620322962) (lf 112155286683692) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332287348821) (lf 122609640030264) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437720) (lf 11408850982) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1224996691971784712) (lf 900827140340645946) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4094074925) (lf 100063074762798) (lf 4094074925) (lf 4094074925)) (node (lf 123709890977949) (lf 891794094777597960) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 11946229810) (lf 3285391) (lf 3285391))) (node (node (lf 1946378259) (lf 123151745122320) (lf 1946378259) (lf 1946378259)) (node (lf 57729259970569) (lf 900819986669961270) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 6567707499954620760076) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 9003002003250161090620) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 963856087935975452) (lf 1319055) (lf 1319055)) (node (lf 131405532717199) (lf 1117012562409111636) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 9003074034455920082956) (lf 7986896947) (lf 7986896947)) (node (lf 3211625) (lf 134155183489116) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885787659) (lf 109955994976291) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 900819985864507436) (lf 134702859460787) (lf 134702859460787)) (node (lf 123709622509769) (lf 13288333382) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255283293) (lf 972886377069330470) (lf 8255283293) (lf 8255283293))) (node (node (lf 7748434236364146507923) (lf 981896882039767116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 117653516222510) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 990885382684229640) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 13153894456) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 98961684070416) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 900822187572265018) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 1062926485121449996) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 7969939303522319876164) (lf 3342661) (lf 3342661))) (node (node (lf 15100813469) (lf 7527082315773431414812) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970954113218) (lf 1826824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131109) (lf 846758097833099284) (lf 8121131109) (lf 8121131109)) (node (lf 3375481) (lf 1098999263142936668) (lf 3375481) (lf 3375481)))) (node (node (node (lf 15944059559947) (lf 7516553251) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282380438) (lf 1008916274136809516) (lf 12282380438) (lf 12282380438)) (node (lf 138003542139091) (lf 1826920) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 846770192461004842) (lf 1056863) (lf 1056863))) (node (node (lf 98966516703378) (lf 1008923977362178134) (lf 98966516703378) (lf 98966516703378)) (node (lf 112713432342661) (lf 819754095744565300) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 990895278289027080) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 16375513144) (lf 3408159) (lf 3408159))) (node (node (lf 103914386186389) (lf 963872580610506768) (lf 103914386186389) (lf 103914386186389)) (node (lf 51132458688581) (lf 8043708267617806041160) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 76972793724940) (lf 7584194637) (lf 7584194637)) (node (lf 3162451) (lf 13288407110) (lf 3162451) (lf 3162451))) (node (node (lf 12483649674) (lf 837755300114546716) (lf 12483649674) (lf 12483649674)) (node (lf 64327672078421) (lf 1062972117002059788) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147507) (lf 8117450179329202356244) (lf 8121147507) (lf 8121147507)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 85766403620892) (lf 1597579) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 1116978477548601372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1004418177033715754) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 9002956945263654748180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973575) (lf 878304193998700596) (lf 1140973575) (lf 1140973575)) (node (lf 846779546229620890) (lf 1117012562409111596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767885) (lf 909804095508938760) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 7305757427780161077298) (lf 8658034801) (lf 8658034801))) (node (node (lf 5972877333) (lf 1008892084880637968) (lf 5972877333) (lf 5972877333)) (node (lf 8486430125394151096454) (lf 1008905279020630068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 15838576648) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 7969903270327254335548) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 1008926169741606928) (lf 270351) (lf 270351)) (node (lf 990904631520952460) (lf 1117004865827897420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877774) (lf 120955675049996) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408225) (lf 9003074068540780544074) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 1116978477548462108) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864371) (lf 119852807602220) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401673) (lf 12617244732) (lf 5973401673) (lf 5973401673)) (node (lf 1007731) (lf 891816085010481190) (lf 1007731) (lf 1007731))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 12685107357) (lf 1008908577555300398) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197264028) (lf 81370839941128) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178761) (lf 9003001997752602951730) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 100059182383120) (lf 3959644179) (lf 3959644179)) (node (lf 118760746303684) (lf 918834387058524214) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642343) (lf 81373255860236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 7969885260326791331908) (lf 3178809) (lf 3178809))) (node (node (lf 1826971) (lf 1116978477548273692) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 8265123247394833252438) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 990873288056291348) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 8117540285406610391122) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 112155286855724) (lf 5033517067) (lf 5033517067)) (node (lf 12685058197) (lf 100063074762796) (lf 12685058197) (lf 12685058197)) (node (lf 1117015867454570696) (lf 14966931530) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852630109) (lf 852006) (lf 7852630109) (lf 7852630109))) (node (node (lf 29139004465171) (lf 113262784577614) (lf 29139004465171) (lf 29139004465171)) (node (lf 1630403) (lf 136347495596078) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517664) (lf 891810587452260360) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408153) (lf 1062957271447273528) (lf 3408153) (lf 3408153))) (node (node (lf 33537051025421) (lf 837769590141796368) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206509478091) (lf 963872580610719802) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 93467883945996) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 8117540277710028996676) (lf 3293511) (lf 3293511))) (node (node (lf 417827) (lf 8264952078723155656732) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 122604942049292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852564565) (lf 972858889278521364) (lf 7852564565) (lf 7852564565)) (lf 3506553))) (node (node (node (lf 24740152582149) (lf 136352529055788) (lf 24740152582149) (lf 24740152582149)) (node (lf 3825655861) (lf 1008918473160097836) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 16375513151) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 1062942977796014122) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 837768494254080052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 13153894408) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1098993765584617528) (lf 3522847) (lf 3522847))) (node (node (lf 88521223348365) (lf 918844280247222288) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132458688525) (lf 109958679658568) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 8707709956493916209164) (lf 7315497005) (lf 7315497005)) (node (lf 3391829) (lf 972886378143219782) (lf 3391829) (lf 3391829))) (node (node (lf 128655344099466) (lf 900805693018800156) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327403610133) (lf 14966489108) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896951) (lf 7969885233938512265236) (lf 7986896951) (lf 7986896951)) (lf 3506559)))) (node (node (node (node (lf 4630585349) (lf 878304192388087836) (lf 4630585349) (lf 4630585349)) (node (lf 100617462112403) (lf 981870488190664732) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 1004410480989077554) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 9002983966861419020308) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892706443) (lf 900827140072210486) (lf 13892706443) (lf 13892706443)) (node (lf 1126002723126591642) (lf 819754091852234798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555702301) (lf 990868890009567240) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105593) (lf 7305793456577180106802) (lf 2105593) (lf 2105593))) (node (node (lf 5973155861) (lf 98959536521232) (lf 5973155861) (lf 5973155861)) (node (lf 48933166964805) (lf 981883682330198068) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 118754235842568) (lf 1941733) (lf 1941733)) (node (lf 3162419) (lf 129754989428796) (lf 3162419) (lf 3162419))) (node (node (lf 516123) (lf 85764994334748) (lf 516123) (lf 516123)) (node (lf 1062970472097415308) (lf 8265123242996786741326) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171752) (lf 8117513225325939146764) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3514795) (lf 129756465823826) (lf 3514795) (lf 3514795)))) (node (node (node (lf 108861718642823) (lf 13086605356) (lf 108861718642823) (lf 108861718642823)) (node (lf 33538930286613) (lf 837768490630152236) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288981) (lf 1004413780731969604) (lf 6510288981) (lf 6510288981)) (node (lf 8255135803) (lf 1062952873400696870) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 963880284506996808) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 1008916274136809518) (lf 516155) (lf 516155)) (node (lf 123160135041180) (lf 103358119854088) (lf 123160135041180) (lf 123160135041180)) (node (lf 3244301) (lf 12616958008) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 123151745138704) (lf 10537361555) (lf 10537361555)) (node (lf 14497161412) (lf 1116992771199762486) (lf 14497161412) (lf 14497161412)) (node (lf 13282160193960349040712) (lf 8707529812508821061644) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522875) (lf 7969903274725300846660) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 900805692213280796) (lf 1318945) (lf 1318945)) (node (lf 47834460741651) (lf 9150593986731289870426) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 765693304271880212) (lf 16577880275) (lf 16577880275)) (node (lf 3457393) (lf 9003002015344788996178) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624254603) (lf 5637693484) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574676) (lf 1008908577555300396) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570696) (lf 1099000918181838922) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102023849557459036) (lf 118754235842598) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 5704491029) (lf 113262784806990) (lf 5704491029) (lf 5704491029)) (node (lf 46734412161093) (lf 1117012562409111598) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 1062947375842476040) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522841) (lf 13556596792) (lf 3522841) (lf 3522841))) (node (node (lf 51131384569869) (lf 963870381587218448) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416439435) (lf 963872582355566650) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 97865930522636) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 990899677141106756) (lf 3195211) (lf 3195211))) (node (node (lf 56628540203047) (lf 8264961085922410414108) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972369429) (lf 1004410478438940684) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641205941) (lf 103364025614356) (lf 136905641205941) (lf 136905641205941)) (lf 3375485))) (node (node (node (lf 24740957888517) (lf 109964249595950) (lf 24740957888517) (lf 24740957888517)) (node (lf 1405189058262908980) (lf 113257214492716) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956933029609626) (lf 1004423677276291154) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 7969876238833885413418) (lf 2105567) (lf 2105567))) (node (node (lf 712727) (lf 1117015865977405536) (lf 712727) (lf 712727)) (node (lf 98531217785703672605851654) (lf 8043681235024925491252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1062957271447273480) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1099008059235991608) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 109958679560208) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551661581) (lf 9150548940839411433544) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 7748515293456293724172) (lf 130307833233612) (lf 130307833233612)) (node (lf 3424599) (lf 1098987168515031110) (lf 3424599) (lf 3424599))) (node (node (lf 59927477723149) (lf 918820091528314908) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135043605) (lf 122608700391462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 7969903248337021779988) (lf 16712130791) (lf 16712130791)) (lf 4496654352))))) (node (node (node (node (node (lf 1138821) (lf 109964249595920) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 927827290783072284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 122606955462698) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 120956211920916) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 123158389325870) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 7516880940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321755) (lf 1099000919121363032) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 11409358890) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 810733698323546128) (lf 14429642899) (lf 14429642899)) (node (lf 113812943986823) (lf 918833287546896436) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 1098987168514752520) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 8707746011679214305340) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 119852807913488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 121509793849485) (lf 1117002666804641864) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 9002893890470824935436) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 129755928952906) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 963877533110681628) (lf 1155205) (lf 1155205)) (node (lf 1089973376620331187) (lf 100059182383148) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9076798002144061472918) (lf 122609103093816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 1098959680724336660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035172900632860393480) (lf 981891933365026870) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094124077) (lf 1116991671687872558) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 765693303332175880) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 891810589734125618) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028833030750216) (lf 5637505040) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 57729259986953) (lf 837769591886659638) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 129749620686856) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 8707836083671761879100) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614215221262) (lf 918820090991181852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 1117010363385823316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 9003001976861882023948) (lf 8255348851) (lf 8255348851)) (node (lf 3309923) (lf 134154915053656) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4899086345) (lf 100060054863916) (lf 4899086345) (lf 4899086345)) (node (lf 11363716797751741530132) (lf 1008905279020367916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120967257) (lf 1004423676336767044) (lf 8120967257) (lf 8120967257)) (node (lf 16846119099) (lf 1062957271447273510) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 927853686511222860) (lf 12013756563) (lf 12013756563)) (node (lf 17181409440) (lf 113255335444526) (lf 17181409440) (lf 17181409440)) (node (lf 778319) (lf 93462246801416) (lf 778319) (lf 778319)) (node (lf 3440913) (lf 1062952873400696888) (lf 3440913) (lf 3440913))) (node (node (lf 14698111123) (lf 900818886352863248) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 1116992771199991862) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 891789696731234316) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 13154189380) (lf 3227973) (lf 3227973))) (node (node (lf 794657) (lf 85769423536156) (lf 794657) (lf 794657)) (node (lf 133605361377491) (lf 122608163454984) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 97866467393556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3195253) (lf 1098997064119681112) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13624500363) (lf 123151745122339) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 109956800512044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102020550485573692) (lf 1099008059235991590) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 99516339626117) (lf 13087146068) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 891816085010481160) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490077) (lf 14764703800) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 900822184887795728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634058123378647646346) (lf 1116994970223247418) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 909804095509299212) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359))) (node (node (lf 58827831894059) (lf 7896044218846057807900) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 1004421473555382284) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 107762072190996) (lf 134706416615604) (lf 134706416615604)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 123158389325840) (lf 1204359) (lf 1204359)) (node (lf 32439284441139) (lf 981870486714220572) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 1004413778987139114) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 7969939277134040809492) (lf 2039929) (lf 2039929))) (node (node (lf 918820095354028164) (lf 136347495284771) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916399583387) (lf 1117010363385823276) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 801717702841434120) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056889) (lf 846774590507515954) (lf 1056889) (lf 1056889))) (node (node (lf 963870385950048390) (lf 918820090991050768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 927840486801653812) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 14496235528) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 891816087292264508) (lf 3506477) (lf 3506477))) (node (node (lf 8117414157133615890572) (lf 1008923970718318608) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 130305886822541) (lf 1117004865827668044) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 8117477196528920117260) (lf 7449731119) (lf 7449731119)) (node (lf 3277149) (lf 9002983996548232970314) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1613957) (lf 1008913529384468508) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 113254932529196) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 122610311200824) (lf 5973401685) (lf 5973401685)) (node (lf 140754200477912) (lf 990885382684229670) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1224996691971768328) (lf 918841538850160698) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094074909) (lf 1116992771199516718) (lf 4094074909) (lf 4094074909)) (node (lf 121510733389981) (lf 9932275720) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))) (node (node (lf 1946378251) (lf 7516553232) (lf 1946378251) (lf 1946378251)) (node (lf 57730333745161) (lf 8265042165009354391606) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 666609714423037964) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 1098981670956892220) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 981870486713892892) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 123152819290196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 882786895388786708) (lf 8255332435) (lf 8255332435)) (node (lf 3178861) (lf 15838576744) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033271307) (lf 109955995164716) (lf 5033271307) (lf 5033271307)) (node (lf 12148170901) (lf 100061195714604) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930391) (lf 14966898758) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255283261) (lf 1062958370958917670) (lf 8255283261) (lf 8255283261))) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 119852807913518) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1062942977795899400) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 945863679390810168) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 1008905279020367888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 918836584202731578) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 1098955282677284876) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 8117513256112264724548) (lf 3162439) (lf 3162439))) (node (node (lf 1843361) (lf 7600869292068403839004) (lf 1843361) (lf 1843361)) (node (lf 981902380672499858) (lf 129757338238984) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 882786895388934164) (lf 8121131093) (lf 8121131093)) (node (lf 3408249) (lf 9003074078436385194076) (lf 3408249) (lf 3408249)))) (node (node (node (lf 24740152582155) (lf 7516741676) (lf 24740152582155) (lf 24740152582155)) (node (lf 16510279858) (lf 109958679560236) (lf 16510279858) (lf 16510279858)) (node (lf 121510733439131) (lf 15838576703) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 11408965674) (lf 1007735) (lf 1007735))) (node (node (lf 98966046916740) (lf 117660831318102) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878649893058) (lf 7527109350565335220276) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942187) (lf 103361072824328) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 972892974139195448) (lf 3440927) (lf 3440927))) (node (node (lf 121506572230805) (lf 1008908577555300368) (lf 121506572230805) (lf 121506572230805)) (node (lf 59928551710789) (lf 963880277192114248) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194605) (lf 1062926485121597452) (lf 7584194605) (lf 7584194605)) (node (lf 3277139) (lf 129755660517446) (lf 3277139) (lf 3277139))) (node (node (lf 15704998059) (lf 9150422815860589019164) (lf 15704998059) (lf 15704998059)) (node (lf 51133264076821) (lf 1099000914021089292) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 882786897804951572) (lf 8121147495) (lf 8121147495)) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 107212853051420) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 8265105201110486532124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 1004421475568648234) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 8117540251321749930004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 900827139937992756) (lf 3154255887) (lf 3154255887)) (node (lf 1126003273486450858) (lf 123152819290156) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510321749) (lf 9395339272) (lf 6510321749) (lf 6510321749)) (node (lf 8658034785) (lf 103366038880306) (lf 8658034785) (lf 8658034785))) (node (node (lf 3825393673) (lf 85769423388688) (lf 3825393673) (lf 3825393673)) (node (lf 8486466154191170060422) (lf 98963563380788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 16375513096) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 118759872987196) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 123152819290128) (lf 778273) (lf 778273)) (node (lf 1062962225558880396) (lf 981897974504915022) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 9396092940) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440993) (lf 118761349382226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 1116999920441557020) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 123151745138732) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 14966816828) (lf 8120901719) (lf 8120901719)) (node (lf 1007723) (lf 12616957990) (lf 1007723) (lf 1007723))) (node (node (lf 3422773267) (lf 107214866874426) (lf 3422773267) (lf 3422773267)) (node (lf 103916399665309) (lf 102262098051118) (lf 103916399665309) (lf 103916399665309)) (node (lf 123160135155868) (lf 1062930883167813640) (lf 123160135155868) (lf 123160135155868)) (node (lf 3211529) (lf 1062947375842918450) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 102258474074128) (lf 6107127827) (lf 6107127827)) (node (lf 13490503876) (lf 963870381587464246) (lf 13490503876) (lf 13490503876)) (node (lf 66528037642341) (lf 7748299120674179547148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 8707755023276515573828) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 810733698323693596) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 1008923971792142422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1062930883167961108) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 9002984000946279481426) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597722763) (lf 112163272884268) (lf 9597722763) (lf 9597722763)) (node (lf 16443220149) (lf 1116992771199516716) (lf 16443220149) (lf 16443220149)) (node (lf 123159866687688) (lf 1004418179181199434) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852630077) (lf 15838576678) (lf 7852630077) (lf 7852630077))) (node (node (lf 46731190509587) (lf 963883583041880142) (lf 46731190509587) (lf 46731190509587)) (node (lf 1663171) (lf 1008923970718318638) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 11945787400) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424537) (lf 1098986069003108408) (lf 3424537) (lf 3424537))) (node (node (lf 33537050976269) (lf 918834384642424848) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 1008908577555513402) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 972885278631592004) (lf 3342663) (lf 3342663))) (node (node (lf 1482885) (lf 810733702350274588) (lf 1482885) (lf 1482885)) (node (lf 51133264076883) (lf 1004400582834143244) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852433461) (lf 990873288056438804) (lf 7852433461) (lf 7852433461)) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 107214463729710) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136309) (lf 112157702848556) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 16375513183) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 1098971775351849002) (lf 2105595) (lf 2105595))) (node (node (lf 188435) (lf 123152819290147) (lf 188435) (lf 188435)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 945863679390810120) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 1062970465587003448) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 927851479636181008) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928551710733) (lf 1117002666804412488) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 7305793435686459179020) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424597) (lf 8707836089169320017990) (lf 3424597) (lf 3424597))) (node (node (lf 33538124898317) (lf 8265042150715703230492) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 1004423673115541524) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 8117459186528457113620) (lf 7986798647) (lf 7986798647)) (lf 3539327)))) (node (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 102816485367955) (lf 1008892085954936860) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 11946156082) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 990873288862040084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 918841538581725238) (lf 13892706439) (lf 13892706439)) (node (lf 1548349) (lf 900818886352863278) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 76972793364488) (lf 6510321693) (lf 6510321693)) (node (lf 2105569) (lf 107764085456946) (lf 2105569) (lf 2105569))) (node (node (lf 3825475593) (lf 100059182366736) (lf 3825475593) (lf 3825475593)) (node (lf 57729259987013) (lf 1008905280094470196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1062968266563715080) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 134153036005436) (lf 3195187) (lf 3195187))) (node (node (lf 188431) (lf 810733698323677212) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 1117005965339525198) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 9002956940865608237068) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539297) (lf 134154512400466) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1140924423) (lf 98959536521251) (lf 1140924423) (lf 1140924423)) (node (lf 64325524332597) (lf 900818886352863276) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973385289) (lf 13154115652) (lf 5973385289) (lf 5973385289)) (node (lf 16846315739) (lf 1098981670956531750) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 981894683016511560) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 109958679560238) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 311304) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 945859281344233528) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 7516569616) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 9002677717688710758412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 918820090991198236) (lf 270365) (lf 270365)) (node (lf 63227757748243) (lf 1117015860944175200) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 93468420816916) (lf 16577880243) (lf 16577880243)) (node (lf 3482023) (lf 1062964968028962898) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476787339) (lf 13086916652) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 102262098051116) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 14093639762) (lf 136354476007624) (lf 136354476007624)) (node (lf 14020102023849557459004) (lf 1062968266563715110) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 5704687637) (lf 117660831105108) (lf 5704687637) (lf 5704687637)) (node (lf 55531042086981) (lf 123152819290158) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 103358120001544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 990902974870536248) (lf 3375389) (lf 3375389))) (node (node (lf 85835946946058649289785356) (lf 981884780365135888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129206509461643) (lf 981886980865081402) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 801717706465624076) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 8707854102468317904964) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794593103878) (lf 819740901605031964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995625029) (lf 1004411577950584844) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498596) (lf 7969840197942238478356) (lf 136355885498596) (lf 136355885498596)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 112163272884270) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 1117005965339246636) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1062972121699680338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439))) (node (node (lf 3691175955) (lf 136347495825443) (lf 3691175955) (lf 3691175955)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1098986069003108360) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 7305793462074738245692) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 1117002666804314128) (lf 121506572181645) (lf 121506572181645)) (node (lf 59929625468941) (lf 8265123239698251857992) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906717900) (lf 7969876222341210996748) (lf 15906717900) (lf 15906717900)) (node (lf 3473751) (lf 9003074066341757288518) (lf 3473751) (lf 3473751))) (node (node (lf 1351112876580225036) (lf 7896125283639350624284) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102762974726248130400632900) (lf 122609640030246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 8117477200926966628372) (lf 16712130775) (lf 16712130775)) (lf 13086588944))))))
set_option maxRecDepth 524288 in
private def p25662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa357c6af00051aae35580028d531aa400146a58d4a000a350c6a100051b860e184c109b21e543f086e10262058c3ef863b0cc21e4c3f6873704760a12845c39d06cd4226016874e850b0af41424287857a0a1a233c4c308cd1036262840c88171314205440f898a103a1d3c4c7074d0d2e167834a869f0b3c1a74349859e0d221e2c2d10789135e26084d689a7130426944d5898213527e9c3f31fa5390e1698e42997b0b4c65e506d85a641b2835c2d920d5421e0e49044a0b3154482c502185964082813c2cd204d407e014901e876f133c1db4477899611da177c2d305dd0da616b836886c70b5c1b1436185ae0d821d8c4cf07610ebe26783ae876b133c1da43cd85b20f321eac2d907a90f3e16c83ce862f0b5418b4429899a10a2213c4cd084d1096266842486330b5418c431585aa0c52188c2d506210c4e16a831286cf0b5c1b343d385b20f4a210c4cd0841108e266842289c71324271447f899611fa23dc4cb08f511e6265847888fb132c23e44e18992138226fc4c909bd139626484e4a037133480d4ff7805a3fda842c18101d9420e09290818f2e1b5e3e986d68ddb1bb40d3472f8fa61cba6dccdaf1b713ff602f81f09c87146c7fe42e785960b9a6d9cdb307b60fd41f88de89b6736cc1f483e51bd536ce70783fd1e990f4616c83d09b5f36bc6d983fd1c8536be1f483e51b5d41fe0988162a0fb0fa47a7507b87fa0fa47a841938d2e131483a83bb0f0e1e243f687e10f261dec3838193081941e634b843b093241c483bc1c30f3e058c374c7410dd141d609d863d0776119a26dc4c109b541ce3cb87d18fa61f42838c4c10386126426b506f9be63d6c1ee8f529e13388c7b083e71f790f462e283d09c9313343038309084d36e66dc8e5b07ce39226f0cde11e420f9c78443d181960f4280ec2d70ac6142265ec02920390bd61c082f4994b32f46528157191941b601782f4a0d703041e95069899a132422c421583aa0852803c2d901820f42388c2d907a11ae63c886b88b5b401c388452b812e082a132c52b0b5a099427981e10d661ea2833c1410315419634785d10cc13cd6290825103b539c6288853e9b7b074c02681ea92eb25d44f8807714c536966d28f57064e3cd2381c1fb0e05369619683211ee936462248b789b1f10dc2198435170934be6c78121023634ba6c7cd6b023234e26bccd791b1e36041b78da49b1f35e46c7836d1b09363e1b98d799b22363c1bc8d78998f331c6de811b1ce1418e01580e8a0c319fc33b862ea0bf1a44330505d86ea0dc47af505b8042415a82cc1d300aa07aa82bc51505d11c0e1be85150a960b2c0e9804d004207ac38182e88e971e443a545e18a42178282ac02703b5414e28c85e08da31d3439f86d0a0a3346469283e519f5192627e84ff0c91413e067825c8e0f10ec26b46c98d3e073c16346338d3e13922fac1c90d3213042c482c1012e09fc3c987990fda1efc37587110fd61b243de904d041602ac056859f0b42078c2948031009a006c2a5850d03d61c2438387910f961abc3d286fb000613cc0f080ff0bea069c33a812b0c660a6a826c5890582025c104504b8d2218e42b684910cc6167c824c7df0fc21ee2823c5890ade167a822c4c10d321362273c69f09cd1c763ec871ca08715bc2b68a7489cf13240e784e6a08341047a485171f65410628985151e95099e15f8266a07f1adc3a2503d803a0b9281dc7ed0e2140e626084d902c240ce3ca8f878fc21b82048d0070ec502360468007012136366c68f4920663cea6c6cd8d06e20dbc6cc4d8d9f0e0df46c65037833602aa81ac13308d140ce1bb836f1af540c667a8d1506fa325a817d02f1e920dec6cc502f86f20dfc6bd4f459b2a3eac1be8f44a05b155c2be479b8f3a1e6a815c4cb0c8e1a2a0c7c5c5019608a20c6c18d0352063a814c23b07fa02cc07150278a5a00dc17f46b78fb61ada318c02502fa03a2316c6310cf218b2811c54b03f615da3d8c7cb0f611c0e8118702a04b182c08682708eb71d6c811c7d90e85408628b802307fa0ba280fc50709f240761c682f4a037182c0868424a033070c0d384d70dd61fb43c950178c461f5636d879d0fa940562ac8509002a07ca809c2bf01f617cc134862301e71cb43f687cc81db03cc00480eca023016c044500f8992139a1b2c2d70ac6019c1b2500d8c8a0a5a800c0bd017606ea3e2c71d0fb21f12380c53f0def400437b42f185a60bc21d9c4cf07651ace3598700a0171bfc3aac7910ea9402633a85a10fd6401e3f687b6a00b1f643ad474f85a60bd2351c6a30e9d400e3a790018fb21eaa7fbc2d31fed3ffe3ec87028edf1d443ae46ad8d5a1dba7fec38b05e91eb629f86a78d4e1eb2391c6ad0e451d46353875085e70b4c17946f98df21f6c38f4ffb8d2216827fcc7db0df13fde28f82f49feb1be43ed87049fe71f6437b47218e421f2c3834ff18a5214fa7f7c7991fdb1efc3644583820e042c00c457f8b0613dc2bf4feb8212041400c4fe9812e02b20d2c1a5033618ec14386631fcf1cdc3f687dc8bd301dc05245e38bd213e42f14fe5817e3f8e2dd82289fc306ac0d8818a9fbf3f7c770837d1d953f7e1bb83711da93f760d681b303153f6e1fb83df1de9340e18f832d0652340a7ecc8cd0776232a7ebc67702820a627eac02501e13f4e1ec83eb1c21) (q (ReplayFast.packedGroup 6 0x457606d81bf02c5456e31c86628db7049c36d8730a26744cc0b151598b8611ea8abc10504d9455604b909f0fbd1d9e3b38798a29b125c0e3914ca2a714742bd5151821a109a8a7c497217d453621e914b89ae42368468660a293026404b8aca834b07940d2508f8d26423a8a3c2d905ae11e2898c1e5209a44c4143514583ca41328a1c5f904cd44f61a9913ca2831a440e0856f227f01dc81a476b8dde1daa89ec6770cf644ee23e81b3076544e631d863916c144de3ee905ea26b1ba40b251338dce1cea898c7390e251fa6098863b0fd2059285fc56f217d44be3748660a25b009404446e1893e1b82895c1b308f944a635387a2a17307ac018902f8d5e1c2206ac0d52171407e29f8b238d4e1d12590d08d09ad2c66298831696130c1c1d84aa79f0e0592525c51d03b527660f1829a92a7276452581cb12a62a9c590869f09ce1394258817f095a2c2458c85e30aea15fc7058fb307fa0fa47a48f9d0052407c178844d0799254e4ec81cb1496254c5538b210d3e13942588b0900f615d42bf8d98954f2c8c4a98a4b205e2a9a893c1a9058d449606e8160a2473fbc87f51218f121e5288fc099015544762b69100a2371e6c26c46ab81f203dc10a87230d5543e609890f8a23316b42cf5117827a04fc00c50f9855243e288ac0fb024d444e0a1818aa2233fb437851098f6e167a094c4db210204a2366c589012e1dac3b186cd0e361edc884502f8d320724887902f210d443e2c480970f261e6481d8fed0f7a442682691090155180e301868aa21b163c1d245bf8b7e1a2a885c58f0411419e0e59066a21307ec2cf51078056076a882c79b09b5440e322829aa203025c2c490348b1b0aa42c650ff812e02aa87ec49f0d26136287dc13121f318ec14350f78ab207ba87ac2dd1e7543ce0f282868ed31da43d450f1808e02b2863c143218d42ae855859ea1df0724023844509b6420409350e780ee439a876c6d70d8d43ae0238445015e43a67f784daa1cf025c0f280ab209a439681d86c288d318f41a08468a1c73fac13950e181360e9a4ecc9d91496254c5538b2321bf070403b80970b121a4486ec56f20691ebe24f87aea1b7191c23f50b9825a058a3d7c1c300ee421c85c879903363fb405545f78bf2040c207458d8c7604c415e849f0d26070c26087930f2a1cdc7c387c9050e0a140b181650cc619843f9804d0a9616ac05980790aee1ebc7ff871d0f4207a410a85f70b1a1e92859c5872165436627c8228844719040a2822305391fa633186e98dd21fa286bc13b0c7a0a1a86ac13b08d1434e1a98478a1a31a4c24d8575211f423c26c50cfa06e0592866c51b05dd432e0e684b109c943260a1847ca18f0d4c23e50b9838642e285fc691217e421a854c63b0fbe16240f287b720761cdc8548208834b18ec33181a50fba40ec10450c586a6430e0a6864708f9430618183b08dbb03740b145a382461b743c6459d8b4619ac2ce50bf8f2a1e643e487bd217b198c85dc6710b3d42e684390b7a066059285ac79b0e3142ce04c83a4a1633fb405650af82620592856c05d011d42ae85084daa153066c14350a7826618e4852c3bb08cd428e26c90a18f361f0284fc7c3015942762c7820aa13702bc7f686e4a1331ab43a450978c72119a84ad0490cc5424e3e487eaa123135c847c663211b1f243ca5075a10e41be7f780aca0bb1d2c379505b873a0e5c1a984b6a0af1e943c950478d621e4a81ec6af0de540e60d387a8a06b02ac2cf87c38d9a1f0a817c497163140a61818426a033026405650138d263d1624f84d68e7b1cf43cf47f78196171411547f58e1608023f9c6610a26198a3f8c4c12031064e2f8819284cb074413247ed838640e23f0cdb320dd1c1e34b87068fbf1a4482347db84f2404a3ecd02f1e8917a60e085e88fa7130c83a47cb86ee41723dfc37d20b50bd616b82f48a570b042954633899218ca3cec2cb20ad1e46165903c8f17130c81a4741804640a2104c2c1041107ae0e981ea83d3074c0f44351859e0d4226cc4c109b10bee16682fa85ff0b3417f4269857e09a20f0c1d103c1077e0e881de84170b0410542078582081a1a6c2cf069908660ea8218842f075410b421383aa084a172c2cb05c90b8e16582e285d30b2c17443c385a20f0a17ec2cd05f90c06166830087830b441e04469898611a21d2c4c707491bbe3a086ee8e7b1d0439e47338e821cca38dc7410e351b763a086dc8d9b1d0436641a78f3a069a373c79d0dcd1da63ce87688e7f1e743c546cb8f3a1b2a36dc79d0db5000e39f80028d831cfc36047278e7e1c9a357c7910d5d1afe3c886be8f7b1efc3de47678f7e1d9a38bc7bf0e2d1c363df870c8eef1f4c3bb472b8fa61caa3bec7d30ef91d663e987588f931f843ef47898fc21e223bac7e10ee91ce63f087388e171f8438547a58fda1e92358c7ed0d611e1e3f687868ef31fb43bc47638fda1d8a39bc7ed0e6d1cb63f6872c8f6b1ed43e4478f8f6a1e3a3c2c7b50f091d7e3e5875e8d7b1f2c35e47838fb61e0a3d0c7d90f411a863ec86a08edb1f643b646758fe619d23f7c7f70ce91fae3f786748f531fd433a47a78fe219d23d2c7eb0ce913ce3d284f28f471e8c27947a18f4213ca37ac7a909e51bce3d384f2834f1bcc0d346f18de2069a377c6f5034d1bae37781a68d631bac0d340038d62) (ReplayFast.packedGroup 6 0x48f4607921918da48f492b921f0d0606d434387250056485428e9217239e45cc1178c590b8e0a643a187490e8a3fcc3da86a709da30cc6118c0517a21a2613091f289db19f4343862b18da48f492b921f09da41a43b544ed98da1a245e1832d1ce213b429485d907ca2ffa5e1cbc703ee2f0a344cc6d0d12133434384cf0ab240540f985250a66003429f831b06252f2626484cb24351c9691e921f187a0b3c0278c430a3a45cc60e8c2517fa2f240ea80b90e4a00c43574c0f98ca2fd491e8c6d2432303c92bc5110a1e49469128c4aa433008400d8bc8981f31945fa9259247a487c90c87430e3a3094607837118a9303e6328bf524321d3436092590d0613240da84cb242a0a64607924782a212da616cc810c2e30b2607c0832362012c0278c0f0ab207ca612cc43183a02e42d99217045e309410a826117f9486626484cb24320dac2595219a47a31b4620911185ca31761968bcc98b3444462c8c5707ca317262ccc6d0cfa1324266868706e2316417286290636115a888d23918a931661b8911105ca496c62c511186e20ca41724c7ba48e020a62ccc4518b2321c63d83e5247143a688880ac98cb2fd490f8c6124ae31a463283e118f1319692b8c6918aa118c632867d0d0e132c3158bac98cb31a492b8c55243e486426484cd099631946438c8107ae497a632cc6d0c2a31ec1f092508ed731949308c86874b1dac1d247c78132072487480ac8f5b1eb43e34c658c2a3192930c61b1865497e2318ba908622e8292ec0bf0455496e26484cd0636117292cc51d22e530062948c00a4af48945fa52558ab215ea929d0a10b3d494623184c909962ea42668ba108663192927c52104ae076a926c3852421492e3e887a689730e4425c42fd806e14b417e51b98052146c8dc5249a0e6188a6c8c4471b21491e0a880eca48b03f40e3843324871a4c920d08309ad48fe26484cb071a12ca91ec38b2477146c844523986e20ba291bc181096948d626584cf00ce158c1b452338b7608aa918c00d011148be2909054a45b133426584cf06220c4c27e800d06d148ae1bd82e8a45302fc07752278b76179a885c09b2215489601591ce8f071e0c3a252238d32421c910d0a10b411aa635e86a8a43f1334265921ca0c702fc831521d81820f3a90dc181096d48663079068a42f147488352158a3a484e12a9106a423132c267855706c1483e2bd8557072948363498666a417121c50752098c8e053414d52078982125c2e78707240b41cc31051c185c62c8c29e4993a382264a0efc03703bd475e027837523ad13be10b872123e90f1627783c48b5f16bc2d98284a40715642c052018966050c25e51ff896612f48fec14308fd47ee22f85ff08ad47e6144822aa3df013c2a491eea3ef149c193803305f947d62a581fb1b7947ce2949162a3e3149c193853ea3df0ddc1a6517f86fa0b923d9c60b22fd1bd619e831080a31ed43d94035842e1c9c37a400383a2014401a8002a3db00948f5c0c101d547a627b91e78a06177a8f2c4ed0429478e35086ce844b0894113800909f2076a8f0c0090026022a8efc00d0115477620782f70769476e2b69034a3b3185c2ec51d788c60d3a3b7c76f06991afe38486bf236147562dc8710a3a70074173903f00911bce3aa86f2a3a31d1435382791ce1473e290825b03b51bae39786ea8fab1f5409245ada34216b429551cd8a32177a8e5c7b50bb1472623583cca38f001400780eea38b183c2f14081809a02028e1d1290a7d44162a8834c8e63441439851c1886e111c4c74993932610cc4cc51bf8ea21a928dec60f08bd0bee29382faa377013c0414cbd8a3e32f28dcc38f0e9d46de2dc85dea36b032c2e2822ca367147482a51b1809a020a8d7c17f1fa946b602d81ec85df146c1c582ee85ff0c9c293803305fd46ae18f85271ce146a62089006a34f16cc05c83c2a34b030407751a38b5617628d0c5890b3d463e21b918e8b870af431d87a48b7f170c2df519f8c76198a8cec09b2219466e0a6864708f5452e349914a8253071c0238128a33304c48cbc63b050918ce0e78632a32b1a4c24384d89f0712141a08f82a3270734271511f8392447a8c8c1c909b509a62fc810304d143ee15881e521f5463e07e85f10819463625387e985521fa2399c7330f3d462e7f58019043a09c2821c5870b3d2e4e5c99043152d42de85b84d6964b2c9429c8b28a31309e407d85f304d12e4e82185751725461e8c38efb0c323f428c3c6150c363bf26c8c43708822e8a6c7cd8f1b222ee28c2ca99089229b25bec44516f9460e243849f135d46062b78666a2ff0434214517d8c72423a5bec433088e2df27c8c5f10c41294607d80fd14a13cfe09e8184819335e43e58f3f06fa3e42062c0c9018a06ea8bdc445087a2dda82fc639091a417a8bcc4ad09c945de0a0829a86b3050c1ac847ca22b011c88a51758d3215bc31c84870cc5450e0819142a1af079486b5173849e441a8b8c02d01dd45be02d916ca03f407c172516d8ab207c28b5c737050d435631e90d4a26318f4898516983821a4403c911ca2131e9488450cf83821b2c37390cea2cf43f48b2cfef015504560e484c1015a1b0c7f686b10f32045426d509ba136057a823c4c1086603f482384daa2b345640a38224a2c700c40f05161808e049a8acc18f22b2089a8afc56103e5))) (q (ReplayFast.packedGroup 6 0x4c0444c0b818a0f52604c4432492136a37dc0df13551af635e86fa8f230074024903f0f21301e83984da980b492c3114c038b32188c600c7d10f752ffe3de859897fb016c0454bfba3c6038a5fcc0b309912fde48182a912412fd60e3904697e307148754bef8ab6422a5f6c50f23b12b9e3478ae697d3121c8be4129888a04a22d6c5890b592f9e348918097cb1a4c8a64be3838a44525efc2a72151064e21881928dc30a8c370474788821d1a381c1c90e0513b624484ec97bb008491c4bdb804248aa5ecc44722f511a609d84688f5f0ac43d74bd7891e429a383c4c10e0d07a60fd81e8821304241394bd5855246625e9c1cd22f10d662578358979f070c87e4bc9895e431a5e1c5270a52392a344c5110d1107a6026854b03d12ee6235836681e300ac0c0825501e12c8e1ab809d07612ba6305915095cf10ec90342678be6099a3b3c4d90ece0e9a572c14308f513860e684e091cb18fc47248ff836206ac0c348e582860f1c257847a90e312bc1e947bf807206ea3d8c8710f621efc1938f468f631ec467a487190e21ec467848719e661efe19683211ed91ec6689831f1a011da62df822a899f10c4267474d95c2025c4cc4747887a10bc5dc47458b221422392c4ab06a644f427281a9035a11f434083b28e07025c8b290868d8315bc348859e8d0f02642c383a68cfb073c270464d80ca11c41b3453b83960b1a276c13309d914960e1816289db070c0b244cf8d2e3e42265c52320d913262d582148973482c50844b58a32414c281857a878b118c1e291d68813148c01784ec8463009407741b980b607c20d7c02905e502065fa8081035e1324265817f097206bc040817f0992132c25a8c6d035e02040dc921f0cfa1a1c1b5838d04623174912862b0812133c6188c7f1916185c1f284ef89e60b8a204cc6d010206bc0dc82310cfa0e341c3836b243e1a1c31584cf081231842d48c78899f31b426684cf0a4a149c83486f5189d102662e8c790596487c2048c2b18c2315430b83e50a920b8c3a187a10ade21c2204c2cb243e10241f28c2d18ae23fc29d85492251102616582e30e861d14353853b0c2e309c472864c84630e3462041b98a1a144491f8c48810306bc0408bd318da06e433e868717b209cc5ea82310c562fbc204861717be08c45f7921f17ca00ac2778b3d04c22f5c05f824f01e2254c0c0823f17b513be1f283db17ba2f9c29184ed86660bca118d21f17ca1334265825b17923f945ed8bd7046209845748ae707762b92204cbd918da487c5f2867d0d0e18ac5f7861709de1024276464d8a921e82277d21f17ca13345d383db09db41a45f341af89de13b404081af17d22fb432a922517dd06be0dc868704e619f40d786c109f20b1c01582550c991b0633e81af220e1a0e12a82c68ca302fc12790d922e5193634181b502fa0aec8969011002608a414e44ef97ee13b45fc84ef0caa2fea277c4ed17f202045e98bf7245e095c32d8bf089db02045fa84ef04b613b2277cc69242a30dc32c8c7889db46cc5f1408189da48d4040921107062fd490c8c130996133c2ab8369009648441c1836b249a31b46348c41242a303c61b874d0d8213ba2bbc013000e03aa277c1f702ba020a040c08117e912fe24f8ba8810331b463984ed09de02046209235097e0df4010850d222207ec026837d00421c9225fc4bf244a306a279cb231ce112fe26484cb0cae12dc0c08c08810313bc91a8081097e306460582cb243e30541ef87bf0e8a1a9c32a923518da193473891ab063648b460644bf89de31b490f84bf24a231b4277921f097e1934286857709e616949128c8107be16cc3818c2304fe02fc127822a8c9b31b42949225180913ce1be80210596152c0fd81d309e61e8435e8743236212943df4577a44a322225fc54b03a6143425f82cb0caa300463e83e50b5241743df44bf8caa311a040c4ef18da2f0c9128081188e195462540818c1e48d419f925b0102306c30b8c0681030df401081fb17fe2ff42a581fb009a0df4010850d099212fc26584cf179e0b94328864d0bda1d0c3a687471ffe1b043d891f503d246c40408577057a124c24f80970b2e2e743b4910c97fb183c644925b04b62ff25ffc1fb06fa008490f860f0caa31f492d85a9179d2f0e6368bc30c2a19546414bc3a46a31b45e18c17188a321c0fd802106fa096c5fe831b063e48b46284bfd8c1e2f3c2d285e0978731b430d8c2f18da48d49128bc2979f152c0e9850d05960b943a187470f421ec429a857697870dfc2868c4b1836008419482e503f61d3436091b102a22f3a277d225243e48d45e1822f04aa093c2778657186d13be60d8c811876308c2d980b909dd2f3e26484cb0926460c54847258992132c5e74689865a1e42276cc6517ea13b4392868889df0a042774bcf8e9a1b045fe4689979e1a225fed24701052f3e01584c9099612dc0c08c370cae473c63c46898d12006c5e74689979e316c5fe8c6d009e0b3c5ff802b1862300c0e880ef016202fc3578c210dfe1a22607c51122212ffe0188c0297fb096c6188c6d0cfa1a1c645862b0c2e322c90f8c7f20d232141ed8a888e4b13b43928c7297a30cb48e8472583fa2fd43928c37178f09545e1c523220d1c965fa8c6509da07f403587248ed7285403b898c8e4b13242658c37072e48da276cbf518ca) (q (ReplayFast.packedGroup 6 0x7dc74443cf818a0f3a855c57121554a5e0f2910aa52b358c29c9220a52714e42d052919c220f946f64dc984c23722947c133091214923c8c0330f2115f60ec857ca143341c850859ca51b0c846c4528b838e4a2634c90aaa24b06fc8924dcd823637325d3c433174d4a1e2228a70a22307947364f41888e46126bcc0dd14cd0cd616a82d30669311e31d8131180f4444331473d979e1cf487c47cb8d2e311a267c6970862301c267426784ce0664142437f8b9e10ec24b914a819335e406487cb06fe0dec7a05265a4ca310a942c03703c11b7625286dc9e8b1a3c2238f44a50709ec2238c58a5030c0c2144ac98132025c5644163855e058a93fcee90c2a3bb293ecee51f4e185c7d1527b892a100a93cc7c90cb949de2b68efca4eb032c1e952498436492414c4c6998d2403a180c03706011d9e3498766a48f0c3c01e4bd997b2491c224844116e52b6e2198adaa4e7111c21b8ad6a4c3343c9308ee49643127c590527188be3b92937c411066d49b61818458a4d70dc46f84e4d806600c47264f699a1e3da41938fa2a31704248c55269a4d20ca41978ce4a4d33c141958ceea4cf3c94781832d19d5499621a8449087e2e9a931cd0f1e860cb47d152618232381292fc0130455363e297831096fb2df46c751818842460292dc5291c991e46288879098af070c62b5259826604c45b052578a2a1e422f0c5bb0bc1494602c8057037515762ae81f0a49b083c8a1524b80c606ea83bc1c320ed49260d88270a48f2f645d8843f1709326e1968c9a811f0094047801301d5404613c9010a4831a3c223849b09ad48fe31d82a717c9058e31c84930266058a8bcc5d10d2e45e291cc48902661fc254ec279153948de24f90b6a46b15740f7523181fa17c48ecc44104f64762916c4ab2335404634781bf088203742e787d49f93178c7e44765804e40423acc0dd20f10cc60e280470661102e349922c86630be407e843f21c21d9436b87590efa048c19883e70815165627f85030b29058e0b186e920c91f5607d85f30fa9316634980db093e316288ac4a52229322e9188c8b153148c62208c8b150948b60e3843d01be125c920522b838e2b9a90fc5530af531660df84d70f2e1e5436b8f8718b204928bcd17909ad486e220918f08061dd43bd52198fba1982908c4c517ae18e43c487eaa41b12945ea82a9026244ca3a2c5930e89482e1108298a40f1a3c2e78620a40b126406e84d523f3420409151e38016005404751d981be174c3ea51d785b20b5443187b31091474601280ea8df31be410b51cf8cf61a142ed862a88430b6416a8420a3571144317519990ea1422435c86b0a11420e21e81c701ba420c8385183888a2a128c0c583084d45ee349917aa2fb175c0708402a2f7126c26951798f2e1e543e887c90c4219bc8324e71884e39c421051518e2211fa8a6c1c7092a0ff4921513d81be03744db51298c7204cc88ac66122231ba40b150fda1fa2b54886c5d712a5424e2619092a1fb17442e78aa0a127424c8ad47398e721bb2590cb21233d0b7625082dd01be175c87e81249db33ba476c831f1d9943f620287750da943ae06e81668d531aa404147cf8f9e18823eac7d50c4143662ba84a702ce1ba433350c78d2e136a857c079134942a63cb87770805429e743832d1cf5422e06d82af179e127c3cb87950dae3e1c09181990a4941de1578c56a0db06fc347849f088e41a6590920ca0bb040c2065053a0ba414c4eb505d81b6037458b505381be284a37dd0530df6267a829c0db01ba2912823ca9904f2294a81fd07709b1405e6cb86171b35405664b8d97065a35ea7f2c67b0d0a18aa7efcc2503bd3cde349849709ad3a0e1dd840c9cff39fc5c3843f176539fe224844116e930de61b8b8308922efa738c10707a51ade07d82668d4b012435b86a49c97070c15290ae9b4b11f423b81470e211cc634b87309acf17c420747cf8f921f3a398c1c70e61358e34c84da9a5303ec0924d078d32134a398d189088e1cc2621cda51885340e2198ba499f3400408746238be609e43114cf1893629ca645c43d088e2a22644cfdf1ade358c1b78d66990f196c32b8ef8990b192c3d243018a5a0c02641c3d30849320606d8d3c98ff04341394c7d889e18ba63cc3e51d0531ce222919098db349c7b183211ef5077e29681de98d306ac2134c658356403a630ce7b1cfe0c846644c5d88921f6a192c3251ed930ee0638c3a98b704cc89a915a82d303840b3c167032205a262cc19902c5315e24f8bcf206605a2370c6930dc1315623f84b692cb259413c827b128525964b2827512a52bb65a3895304f22bb25a3c27b04ea2d1a628c24d23f1313e0c18392989715bc5c64c098d2e3022624cc49176610f45df4be3829a0a7237bc5f3202e2f8a29ec6f70a792d0607e80fb168131262238441175d311e2e8920509b531162e88f90988734746818cf89883341c694831f19fd30f601d8419062d30ee145822a986f11142238b869867071c22385f301f61a5c26d87970dae1cbc3e88267024a08ec3104c318d1e17443104c2f8be603ec81c4c2d8d2e071c22384da984f00149184c258dfe1d548134c238cf61a142ee862a984315b45204c1da106136a60dc2f9081d306606f8124982f060c0464c15864e0cb479b4c138c2e3f22607ca450ba22a22074c0e9181b) (ReplayFast.packedGroup 6 0x15b48515375838e3d1439986b6a6e7129450044738d1611cc9a350b782621274152807f216d4dc652e824514a54dbe70683e71f3d4db624f81c3211d154e2a985550d154a0e1579282a6d7175c21e849704ed171e33b85c6a6d311ac25b5299a53229d29b3c43d176d4d96342867b0c5d0d7e04e835e9827304c7e253638d3a4ca2557c275155d4d8612b92e2a6bf148412d85e6a6bb07c40f6935b8ac20a629acc5ff08494d5e01182e4a6ab015c1d9535386de3e929a8d34f1c3a0954794534f84b6095c6ef435f86be0eca9a6c7f72049431e0e490c6a69716ac11a821489e70cb42798688a69311ac93a46bf8d7e47d2996cefd265a35c21dfc03305a21a8c35083bf05fd42be85789228ac7019c2b181f0a68f16f41e953458a3e179a9a1c46b07a51bae07d86eb0d6d059609882a902c9316e2498c5aa68313dc28185e6a67f0e348444bdb87ee2f6a301c22f245d13362668602a67b126c84751db8b7e08b20cac69123b502be80080ee815302a40ca80aea6770afc07d86eea67306c414c477589ae10143ba8794a66f114c27353358ade4aca905c64124151d9e2c78766a667120431953318b922f9a997c4f509fe179a996c1fb1ced09161518244a6571a7429d524b83da017c92553298c0218ba993c44509b548862c4869924424b52992c699221e4b52873c1c121cd3bd623683cc9bb337641f38ed49ba73bd46e9531fa63e366a975d10d25d54c8e93a87b2a6430dac16985791b194be605c92f8a63f3d2c1be8fb29ddf36a430b8dac99f333e40dd4d8f872a363c1ce4dd59da23bbc1f38dd4a63b15b42ba8a9a8af3141427d8578a58b1804138421d843a09b2834d11703090bc601782f0a07b27f424f8b8a842b14a4130853f0f563fcc38e81e100020852816c02f25891ca60e8903c84ef1a4c83442678a3640b2122c277041e18ec2e882670e520912133c72d0e6e099a98dc49f0386452a98cc65f0ce2166a98bc48d0fa54c563c4877aa16f070c85b531385721b220a3c14b028d44d689a8660a623036c58a530f829a190c1e88647053140a62ff8451205144be252912f0db94b6633d867925b1051e0a380188def09e437b512b875e0ec434281b70851436e1d783b10d0244aa321c14d21b503ce31180f30d6d18fe31f86430a110bce01682f2972f131c2618b96a61b092c0ed530b804e0222984c5550aae11da983c75105f52ed6010834b0eb60b921a8c24f2451015626384c300aa15441a84b9d898e130c26284c1176a0c0c5ce4bed84822fb2982c5ff0c514c0e00780eaa6030e2402e808aa5ff1134273434b898e130c1a552fd82a247aa1e0c4c3098a16a41e0479d898613141f285a90f3a42641e04349898e130c2a4834885f7131c26282fa8697013c1a552fb82b212a27ffc02d0a360e0c3a740539ffe014c0f581350d414be62d98214869f15241a74bd18a521d0c5e88ff322c54bde017852303b54bd6300868a8def112437b52f38bfe18aa857c07b215d457e51f85d114e10a46148915ea5e3443457d85d116ed44ce098913321f14bbe88688e90ba22262976ce211be20db4700510d8b9e44322dec5c10b7a1a2a975cb030ba22e3a974cfe7050d4b9e2db85b50d154b960e082b100ee0592971c5210bcd4b8631c848d0cb944fe0e0913ea11b1a4c24b85d70c764234269509d8136427296fc5fd0bf6142296ec6710cbd47ee8fd862aa5b71a7496b52d9860640a40db83b49acf03f421b8d66a5af0ae429d5161838a458296ac69923214b4e34a91910f2e1e643e887bd0c3a19cc2d052d18bfe109a967c257245d45de15b9176a59713f428192caa59b039c043818ca5970f4c00783149b1f155c1b443118622363c964c5310d154b1e28d82f2a58b148c1794fc187be0fdc7e052c387b63bc2949c6952525300629c8c00a3cf14648f3857aa5830b5c169850509f615ec1c952bf8b720f3295ec5890f49389e7138f64a57712c427052b990a2006295bc4f509fa15ea600cc010b414ad6188831700720eca959c1c1056201dc62d52b1805a0bc2957c5550af54a5634a92949803300430e41938906064a8f6c17f23d9178612885e0a0c7093c83146b784f21ada870c58f21c14a7e3058c7e86b3190c1ac43a5898e0e9201ac1d500691aae07d86aaa3f34a7c6b151838d2e135a856c1c723f12e9e1bd8d688e8f1d1c6c88ba717613db68c18a669e672a142198a80870f0e1c85648ef91de23cc1dd88e6863b0c7479983231e8d0c76194831d1ed92ba61818ae8a55b1f846d983f307b23852681cd03175d35f61f48d7c9c4f3f041f38e26a55703746ee52538d32494c6834d03887a340a59fc0fb01fa2cfa851c6992146167a934c435087e2a02921c1c72485499e93492669927324c18f8c9e9efb0cb41908f7ca20b015488252a987ba0fbc7de52a787ea0fb41ed8e109a370fdc1ef8d1aa07b00dc81e4dd39b9e376c1f28dd29deb4a9c1fe83e71de94a9e76b83e91d9d4a9601b81d100aa40f2951d2a3195632c41f28cb8a5474a8c1fe83e71a354a8e67f92a187d233da5bcc42f16f13ba67668ce1065a3ba2853d0a719913dde6748f1b065a3c02697cd2f192d1e467ac8f771f8a1e4468f52758b8a49d294fc69924414a760f287932076442a94dc1d7003142ae34c90aaa533111c53c4e89887a27f26cccd991e3a)))) (q (q (ReplayFast.packedGroup 6 0x221447691e311e24c5c39f87a9084223ea442c4950b9e0b5416c87b304be1a3c31d819311d604ec43182a70cc21f7439b90f31109064e24a81931ee60a9c4324f73832618ec1bf81c91015369e6d3815109f6005428282d300160b5c2bd8089072d369e31d8da7094e12944644da7892a369c464868f0552173c33087dd0e6e21fc87d88569b4f054482c46f78d2a14e437b4893892a0b5416c88929b3b0b5416b85850b0e0ebc41149018d2a0b5416c93a50f5217c42f988fda71e232a474c1c9218e01ec89144858906121446448d387764172449c5f10be64dea43ac5f3113d20de2c3858f1119125619a887511fa20dc469890111d2125468387990f7a224c9c58f729b0336046ce83e51b4d23d616b82d908fe480423b48b9a00647c241bc875106e4e2c48088930f321ef42cf89010ade141c27d85050a02466241bc87511fa23a441b88f509064e2c19a84d2906f22e49bc8836917321d447e82d905ae190c45c938b066a0b4c0e182a902622c8491b856700d60e5a6eacde718b70f94706487590ea234c48088e9113b141c27d82d305b215b42ef85791f663d241f28f9c90eb22741b58dd510ea0ac444e84ab11ea475c1b58dd5120213ec28282d305ae21d42bd856f072e01ac0df8c5a913b4b0428384fb0bbe234c48088e905a60b642bc84a10ada3eec7af83e51f9d200e44e8047100530760e38c1ca10342048c15321857a0b0443d52bd83924c9246fc2d705b21e942e1863911bd49060e39240a4f3072483752578b120ef28f1c2d505b217c42f99390a3af1a443478900a28f131426188eaa0ff025c443505986d613ec28282d305ae16048f148d7855241fa450c2d505b222843d988d69f1b0cd40e184d70f3e130441e82c1012e1fc499d80fd23ad3cf609b9096910b0b5416c88790f66221278ac837103220a44188e81058218e495e4e8185aa0b642f885f3271139f614a8297035219dc1634e4da4f21e521eec3dd1e9d37f61eb8de8842f16cc10b4deb8582221a46fc8f10c8622d2210c589110d0cd619a8420917b0b5c9904335866a10bc21a88ba866b10ac19a44218842237c215843f066a22f26eac8370962234a632c0790e051086632842b27020b5416c8423084206ac33c8dd5201e23f26eac43d26f931962238c650882238a632c42b084219e416a82d918ca108a658c58911b9138e04b9140836b06d4345446385a60b642318cb107c60fe47a6446385a60b5c16c8deb1bfa383c70b846307be138a390c60104dd1c7e13092f90e3e3fe4942421781720a0410b872120b123160a0829489c70b5c16c88e1228e3e0c23b81a90cee138c9c148c185a60b5c9d38f5a917f139c25b47918d2648e22bec2d305aa310c45f93a90f220cd46ea8015002e004400592b90a0a0b5c460857d1bea23140f9836f1d0207e478a4dd59baa343a6fac21b04de09b433f93389bab3b947d186891ca11e4668783350f222272462c2d71c991e4645f93a90f2215f419a82d305aa0b6473e88c504b6375408c82791c3237d429384f2918b18b493e88c49cfb0cd445d48c184ae0954460457d8a0a0dac2be4791802a005c008800b066a4ae445f82d711861e442b88e4da6a63e323c8c2d51c9a22fc73e87908d132f44344479185a60b5492b87909cfb0cd40e288c3002a005c008800b25724eac43e48c1a74622ea45fd3a905b20b4c7a682d71e7a0cd400b8011002a1414005887d257207c446188071cfa079445f88ad08c60acc3648f03118207dc38153aba64a139c46053a989f6002c0ed53a79b460dc47c753a58b1221fa449c58911253e2e16982d705b23cf41f28f8aa50b14b494253a385a60b646d98f5b1c3b38741f38fb6a743095c912818ca73f0b541698336a73b0afc1608878a157162485552ad88564ab29cdc097273307240555397839245968b284d8a72b16046c641a5854e0692890c4b1258110b624f81c30d2610b45eb912109ad478e8f18d8ca727072485148bf85ae0b644568643117d4cd647d88f10d224cd29c8c8a90f6623b29c7c7b3113d4e36229867ca7174e2c47e869912014e2e34a869711f54e2640d87b3104d4e1e2c39288a70b4e14249849f11e14e16417848710514e0e9c184a5093e238a9c1c825092e20ba3fcc8250ff2207a9c0c5ff08414a562568f82877b110c94a410182020ef4206537f8552467a9bcc4af1f053dce2b6859e9eab0b5416c8e1f063e3dcc1f38df69c3f3ee41f38e1e9a333ed47aa83e51f8532c616982d91f6a3d541f38e168ff30b4c3fc80471962346467d83e7196534661f183df195532c616982d9196234641fc8cf69f07050c8a343b1904a0ec47c182d305ae0e542bc4f8385a60b5c1cd80c911912356872910a87634de40d9880926fe18cc47181c900d6050c47082d305aa0b5c4738699076223547c1858711920e4c2b39034a6ff025c4415379a6f21b24471537d888e10cc9be88e90bfe237a9bec42b0866108446f5379a6f222649be92db11d14df68a388e1090e071c22391830f2a1f249be88b3228e238442f82a722ea239a9bed37911324df400a850503e14df614d867725ad4dee45187b311bd4de600b800b045e4de411784fb20a94de6077818ca43318e45eb868f0b9e1e1c90c413d827a03940c447d58b9e11043ea4eb383960ae40c44e219c423acc11d8fcea6ef) (q (ReplayFast.packedGroup 6 0xb262a884950b9e1a3c09b84bb098e141c27d85df066a0b5416b82c9050237ac8f188a904f2481c3e68f891ee20e8446f42c985920b5416c87b309150b2616a82d90f66154424a85cf026e141c27d85df03260b5c45a88ed0c860b84478413785aa0b6409b87b3066a13442be4137866a12542a8849708421e643de8193026e21ec45b87df109504de19a84950aa2125c21087990f7a1e6c34b84bb098e0b5c16c8643026e0afc2f988370f5218e447986c110c904de16c82d70c86229c28384fb0bbe15e424a86970aa20cd424b84210f2a1f2497086390f261d8c3cb87770f361e7c25d84c705920b5416c939d10f2163c04d919d21c21ea41a383450bd617c42f685ef114a10a407a81c70dde119409b83ff0806396c28a80230e51202616f819305ae0b644578643119913761dd840d0332425a25dc4bb0aa2141c27d85df0326125419a82d305ae0b6426e85791e963e7c7d383df07ce3eb46ea868f101222c446d86430842236425b879502fe1f241cb856725c1202616a82d705b244ac22c45798aa2173c24a44dd8aa2141c27d85df05be064c24a82d705b222bc46786430b9e125c2598fac8977154416f849505aa0b5c16c848b225612ec46384b109b9122e2a884950b9e154428384fb0bbe0b7c00b82d300160b647a58f9f07ce0f7c6ea8fad01d6122c2588fd88aa3064c24a82d705b2224c45986430d1e238426186390aa2220c4738589201214e49cf88ba8aa30b0444144dd85be4b04463448b85be064c16b82d9091512ee16a82d705b2101c89588a12022208a245c4af0c8622ba242c5f31011108634b84d287630b5c7c442e187763e7a16fc2df0326125416b82d905c222dc32188f307624e2c47d842111de122c19a82d305aa0b5c16c912b11ba0d0479d84d320e60b5416c87b3115617cc19a80fb04f245343104421892a0b7c2e7850709f6177c16c8f9e87630b6416b819305c222dc32182df092a141c27d83b111de177c2e78f9e87630b8421083b111b9108617082d905ae064c45b864311e60b7c19a850709f60d0421088ef090a3e2c2ef8f8e890b0d0416982d7089a43d4461442185b20b5c7c043b185aa0b5c16c912a85c30b7c1b5889c85bf0b6416b81931166190c4708893092a1a3c24288e70c72130c44182c10761064e0c982df090a0b7c6d382e1112612543478825252a2384261863b057a220c47383b18b124422170c2df1b4e20940c9836b092a1a3c28384fb0bbe0b8497782b9076212cc47a86770a750b86471836b05a60b8424285791ecd0b861b5863b066a0b8421084858aea217a210c2d70af23e52170c49b06de39348bd42df8326141c27d85df04fe125400b80150a0a0b2416982d505ae0b642e784a1084208b40fa82df03260b841b584b3097a23d433b92d705c2064c1b584bd092a173c28384fb0bbe1212170c4950326108482c827f002e141c11684a10b9e13ec2ef80150a0a0b2416982d505ae0b6498981f5090a0b7e7c98fbd1ec23de475a8e8d1cc616cc05c82df05c214b42a892a4890b0dac27d850505a60b5c9ca801705a60b640c191af1bc20a8c15388428843064c25084950b9e141c27d85df002e0b4c00582d9090a10847c180eb1e11108625d848505aa0b643d9819309421254347863b1b4e0af426e9295104e131421087a51b3a20c226ec2d505b21ecc0c984950b9e0dac28384fb0bbe12f422c8335118205fc9d144bb890a0b5416c87b3092a369c19a8e81252a15f2242c193094212542e7836b0a0e13ec2ef850505a60b5c2428f931ec20dbc2c08fce890b064c1b5850709f6177c19a84bb096622f40c1817f2746137429d44218b9e1a3c31d87dd0cc20a0614f86c88327125431d82bd05aa0b640c98281252a108446488cd098612143d988cb262e1cfc48088d0890b108446481930502125419a9295119a227c2f984c30d1e18ec15e8279240e1f343d293a511a110860c991210503064c6d38821002e002c0758da7104a141c27d85df092a0b4c16c8281103609e46e942819b4e209424a85cf0d1e18ec16a82d90f66209c36484c5053e18cc24084ab0cc23c543ee41938326369c24a882f104a173c9c1868f0c760a0440b82a706fe19840c892e88503369c40c81e5102d064e0c98f830502238c478848d08410a060c98f831b4e125424282810762238424388851146091415c889885033e0c24a850709f6177c13f8017002a141416982d705b2173c24b8f09110a08b40fa8eb51d1a0a04796817d072912167c1850709f6177c13f8495002a141446488cd090a173c0fa887f1d1a079442b4193892a0b5416c81931192233c44087b310ea218a440c3350afb11642be486385aa0b643d9889f101309e49154193892a1a3c31d82bd0326224c47184c11011064e24084af0326221424a85cf0842218c2f9923f1091218e240886309821a3c31d82bd066a23ac3d4486385aa0b5c16c912b106e32c44404421892a221431d82bd11e222a426188fb23c61a3c19a84210f4e1f4413c92068327221424a83351ee6064c47691e311e222a44699315262d064e24a8f730b9e064c91f88629ee7451c24a868f0c760af47b94885892a1a3c31d82bd05aa0b643d99147110a3dce449880911c523ae3cd84d290130cd4441880911ce4b542c49056910b0b5416c87b3228e1254347863b057a) (ReplayFast.packedGroup 6 0x16cc37c81de8e7f1a4c87744dd8fce1cfc3f1877d09b921ae2fc905c88d311a43c3879322f5118e1a1924904e219dc23145dd8d3a118c96245db8bba176c2844865887a111c56a486391720bfa1e1c0b507ce0f0a42fc2090ce243ca42bd11b0e7521462ba81c92679212e03b916690930c5c3d848438d2215b48d0483d8d7646c2245c133091520de70b8fd31bd920c634c85a0905f025c40748298d360ecc1d781ad201e114c2278316893b12746324827886e17c413d8c30904b3e1c97248238b9e037465c48218d3e432a40fcf33087a10bc54547bf80761efa40ec4932565206e03c90ce90330534323919b07a20a6240bc09f003120460e4837e901f072483a480b8c72121c3d2879309a9202624d9376900f07140238543a13e4a4a2a0c02d234914be612928489d3150c274854087d714bc96442e187d60b8231fc2ad20c9002e005863e828f002c0a34805801641a2401c00b222d200600592de8fff002c87147f980164a6a3f0c00b23151d1600587448fa7002c7f545838016160a00cc00b0031142600585088b331664339861c8f4710f460c4791895a19f23aac1fb1c5d1d2e3078f408ccb070c33245ef887a17ba2bec2b10af91ca6348911c826f0fb409b4723838e4c9a37ec371176917062e08ef4843b145c5ed4105820a0872133c38304cd1b761c88c1686bf16441af46b9857e30ba16ec43f05b91aae1548c468ccf070c81f46658d262c822f7c1bf240917b624991288b17070c845457d80fe43622bcc1d50d5515c60df86dc8aa30abc62c450787ea4aa2282c1bf1e89140613d8c3289f704ec89844bb80f615c481a44958b121a6488c904c8917124c8ae41e7850a079c14344838ade3cc2232c26f04da19e4231c1ab058d10860e5911284cb12ac31941e783ce0992201d02508b10fae98a87d287af1a442b7865e874f199c3348664874b111c8bc43438cfe19e4159912705310be617c87630ef20e9c3398c1a84270ad4904411f8b560c842968517003a0b2c01881d1046a098494286ff0dfa3fe43aa86b90e961c8c3d182fd00920b9426482130b160d0c04c811f022e04d41d2429585320a542b081b887631894313868a868b0fe41f38ef0863b36cc3f092ad1c390b4e18e8c42832714b4394413787e20f6c7a7401787da0fac1eb8f52802b35cc78c81591bb900460088ce5064e3c12008c321063e33ba005d39f026e005c00880150016064c95c413785a604dc27d85050af615bc77542e78a2e0b9a19ac3bb1c050b561dd8e1085a74e7c09b82d305aa3b6446142e18bf2234a16cc093076d07d697984570c5904de9cf813683270b5416987b0826f04dc0fa86010326141c00b87210456094434e862a83eb00540c9850503ea141c00b82d305aa08b416c8335100a201c40087ff03ca0b841a282611c520c84715434585a60b5473583211cd10cd60c982d904ea04dc00b8507045a002c00a833510ee21f496d8047103202241a2883c866b07140c982d904ea03ec09b80170a0e08b400a850503ea002c19a8047115a225c96d881f011221440f280771aa209846a04335826e1a7400a850503ea4c84170833525ae22540f28842866b00540058089066a2074425834580ee32341308c8e866b025c0f2881702620cd45e090e8866b025c1308bc521d10b86662826119750b6600a850503ea226c401887909f61414424857b115607942b78cce85af17248a541bd8d36114c317419385b20b5c321827f026e0cd434e82c903260d1436482c7270a06f4412840307621084170880f09aa1e543ff88110f920ac48ba442183361b2404b907f0d263e343d7888c880704dc1ffc69d058e06ac1a343b1826e1a741648193068a0b6416b86430d924e14412850709f61414280939d114603ec1d8880f266a21aa1d8c2d905ae190c13f83b1066a1e4443287af11e50ec619a879105c10d1e3008272868b0acc9d442c9856a14ea0c9c13705b20b5c321860f002e0b4c00582d501d64ea415986c9059212dc0c980dd1c2237b46fb83e51e12387c7aa85110a4e36d401b853f0f563fcc1288dc903c1064e19a8017001603ac16c82d70c860acc36484b708c604dc34e82c7037a20a441781931e6e11443cb88270efa0eec07e840d0bf237d440d42df8c0218aa164c2c90906126441442c9905e123c4784193802e002c07587f8826f15440c98137059212941ff82df101204dc1648551094a448441442df8806154424a85cf0d1e12ec263850709f6177c16f82d505b218e497083b1068a31d43ee83a10f4a17c42f988fd092a141c27d85df0aa2173c2468fad092a141c27d85df0aa2173c09b801705a6002c16c8346826f100c2a884950b9e1a3c09b84bb098e141c27d85df03260b5416b82d9116a37ac8f1864311e24b847b887dd11be0e847c4440385ae0b4c16484810ace1544246839310110ffe16b82d90c864a5440e42e185ae0b64405864310090b262a884950b9e0b2417084030c7220242a8850709f6177c00b82d300160b641ff44038a0e13ec2ef8551092a173c1708c75076212ec1a283a10d1e131c16f801705a6002c16a82d90cc21f743d285f309161ecc44f83ff9f5a0d1e7a58f9f09620f9c0758c5a868b0b547b842e18aa212542e7868f026e12ec263819305ae0b6445a8deb23c6190c47886390cc21f7446f858f110d))) (q (q (ReplayFast.packedGroup 6 0x125c81e46658d26393426c44899a22046470340038912000a266c4cd0d150d8e154866480cb01941b14de38cae345a678ccf1150937866f18de09be73db421e843f14d9378e6f18435151537ae07280e7003137a607e81270da70be43694de3888a3786536843314d1377e17583368e971d2c94391849b9b466c1e88be299530fac6544cf1892e33c2480c48d15210c26184830b120137260d880690fa537060fb8ebc9b4314646d04db5893e27d26d9c6932121369e00683189b4322942ef4d9f91c211626cec49f04ed086605c82188c0f181c2994c318c0e30c25d3cba71dcd35fe7bb81f9214d14f6294853d23e535de11785e29aa7354c0fc8d609ad74a7c22d4d558ac207ba6a8cd5103fa07e46aa4d519ae607ec73c4d419cde35a40fd8eea83270b340c94d3f92a6111c5824311918e4bcc1884c93992607f40fb8e7499273b1c0fd8e6c98c3324c63081fb11dd004664988ef03fa004269bc03d100534ce0e289149a6334c411a82411b8d34c67068d2584663ac2653c11d0242329a682c557076533ee01692c6968b04641fe83fb19f50fe608c8d2507f233fa575c27516892abe13c827b15d51b3e367827b155d33e69398ae08c8b0a74320864499df40cc0b34ce78232382a672c56f17d132ee33f8cba851f0a3c4554ccb9d9a185c7a5401f9ba23b8c6b48edd003e3b9a1e1cdd11dc63bb4766902121320f0a662c5190aa532ee2b28a9c99732b8413c8aaa97c7191c5f148fb82f223ea612c69d0f7d234600688d082c7036c0b14b4b8b7a1c421abc35707650e960e383a4965f2d2c5978c2515fd22060f681ef000e220265ad34d203532c66d086171b4532b603b89d685bf1a7416f4ca981020c5a649cca919260cb49464cab9a3e3d641968fc4995335dc6c18327192130ce21e8c3299370fe445c4c8f91720ff47844c8d819a0062636c5550c821422266c4cd0c0e1422632c49f1399316e13c8aea98b31a3c40e4c519eb63b447508f5711c63912623d1fb08bd30ce217898e98630c242994c2f838e4daa615c1c9102219bc57348bb91762e125fec02717f930961228b8490ef121c43b4469893611a260dc497211d3066287861710c51916322850891a7234c65b811d1a3d304e8c38c12982b38946f8832d196d302e1f383fd1b3d2fe62de8bed818a1c425edcd311a7e0f9469b4bcd9ad618546b64bc5a4d638025e0cd311a7a0dbc6994bb5897a4da41cb4b9197220fe41fd8ed697233b4c1fe8ef897130fdc6eb4b799762127c50a4b6f892e2882590c98d088e262258ccb191bde32d41908df896332c64196831f19592c6665583271bc52a7630486050a11240600588fd828e11f247dd1e10116043c453455f8abe1a2a47ac441240d23ce856872291a3004c087428f851e06ea466c8d10242233220fc03b083d154e2a9857a91cf239c4798f2f0c323c92479c6170c363ca2478cfd31e460fe46ef48ef98da305467e831f1a092006400862a8f1701fc03d890c802300443c58efe91db405c6b448eb9b42326c6bf48e79d923b1430a8ec091c7185c287934a91c30cdc20c833c91bf245c4b88665132d237614d864511190d961b28d8c91b7016c14a81ec91b3016404448d58a3a4952469c1210232386a468cca9023a33aa467c12102324d3a466c1191bbd232e66f8dcd1d81232666581191b8108b6116825c911b076444648c78cfe19dc315478b9e1e0cb46734771914e022a393c72701ba037c4834727929a036c48946cf953a254a31ec8d51fd116be0a3847a89db002c23b44758cb619647d943c5845e08a20dac5bf0451038e23a81b4816b002c23e401f816a056400f83c50d9e038a0a2c149028a006220fc41f1631119e904927488c70fa468b428784360acc23140038c7a070c22391830f261e1c3c582cf0266119c3ca8f870e6e1e5c39782bd0d2e13b42928287050a16bc8ae804f01b203442bc91a70fe21dc4001872723124be2461d01d0ab20e5a2d4c5cf094a0e9a1e1c5a90785230611792f68e83143c7f846d184762fe2173c3fd0e821b4417348bd884a041c07748bb84f22cba45cc8b9117638541fb8de891770f7c1f08df291734a44711406380c606ea45bc63b05524c6a45ac1cb02820ad40c248b3916629bc2b68a62916715bc2ba8b6a916314649a0857a8f7f17fc8d5408181021efa1f5c08107d50ec604083b08aa702042a94473810211ca457c081268d22b60408cf8815f020405748ab8102492a454c08123b50f3e04083ce8ed302043b448a7810249422dec0810b79229604092e68623020418848a381024bd22dfc0810b7d031604080c491430204800468b81021a2a0ddc0810375227e098863b2269227604085bd18151eb628787ad0bb1226e34d844f260922662b190c2912f16ec6284895887a2de2449cb7308662dba3e2c5ab04c22fe43e28bec810330ac5e68119010122369058508910f06e427b9054805f00bc7214885802607ca3b6c2290012076a1e2d0050eda0f12441d0210e861c742d58bf90a2e40843a48279239502462c38699216602442cf488189ee076a43fc0990b0e437243ec007002603ba43dc487150521e63cc8fed273121de24b89868e731ce487946f98df22e442468b8a8df3125c37c487581fa3072267c1c704f6133a37cc487171116ce00291de83bf17e48a1886b081e) (ReplayFast.packedGroup 6 0x3d427e1c9d513ae39144db4fc1817610a276bcfdb1dad3ef603c892685270a4c3454fb9823a04846574a4180ee29027dac07b120d3e7601291e101dd290e5248a471efa290a69bcfdd1fc234dc0c547418c2e1d02266c67909993e5e4a98f95a4fa49fc30dc6190c363ec27c0c51b067931b6636829a9997332c7a34cf799ee414264ccc9119320f946514d939b9209b22e2c1ad1f010c161828593075d05767d08d931e2e3e2c0ae84b8819717140658f8c9f273eb430a8fa89f1b02743a283b282b730ec0c3401582b6005270bce171f860fa47da4239a43a050c11c4b79892e1dd243bc87716f13e2e7d08fa707c23e5a6fcc415082637e2277c51109dd3e0e04e83b4828f051c6be4357803202741ab4f65835a403a66ac31f19a933e66f38e09065a32ba56dccf924e62b6a01cc0390141056e0ad815d1a693d86073858302dd3d7633890a29eb7072c4024f51846e377478f823b1d2d2de65bc8988977b125c2468bbc9c27070c26d4b79891a26525b7cb7910f312945b744d390f2134a121c6970c4108e6803921d09fe02d211bc2371b8e090c7584237846e08e470646bd8d7a46c2478c1b3035a061240bd263102e0ca41978cf4902f3d1c1958d128f5316243d443a987520cda303cc212511027604e88168b833ec47a5832d1a2d14ce0e4938687bb19ec29943cf87ba23c2186c30d0c0d05de2e08f81195211bc1e7416f82ee05bc0dd4c038d2a300a68dc0690b0534667a38f9b07ca3ec2189c453089e0c4a2dec5bd200d04de7e08d18802f005c09b4d199ea20f847b24cff9f9a3d741f28fb899ef346c67b83e119fd0f7e2438b12802f005c1ef83f71c250f7e00b83df1eb50f662438b70826f346409b8f6107b23ef27bec1c7270d3d360a184789e73123450d4e1d9c3a40f2770c0790151389e8059284899b19fc34284cc8187030c1144e1387c23d32233c467236937be0ba877094af09d413d8a569b0f290413d8a78915309044544c419c4e41ec70983e51bdd22a66208f7d1e720c9c7b24885942201dc4c442938ac20a4c44288a89afb002c23f4c0b810a3b825edcbdb181635f46c34f81836632a276fc1ef0ac607b4281801322a11926324800d001e3b7a745c6190c3636aa425c1c9109531e66fb93728ecf02643b348e586b2239428440639cf631e4745405f80be018a7bccfd5181b00246064f779ffa0a3a7b9c5630c8525d63c5897498fb17fc63e48eb91d63dcc64f832919213dce195832f1b05160628e85809b4f0d7c6d3478b8f1642ba1f3cf9d07ce382a239c41308e53db600780a101853c962fe8f249eaf0c14186845691f70234045800d11f53d5602381c91c9b41bc3914c87990e3bf432c8ef69bb71a4c72684d49b9f26941548a589723042c04f924697132e446e78b891bb53d4e24d866486cf01841b34dc9836e37227a7c25521093d1612e80c30ff13b2e94f84589c0300ac1a8436d86da3b2c1bc8e009dc3020400c436d9daa3bdc1b68ee08f9b1f3430e4dd99bb23bca765ced306e63b2a44ac5bd0799224e44a88929e8329a42178a669e773384799c11b1ba13cc6798807f00f6244a798c9fd00ee26021dbc41f076d3cbe185803c8b1b16347144df99bf206ea1f9c3f31b9e0fd476b4f258bfe0c5a78ad14910953c3e04280189e131a2c1f5860c9e0b00149814eff86722df26a9ca9d04dd0fce1f883f31bb5324e6498d531add3bd62bb912c9dbf053c0404ed183fa34ba762c3ed258520762b7869110392f365e68d708a0b15bc0e38697093e1414158906d1b661e6430b867117fd3a861568ea10d813ad62b7859c9d4319c41eb4e8d855a15bc1eb90490b393a062c49288818f031c14d4dfd818608aa5d3d32b011920de5d38ecc87df1d141d743dd9fa60f741f78dfc87bb3f4c1ee883691e323c47814e438a06390a324c649062d39e690484b69ceb0a9c6d94e6981f62cda681c9b10262297265dc42f142d30862c485871381192632483ea82f706c4610417382f605cc0dd4c9b82f205c40dd4c8f8d0a32ea3b4d32308b1165611585950ed122e664788b907f6326a5e2c69b26512f065e08bc506ee0df46f2455b9cd2340a1b0c55b06c12ee65dc8503268537e60718df88187031c06181ba9bab37547014e6d95f6036c4fa455f8bce1654452455b8ab6157a6cacf191b2a055c7034e6b8e220c72441c3fd1105230e27e84f70a06230a734c42f26cd398e546842f150d0f7e1ef8fb69cb728442198a0c9c8b16249454e4389f215ea46fc91711be0aa44b84e2f8e8a0ed2715c1bf01ba12943554a3d933e0aa451e4c21835606123e2c2410f89220e11d888290eb10cc43a458f894a45f226ec48d09b90cc62c783308f47071c3d146eb8d1e1baa173c56f1841008e01182e6844319041104e298386404a144c46b070213dc1b3801309f20f4a0f9c24b051213e427b925f03e51f560df912e8dd709e43ea44f1857e1baa1dfc4f1077d014e0e980529c47123c90c46bf83f61afa151c2a32119387e15491329c3b37dc2538a1086cb0dac1b24e1b9e3e3c041fe8ddc9c2b3b346e883fd1dd9058e0df81629c2304c48ae4c9b87c6326c7a94e0186de3b7a110c221052d342e5558ae11546091455a4c959a1632541b78ca09a170df41b88d0a991f3c24647907d117137de268849b1bed37e606288ae9bef)) (q (ReplayFast.packedGroup 6 0x492678c26f0b761422148c2911b291ce615e80970e7133b64bf807713f514b6296925b1ee902760d9809c82c3070403c816091bf237c7e2406380c64d722e3c6790b8d333634b8ccc99bf335c756832d1d3d333634c8a9a981319cc6044cc59f263e8264ed2b724aa31b264ac315089a0c62648c48d094a26ba01dc03b021d312e2ba8c4a913322645f14c8da63a15bc5ca4a4d88b249bc22f4245947e29341228a5897db10545f646a5859a00cc352452d8a4e14b472e4c858a52078230dcb170ada2c0a27fc4ff0c3531f6337861e98cb3ff49ad88aa98733ca47868ceb18723a647608f03023e38e2611c4a119e130861f5831686ef32541bb4b9d895637325a2c49716892e6e7618e9b1c763cb44718f2a968b12944d84b1ba39e308c3a24b099e023c6c6748e370d123af2582c51f05e52b2676983451bad29fe7528f671ec6391c4718ed4945f299c55d8b4917be2dd2479ca970a722a62170ca5914ce293453482e114d5133626684288443403411043c38786319458244719b9e0ac415389e080cb11c403248ed8cfe19dc66242218442142246fc6571f8d21fe2cb8c84813b06dc066809c8a6314c418c48778d26136a052c19f0149202e6a88d988ecf3c643a6cfad0cae3eaa1bcc37906de37fa1bbccfd19e60ddc64842e38a220b8a355d3711531186e259920123fe10448a8449189222ea22aec08d004a37ba282c63b1ce913b61588db289730f8c76743dd8cf20f721fcc68f0cb90f7e4018c8c8787126c25389d481df03bc8d28fc0826f04dc67f40cb8196125c2468b1a874b1a4443f435984f60e921abc09f16110c3615a90668613164c18641df8d3631f2081c10303bd079e33781e6860f10d46f442978986202a149cb4507f108b622288f2842f12e424b8f3882bb3a5c71b88e31e3d032e1ef8b1480c71574149401f860e4bdc2bf82ed071e085c28e822d00c6139c92a801f049e47ac73e80cb19160d5c6e08ec51f2a3b72065c22d003e085c2bf830705da03ac05e838323d611e403184e7071e057200fc22d0a3a4954031857f060e139c19d92f7045e0e0c176838f042e0974065874719160c2493a83571b823b1400f40cb860e4bdc116851d00c615fc273838305da0e3c10b921f0ace4abc0658f95052d032e12e913b019605721abcc8b0c362dbc0908c9d19da07dc66642978e9a29fa10bc51d045a018c2bf856725760a5c0eb92d7039619e409e8e430af6155c1ac83d3060e0e3c7c68fe1084a1d1c7ca8f8b042d0c1e031833c852f08b48d99217031905260a48356847308e427c9006845b018c2bf838b0679018e364806282930c1c7c140638a3a15ec2ab8e43256e235414b85051736018c1e1842b0afe159c0eb874d0d1e08b41c7833308b223b468d81490d56005403b91eb09da21dc78c81f71d091aae71881c71ae61e4c81d86071416271c94b89ec8293237473e81a903660524831803d1e8908b60eb8337072a309c60688d90632237494f91d104590a5e28e856708562e6c0318a7f0d1e4adc95788d50a0a0f0c2bf8fcd037e1d9c1c78015019e093c14b8e7706c61aac2528a848ecf10ac7e68337145e12942e6c49f150914162bf839107162e6c03183c30ace235495b848108560c6c19b8a2f0e9a23b43b380771cf2141449e896f17be265a282c5cd0a0a237a3b3c2f7090210ac5648e791c62071c5ce8a0b0ece271a5cecc2124a52b2648a89171efa2442517ca7f1f9a1a3c0df8a2f19be39dc106904f0d5528be0df88dd050e39f4904812b041a2e745178a5309e22b244964a2f837e28bc9ba8a54973715fc0318b9b0a3a0e24985921f26a92e6e28e857f1d72487c5cd839506660eba75cc57f070a3cfc22c4e31943e27145ef89ea99bf3f3473b82a9233e3f9c5ea45cd8562370466f8e311d7235842e685cf006201dc8e94d73838e136a3a6cd731dc606fc78a86911d0216244cc874d227d3c565df8f15133528be7409387145d3f364d889b31c8a267273bca5d1452391452f4d1b836206dc68d4b9b8aae15ea521c147096d018e1e1857f08b2072c0318391071e021409e8a430ff1085e5d8898d176614cc5cd40638a3a072c1e1857f03ae15ec2ab80631fba3f841ca8fcd066600f2031c51d078615ec2ab84590afe075c79f929f255e23548bb822f0856159c1c58337061610447ad824f00c6085a6e0cd711d9207dc73b40639fa623b40318dc11cdd018e7ea8d1900c6185c0fb8f1e9fab09e45548b3b16724af44ad4fd39dba018c77181e516ce2d947cfd2bd12e53b8e5718941159614cc5704edd95aa2d6c5ef8bb2842f3f4c7cf8e6f1dba3af477182171d213e7e7ea8d1900c6185c7cf8eb11f12085c78f4fd584f2293a7e9ca9912622a6c51d81c51d010f0e36483c29f9b200c0c543c3a42e0f0a7e1c07713a9386e4cf849f148d36562ae868a9ae7288c5108919257a272253fc9b514fe2a644988a9b03824e1a1e1d2f70785031e11480c7044d290e18583368edb14743b643c38afe0f0c28e9055241d005600a8d9487873f342bf838508b23cfc1c8842b0ace290c1e18fc30562386c6b9807712993cfe8608303035a0ebc33d82c68787254c203857f07220e141b58567116a12bc47881cb1c86430479f83d31bfa290c1e190250d9e2bb44b292bd155d3f3628e81db0012116494f8e430452) (ReplayFast.packedGroup 6 0x2d2a3a3cd551dbd0f9e1be83e6852f1a4c14b42fd9c4e0bf2346c79f05821bbc07a8272854710f415145cd838e10f426a45c7928e272c51f8c5915f913362668a3e8ab330c422c452d8ab23dda0d2c6910349053e15c814e8a17020c5a285cc89df31e470e44e195822e345398bdf169d13364a38077139510762838e1687bb00cc8df82fe852b18e42438db282ff06cc0d6818682eb35a40ac8dd082d716e45f640e98b061332072c32d1a1900ee77a803b049e0954912802502fe05ac0ba80e507ba0a540ec88db0c5a13bc33e853b08ca19e433b867b0a16017445388d10aca138420e85c70a1230c407444e18c5a1382074cbd9102e03a2285c62d003202048c0833924ca1d1c07444efa05a132c605833a89c30ce43d88bd901d10a560129301007646e41ee816b02fe093c12a9225052a18b400f853b0cee390c40b847d20d6005c51743dd885600ec072817502d605fc1278255244a0094035829509c2022c00c808125b61b2429d850b08be116434683dd2372148c18d810b11ca06ec049852d1736168c5de84ee8a5b11d43b3450b81024b6c364833708bd13be2778b5715a22a145ef8bae89df071c26d87991fda1ef4055898b12761f7c49344e1807605d412a8085114e132c96d86c91b3e117a211c4231dae3be2211c4231de20f9476944239fb60f8476742459e4238fc38f8f108463432c22c403ba20e13dc01d876502ea08c47fe88a081774af458a403b80763de40be81750d924cac29d8679017503be5578aea8177009443e80af238e116422f80a1060603ba01dcf9d244a46cc7bc817f02fa00ec88384f525ee00941b5862d017648a48d291c7002e14ec33c8245117a0cf418b42458a5a0ce4621850b1dca314461c88df0d92119436791c109de2cbc4b292bd048903a63168fa51f2a204a01dc02501d210ac912817f1f3a18b4270808525ee009401d8422817705f40129229118900ee21587d30b0602ec01d8efe884702148d9817f0856441c27b92f7004a46943a38bd9084622f4181867f15ca0da61b48392811f05fc1c6808e90ff321c7648ec30caa3b1a40ac49712011c0638091f290272e1c2b78a708f47313c1cb428f83620a3a2d1cebd1e36185c78f41a58b1215bc0d2448f863a2dda02fc8d100bd03fe07e81bf091e03fc06e85a28ef70e0c86644ed893e13b239fc38d09951b4e48e86bd84ea247a314d0b5209918862c491f88b432f64938415b82b64784115415b82b606321bcc41719510dce97683791bda0dcc6f244f197da06ea1dbc1b7076d10367de8a72876b285440e8bac8663070403b909a829f0acc0a742f9a28228820c7c18f23364562094c4f1076903fe09990a4810704a44d282f9136a020c4d8869d0f7e26b421980831362071c4d989031ac61e643de8fed0f2640ec3cf82f90d262054409899d0b1203fc91042f9810626c44d986930982111c61687970f261e643e887bd05f2268415f82790be6188c310887f2342267217cc083136226cc4818c2d19fe1e647f687932076111c0e3825f133a0cc42c4904d0a56025c910804323e61af40554129810626c434987230f323fb40e38903008e0cc208ac6930e7e045409442118f32067c85841a181f609d43d14115833e06640d081148107240c4d98211134a011c04189ad086a1b2414f899d012e071420685c901fa02b436186c50d960be43e487c11352210c4d387251356417c4d74211838a267404189ad266e08444da459381fa10d48b0440d9206071404189ad081a26d44ce821193661624108440d92061034231c4530c5910364d5899d010626b44d28047012e071434d842f01fa02b436386d70efa048c31585eb08c610322c8c0970b12201a19ac5ff0379020e19a89b50106113c2ff869b20c21a2a1dac44d06064b647b283b4866b0cd497f89a48a6b345c1fe8cae866b240c94f89a10dee26ca198cfe91339020e4d98903010626d42c28535134a201c04b899c85ab026480c82f90d85020e16a899d0b2226a404189b10a6a0cc44d242d5810626c429a89a505aa164c4ce89a90663077c4d689ab0662240a16ac67b0d0a18bc19a8083136214d44d2842b089e26b44d580fd1fca176c37d80ed05aa381c25089a70e4a240c4d48047038a0264369812285ab26ac4d689af19224afc16a4335810626c42d0844f1fca26ac4d689b30bb61bec07688b11c1615b44d384ab135e4afc19a45a18a6a269433d86850c52176c37d80ed135610fc70245358a6a240a0cec5f10c720eec8c7877b0efa1e243d3819d212d14d62d0853525fe26b229ac5a1133e14d44d9499f936a1a140de85a081ff03fc8d045a19362020e2d08083120516864da85a1135514d62c281c5042113c61818c68842317c426286950c6612044d59231133e1b2414f82b31346173c31d85c3226d020e0e2899d012e26cc2c28815102613042238c2d251248843c987990a6a40ec7f6904d0a564e640568cff009a152c00d803101061afc35d8ff30d42014c0f0821109e116864d9843d0c1e240c0e386990b0a205440992d525121e4c3cc879f20763fb43de85a1133a03fe28681c709820b0404b852b209a4e6405680310a52152c00d804d008e14fc3d58ff30d42014c8b180ff0ddd31a633d8685089a31a267fc9b31206126c34981c909b21e643de8843133933ce22381c72102))))) (q (q (q (ReplayFast.packedGroup 6 0x313417d87530ebe132c1b583830696314a02ac21d060e31dc26184c117c2318c02a836b07060e2c1768c5318ce0d2c1f687610d5a1e3c1e083750952317c97e8bf280ab318c28d821d18ee099c62982ef00aa0c7e30c8c2880ab0c6c26284c108961e04802805524063042177c3f524762fca10ec2ef187e0dec5f9821d0b0231dc28b834907ca1bf41fb8c5f063e390c8d4431f98d60c7c6264581860e2f821fbc21d05de0c1c1fb8c7685c7131426086150652112c3c182e287ef2f8461f8c630a2e0fc41a4421d843a314a1bdc2ef043a0c1c1b88c7686eb130c260837525f50dc65f08c53187e145c1fe834885df08741838c770a362f84629837105de319a1b8c4c309820dd41a587610f1e0bcc5f983fb25f508761838c7717c205643bd8c3e82b3155c0ac8c67070a16020acc4c3098208741bd83f70e9219643c78c350952056490a8bf286930dc41a5875b17b90c1e63b916f060d0ce68f68bf2860f15fc1b5838907220e3c6088c53187e319c02a90050e86408432c8bf3242a30d2173c0210a2a45fa121c36f0691063e02389a921da048a0c4c2e7149215d4583416b82820ad40c4416394e62a0c8258a868207060436440a982c61a74081893b15a6063c96d853b15420a7c13a8a31155218040b58ad1037a2aec02380a900f6432c56040a98ade02a4362870b040905ae569818f02c61a7429d8a310ade0b24559863b053e072c96d893b038a42fc5f490d109022b3c560814302d61fdc86989ae82d7040c5698163031e4b6c550869d0a760a7c51882c9156618ec49d81c50ade2fa4567814321a22b0485f848104ea2aa40e592c526c60b7c0db842b02d64e1c23c8353158d063e4e18ad30d2224ec0e2818f15a228c403b856f103a0e945678ac70e4a2bf4046857f154203b4640418f92761ebc518410384862b4449d81031576111409392d515a5049e02381c50f2e1e6436b8fed024e067c4d4410384862b440b1893b038a063c2158451159a03f419c84d524861e5c3ca877d0e5e3e1c18389c301b603445508a3100ee392c5598103050e2aa219cc42b14620ce42438ace8673058c24f89c325b62a840e58481159a24ec0e281430d260ab443b88750f2a033c385818700d62b4c2b78204831f28c449d8339031e270c0b180770c5a0cf47738cbd1ad10ce60c789c30486127c568418f82c64cac19c824315a2121c56782b5156612040b192db15424d8c554818f041e3a4219cc24315a20c1e0b1869d127614ec5698a31053e42fa121c2430672058c49d81c501322aec023830703be2b3219cd33702c5090e0e781630d3a24ec56393371576090c5608725201e432c3198acf089e270c2408133159a164c36a8f8725ca28c2121c93b02c64cdc55d80470672113c12143399276058c99b8abb008e2b4c19c8243959a164c36c8fed04850ce633e84811276011c0b186910ada0ce44e18ee10d961f0485d861c867315b433e848102c61e4456786390672187634887e70cba172444d43399276011c3658243815201ec51841af835e0ce20b1cad302c62b4449d886525aa1e643de87950f922b5451889a7048609e4554828715663ad4153863b0c2e0f5a121ca3115a6058c568893b04861ebc4e14243934e28c4569816315a224ec43292d50f321ef43cb87d10c3a2b5415c856f0d8219cc12185c9003e3baa4d3ca3115a6058c568893b10ca4b543cc87bd0f2a1f244d38aa082c72b5434a893b0d922cbc563863315fa28c4550827b02c62b0460b807b1ad1058e34f8ad50e4a432c567816313852cbe34f893b038a2b5434a80990b0e28c425d8ac121962cba4d3d0fd1d41187656a893b157618745638099134e2b4a597d1411385187655d8ad5089218745698ad515762b4449d869723221e643de85391d6a28c230ecad315762b5429c869515fa2a845188eb521fa1eec74687d10c392bf634f893b25ae1b244e182b3146207045598077103a15bc56787e90e4a129c5604aeba62228422b0c561076126d6348918c93672c5c2e88bb292f30a8470843e38ade428a1f0c3e107c64a9c70643e187c6385c70683e11c1d193606d8ddc80cb06cc032864d0a0638ba1d6c3ad037510fe449843f086a2e8a192c32f064912fe4bc8a6700ee27d20d7c33b035d124e9308fb91e75085e10b8493094a12fa4d8c20d0b92413a4d7c59500263db24d5c9ab14dd26b652c807713c126ae03b89f889f725e45ba8b4916e213ec55d49a9838a43c24d3c587100d02868e380a1015d26960df8d2893470ef429c8c08934303b46ee499f8bc6383230ec66f0c390336066847d257d212618d8848814b07040b386e30dca1b5c7f680a502450096016802507391d3e3a7865e933b09ec622440d9e62103404147a985821ea2380c5290e010bf613082fc9207185c706428987020a22480c5f304852396288901e91bf0afc2f98c0491b710c48c147d799d6348432b8d1e8c4703f473445078396061220ed33b0fae188a1f1c41d0a0e0fec1f18fb6807b00f43fc48d1804e0e1a011ccb719ba34ac0118cfc86ef32241bb811917812316360856f0d224252134c5631156355491a82690d1522f63a585ff1bc122862228e448ecf1624105474f8cd231f2144c2890e9e001c0048bb88b9b0934919428f83660a3a1dbc4970b9909a634283b68207040c134447388e6) (q (ReplayFast.packedGroup 6 0x2a1c3a7cc4b0ada29ca3a4d0530df64af489e80a88e7f066c8cb47398a5642e410445ef8bde067c407458d893e163403b81648e37132c19b43498fa20d22384c4fd1b4d131e2638f1e886310c47c8907311b508e611c8f4c8dfb443424b8ae70cde376a378d2f706791bbe8c38c131dc91bb678d86571f61005e00b8cfb07c1122e53b892514c628b42c88a78800308d4000444b855e122a21ac42f08950b5621a82d48217042c79743798cfe0de2147c1a9051d1b6e12a82571c190f7616683dc833b12340ce46d598ca06ea1bcc67906f103fe21780fe8da70dac61144ed838613b2368cdf917f119ce339897e8d7329044a446b18c3a01e403f891c8d5b323453c46a385661b22346c84b179e066c41287948ceb1a4c639418d8562070c24f856f07c619c49b6415ba4ba056a031c29100c500560c680148c4f15b44da411d823a189c08d8ee48c4f046408e4221a56e495411045c38d1e173c44f45af894238722c5c4a51c3d139634f81cf210a13921f9c3f31dc913ae5728f050b5d0e5625b8394883b001c006887d10090c5681d87370839078631286270aa5005600a83f6824f0c542288318808b2bdc13a8b2a80831a4c0e3844509a201042a881270106170c497853900890106349822f04ea01043698c730f323fb44d48097144d0106020808304f619d4022c9310d3a0b2449082a3124d010634987230f2a3e1c3c9903b04f619d413a81c7088a0abc06d848b18ae127c2c586e10cce03540228041033604bc49887fb0ffa246c49589210d3a1804357902b0dfe1c242c2820b041207842758dbc8ceb1a4c222804718e62fc42c587930f3201ac04187371fda26a40cd819f012e08b40678233047a22d48cb8a28824f11140938c7288df1bec23744c98d1e1f3c33043efa21a303a1aac35507dd000638e8ff304c213240008c848ce72e144fd87af170d19b62c480971fd24394104465d80361a8435d8c7a8a9f153c1ba46598d92117a03cc07900f6020a310c0ed1ba2187e1f88e6c8c3b0fdc7da80828c2b1bec0768dd08973178c8868e0c868b17d496a419195920d1425c4153a0a62682053c1910332066c02380a702a6048a2f2c7c31351170e48d892d0c4224ba2ddcb87008e266a08eccd1023a33622c9ce071dce0464688458186021e320bcc1790ee1145e40a887b1509144e647826e898f3c74262c6551e31130e7058eeb02323452260cff30e3a47948b144ad8cee2b92254c71b05d111ce3b791f682d7072c0b5446f81da3832235c5d71c19112e07e8e82883b04c40f2885e85ab03f40e2804705a90ce6553833887ef0fdc22589ff083a273448781c514061a5491889fc883b020c4878a0307ee112c4ff85f10d2a107436482b3137e278c2c4809703ca082438d82c10c760ba220ec44b13fe0fdc21b841d1401112e487844b13e20fdc5018591137d112e50183f725fe2804487844708950fde1fb890f1d120fdc501844b883a020a04fc3b3013e20a21fbca01140a0fdc501441da57a26fa209c69108261f443a7861f0fca19cc5ff44138d221eec3f1931887ef1b2404189bf121e0a7c04b85890d821f043dc86cb0f9226a44f88453271a18b4240933087eb15bc04143f181ba037c4e5432b8b76094c9a2432987e20cac1948d2687e33d8c1978cfc839b073448f420fa5e22cb457d8b49041e3ac21f6c931123e073449640e388e62d2c45780b50826038a126c5bb049a17920bac1751dcd0fa67f792d4803b00743d443db803a1a321e0c01d11bd0e1e00e841c833b00740ce4383803a1ce21bdc01d20710dd600e910886e3007499d436f803a1ae21a5c01d0b850d2600e87a686730074376431f803a1bc20d3c01d034d0c1e00e86b08603007437742fb803a19d2174c01d0fdd0b8e00e87ea851300743d242439be61efc40f421d803e117a0e6c5f304f2071c57389268347068c4fb84a516e5068e24b8db4803b00745e59225185204645f941978b724d7a0bec25b0bc5056690f83b123cd030620b868a811f12b40a181cd030d015612b92f6803b030463b8be102b2007402a8c5f011e30fc1fe8338811f03045f0873f02b101561f283e9187e023c5f9401d82b203045f0801d0e7e30fa00ec15901822f8402a8c7118ee2f2c00e8513032e05f41748743200a090c4688c5282fb009c1b7817c832f060c0d1417d870e314a0accc6700aa31c432a8c7681e305f477a40c180aa31dc63880c10caa319a060cc7700aa31c40cb8c5f01e2318c26380c102b230fc144902d0812314c18d8c4d23de31ac983875c82b3065c62f80f118c6144c03584c3098a130416d837d20420ff41b887430e9211ac9a486a30e3a1ed45d08b971752307c208812904761b448d18c4d02b22dc2060cc7700aa31c40cb8c5f17e603040d1c657186903c60788c3f06fa0fc41718c6a81e3065c62f84c7098a13041448c5323de1d843c2902d0636195c61a80c117e60fd418f844a818303040784197832e30fc0d18c530caa319c1c084ca8347065c61f84c723de1d843ae86ad0ea20f041ed8c63205a31ac18d833305f631320cbc0210439056613c8449032e068c33684c502b231748c482ff0db508761be879c82b3131c262830080ab31dc183821d00aa056461f42ef88de13c20accbe10636145c37e815918a5015610e831b060e01541998be118d6) (ReplayFast.packedGroup 6 0x2f241a9830500160bac8d98392822718ec0f281c5090e04ec6e18e7302260e0a101c467131602a403d81c521fe119c4c5807b0152025c0e28507175e0a0434f8c4b0d8a1c2c10181e505922d62283c69309364592270c0ed20a6374226fc30306a6436a26acd7901050fc61f892f11c1913261818760839b073449844ad855e1932251c1bf038e34ca237c0ed0e4e3742234c1a50151119e5c684670e9e15fc7754467971a29cc4c08469171e119c599827516064b6c1fb90df0151119e2338b690c024d8c05481bd08564af45c5446984f209ec5998b03050e1382233c9810152025c5c689a90d961f043ef8a72885f26a404b80a8877309ec772437d87de11ba190c32119aa336a190c321065a3a9a1b1c52104a2489a1b0c4a500ee43aa1aec1c11c5240cc2c64341893e1a3219ac5d7247d0bde05682dd9fda0c7a16cc4ab09bd0b56098863b06f5096634e92f2843707f46a74209919a232a0b0c55722a504a610b859281ab119c8f5825c80f302fc8b84051925e04a454680fd01aa2a1c06e81bf085e08240b0807900a229dc25186c90566297c46b86e30dae048c023933714dd01e606a8a8701ba054402880ed125e023403c8d3482c32a5c0288a7701aa2a1c25180dd02522a3421781bf02a224bc03c84d50f2a1e647c38fed206e0582104c05114ee035454384a301ba06fc0948a8d01fa2a6c1048a97199a236c84192310f2a09e45248f8714aa0a1c46b8a5e84132a1c54d80d501ba05441048a4901da174c4cf4209950e014453b80d5094606fc0a886c9125e0a7c15980790b86297a06ac08301aa2a6c96d8a4903961a740948a8d01fa2a1c73185d701be082413a82c70592295414f8a5f0c0218ec51c892f17ca025c0e28a97037a063c53742098106035454d92db14922a1c0288a7702522a3407e820914de0b740e2892e8413082404180d515364b6c5248a8701be04a45469245152e398c2298ee4841301441048a7681cf0adc6fa40d58106014453b80d501ce08262508a8681ab035454b869f04f6086a073c08301aa2a5c0948a8d086e17c4364829f05720ad45248a5f0ba218ec26440d58d2e071c0948a8d086e014453b80fd2482126c3cb87d1133a292415c80d514aa09e41ae8cf3136210c206ac05114ee49040948a8d086e1a5c3cb87d1133a29243be8d6705ee1e4c3c3849b038e03f414392d714be19ec15e80d5152611a486a813b14fa0cfc16c830681ab04a454684370d2e014453b92410f2e1f444ce8a4925ae19dc3be918f07722b9454380e7125d01460948a8d04b22a5c0e3843300a217c434b8a87076e173c24292310f2e2954524877d050e463c21a8a5f07722a4c45b808325ae12bc256405195360b540418129151a096454b8433038e0dac3498e29093e1e4c3ca87371f0e1f2406a813112f20aa431d8bd5116e0d8c0b290f90ae21fcc2d585d900a2408a06ac129151a10cc71487970efa1a4c52f80d514920acc1438a55125e0afc43583b902522a3421980fd1472025c91c8a931ee6482206aca5f02522a342198e290f2a3e1c3c9903b0f2e1b5c24f869d038e03f4437886d01b6112c157855122ba048c0b38a9301aa09d40cd812f0036191c52a88a30b0a3f944978a390412172439c854b04ed0b5634e82d50592297a16ad2db1492096454b83350c760b5413a8a5505be2a1c2e48be4866b0a7c99542d582522a3407e840b150d096612c8a6f05aa4cdc54d42d582522a3434f8633219612042558a8701062a4c06e83bb0b9e486a12cc82101060b545498259150d0b560948a8d0e4a24bc16a8a7c84b304a4546863901fe011c49741a1894e206a094c129152e068454d81c704b22a1c2428ae714aa17ac63f425983422a6c13c8258834304a46128a9714de068402092db1491096694f8a548253096419a81a104b211343c88a930d3e432c53b812914fa0d045438a9b0882173c1be8a550c164b5c1b085e31f1d0df622082791dc909660d0869f09ce113c4978a871536173c537804725ae29242f1827b19c5086e96b8a4883430684524929f06f906860d080830d920a7c1598a5f0262096452a821b0e761b9c2b88a8684b3020c0d086c90566297c098863b053e06fc2838a9b11362a1c2e4825901ba15c4906892f222a374436f82610cd640ec2958a388a0f020c8088a8683432a5c0d08a868437086c81241a18106127c0df83b7087a03743cb87950dae1ddc7c388d714be141c5249283008206842c78a9b14de29541dc84512035141e04180dd037e0a1c52a80fb0dd6048c54d869d125e011c3df8a6e89a709e44d2437d94aa09d430a421b841a086c5ea8a5e86bb450c39988da81cf1a4c0e484d1090229dc25e84b3240213643cb87990eee3fb421e86b9153612142e78a550aba292415c828725ae297c33c86770c763d4c073850700d61ac426940e7887a072406780e70eea49ec1be83b9223e11fc3f0835d14f915762e7843d0d260724117827b01be178c37e840b0eea38341be80f50aba35c235cd2db14920a8c52f82b526551ac604b8a3880f301e403b8a768c3b187435886b881772c5c52280bb129916be2d783368ec30ebc342867b0eb91d7e62d89528b5f146c133921f075d13be2d784ee8ebb14742a9475198961d423a9c7530c2e349c3adc1191c491d4e70681191a551ab698e86ac8ea3))) (q (q (ReplayFast.packedGroup 6 0x9fc8f98ff523e907a61068261046a238c4a98721008e250a0dec04d205e07a2078c0011d9a03c40de4001847e3d2428e8ecd1e0208f47a383051e96332c1988de722e63a7c720800104c209f639a827c866333d408c8ecc860b3b3491281bc847f3b3478081bd244a195c7a5423d847e08f47a592251bcd0b7625b83e085b3229497142ab892e175c85483b682b323b428c81588543037c2354295a36e177c2da8424845b329c464421381ba037c4ea41f781de1d7a0f5c05d261506460c88dd0837b33d408c8de6817702a40a481bd03d628440fb80bb001507ae0fb800b014e05240de84a303d6084c054869d0d320b0404b87af04862a0442e885b25aa2fd40988a5b056617d2109c00b029206f425181f703d61a7461280a904261ebc1214213812e4b543cc8fed257a26a453341eb8d32020c0f58c25042627d20f5c0831cb6057e95e80a8814f07dc0a481bd01da029c0af81eb13a2396c3a48dd104ea08b44ed41eb829206f425181f7014e057c07681eb01b62c44219874883d7002c0548dd10d32183c1608589012e0a5438c87c10a564134116859f1062188c2a5850d0a520a842198bf5257a063c097813103d614fc353870485432cdc13a8b10852b025c3cd86cb25aa0484056422d8e420d8c16f415f8016284405480bb8b12025c8a08a84814f06f40768149014e284458a80db1ba209d494f8b38814f07dc0a481bd0946002c11680a9014e06f407681f702921a740058c250176036c0af8ddc817702ec2228afa82bf0aac150885b10ba296c1218344814f07dc0058149037a128c14f80a702be0a5452286fb20ee010461284be852b002c0a481bd03ee0a7c25180a70f5e057e04190bf0ade12046fb815f042d029e00580ed014e08b6041822d184a27d2116c699042731cc88780a8814f002c2ff8213196a10ac22892d50f2e1e6436b8fed014e04c4054809707b5029e14f8af11692036c02380a70662296a109c22d00161a6414a8213149e01dc5f88c2516590a5652290e7015108b65788b270427036c13a8dd083ef249c0de8913029226240c6800a837b06f40a481f70426002c99582b5045908e619f8090845b1a6418d81c50d3a183c61280a90582162404b822d1d024af491092d50a1a296c54087930f3218ec81d82891fda14ac2fc8701015908b6219824317be2d52109c14900162a1434e82c9042602a20fbc1490d3a002c0fb82c901522a14109cbdf16ad07de0058691038a1a7416480a9145e025c0238e4c8293052434e90cb03ee002c2338213266e299c05480970bca210a109c467038a01ec39480a883ef05240dec69d037a0b244b541bd924e06640054149801606f436482b30292249c4b58633090211a20a4c21303ee06fc0de86c90566002c0a48077045a4cdc5a4422d801606f436482b303ee06fc0a4856f0d224ccc3f441498d3a296c53381490459084e00581f7037a1b2415981bf0426296c15e813109ce113c54080fd0152025c16e89a8845b119c206862684271a44108c0770ade080e88080a883ef06f436482b30016020c0cc89e4837b07dc0de933713e906f600581bd0e4e011c0e280a922aa1bea0fbc00b037a1c9c0e280db040506f60768dd1001607dc48989d104ea276c30080a9010606f404b89f50bca1f7a0fbc00b037e07dc101894c8293052422982d8840702a45229169103a01dc2338b13074a1c9458541f78d9203b46e8800b04ea02a415d81f712b6249c2b782030afe02342068d3c8407002c3ef87c10dce1c8494f844b07a248b44c341f7801602a42c48097040607dc5274203801645a423380970b1206fc30081bd03ee299c02380ad0d861b1481d8f87209a112c0f18a83253e2e720fbd141001506665ef80a882bf430c862833f0122281a0a4c453117e4e32005c00b03ee080a005c0510016284c58b82ab040605244c580770382414c27082751676180405481bd012e2dd402385e90d8e1b1436b8f8702ce057c24081990cfa10ac0914203975e002c509898b068201420a4c00b1426262c028814906822eba0a4c14903ef002c50980510562262c03b81c10d920acc5ac80a9026218ec87d809707061cec37386cb02be04442f44149801626cc2f180ed20a6383207ac4571dc9002e11680f517664b6c58b869d0d26002c5ba898b0e46011c08a87930f32044c11987371fda08f416489a90e7e2d6207ac69300162dd44c5844323221e647f6842e801708b40058b9909a2262c0e2815101520144101836b01ea05245d98697185a1f1c3c98799008640ec7f6910b252e447c0f181f70d7e2d6410982951755052602880a90d3a0b2443b929d16b103d66248c250ab5002e10884d100162c5c96d82b918920524028400b80a2134400582b502924cac624400b8152014415684d101ea002a116cbaf104208420a4d32b0d26262c0e484d10152025c1608bb30292120425784d717561e4c3ca86390f9218fc58b80f50a760c1c09d8b59050e3f5c59d820d0e5a1ada0a4cbb302922c5c2f1827b003e21fa0a4c1cb027a4b3429d867b0291002e5ac863b0396262c0e48383025604ec5d584af09be0d4c11c800b030d08461018a8681eb03d407d80fd16762e948128ae9060640a43b484af09bd044e0e48723042208b2005c203001612040c1835926562eca005c22f235a2d644c581131756) (ReplayFast.packedGroup 6 0x37421f8c3f11dd10b4e11b842b0ace0c7c4a38aff0a662be2093c8b125ee08dc19b8a4b000a100c3ae92b7024e176211bc6f1116218b47cb851d116217b497b8a4b242e001c004823722da17d4812826f1aa609b430286090aae06c420f87111cd619141698d7d09f517d645884e725ee18b45ec8817063e139c458862d0ace3b943678e45117517b652580090bda3f8c9b185e28bdb292c0048005242e4bdc8d985e7256e390c94f833d062e08ac73582d3116a12fc69745e9910a2a122f3ce430ed917961b5857e8bb30b1400f426ba4aa4adc0d8826b18da0b142a945d38d3a154a2e1c539214116f655e8a2b12721ebc4de45b78afe0e1462a45b5a4f24b522d2c00b13a22c543d7894c8b470f44803825c86bf2f347458cb0861f0ecc1af830f1bd623c22c7c487217d16364938a850a6629ea2aec27b08dd156e3f6819b272d15462bd921f1a0913ee27d8a668a9333b453845318b6e231a293c5b70bcd147e61687970fa21cbc223869704f203ec35b890113623072248c68f0921145611780ed0bc60a844c6443781da1c9c25c43498d1e17c421b8349133914461bd80008a0f39641fe8db089fb3ac41fe8dc689bf3824263c9031ba10c0616080970601131664d8c26894336348e487d88937291c3818a248923173c3ea43f3834a2d921c9c2b51fae0b2207ac39301e905f60be8466822712c431040c587e62e246e980c5022511ce250849b092111ae9348f40889f13f428183171c5d112e2b7831e806f098401b8c8486430c847518e9d064e334a1dfcc9f03fa349a0cfc093033e477219ac3bf16fe12345b94325892e02a218fc44b064a0c7c96d89f8863f0c94028831f001603740df86c905662d342c581e5157d0c960058b0101be0c7c192833500f2374219ac44b063e1a6c19282c9169a18ec0288b01055a09d45988bc512fa2afc22781c516f603f41c1813b17a62e02192c05113f206fc4be8abf13560c9218fcb8300160cd44fc83b70f2a3e1c4be831f14dd0cd6225800b0d3a4b6c1648b0114de0cd45a6444b88e611ac225447388e611ac4fc8b8700162e0c06e827b04f22c045988287169a04c483c82a500a111ce235844b170e002c5c1843b24e111ae5c3800b0b9e11ac13d827916022cc415c82870d9229bc5a6923f170511ae73f8ee508be1b2473f8ee508be002c15c8b010bc601e4150444b970e002c4fc8a6f056206fc34785cf01ba17b42be8b8104ca2daa21fc4a521d510be1628c46881b04143fc424d849a0d1c7f14403882e14c21f8ccdf19f2220c2e043dba5ee095c688865b19d10f6612b82550496338468b8caf1106335a1dfc49707b10e8e1a587928743371469d81fb1c490e4e21f8445112506465c491d503210dee9b783e507fa380a182c305098d0d6647e90c9184d0c8e1918f6886a308bc1f7402d86b2325c6b481191a6a00b416d8d9b1ad2365c80a8d490056238c1a88d5c86b3325c6b48119244a34d2016c02d1a6a325c08c8d68869f178c1f84325a1fe1b147c3800b063f0ac41b0409b8582026c94b8717063d028643e80a086470c9468083231a250cc60eb87e086572544656805085df03dc07c86ae841f178c10742e38e42100a167c32d00010aae2e083fd19f10a4628a85111f5d094e7ae8664842710f415541e981da37441098aea832f2df422e8ee482fb03741fb415d8bd60d2a02fc05f0521044e17783d28207094c2f14079820618ca024c047022500ce912862c805b0cc411e8001005a00cc02481971e39012678d831b0a363af4912917302b900ce000833100660ccc016823d0092114422980790a363ffc91288c71c86401c6d292f722e608bc99582171ed63b9c7558f990e3e394a03cc02d009208f403c932b01d901e612d8304809300b4024817d0609012611e8049066100ce016823d066201e40198197a44a0c142628f1e80f348943168049a44a007a019cf1d244a0c12016c001247a00cc0168fa51a2a0484775402d800208f41988033244a00b402480790cae0484776407982423af2016d23d03d200b428f82f5065601e42868cd71a12152468482cf03aa0c6c9af825b0b4a178c30791c30a5232fa03cd23d1f5e1bb4689923d1f5e00b428f8ff7197a0cac17a836b1e36365c7568f8503fa0754167804f04b6065c7cd80b90cba00c472a40499e2e195c7d34033a44a000411e833106b201e432b8333085648f4240831b005a033c0f48c751f623dc4286839321124cfc17a836b1b363e2477680330c26218c2fc87011cb100ce2a4804f08e60e8c1d0801b03fa194c327865705120b8c3b98789080a00cc42d85490a4e0b34286834f0f4100ce00d80330d6a1aec02491bb038a045c0aa837a869f00cc16690050d420efc79e834e8727148c000407986b20ccc18d8f1b1e160b3429383930a4600b417a8f130a920f6c03c8e9687b73c7c78d850d03aa16ac2d191c28727149c166850d005a147c19582f51d2e3c4c0ea854904b6147c2f185e70c1e16948e14359a47a0c6c7d7923d0a4648948b98eeb1f66395c4718eae80f3093c03c4331a05a0002182c4750e9908fe689861719c108f65e3800083e747ac7828a4283d334546f18ce881e33f9497985bc800303c46bd80011d9a0cc46f392252426095490a8f4719ea3d2c66584f91e9239040f48e9f0ca207cc92e825f1cf6)) (q (ReplayFast.packedGroup 6 0xf6034850b00a2159c01e8a6714da29c42e78252807b005c0ac80690a1610ac2b3803d150a23cc54c85cf1f6100f60288e81214214e451d40178026005c08381b100d200f42bf92b70a3a49542bd855703ae03ac68d8391016a04a200bc01700d215fc05380d523d60bb419e40d5802e029c009935923ce485400f40a7802e004c06a935923ce029c1858e4900d200f47c0857b0aae04f40eb800b028e0b7209ec0171f0215ec2ab801326b2479c053830b1c9201a401e81d7028e12dc1f0832a81ab029c00b801308363e042a980d5184a176206ace430a32174c2ef40a78676005e009801725a2109c33c86851b4201a419140178026029c00b85190529005e009929f014e01a401e857f11aa14740eb902d0af603542128679002e484c18e813d072208fa09ec00b00d24c2419540178af6155c9578069058e005c0d4831d0b6e11f41a640178af6155c95792b700d20b1c0d481f308fa005a06ac069007a004c20d8553058a0352053c0130bfe1a743174069807a01a415b81410a3a3272034c03d057214ec33b867925b6072c72180130afe473403483890722021c0428359027a160c1e9821d084901a6721803d25b6473415c853b0cf2072c009821d00d204f47f08421190501a601e82b91c864b6c8e6821d003e14ec33d867921ee004c2bf8385095e39c428e81d70af6346c18792cb084900f60098127009e0c0c2d74013807a147490f92af002608dc1d884b4802700f40278e430afe049c2d782370666485c009836b149600241ea806905e6029a066cdb905ca3102034c14b007b15fc28e921f0af64adc2ab803d00d20ae496d80cd071e0e2c95a93a1003d033603482b925b6147490f92b70af6155c01e8197256a056400f406980d2033412d8492819b01a446a851d243e4adc2bd8557007a075c72192af0afe18b406681ad071e4ad46c9801f058a3c220d6c069032f147490f92b70af6155c01e833d2569033628e921f256e15ec2ab803d00d218b40eb930d003e4ad2044c2b3058a0b0c32440698a3a487c95b857b0aae00f40eb80130afe4ad4384833301120e5201ec19704a2147412b822104b615ec2ab8e43255e2354009815923d20f3434e92db01760b1c25b81a9035606b4066803d00d246e40d787b108e20f3a0cbc57f06d60f6415c92db0396075c0f083351a6e007c5be819707163d0c7288d0f0d123e8a19ac3d905724b6c2bf81e1002646e41c8833b0f622df419a8fa087b30f6418d8013066e00bc10b8e531f5a3b9c7d488e30b26418c75543d988ae0c8e7ca83230c5a19cc5384017802e0d321afc3e927310d36005832b8c5a085c6628a15131a2a243d78bb0862704646ee423f902e2ddc25f835e83c3007c22a414b88b208da058c05113da01dc4b840138026390c8a985550aae369204fca5d0d2238aa009c57f095e0e2c1b58e43256e052c00480b10026003c0f083d1200e11b446a851d14962f8c90f8849081a08fc2d1829f058a1a2c04f860d017608bc00085071c2a13f41ec827d84c2130413e423f9c8615fc1c5836b26c2056419e84711611052e0a5857f1c861c4495b83850a3a35f20a5c23f0afe0e2c0d881b3029608dc95b851d007a154437a423f847e15fc721871107160dac22c815901760bce6208dd3254636e4172c689000108fe2bf84af005603aa0f0c57f256e0e1400780090a3a051a0b0c0770059027e24085670c1e1a3c6c8809f08b2071c77284d70f2a1f246d98277233e19c42e786170016488c4b5409f8afe12bc1c884811b22183c22c868f0946027c4f5896f16ae173c8f38a5d00ee368a04fc567057a467c31d87dd013e285c50f85f1051216244e2409f8ace1fa471585e8809f08dc0f092b7024e013c11f8161013d08fe11b804f024e1474525857b000a1a7412c844f035a10bc163404f809e0b9417985c1009e0b94179831312a6485c26f8ee9023208fa179c57f024e146c1c7838b05e605fc2a842e5809e0b94189c31325ee1702189d21725ee3ba41208cf885cb013c2bf836b046e4adc093839f12a60b943648633039e0e2c1c8838500021ec40168c3d065614b429c8e871f623e1488290050e86408490b84de85cb08dc215856705ca014470d85c3148d0b961728b1f12a20d044eb42e58d1e08dc21585670a7216743e0879b05ca4644709890685cb344c023894e809f15fc0938567063e013c51f82e513960c4c0c6872515fd0b960278947147e0c7c2bf82370856208457f92bd153d013e027857f1042117c11b404f809e18cc17281a31f590b968af85d10ce5013e18f86910afe0dac093839f07160e441c28001005a152497880218042159c7768c751f623e2429b8613009e0b943a19005069a15342a743138b8e254a04fcfe5013d0b4e0e18d9c83c314640f085e284d7020464a422b9712401c2114127824e08ac1358a4b000a147497b8237243e4adc95785e7192a4a7c451833708b509ae093851d149608ac00292f7046e487c957875d0bce100c94f88a3066e1172115ca4b0012147433c8e430bce08ac135827284773b643104127824e40b490b823b046e0fc4525800506261ec40ac82d287e3178c90b800105a617941f842d3a36600b411d81271496001c169808f0afe12c46c742d38c4234c4266423b916215fc1b5812725ee485c00083f105a634c47768e910476) (ReplayFast.packedGroup 6 0xbec69f85eb0c5d02460a481430586004c2578187035a0cfc2b78090835b11e42a0839a82ef05640a481c90749056615a8149053e2bd45878159092e002a0acc693013218ec0e484d9272e423c3c981fb2076442c55240cb8292072414f815901962bd45878b1d0c7604ec04c8693232a121c5f48793272e07ec8b540cb8292032c2c78b0c8197161c0bb81490d3207243cd80cb09b105de3e086c082b30a7c15a89d719ca274a0a4caa30292291c58f894f0b12025c3ef8bdf22821edc57989d5207614ec0a0904d0cee27620a4ca47163e15bc348894f02922bcc15a89d5057a07048808aa28293291c0a48b1e80a714ac018804d0036014a0a5d0cf0f8105265ef8aa28227070416a40ef86c61c82034c94517be2472032c4e7008a12c4032845b008a0d3c28884110f61019625581ad00ca08bc02284e708b61ec467c8ee919be170420880b320f636bc30b827d2545019602284b106d61b2400780650002385429a86890a0d019603484d500ca112c7b140698db638942e7881280cb13541fe844b1fa1011600784e7008a189430085fb0c661b247a7814908a640b40ef842b090201941b584ab09620f349518c41059e01a430f8dd480d3374c9518c410566092c170844b14fe1a246dc406589ce011431285fb0c661b247a7814908a640b40ef8c1700ca03bc459806925b625d40be8d3c81df139c02286250c661b247a7814908a640b40e7869f03be1ec467c8ee9055617040bb8119254101a61508af680cb128407740458c661b242738f4f0292114c81681cf0d3e077c3ae81590d1618ac12b8521245e0d8c971924f265e4d04034855f0b720014004839f10920c5c0878113116637640228d8d00ca0eb2089c4ab0962044c0a5861f0896372c6fd82fd1b6d0566364869f0d0218ac0a7c25705b1052e0418a691456248c53580fd0582025c0e281330b022f5a0a3c2bf0bf24842093c19106da119a077cbdb07ce000206acaa304ea2aaa049c0ef12a500be13a89628043288c03b899a802f374470684c70c323862007c0130d92004c2b3829f002e0b1431984810dba00bc2bf802d070a2084255800f009e0acc0108089082e1d72010c7b1063e0354348919f0fca1ef42cf85850b0e0ebc4bb89f304422992007c013002e0b0c95b86330afe12ac0108127001e00bc19b400f992a09ac006800f029d008672180130afe18cc2558147079a005c0a5831b02b220841c2836b005e000436e802d073e024c11780ed06fa0dec3b5800b0d2a17440104093802618cc2bf8385002e16bc1ab8e430956051c1e6814b02b200bc0008821256e0b1428e92150eba15ec2a8837b0c1a1c24049800b015210342c48a4513a245044a64029899600a48dc803b0986015401d838d07b6085432d8ddd02323af210ace0702323b9a014c03b0052383468b81191dd900a6265838d005246e401d92f70a4608bc16e930d205a102418d82ef05e608541728fae842b16ac287830507f6137c6e882151b610c1677388e31ca50bce75583fb1b8d0bbe26182e505e60bbc6e342f3978616ac3d686550c2e3b9a177ce910232335a172c6551f510b76265838d23720c12085c10b08b10b6e2b78916857b3f0c4a742b78882002a14ad0530971099e57684e0847f014453a8a2d124a214c0f9423d8fa609b20facb0503e908de27790c902e908b6286853c82373b9408d8ce0844320745b6406180c200e210ec0dd124d084e1178fe281831a3c2f884350182137497087790b2e1f32101c82308cd045606e811483e7162404b82c10392358c2da92bd1d0248841af87930f3e00fc021903b209a14ac2a5804d03e6014e02981bd107907ce1b8830723e60bbc37f41bd812e04c4096873882cb0e34016406d893e421c3ca87c91f0e1e4c39b879f0d260af49bf8bd50262059431d873d00da19842d5857906020c1c04a81bc83c3023401641af920e275c95e89b6835b49d428840158fb200520d1c1170fe1067621e8cba832f1a5c218418f845a331a0bcc0df042505d623986f882bf05e4046403d89ee00f20a5d3370025051e97f8012827b004c82d4129a57a0d1208ac1c5031d041e0098bb481cb004c1b240e3854a0c5206ac9ad12cd0306347819c816b011c08a4069953a33c201ec50306a9007e2b085da802f139c009c03d002e004c034815908a2007c28e8337243e4abc16280c080d300f400b801302b2114400f8069080e15fc1c5833301aa085c7d48d111dce02d47d640d58a364abc90f838b04ce4adc23b83c9058a038a01ed02d002e00f40ac842b00d2004c06a87b10822039400581071422057c4894107802e00f40ac80d500261ec420880e50016041c0c6898881cb00042e08d1907ca0392083c001002e004c06a87b1082200f40ac80690ace01dc0e0802d1dea0dec00586910405035603481a3063e00f400b842b0afe159c06a8391005a041c92985890b79041e4fb807712f503560008069034615fc1b58ee71f5234443448e52807b15fc0098407002e00f403480830a160564228801f01aa014421585670002041c1c284c90b1a04a490a837a825315fc0098407002e00f403480830a160564228801f01aa2932083cee7242a122206ac2db071e0e2c1998d111f523eb411e8175016b30647b5403d802e004c01e815904b100f60348083007a029e0e181c11259)))) (q (q (ReplayFast.packedGroup 6 0xdac3c581e082a7092c01841498896003c68a8faf1cae3bac0a491f304be0984757865119cd05260078d151cae3fcc3d587411f6648946734145801e34540008faf1cae1a2477541438d123f12093c00f1cc23f2c77b8f5f0d12348a06cc62d26ca053a06bc00b076a2632068c2df04a21772043c0871e1d0166045808d00b23aca02ec25d0061014e02e8052804703140c1802900764b3c01180d1171202ea068c05b004e076c27c80c5259e008c16f8227006200ec69840cd91522c62030c7a3066e0eac030409d8b124372040c03114ae1b3c5a38965257a07da011c0c5030646cc01392cf058a016c0e581db09f2031c0668023046203148d98027259e016c01d80290396060c0ed84f9058a031c066808108220274018827504f62cf414984b8813b00a401d805b17123b6419b820e810303148d98027259e016c01d80290396060c0ed84f9058a031c0668023010a160c64d84f702e20f7c04e8081085219fc23d83688047060c0a88029007623ec045815f00ba105420c88b90ea2119c477837300460db2066c1cb02a200a401d9025047a09bc8ab808500ae017433f86852192227445c845b024e1d44233831b06e6008e08c8022818f08940ad90cb1d9503160e580310076016c29d86790cee009c0ed922f09f23d444438dfd018e015c3ff405b80b60ad461380c5004e0512062c05b056a0acc0618c0d0eca031434e82df118e3f940da829c818b4b3c02d40c380b60acc06182b5181a18c2048c09108b1030e02d82b3004e076c27c82b52616015c46c82c3236607ac06b802901a202341b58031013213c432180c30c66120406c80c5019a4a8a06cc29f00d6002c348856f040a1c343f283a722b617445d640c38062116425b8217253e099c061856f1c41035e06b805b05661bc206bc05b05660ad406b84e70b424bdc04c804f11a6205c22540d780b60acc15a82c301a200c4014845b004e4c2c0ed8057114e4a7c27a84f9187a030c698823a81a3016c15985e280b70344995814103961b2416483930cee0a6c0dc805b0a062ff401d80270bc2221c0b5821f071a21c400c8081066e1ec422f8f95091d034677a8c0d0eca009c73e88d91e6a0a6c881867f0cee1a0432088c7058e06ac1398229111a124c3648559188d032e14380308133178c1be409186a60c0c89583af078e377c3a240738d22129c158806983421f043f390bc80a7009c0454039a036182c08687b308be05bc9408038806300c402289530d3e003c029882117a601cc048861b1626002c0348c6f0c721a5497f8b110be20dd42c480a8812300c402285cf12a501ce0188821008a178c0c48fb280a7014c0078031008a178c4a9837d0b9e00c402280cb0bc601b62b78fb280a700c4022895300a6002c4e88695038208445224069806201144a9805315f6002c2c880a880a700c4022895300e601b44a889330b122474034856f0d820ad43dc8053120d01ce14f806d8d9200c2029c7c90b522532026c04d01a2199a026d0870f2a3e1c0e4806d01b2235a018c03101222912018c091144a052424b814901321a6401889530876341c3cc87bd2342054c1b5818880630134048891d013216240a481c9210e1c0c41787930f32488c85187bd0a1a02642c4903b0a5600c4826854b03a61cdc00d80910d3a052434c80831082210c35f80530a760d2c14f81e6809b05640a484990132055c4178143038641142c487990f7a20c424e8793207614ac29484f301ae0544048843d147a126441781c3208a1e647f6939b00e61ef434c91a10f2640ec826854b009a074c2c487970eee054437d817682af024448e40d78122247413f81490932050c0ac80990b12070c82287990f7a3fb43c9903b0f2e1ddc34c8091093a413404b939b105e14ac8d0883103a647d4026854b003614a4286870509e61a9c29f843902ae05dc06b88410e7105de24c866708020b440de41578386055c32b8b7882b3024451241438286052421d836b02a7024441f8841123a052404c81f31449050e0a8814909320264048891d0c3a126a04cc051012302644a88149154a050c4a98091160e01ec0e49123185902460a189530292111c04c8951154a025c0e48341185a06bc3cc81cb1fda02ac03580910026202c20e92f7118607c20a1c09901221a7429d89d70562054a04cc56f029202640ac81c7028505660a4843d1299050e740893281330264048932b00260524048856f1e3a1a640e485e308ea3ecc843910f21f902660a480990286125c2d241438d320724843910f136d02663d7814881230524048818d012202640a440cb81da0a5204cc34112a1024606589510292275c14f82b515ea18ec4288b070d26026404882c5154a050c58e848710ae435a0a1c951179219fc00584971022254c830842b05ae18aa065c09901220a7c0a4856f17d2032c85f84810286274c15d90c50785050e15a8149053e032c8a7819915e1032e04c8149053e15bc48382b5128a18ec60d894c813305240e48951120e0ad4034893281230a7c0a4809112a2252c4838587056a251431d88c5092e2532048c1490392032c04889d7139e161c04c848107c502660a489d7057615bc11c90c28123052414f81590122453c58540918292056434c82b503920b140098587013212ec0bb806b0122062457786c1251231bc31d87bd0856) (q (ReplayFast.packedGroup 6 0x134c4aa802b80ee156a013c44d08a2000401582b1004d00ae5d8800b0d2a262444281bf01524a7c1608589012e2ce413c80fb0be607a401582b305aa2d5a015c2b10152358402d91ad22222d5a013c44d000203740138dd103d2095401d800f1d8e358403b8010804f4a7c06e844d08a232e400dd29f089a1144000842b004e006c77a8ddc804f009c5df899901260acc43c816e804f2abc2e786da80370004674801b20c60c4a00dcce900020c4c007802b0aee03ac05e935d10150006013805725b61b2422f805725ae19dc01386c900024b6c11781cb001e0c6c02c806100c6062c0c281bb08b2489412784071ec2106420a83930096019c8ff81ef0a8a02bc01b8ce10102006c0fe8e331df63a4c7798edb03a20282040c00f1a8635b46ac8d6f1aca35c40e88529204e16ac28682cd0de500de18d800f006e05ac04086171dba34540fe8165193100de00780370116031c05c8d5f03fa3ada063c00f1ef607f46c440b9817207f40b28beb1a96047c6c140b9801e3efc38f8e648117003c0454037801e02e406382ff18321d5c35980370436399a063c00f018e238c6c581fd1efd031e0078e4f03fa351a05cc00f1d62306475481fd1ab502be6748f1b015e02e47588c191d2902e678d8ce9048a238c60c8e34815f3a3c6b08ebb1d7e075400d80a181720f72045cdab03fa3f42040c00f030d018e0e581b1028222aa030c05900ae009c36492db03ae0184085880280c3015c02c81d703b2009c364800125b6072c0c581bb08b2346c17a88e080b3015c01380010396003c0d981b711e2093c36a880a80af015c0138001039610ac995853b0d9219e402c8185005601840504059801e06c409f814104e607b40408c9280af009c006860f0cb1009e15c82b51102009c15c80310002015c006827b001a003c2e8932c80af009c15c8031000201640c0805702ee003c0318e0d046a34b46dd81fb1b95018697b926d066d015e000802705724bdc02c8181056a089412f8177253e015c18d800f208200c413d8061263a3ecc12083a11b6e1c0465b406188b212c40ad8b9480b3015c15c92f7056a0b1400081cb00b201844d7808b0d0a0ea41398dc9005623fa045c5bf018d018602c80010572072c13681b711fe00ac05740598002015c013842b05724bdc007863301024cb441b839d25d5015e18d82b925ee009c01882c50002072c007860f08c630947f2862b05be231c05d85fb00ae08ac02c816d242600ac07891c7115a13dc275806119ee04dc007904104ea0d9c0ba87010192049c3aa8d8080b305fc36888b880af00c484282a0804f0ae401882c50002003c91292f7249e14840028009004e178c612845301de4754087855f0176053c29383a923fa014c0b980610965014e007839d032208dc0648275024e15bc59a4027a38a0032000c00106360034307802325ae1a7c22f4001807600a40e5800123c216cc013805300464b5c045877100b219dc33d869f00ae052438d83b311c213fc18c400186d6016c8d6803b0052003c01182b900020514584829103f236fc6648e2d1cde3a1c5e8935682ef003c6a041699e763b92072c03b092502562248ee4811346f400640118ade265a006c011012a052434e82c3001a022434192250056231c12c87b10b8a02ba066c2b30061022600680950d3a01140fa400da05a003400880950d3a052400792cf0a42095c92780090112225c2e68fe3049a3184146936307d630f2044c00d0022095c0188149005b33e466f82331dd1007e0fd802c801b0254008869d0c5617ec12c88c70c5a0b0c0a4800d0062007c1bc8f250b8a107c1478c3b098a3ba400780631c1a305411a8d2d03f636ea031c2411a49003604a869d0c5617f412c814903b22004424809525b600441598259118e3f9434e8149001e003461381ed18c21594044835b0621007e0668ed8802340b40a48095265600443b28ba706d635fc0a24011812a1a7416381ab068e06a499580450292003c008816902ee062491285210c4a158c031800703b603947ab8b1b003d039600780e519f20e5c0be4189829202540b4869d008a311a0c3cfb303fa328a0bbc00f101505ae00783be82d3003c475926703fa0ca4655405d9ea201720afcb191db208cc1904095829205a40b5809502be26640c6891882bf02540a4816902d6057c2c4809705f21a640e4910f16de13620afc16b15c2272434c807717e102560a4816902d602540bb815f15c21a445f840b597be2d92059c05b116902560358151029205a40b5817700ea01bc0af8ae1111e2244348856f039219d42228049016a3d543c99289019e066c04a87370ce222d455c82a7050a453c059823317f5057e0a4815f02ef26644a0856f114105be95e83f282d72efc4cd8ae3012e1a4c7aa416982de05ac57180211446266c0e080970d920a7c87f86c30d8a038c7c38b670d4600c400584a502d105ae0a4816f0ade05ac0af89c902ee06fc0398077158a0e943928aca82d705240b7894102d61a8c28a803083071a8c01841779282272440e8adc82e3016c016416f82b61a7c164899b15c616ec5b381c503ca05bc31e8b9e82df1a7c1648b6715c607942dd81cf001e432c13486ad199d05ae5ef897302bf011c0e2915482b71b2415c80310d3e0b2431980790902178c150846916b5056699981a482af) (ReplayFast.packedGroup 6 0x14c4111800717de014a010c0ed007a4bdc4638fe5009612dc0a681070041012e45c8899112900f607683d105160a3401092f71171008625e84b708fe0e042884015804e007c26880030002008401380031032005405d869d00b6003c16388c71fca06a414d8299112a158c1cc8e01099622e200ac027003e13440018001005212dc1b18e7d004e016c0078563244a0e642658014806b27b451189170c760a9c4084027803e134400180010856116405d81c71e6e125c3cb87930f2a1df481d870b004e141401a9387007a0ac43d784ed04ee0814617896d12d224dc33785a70c6e1754038807d006203f458d819f0ece103c0808192807b242c95e89ba806b02c44f682b10409009e0e38f370f2a1c2c7c3879320761e5c3be879f092e1a742b785730ad200d401385c90b96195c31582df0bd62d0401e82db13da28644e3830103ca103c0808097040e04e40ff8075032500f687580dd11ae02c201ac56f0c76193c4f6836112e1009e6ed914b0ade0ac415389ec804312dc0108e78803f000c000801f004e287c48a89c50ade116401589eb054e45140f287f50e2500ae50f869d142215bc50b8035143600ac0a685c90bae18ac01885fd0566008446e4035801e118424683bb096e3bdc6918fbb02324874705402b938a245450f802b006a210c1fb40378b120b04348863b0952451201aca1f138a15bc348891500b600ac8218a0906a604f498782b325ed00ae3db87b920761f2482681e31b9a4824240829f17cd009e0018001008a0a040138a151226002c0548a0d0d1e07142b782c10b12025c2f884bb07ee09943198a0f090218e48494027808a000c000842b004e00ac36482b313de26ec48589ed13ce1a3c2e78589012e071406084bb13d209941fb402b808a003c2f180ed221a01b414a402785020114000800f04fe00ac2f1910d0576120c013402b8502011400086c904ae009c0158159139100ae2b7800f0b9e3eca013c63b04fe011400180011446286448b89c70b9e03f40e281e5070604ac09d8a1d04ca1d1c1fb808d00f6355a00fc00300020ac400f8045037e009c005803501ba1b24159802b0262162c31d81e509222b8a015c04505622d9c5ae868f0b9e388c2be8b5f04ca2d42013d333037e01141588001001e1a442b7802b00ee207403987e9004e00d436482b304ae00dc132808d16a6173c6d6403780362d8201ac03101da038425c4027808a000c00084670c6612ac01380d680571b24022802b128214540d28031056625ca015c6c9008a00ac05481a512d61a8c2ae80308057173c21b80dd0db5007e0df801e80534824010c563261d007e00f8020804f00040078027005235346508d6f1b523bbc34480551b0900a6161800f184e303402d91ad261607ac15d88a704960764289810e804f003c6748d751c7a3b1c78d80290d123c1a010c00308b1007e1588003063610ac30780bb094a007c348856f004201dc038807f00fa24f4406898f01ba03f4715896f004e15c460386e30cde1b5c3be840f02021a9409140278b12263c406856f0d220ac4007819b026604b44ca80270e1a1c5c3de82010ece166c0f1852911ca37349048f4f05664bdc6f8402781fa1b643f2877f0246198c352866f081d00862b782b1040a1c3c373843e803f1294158800f176e265c47b88f915be01dc1b082c1012e037405280fd0dbe1b9419c8043007e038c3868133025a04bc5b181ff17761a8402d81e30f56373490484e91e9e0e8200dc2b10b521ba41b04003800210ac228844d0006007c5088a210036271450f8695105a24542518589012e4a7c4ee827901f617cc1c380f30fb607741e08c0323b202dc14185470b6215ac01a401b8002000c226801f143e11445108695122a28442518407063627142c4809709760fdc00c8a090d9a1a1c010801b03f6410c2d687bb0a5e1f4413c85f311e9006e22680010006007c48a84510856128c50f8a21138a025c34a858909760fdc00c8a09004201d403786cd0d0e20ac5088407209a19b438a903b07ba1b5c3db80d301ee468409281fd0035008648a83a5143d007e215800108a21134001831b003e0084511891700320fdc47489c6804310ac18d800108a21134001801f0946008448290ab07ee00661818b23007a2e44184833705d60bb428480e907960062010c42b06360004228844d0006007c95e8303080e0c6c2b7800f1cae3f7c7b7401f8946101c00f8d630c0e1e4c3b1802113824af4488402185b64af44e48407257a1a1c7ef8731253e26e200fc9c70016288c5058917218e1e4c81d8763213a4384242852e8007009c22880010856000c02b80dd031a015c24c80210d2641c41588cee800710ac22881bf004e000494f8003006e1a5c02580dd09321c1c3cb87930f2a1b5c81d8f8709a6007c0158962803f126494f801f005624d200fc42b257a4a7c0df90ab12ae016c02c8959270e007c8854059a53e1134228809112be0ac4947404ba53e002c05492bd12b609e423782b30a3d000e22681bf08a2101c21582a50262012c34b8759216e002c054800308ce4af44ad898701f6026c04889848097015c06e84990095015e00580a9257a2632025c131054a149436f8f870e6e1e5426b86690d3243cc57140378096037401b8ab91f3e2d9a025c00b01524af44b540378d2e126438387970dae))) (q (q (ReplayFast.packedGroup 6 0x1cec3f3801d041600ee3f981e680731b9c0d3811111ad009e013800301ca0582013c00d0d1e006c04b8077038243fc1a086c301c605c404b809d16c5006e013801b0d4600c402280a90bc6139c01282a0804f006c01c805b056600c415a827f053e009c251804901520c6c3498031092e037c1db843d0bae05e461780ed1ba21e5c3ca914b0eea09d43958f870c6a00ec8758d390006020a01dc2e70e86092438e82188073009c01c83ff0075012601c860f001a0104515403b803600ec06780270072071c9958057093e012461280a9005212dc03082b1000610f47914061946610b451a40498072183c349800d1456012448d403b804e02a40e380392656015c033803b00c2246a033c05105624aaa01dc6930f5e289c15f80fb0075015e01c860f138e020c2b7800d000618b405485c9092e094a01dc43d01ba00ec8418ddd02aa019a01dc49901ba156a013c03b0152006c56f8013146e15bc02b82b1055a2714018932b01660a1c01383931556173c08182791df9015e01d80a9003624f456f80130ade016c6ba8077138a00049958f270882009a01dc0a9003624f456f829f056a0acc4e28031146e01dc25280e10bae059c3748be6804f00e45704021865e0cb4202401f9dca324c670803b009d006e02b8021003600e4307800d000618b42e4923f0151006e02b8021054e009c036863b0036183c0068c25003e18b49b18ad70b922aac1eb87e30e5e01c44e292db0062035492640718ade1a4471580a88037009c49e8057004201b42b78ae100e2271400d80a880e3009c570805700420a9c036856f0026000403882b91e4e3b1c56d8279253e2aaa038cae1006201c413d92731dc9008602b8027004228dc01c92db00620a8c05440218042020a038ccb51a15008602b802700da28dc154883b1072008448d406d95be014401c860f001a3094001862d26c62b642e48aad086622dc77289c704ea0162013c057008a009c49f8ae3038a1a3c028806d158601ec2ba918d138e0004273406d808a2b8c02882810c7601b44e380a902621242036c69f000212c48c94027808a009c51d84d100e60032013c06d0ada15bc516802700e24bfc515407192361bdc94f8a26804f02a42208a33004e099451a406d81521a4402b82810c76173c71584e700da000422085cf0d221a7c32f87e30fa201c451590cb089a15fc519882700d23c72038c7e50f7a1f8c3e885390b3101b6268808305020f5c00f87e5137a1ef429c8eb480af2adc0388ab900722ad402b89bb1452003c140856f000202a4220806d1e4d015e02b8ab100e200e455a8a2900e7007c273405780ae01c455c8039156a2adc49b853914520a0403b814b1d6901c649b8045156a01c44dd8341145101c60228059126e2adc55a80711452453c0544071853e0abc99589ba80df00c406d827b00bd01b615c83b9006101a615c803080cf4b543ca8f87093244942f780a30345017e77280251ba100e62688013007224fc4a0891b0ade111c02f806100020ae479382a7126e02cc14380638ca20e4a030c93f031a241202fc0391282246c223893f0ade134400980310ba20ab402f82d31209017e0008fc88073017c01c8ae3147600042b7886509a2004c7d2403980be07240308039006217442238c2d04f6133c28087cb0f2e1e543cc85eb0e561f243de8ea11466289c0868271041a091c06f80a88073017c268801300ce3bac22380671dca000415c80390392018c32d8657032e4a7c519406780c230b43c9844705721a4c03380690ade195c01c92d3050e165c309834b145101a661687990f7a1e543e486930b3a167c30b8671064a0fe2033c061185a1e643de87950f921a4c031859d0b3e185c96e406380c20ae40e4856f00720a1c514863b06fe02a2030c44700c200c415c805100023b9413c8aad01ce119455b82a704a2239a030c27b00a20ab461580a880bf017c4e489c7039202a42e7849707ea094a02fc05f0062018403180670f5e20ec41c8a2905520082033c88911162adc223835c80c30acc14380c300c2018e57187af1475018601c87af00ee0ac46a28aad1ac209849ba405f80be1ebc9418a3a80bf4a0c5714059a5b600c202bc4a50151013e0908f328073147c513402581da00947008392804b015c02c84590026017c027800307de178c0288031004a0dac030803914ae49da01cc0ed10fa40943fb803880c33be47e7827b0d59009643e805700b2116400980ed009e000c1f785e300623bb452b8d87204a1fdc91480390049017e0768079007603b4240830d009e000c02b83ef0bc600c400984590da6145c21082c51dda295c6c3902507320d4c05f859480af03b49959085009e114c01d800308564bdc02b404f809e011434e9225188d013e22f85e3009e00ec31980ed09620004958848b07de4c7a02cc1cf0d3e1394163405780260e743ec805590aa08fa029c25b0061013602889291262009c495404b8866264201ec6910ada129c03440278b9e0302010c1310d22127c370804c802b18a496a4007800e09e413d8031050e277c48492bd1371001e4e48919106a20cc0948a228007000c00f84d108b2009c02d801f09a2000c000869d01760054159802106c6009c00a82b30002000c00f84d100b61a7405d82c3004218940768031001e0b8c02f8be3096e4b8c02a924f029e) (ReplayFast.packedGroup 6 0x15bc01392250c5a2c82013c8d302d1005e00980210052001c00f802b004e00c418d801705b601a4031856f00b60a9c4b840179dca09e42b7801712c500c600980210052001c00d801f00563b9413c8027038e183c225925712c615d44c18017006a015448b4017802e1194158803e802f3b9403d815300f2005c08c80dd007500ae00d81c70056266c2c4856f251100ae772862d20c24d9434e868b00f6014c03f820911a602fc04d81f9235a063a00fc0130022007c4cc86ef004e264c94f896104f2014c0b4402780923b9200fc60f0c5a016400680bb0062172448a80dd0562024a003c0290042006c0158037000e00e421e8447004e004c00f80631db9007e22381c5144615bc8aa8495009e04840f18079003d00e60038c490072018c0358013038a15bc8aa86ef00a6013a035c0b5177d00e60e280270026287c51091550ade013c91286ee800f009c01c92bd1dca0c6c0098035000e018c02d806b04f223a41538063165201545a8406b854e2d9a02dcf1b1e4e33a471c805b0459018e059807d0725016e77282091c7201f41308e98800f3b94511800704f227b44ef82a708ca00fe03e8208806b3b9403480cd00f6054c03c8a23006a005c08c803b823a347466087c51a4100e67728013007200ec01f827900922e4c02a856f16850156045867901221194139810900fa021c0bd40498dde014c469403f9dca004c5df856f11a63c9c03e82a707262d9201dca1f14422f7c13c89eb0196277201cc01300d201ec50f8a210ade1bba01bc02b17b200a4006801b012e008402d8ee5001a004c01f827900d205242c88047168601543eb402b8052009c010801b0c1e18b483093650d3a016400680bb0b921a2c3df819d0bd600ac95e923f13da01fc04d402b804e287c01b802b13d500a6010801b007600e449680291262073422380cb253e24a42f8804880ab01fc2324049924224b40e380510d321624039402980a224b434c85890c5a01649b18c25017600c42e48083123e24a406e8147012624ac14f802917ed00e601c8c8b00a2012401c801b0076071400c40498072322c01c8a99003607140108ee5208e015402880970b120b0402480828073006c01d8c25006200e201dc01b00a2162401d892d1246018c49881c70779018e01d8923125a006c028858900420b04316906126ca1a7402c80bb0b921a2c04184390bd617fc45b80a712420a5c0668029125500ee00d806300a237cc00ac06b038e3a04028801503a600ec427807103e501ae0288a6d0b222a62031c021003641849b2869d0d1617ac2ff80590106142c05d93630c5a025c02885890582030407a80630d324b549c9880f0f260a24327809c80c729b459f8114804300840018088807f025c013800d007e016e95e86971eaa0c7a01fc9f70b22287a010c01b0042117c01f80439d960fb201fc02100a210ac0e2803f00333a042b6805125aa1e4c3b187970efa00540e9806d03e60b3443986871ace216400c8860807f008454c886710d2071404b80510b1210ac160805b02a201548238a5319c2010c01f806b14ba018c059406b8be6014434a81c50c760d2c1b783750d8604e409a856d0d5202aa02ac08b0cf201a404b80510b1201dc23280af021201f47ad806b010a065402a405b8106014454c80970b120b040248a5320222a12024c0510d2a4a7c0658a8b0092297201dc1c5008e030a010c0590106029c02885890856008422880bb0a16037401c892d12521a64838842d0f261e5449580c51f0e00a446b89208073016404180bb01ba142c028803925aa005424e879703a61ddc0f982cb05a2100201cc09700b2142c05d8083014e01442c482c115161a4407e80390172294c2fc814705aa2a440148a5c807321a404180dd014e014406680a91a06297404f864b0071008602c805108560084536884d1246055c42781f2804310ac02c808300a2162401d8047125a1a44391849f0f2e1e4c3cc877d0eee03143de80b9123e3fec023805901060c9c2fb892904b2172405d80dd004100ee02c8083014e01442c482c119c200ec49686990e463a043cb87930dae031467480b917ee193c48f805b051203ec1318123019e3292062c69d00f60334315815d124100ee67080590106029c02885890582025c7f485b50d861b2c81d87c10d2214ac8d0803b19d202e43278a5304c60a2201dc05900f6033412c82df14a200ea061c0510b12030c49683bd1261030e0288589012e16d42a18a98807724b4681803a818337cc0ef846a817f3b4410440bd901207ca037c63b02620072033c22f00dd00c60338030804b08bc012405f845e017a011c22f004502e60688030816f08bc06240b1845e1882057c331006102661178098815b08bc27040a98db600c2052c22f0449028e3418030814308bc2af409d919e00c204dc3430061024e9a8803081230414018408ba5ae00c2040c22f12c901fe128803080fb093c018407b84ae00c203cc255006101de0eb803080eb08bc37840738746136a038c56d063d01b694c805480cf1a7496d80bb184a30cc1218027033900ee0e2803a80c31a542c48c0080af014453389270a862a22024c5f101fa044a01dc2c1012e0bda01cc0970b120b0434882a9003a02b436186c520761cdc1a583070f92082c07c803a803b0aa404b858905821a4401f80390e32)) (q (ReplayFast.packedGroup 5 0x1a7c0228051003616246bb83510132008c70690cb011e037c0b14005800a24b4003800b001224c4009c447077100260058005125a001c0048c2526c624a435e84330236017a005c0050086001c0128005125a00246128929017603f4150840b01de1af2004c007000a24b40208922800b002c6458007000a002c004801b002a3b9400c8012802b001c01284ad010614ec05980b70cf205ec6bb805d04e60292004c009001700149958083000e12b40128032800b0014645805100361624160800b000e0014162801915320054033929f01060b243554019838a0064028401595322a2c0338349010618ec1648a5c802709ec54c400b800a0026028874b002a006a002c2c501b2001405d8007004a10ac46082c50026014400d82a101be03bc3018521029e017c05083a904ea0ddc5298845108e07ca002c00711820b1400d801d20c218b49b293630c5e493c91288a50bfe22f40028009078a30840af800a803b006c00388c108560094005842f249e002407782130059002e028858914da213442781c70179001e00384e7003a000c006801b000e1b24034829f0d3e073c0c1801f01460084005800d030615bc0148539004d00a60ac858909c6259a013c00f0eb63bea010c02102b20c7c023891680170c7c02389710c7604c4248800a8043242c02389e0803f0074001800d0036001c364869f039e060c022801f0146054c03d8ce108b64a7c010882300150086006800f0ade2f7c66e8d2719860984592401f803a000c00680070d9201a434f81cf008a028c03d8ce1003e09e46b589de803f003c2b78752803b001c3648069010606fc215801b0d3e073c0c18045014601ec00f844d004e0074034808300a20a7c34880210ada00f44908e2b124d00860348a7908ce05f42e780a8803b073c34f80a30d9201a404181bf030601141328633090200740228020803b01a40418051003a00a406e8a5b10ba01ba014c07b09bd0076028887314c244e492c801c804f11340418045004e0994265808d005215fc8184029808a080c53c402780a216241608691004e208c52d8a810c7604c42f880fd124e0c04174402795122a3c54a913901fd007e007800700361b2403d81cf0d3e028c0348183008a009c00f80070d9201a40e7869f014601ec01380831ba2087402384d4803f007c02885890582025c028869100d2020c0238117023229c452c80a90c22044a013c0830036011401382f1091602348184027808a009c4988823124d009e04b81bf00a21624022902d00ae129406e8065196500860268926803f24c413c8d6b123d005e21e8b20800f00840148007002e007c009843d0016) (ReplayFast.packedGroup 4 0x280090002000c00580071336007415b8ee4800f002c00280010006002400380450d3a1efc9b18997009600bc772400b800a000400184e7000a0004005801d000605a491280070026002400780110ddd002e00280010006139c0028001000600240058ee502d2489431680171331002e00280010006001c13a801b001600340e390ab0ade0052006c007001209d40008433001a0204612895c801b0014000800300124a7c9b18992801700140008003001226649b18960800300240028007001a002c00c899709ce10ac0004019800a002c18f800d000e0064002800d00160c7c2218009000e00060008067122d002e00f84e70015007e002800d0012001c2158001003e1b2414f827b00ce0b6c48685d10a72104a00fc0050002002400f842b001a001c2518067121a268c48a401f800a003400ec27b000d00260028009000601d40034015801e001c7728e5f1182347c0a18f588013005400484e6803309ec04a401580120014006860f000e002c61b83b880170014006860f17b200140058148801300140008007001a002413d80ac8017001c002800d0ba2006c29c80610cde3a32004c00500361624003800d0002025c403827b0161001600284e7000e009400286c9053e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25662 : (runProg 6 (evenMask 217) (s25662,get4 s25662 0) p25662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h62 h76 h82 h84 h86 h88 h92 h96 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25662 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3992 u72 72) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5161,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2158,(R Z6280 u83 83),Z2158,Z2158⟩,⟨(R u127 Z3051 127),Z7150,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z270,(R Z4340 u87 87),Z270,Z270⟩,⟨Z1452,(R (R Z5397 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7463,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4724 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1791,(R Z5548 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,(R (R Z7690 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z716,(R (R Z4869 u72 72) u106 106),Z716,Z716⟩,⟨Z1955,(R Z5780 u120 120),Z1955,Z1955⟩,⟨(R (R Z2804 u86 86) u126 126),Z6997,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3725,(R (R Z7797 u40 40) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1268,Z5188,Z1268,Z1268⟩,⟨Z2236,Z6444,Z2236,Z2236⟩,⟨Z3094,Z7168,Z3094,Z3094⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4440,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1506,(R (R Z5424 u87 87) u106 106),Z1506,Z1506⟩,⟨(R u62 Z2365 62),(R Z6729 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3317,Z7592,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4787 u72 72) u86 86),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1822,Z5582,Z1822,Z1822⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6877 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3557,Z7722,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z736 15),(R Z5075 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1989,(R Z5838 u106 106),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7028 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,(R (R Z7823 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4259 u86 86),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1304,(R Z5331 u86 86),Z1304,Z1304⟩,⟨(R u12 Z2258 12),(R (R Z6544 u40 40) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u127 Z3163 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4576,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5474 u87 87) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6774 u68 68) u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R Z7638 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4811 u72 72) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,(R Z5640 u120 120),Z1873,Z1873⟩,⟨(R Z2672 u20 20),(R Z6917 u83 83),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R Z5094 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,(R (R Z5967 u68 68) u83 83),Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z7077,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3831,(R Z7841 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4291 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5361 u86 86),Z1343,Z1343⟩,⟨Z2295,(R (R Z6632 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u62 Z3200 62),(R Z7393 u83 83),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨Z478,(R Z4656 u106 106),Z478,Z478⟩,⟨Z1730,(R Z5504 u87 87),Z1730,Z1730⟩,⟨(R Z2502 u104 104),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3452,(R Z7665 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z693,(R Z4834 u72 72),Z693,Z693⟩,⟨Z1918,Z5700,Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R Z6971 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,Z7765,Z3666,Z3666⟩⟩,⟨⟨(R Z941 u20 20),Z5128,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2142,(R (R Z6075 u40 40) u104 104),Z2142,Z2142⟩,⟨(R Z3013 u126 126),Z7127,(R Z3013 u126 126),(R Z3013 u126 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4024 u72 72) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6308,Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4357 u87 87) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1478,(R (R Z5401 u86 86) u106 106),Z1478,Z1478⟩,⟨Z2352,Z6700,Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4755 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3524,Z7696,Z3524,Z3524⟩⟩,⟨⟨Z720,(R (R Z4885 u72 72) u106 106),Z720,Z720⟩,⟨Z1960,(R Z5797 u106 106),Z1960,Z1960⟩,⟨(R u63 Z2815 63),(R Z7006 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R (R Z7802 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1285 u81 81),(R (R Z5315 u86 86) u87 87),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2241,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R Z7297 u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4456,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u62 Z1510 62),(R (R Z5436 u87 87) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2370,(R Z6737 u68 68),Z2370,Z2370⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z4793 u72 72) u86 86),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1832,(R Z5595 u120 120),Z1832,Z1832⟩,⟨(R u49 Z2598 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z7726,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z742 79),(R Z5080 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R Z5843 u106 106),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7034 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3774,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4264 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1313 u18 18),(R (R Z5337 u86 86) u120 120),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u12 Z2262 12),Z6564,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3175 u126 126),(R Z7361 u83 83),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4596 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,(R Z5484 u87 87),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R Z7642 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),(R Z4817 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,(R Z5665 u106 106),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R (R Z7752 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R Z5100 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2122,(R Z5992 u68 68),Z2122,Z2122⟩,⟨Z2965,Z7103,Z2965,Z2965⟩,⟨Z3847,Z7848,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z244,(R Z4299 u86 86),Z244,Z244⟩,⟨Z1366,(R Z5376 u86 86),Z1366,Z1366⟩,⟨Z2319,(R (R Z6640 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z7413,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4668 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z697,(R Z4841 u72 72),Z697,Z697⟩,⟨Z1923,(R Z5754 u106 106),Z1923,Z1923⟩,⟨(R u62 Z2762 62),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u62 Z2762 62),(R u62 Z2762 62)⟩,⟨Z3686,(R (R Z7777 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨Z1046,Z5133,Z1046,Z1046⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨(R (R Z3017 u106 106) u126 126),Z7131,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u72 72) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1247,(R Z5174 u106 106),Z1247,Z1247⟩,⟨Z2217,(R (R Z6323 u40 40) u104 104),Z2217,Z2217⟩,⟨Z3075,Z7159,Z3075,Z3075⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4363 u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1482,(R Z5408 u86 86),Z1482,Z1482⟩,⟨(R u62 Z2356 62),(R Z6721 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4760 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1812,(R Z5566 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2544 49),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7704,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4891 u72 72) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u127 Z2846 127),Z7014,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3756,Z7813,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4180 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1289,(R (R (R Z5320 u86 86) u87 87) u106 106),Z1289,Z1289⟩,⟨Z2248,(R Z6488 u92 92),Z2248,Z2248⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7332 u83 83) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z406,Z4484,Z406,Z406⟩,⟨(R u62 Z1520 62),(R Z5444 u87 87),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2389,(R Z6742 u68 68),Z2389,Z2389⟩,⟨Z3327,(R (R Z7617 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4797 u72 72) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1840 u40 40),(R Z5614 u120 120),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2634 113),Z6891,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z7732,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R Z5084 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),(R Z5848 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4276 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1323 82),(R Z5346 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2276,Z6584,Z2276,Z2276⟩,⟨(R u62 Z3191 62),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4612 u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5490 u87 87) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R (R Z6806 u68 68) u92 92),Z2454,Z2454⟩,⟨Z3420,(R Z7647 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z671,(R (R Z4823 u72 72) u120 120),Z671,Z671⟩,⟨Z1897,(R Z5677 u120 120),Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6933,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7756 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),(R Z6028 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 Z2978 62),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩,⟨Z3860,(R Z7852 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z255,(R Z4305 u86 86),Z255,Z255⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5380 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2330,(R (R Z6647 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z7429 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4696,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1760 u106 106),(R Z5525 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2522 49),(R Z6839 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3464,(R Z7674 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z705,(R (R Z4846 u72 72) u120 120),Z705,Z705⟩,⟨Z1931,(R Z5769 u106 106),Z1931,Z1931⟩,⟨Z2769,(R Z6981 u92 92),Z2769,Z2769⟩,⟨Z3706,(R (R Z7781 u40 40) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u87 87),Z5148,(R (R (R Z1072 u81 81) u86 86) u87 87),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R u63 Z3024 63),Z7135,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4132 u87 87),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1261,(R Z5180 u120 120),Z1261,Z1261⟩,⟨Z2224,Z6336,Z2224,Z2224⟩,⟨Z3087,(R Z7164 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),(R Z4396 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1496 u95 95),(R Z5413 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2361,(R Z6725 u68 68),Z2361,Z2361⟩,⟨(R u63 Z3272 63),Z7583,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4766 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1817,(R Z5570 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2572 113),(R Z6870 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3542,(R (R Z7714 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),(R Z4899 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1974 u104 104),(R (R Z5820 u106 106) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2880 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3761,(R (R Z7819 u40 40) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4253 u86 86) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,(R (R (R Z5324 u86 86) u87 87) u120 120),Z1295,Z1295⟩,⟨Z2253,Z6513,Z2253,Z2253⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z7348 u83 83),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4508,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1538 96),(R Z5452 u87 87),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2398 u126 126),(R Z6747 u68 68),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3357,(R Z7633 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4803 u72 72) u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5634 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2664,Z6896,Z2664,Z2664⟩,⟨Z3591,Z7740,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z753 79),(R Z5089 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z7067 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3827,(R Z7837 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4283 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1333,(R Z5353 u86 86),Z1333,Z1333⟩,⟨(R (R Z2291 u76 76) u106 106),Z6612,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u62 Z3196 62),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u12 Z470 12),Z4632,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2478 u40 40),(R Z6813 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3436,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z689,(R Z4830 u72 72),Z689,Z689⟩,⟨Z1905,(R (R Z5690 u106 106) u120 120),Z1905,Z1905⟩,⟨(R u113 Z2733 113),(R Z6959 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,Z7761,Z3654,Z3654⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5113,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2138,(R Z6056 u92 92),Z2138,Z2138⟩,⟨Z2989,(R Z7116 u92 92),Z2989,Z2989⟩,Z3866⟩⟩,⟨⟨⟨Z262,(R Z4320 u87 87),Z262,Z262⟩,⟨(R u12 Z1404 12),(R Z5388 u86 86),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2343,(R (R Z6652 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R (R Z7437 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4711 u120 120),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨(R u113 Z2527 113),(R Z6843 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R Z7684 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z711,(R (R Z4861 u72 72) u106 106),Z711,Z711⟩,⟨Z1941,Z5775,Z1941,Z1941⟩,⟨(R (R Z2800 u120 120) u126 126),Z6993,(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3716,Z7793,Z3716,Z3716⟩⟩,⟨⟨Z1085,(R Z5154 u120 120),Z1085,Z1085⟩,⟨Z2154,Z6164,Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z7142 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4000 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1100 u24 24),(R Z5162 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2159,(R Z6288 u83 83),Z2159,Z2159⟩,⟨(R u127 Z3056 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z272,(R (R Z4344 u87 87) u106 106),Z272,Z272⟩,⟨Z1466,(R (R Z5398 u86 86) u106 106),Z1466,Z1466⟩,⟨Z2349,Z6676,Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R (R Z7468 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4752 u72 72) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1796,(R Z5552 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2534 113),(R Z6851 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7692,Z3517,Z3517⟩⟩,⟨⟨Z717,(R (R Z4873 u72 72) u120 120),Z717,Z717⟩,⟨Z1956,(R Z5783 u120 120),Z1956,Z1956⟩,⟨(R (R (R Z2805 u86 86) u120 120) u126 126),(R Z6998 u116 116),(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R (R Z2805 u86 86) u120 120) u126 126)⟩,⟨Z3726,(R (R Z7799 u40 40) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1280,(R Z5190 u120 120),Z1280,Z1280⟩,⟨Z2237,Z6448,Z2237,Z2237⟩,⟨Z3096,Z7169,Z3096,Z3096⟩⟩,⟨⟨Z354,(R Z4444 u106 106),Z354,Z354⟩,⟨(R u62 Z1507 62),(R Z5427 u87 87),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2366,(R Z6730 u68 68),Z2366,Z2366⟩,⟨Z3318,(R Z7594 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4789 u72 72) u86 86),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1826,(R Z5584 u120 120),Z1826,Z1826⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6879 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3559,Z7723,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z737 15),(R Z5076 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1990,(R Z5839 u106 106),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z7030,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3767,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4260 u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1307,(R Z5332 u86 86),Z1307,Z1307⟩,⟨Z2259,Z6548,Z2259,Z2259⟩,⟨(R u127 Z3164 127),(R Z7356 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4580 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5478 u87 87) u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6777 u68 68) u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z7639 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z4813 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1874,(R Z5647 u120 120),Z1874,Z1874⟩,⟨(R Z2673 u20 20),(R (R Z6920 u83 83) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3632,(R (R Z7749 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5095 u87 87) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,(R Z5972 u68 68),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z7078,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3832,Z7845,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4292 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1350,(R Z5373 u86 86),Z1350,Z1350⟩,⟨Z2300,(R (R Z6635 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u62 Z3201 62),(R Z7394 u83 83),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨Z484,(R Z4660 u106 106),Z484,Z484⟩,⟨Z1733,(R (R Z5506 u87 87) u120 120),Z1733,Z1733⟩,⟨Z2503,(R (R Z6828 u68 68) u92 92),Z2503,Z2503⟩,⟨Z3454,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z694,(R (R Z4835 u72 72) u120 120),Z694,Z694⟩,⟨Z1919,(R Z5702 u120 120),Z1919,Z1919⟩,⟨(R u113 Z2745 113),(R Z6972 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7766 u116 116),Z3680,Z3680⟩⟩,⟨⟨Z1023,Z5129,Z1023,Z1023⟩,⟨Z2143,(R (R Z6076 u40 40) u104 104),Z2143,Z2143⟩,⟨(R (R Z3014 u106 106) u126 126),Z7128,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R Z5169 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,Z6312,Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4359 u87 87) u120 120),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1479,(R Z5404 u86 86),Z1479,Z1479⟩,⟨Z2353,Z6712,Z2353,Z2353⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7473 u40 40) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4756 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,(R Z5559 u106 106),Z1800,Z1800⟩,⟨Z2541,(R Z6861 u68 68),Z2541,Z2541⟩,⟨Z3528,(R (R Z7698 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z721,(R (R (R Z4886 u72 72) u106 106) u120 120),Z721,Z721⟩,⟨Z1967,(R Z5798 u106 106),Z1967,Z1967⟩,⟨(R u63 Z2820 63),Z7008,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3739,Z7803,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4173,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1286 u81 81),(R (R Z5317 u86 86) u87 87),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2242,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7298 u83 83),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4460 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1517,(R Z5439 u87 87),Z1517,Z1517⟩,⟨Z2376,(R Z6738 u68 68),Z2376,Z2376⟩,⟨Z3323,(R (R Z7614 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4794 u72 72) u86 86),Z618,Z618⟩,⟨Z1833,Z5608,Z1833,Z1833⟩,⟨(R u49 Z2609 49),(R Z6883 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,(R Z7727 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5081 u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R (R Z5844 u106 106) u120 120),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z7035 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3793,(R (R Z7828 u40 40) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z194,(R Z4268 u86 86),Z194,Z194⟩,⟨(R u82 Z1319 82),(R Z5338 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2263,Z6568,Z2263,Z2263⟩,⟨(R u62 Z3182 62),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4600,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6788 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z7644 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R Z4818 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,Z5668,Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R (R Z6929 u83 83) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R (R Z7753 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5105,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2125,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2125,Z2125⟩,⟨(R u62 Z2971 62),Z7105,(R u62 Z2971 62),(R u62 Z2971 62)⟩,⟨Z3854,(R Z7849 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4300 u86 86),Z247,Z247⟩,⟨Z1383,(R Z5377 u86 86),Z1383,Z1383⟩,⟨Z2326,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3234 63),Z7414,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4676,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1750,Z5517,Z1750,Z1750⟩,⟨(R u49 Z2514 49),(R Z6834 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z702,(R (R Z4842 u72 72) u106 106),Z702,Z702⟩,⟨Z1924,(R Z5758 u120 120),Z1924,Z1924⟩,⟨Z2766,(R Z6977 u92 92),Z2766,Z2766⟩,⟨Z3688,(R (R Z7778 u40 40) u104 104),Z3688,Z3688⟩⟩,⟨⟨Z1048,Z5134,Z1048,Z1048⟩,⟨Z2147,(R Z6089 u116 116),Z2147,Z2147⟩,⟨Z3018,Z7132,Z3018,Z3018⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4125 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1257,(R (R Z5175 u106 106) u120 120),Z1257,Z1257⟩,⟨Z2218,(R (R Z6324 u40 40) u104 104),Z2218,Z2218⟩,⟨Z3080,(R Z7160 u116 116),Z3080,Z3080⟩⟩,⟨⟨Z300,(R Z4364 u87 87),Z300,Z300⟩,⟨Z1491,(R (R Z5409 u86 86) u120 120),Z1491,Z1491⟩,⟨(R u62 Z2358 62),(R Z6722 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R Z7576 u92 92),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4761 u72 72) u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1813,(R Z5567 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2546 49),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3538,(R (R Z7705 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z727 15),(R Z4892 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1971 u104 104),(R Z5811 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7017 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,Z7814,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4181,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1291,(R (R Z5321 u86 86) u87 87),Z1291,Z1291⟩,⟨(R u12 Z2249 12),(R Z6492 u92 92),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3124,(R (R Z7341 u83 83) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4488 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1527 96),(R (R Z5447 u87 87) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6744 u68 68),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3328,Z7628,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4799 u72 72) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1846,(R Z5618 u106 106),Z1846,Z1846⟩,⟨(R (R Z2645 u83 83) u116 116),Z6893,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3579,(R (R Z7734 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5085 u86 86) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R (R Z5850 u106 106) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7062 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3814,(R (R Z7832 u40 40) u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4277 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1324,(R Z5348 u86 86),Z1324,Z1324⟩,⟨Z2285,(R (R Z6603 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u62 Z3192 62),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z463 12),Z4616,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u40 40),(R Z6808 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3432,(R Z7648 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z676,(R Z4824 u72 72),Z676,Z676⟩,⟨Z1899,Z5678,Z1899,Z1899⟩,⟨(R u113 Z2727 113),(R Z6934 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7758,Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5110,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),Z6032,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,(R Z7112 u92 92),Z2981,Z2981⟩,Z3861⟩⟩,⟨⟨⟨Z258,(R Z4307 u86 86),Z258,Z258⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),(R (R Z5383 u86 86) u106 106),(R (R (R Z1392 u83 83) u92 92) u95 95),(R (R (R Z1392 u83 83) u92 92) u95 95)⟩,⟨Z2338,(R (R Z6648 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z7430 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4700 u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),Z5528,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),(R Z6840 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7676 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z707,(R Z4847 u72 72),Z707,Z707⟩,⟨Z1932,(R Z5770 u106 106),Z1932,Z1932⟩,⟨(R u62 Z2771 62),(R (R Z6985 u40 40) u104 104),(R u62 Z2771 62),(R u62 Z2771 62)⟩,⟨Z3707,Z7783,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5149,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2151,(R (R Z6143 u40 40) u104 104),Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z7136,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,Z5183,Z1262,Z1262⟩,⟨Z2229,Z6348,Z2229,Z2229⟩,⟨Z3091,Z7165,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1497 u95 95),(R (R Z5415 u86 86) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u62 Z2362 62),(R Z6726 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u127 Z3296 127),Z7584,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u113 Z2573 113),(R Z6873 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3543,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4901 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1975,(R Z5821 u106 106),Z1975,Z1975⟩,⟨(R Z2881 u24 24),(R (R Z7021 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3762,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4255 u86 86) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R (R Z5325 u86 86) u87 87),Z1298,Z1298⟩,⟨Z2254,Z6532,Z2254,Z2254⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z7349 u83 83),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4564 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5466 u87 87) u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6764 u68 68) u83 83),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3372,(R Z7634 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5635 u106 106) u120 120),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2668,(R Z6898 u116 116),Z2668,Z2668⟩,⟨Z3595,(R (R Z7741 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5090 u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2084,(R Z5863 u120 120),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7069,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3828,Z7838,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4285 u86 86) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1334 82),(R (R Z5356 u86 86) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6624,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u62 Z3197 62),(R Z7387 u83 83),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u12 Z471 12),Z4636,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1712,(R Z5497 u87 87),Z1712,Z1712⟩,⟨(R Z2479 u40 40),(R (R Z6815 u68 68) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3437,(R Z7658 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z690,(R (R Z4831 u72 72) u106 106),Z690,Z690⟩,⟨Z1911,(R Z5691 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6962,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7762,Z3661,Z3661⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5120 u106 106),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2139,Z6060,Z2139,Z2139⟩,⟨Z2995,(R Z7117 u92 92),Z2995,Z2995⟩,Z3868⟩⟩,⟨⟨⟨Z263,(R Z4324 u87 87),Z263,Z263⟩,⟨(R u12 Z1410 12),(R (R Z5390 u86 86) u106 106),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2344,Z6656,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4712 u120 120),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1786,(R Z5544 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2528 113),(R Z6844 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3501,(R (R Z7685 u92 92) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z713,(R Z4864 u72 72),Z713,Z713⟩,⟨Z1942,(R Z5776 u120 120),Z1942,Z1942⟩,⟨(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R Z6994 u40 40) u104 104),(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z2801 u86 86) u120 120) u126 126)⟩,⟨Z3718,(R Z7794 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z1086,Z5155,Z1086,Z1086⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z7143,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3985 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5163,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2162,(R Z6292 u83 83),Z2162,Z2162⟩,⟨(R u127 Z3057 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z282,(R Z4348 u87 87),Z282,Z282⟩,⟨Z1470,(R (R Z5399 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2350,Z6684,Z2350,Z2350⟩,⟨(R u127 Z3257 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4753 u72 72) u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1797,Z5555,Z1797,Z1797⟩,⟨(R u113 Z2535 113),(R Z6854 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,(R Z7694 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z718,(R (R Z4876 u72 72) u106 106),Z718,Z718⟩,⟨Z1958,Z5784,Z1958,Z1958⟩,⟨Z2806,Z6999,Z2806,Z2806⟩,⟨Z3729,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1282 u81 81),(R (R Z5313 u86 86) u87 87),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2238,(R Z6456 u92 92),Z2238,Z2238⟩,⟨Z3100,(R Z7170 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R Z374 u24 24),Z4448,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1508,(R (R Z5428 u87 87) u120 120),Z1508,Z1508⟩,⟨(R u62 Z2367 62),(R (R Z6732 u68 68) u83 83),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3319,Z7595,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4790 u72 72) u86 86),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1827,Z5588,Z1827,Z1827⟩,⟨Z2594,(R Z6880 u68 68),Z2594,Z2594⟩,⟨Z3560,(R Z7724 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z738 15),(R Z5078 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z2001 u40 40),(R (R Z5840 u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z7032,Z2912,Z2912⟩,⟨Z3769,(R (R Z7825 u40 40) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4261 u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1310 u18 18),(R (R Z5333 u86 86) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u12 Z2260 12),Z6552,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3165 127),(R Z7357 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4584,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5479 u87 87),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6780 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,(R (R Z7640 u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),(R Z4814 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨Z2700,(R Z6921 u83 83),Z2700,Z2700⟩,⟨Z3633,(R (R Z7750 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5098 u87 87),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2108,(R Z5979 u68 68),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z7079 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3842,(R Z7846 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4296 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,(R Z5374 u86 86),Z1356,Z1356⟩,⟨Z2313,(R (R Z6636 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u62 Z3202 62),(R (R Z7395 u83 83) u116 116),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨Z491,(R (R Z4661 u106 106) u120 120),Z491,Z491⟩,⟨Z1735,(R Z5514 u106 106),Z1735,Z1735⟩,⟨(R Z2504 u104 104),(R Z6829 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z695,(R Z4836 u72 72),Z695,Z695⟩,⟨Z1920,Z5703,Z1920,Z1920⟩,⟨Z2750,(R Z6973 u92 92),Z2750,Z2750⟩,⟨Z3683,(R Z7767 u116 116),Z3683,Z3683⟩⟩,⟨⟨Z1025,(R Z5131 u106 106),Z1025,Z1025⟩,⟨Z2144,Z6080,Z2144,Z2144⟩,⟨(R Z3015 u106 106),Z7129,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4033 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z5172 u106 106),Z1235,Z1235⟩,⟨Z2212,Z6316,Z2212,Z2212⟩,⟨Z3068,(R (R Z7157 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4360 u87 87) u120 120),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1480,(R (R Z5405 u86 86) u120 120),Z1480,Z1480⟩,⟨(R u62 Z2354 62),(R (R Z6715 u68 68) u83 83),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3264,Z7485,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R Z4758 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z5561,Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7700,Z3531,Z3531⟩⟩,⟨⟨Z722,(R (R Z4887 u72 72) u106 106),Z722,Z722⟩,⟨Z1968,(R (R Z5799 u106 106) u120 120),Z1968,Z1968⟩,⟨(R u63 Z2824 63),(R (R Z7009 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3741,Z7810,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4175,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1287 u81 81),(R (R Z5318 u86 86) u87 87),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2243,(R Z6472 u92 92),Z2243,Z2243⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R (R Z7300 u40 40) u83 83) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4476,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u62 Z1518 62),(R (R Z5440 u87 87) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2378,(R Z6739 u68 68),Z2378,Z2378⟩,⟨Z3324,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4795 u72 72) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1834,(R Z5610 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2610 49),Z6888,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z5082 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2019,(R Z5845 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2927 49),Z7036,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3794,(R (R Z7829 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4273 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R Z5342 u86 86),Z1321,Z1321⟩,⟨Z2273,(R (R Z6575 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u62 Z3185 62),(R Z7365 u83 83),(R u62 Z3185 62),(R u62 Z3185 62)⟩⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5488 u87 87) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6789 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4819 u72 72) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R Z5669 u120 120),Z1894,Z1894⟩,⟨(R u49 Z2712 49),(R Z6930 u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,Z7754,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z788 79),Z5106,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2130 u106 106),(R (R (R Z6004 u40 40) u68 68) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u62 Z2976 62),(R Z7107 u92 92),(R u62 Z2976 62),(R u62 Z2976 62)⟩,⟨Z3858,(R Z7850 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4301 u86 86) u120 120),Z249,Z249⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),(R Z5378 u86 86),(R (R (R Z1388 u83 83) u92 92) u95 95),(R (R (R Z1388 u83 83) u92 92) u95 95)⟩,⟨Z2327,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R Z7423 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4680,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1751,(R Z5518 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2515 49),(R Z6835 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z703,(R Z4843 u72 72),Z703,Z703⟩,⟨Z1929,Z5763,Z1929,Z1929⟩,⟨(R u62 Z2767 62),(R (R Z6979 u92 92) u116 116),(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3697,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R Z5135 u120 120),(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z2148,Z6096,Z2148,Z2148⟩,⟨(R u63 Z3019 63),Z7133,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4127 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1259,(R Z5176 u106 106),Z1259,Z1259⟩,⟨Z2219,Z6328,Z2219,Z2219⟩,⟨Z3085,Z7162,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z305 15),Z4376,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1494 u95 95),(R Z5410 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2359,(R Z6723 u68 68),Z2359,Z2359⟩,⟨(R u63 Z3269 63),Z7579,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4764 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1814,(R Z5568 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2547 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,Z7707,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),(R Z4894 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1972 u104 104),(R Z5814 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7018 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3759,Z7817,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4183,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1292,(R (R Z5322 u86 86) u87 87),Z1292,Z1292⟩,⟨(R u12 Z2251 12),(R (R Z6507 u40 40) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 (R u62 Z3125 62) 63),(R Z7344 u83 83),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1529 96),(R Z5450 u87 87),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2396 u106 106),(R (R Z6745 u68 68) u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4800 u72 72) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5622 u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2652,(R (R Z6894 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3581,Z7736,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z750 79),(R Z5086 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),Z5853,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7064 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,Z7833,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4279 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1331 82),(R (R Z5349 u86 86) u120 120),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2289 u106 106),(R (R Z6604 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u62 Z3194 62),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z465,(R Z4624 u106 106),Z465,Z465⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5492 u87 87) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u40 40),(R Z6809 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3433,(R Z7650 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z679,(R Z4826 u72 72),Z679,Z679⟩,⟨Z1900,(R Z5687 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2731 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,Z7759,Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5111,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z6040 u83 83),Z2135,Z2135⟩,⟨(R u62 Z2982 62),(R Z7113 u92 92),(R u62 Z2982 62),(R u62 Z2982 62)⟩,Z3863⟩⟩,⟨⟨⟨Z259,(R Z4308 u86 86),Z259,Z259⟩,⟨(R u12 Z1397 12),(R Z5386 u86 86),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2340,(R (R Z6649 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z7432 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R Z1763 u106 106),(R Z5529 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2525 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z7677 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z708,(R Z4859 u72 72),Z708,Z708⟩,⟨Z1933,(R (R Z5771 u106 106) u120 120),Z1933,Z1933⟩,⟨(R u62 Z2773 62),Z6990,(R u62 Z2773 62),(R u62 Z2773 62)⟩,⟨Z3708,(R Z7788 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1075 u81 81) u87 87),(R Z5150 u106 106),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2152,(R (R Z6144 u40 40) u104 104),Z2152,Z2152⟩,⟨(R u63 Z3031 63),Z7140,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1264,(R Z5184 u120 120),Z1264,Z1264⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨Z3092,Z7166,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z341 79),Z4432,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1499 u95 95),(R Z5418 u87 87),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2363,(R Z6727 u68 68),Z2363,Z2363⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7588,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4785 u72 72) u86 86),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1820,(R Z5578 u120 120),Z1820,Z1820⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6875 u68 68) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3553,(R (R Z7716 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5073 u86 86) u87 87),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1976 u104 104),Z5828,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7023,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3763,(R (R Z7821 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4256 u86 86) u87 87),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1300,(R Z5328 u86 86),Z1300,Z1300⟩,⟨(R u12 Z2255 12),Z6540,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 Z3140 63),(R Z7351 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4568,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5469 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z6768 u68 68) u83 83),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3375,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4809 u72 72) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5636 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2670 u20 20),Z6899,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3596,Z7743,Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z5092 u87 87),Z758,Z758⟩,⟨Z2087,Z5864,Z2087,Z2087⟩,⟨(R u113 Z2952 113),(R Z7070 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3829,Z7839,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4287 u86 86) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1337 u92 92),(R Z5359 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2293 u76 76),Z6628,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u62 Z3198 62),(R (R Z7389 u83 83) u116 116),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4640 u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1723,(R Z5501 u87 87),Z1723,Z1723⟩,⟨Z2492,(R Z6816 u68 68),Z2492,Z2492⟩,⟨Z3439,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z691,(R Z4832 u72 72),Z691,Z691⟩,⟨Z1912,(R Z5695 u120 120),Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R Z7763 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z935,Z5123,Z935,Z935⟩,⟨Z2140,Z6064,Z2140,Z2140⟩,⟨Z3006,(R (R Z7121 u40 40) u104 104),Z3006,Z3006⟩,Z3873⟩⟩,⟨⟨⟨Z264,(R Z4332 u87 87),Z264,Z264⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5394 u86 86) u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2345,Z6660,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7448,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4716,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z6846 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3503,(R Z7687 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z714,(R (R Z4865 u72 72) u120 120),Z714,Z714⟩,⟨Z1943,Z5777,Z1943,Z1943⟩,⟨(R (R Z2802 u86 86) u120 120),Z6995,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3719,(R Z7795 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1096,(R Z5158 u106 106),Z1096,Z1096⟩,⟨Z2156,(R Z6256 u83 83),Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z7147,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z3987 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1150 u24 24),(R Z5165 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2189,(R Z6304 u92 92),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z291,(R Z4356 u87 87),Z291,Z291⟩,⟨Z1471,(R (R (R Z5400 u86 86) u106 106) u120 120),Z1471,Z1471⟩,⟨(R u62 Z2351 62),Z6688,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 Z3258 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4754 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1798,(R Z5556 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2537 113),(R Z6855 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,Z7695,Z3521,Z3521⟩⟩,⟨⟨Z719,(R (R Z4884 u72 72) u106 106),Z719,Z719⟩,⟨Z1959,(R Z5786 u120 120),Z1959,Z1959⟩,⟨(R u63 Z2814 63),Z7000,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R (R Z7801 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4168,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1283 u81 81),(R (R Z5314 u86 86) u87 87),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2240,(R Z6464 u92 92),Z2240,Z2240⟩,⟨Z3109,(R Z7171 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z375 u40 40),Z4452,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u62 Z1509 62),(R Z5429 u87 87),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R Z6733 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3320,(R Z7602 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z590 12),(R (R (R Z4792 u72 72) u86 86) u106 106),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1828,(R Z5591 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2597 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,Z7725,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z741 15),(R Z5079 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),(R Z5841 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),Z7033,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3773,(R (R Z7826 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4263 u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1312 u18 18),(R Z5336 u86 86),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u12 Z2261 12),Z6556,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3166 127),(R Z7360 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4592,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z5481 u87 87) u106 106),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6781 u68 68) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3394,(R Z7641 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z657 79),(R Z4816 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,(R Z5650 u120 120),Z1886,Z1886⟩,⟨(R u49 Z2705 49),(R Z6923 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5099 u87 87) u120 120),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2121,(R Z5988 u68 68),Z2121,Z2121⟩,⟨Z2961,(R (R Z7100 u40 40) u104 104),Z2961,Z2961⟩,⟨Z3843,(R Z7847 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4297 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R (R Z5375 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2318,(R (R Z6639 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u62 Z3203 62),(R Z7397 u83 83),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨Z502,(R (R Z4664 u106 106) u120 120),Z502,Z502⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨(R Z2505 u104 104),(R Z6830 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3456,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4839 u72 72),Z696,Z696⟩,⟨Z1922,(R Z5705 u120 120),Z1922,Z1922⟩,⟨Z2753,(R Z6974 u92 92),Z2753,Z2753⟩,⟨Z3684,Z7768,Z3684,Z3684⟩⟩,⟨⟨Z1038,Z5132,Z1038,Z1038⟩,⟨Z2145,Z6084,Z2145,Z2145⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7130 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R Z5173 u106 106),Z1236,Z1236⟩,⟨Z2214,Z6320,Z2214,Z2214⟩,⟨Z3071,Z7158,Z3071,Z3071⟩⟩,⟨⟨(R Z298 u86 86),(R Z4361 u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1481,(R Z5406 u86 86),Z1481,Z1481⟩,⟨Z2355,(R Z6718 u68 68),Z2355,Z2355⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z7567 u92 92),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4759 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,(R Z5563 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3533,(R Z7702 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z723,(R Z4890 u72 72),Z723,Z723⟩,⟨Z1969,(R Z5800 u106 106),Z1969,Z1969⟩,⟨(R u63 Z2826 63),Z7012,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3746,Z7811,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4176,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1288,(R (R Z5319 u86 86) u87 87),Z1288,Z1288⟩,⟨(R u12 Z2246 12),(R Z6480 u92 92),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7303 u83 83),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4480,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u62 Z1519 62),(R Z5441 u87 87),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2383,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2383,Z2383⟩,⟨Z3325,(R (R Z7616 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1838,Z5613,Z1838,Z1838⟩,⟨(R u113 Z2632 113),(R Z6889 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7731 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R Z5083 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),(R (R Z5847 u106 106) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),(R Z7058 u83 83),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3810,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4275 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1322 82),(R (R Z5345 u86 86) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2274,(R (R Z6576 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u62 Z3186 62),(R Z7368 u83 83),(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5489 u87 87) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6791 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7646 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z669,(R Z4822 u72 72),Z669,Z669⟩,⟨Z1896,(R Z5673 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2717 49),(R Z6931 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,Z7755,Z3642,Z3642⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5107,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2131 u106 106),(R Z6024 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u62 Z2977 62),(R Z7108 u92 92),(R u62 Z2977 62),(R u62 Z2977 62)⟩,⟨Z3859,Z7851,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z250,(R (R Z4303 u86 86) u120 120),Z250,Z250⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R Z5379 u86 86) u120 120),(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R (R Z1389 u83 83) u92 92) u95 95)⟩,⟨Z2328,(R (R Z6645 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4684 u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),Z5523,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2518 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R Z7673 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z704,(R Z4845 u72 72),Z704,Z704⟩,⟨Z1930,(R Z5768 u106 106),Z1930,Z1930⟩,⟨(R u62 Z2768 62),(R Z6980 u92 92),(R u62 Z2768 62),(R u62 Z2768 62)⟩,⟨Z3703,(R (R Z7780 u40 40) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u87 87),Z5136,(R (R (R Z1071 u81 81) u86 86) u87 87),(R (R (R Z1071 u81 81) u86 86) u87 87)⟩,⟨Z2149,Z6100,Z2149,Z2149⟩,⟨(R u63 Z3023 63),(R Z7134 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1260,Z5179,Z1260,Z1260⟩,⟨Z2223,Z6332,Z2223,Z2223⟩,⟨Z3086,Z7163,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4384,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1495 u95 95),(R (R Z5412 u86 86) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u62 Z2360 62),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3270 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4765 u72 72) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1815,(R (R Z5569 u106 106) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3540,(R (R Z7713 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4898 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1973 u104 104),(R Z5818 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2860,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2860,Z2860⟩,⟨Z3760,(R (R Z7818 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,(R (R Z5323 u86 86) u87 87),Z1294,Z1294⟩,⟨(R u12 Z2252 12),(R (R Z6508 u40 40) u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 (R u62 Z3126 62) 63),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4504 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1532,(R (R Z5451 u87 87) u120 120),Z1532,Z1532⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6746 u68 68),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3352,(R Z7630 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4801 u72 72) u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5632 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R Z5088 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R Z5857 u120 120),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z7066 u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,Z7836,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4280 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1332 82),(R Z5350 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6608,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u62 Z3195 62),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨Z466,Z4628,Z466,Z466⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5495 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2477,Z2477⟩,⟨Z3434,(R Z7651 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z688,(R Z4829 u72 72),Z688,Z688⟩,⟨Z1901,(R Z5689 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2732 113),Z6945,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R Z7760 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z5112 u120 120),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2137,Z6052,Z2137,Z2137⟩,⟨(R u62 Z2984 62),(R Z7114 u92 92),(R u62 Z2984 62),(R u62 Z2984 62)⟩,Z3864⟩⟩,⟨⟨⟨Z261,(R Z4316 u87 87),Z261,Z261⟩,⟨Z1398,(R (R Z5387 u86 86) u120 120),Z1398,Z1398⟩,⟨Z2342,(R (R Z6651 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z7433 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4709 u120 120),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R Z6842 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R Z7683 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z710,(R Z4860 u72 72),Z710,Z710⟩,⟨Z1934,(R Z5772 u106 106),Z1934,Z1934⟩,⟨Z2776,Z6992,Z2776,Z2776⟩,⟨Z3710,Z7789,Z3710,Z3710⟩⟩,⟨⟨Z1084,Z5153,Z1084,Z1084⟩,⟨Z2153,Z6156,Z2153,Z2153⟩,⟨(R u63 Z3036 63),Z7141,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1267,(R Z5187 u120 120),Z1267,Z1267⟩,⟨Z2235,(R (R Z6423 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3093,(R Z7167 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),Z4436,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1500,(R Z5421 u87 87),Z1500,Z1500⟩,⟨(R u62 Z2364 62),(R (R Z6728 u68 68) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7590 u40 40) u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u12 Z582 12),(R (R Z4786 u72 72) u86 86),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1821,(R Z5581 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2575 113),(R Z6876 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3555,(R (R Z7717 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z735 15),(R Z5074 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z5835 u120 120),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),Z7026,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3764,(R (R Z7822 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4257 u86 86),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1301,(R Z5330 u86 86),Z1301,Z1301⟩,⟨(R u12 Z2257 12),(R (R Z6543 u40 40) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u127 Z3162 127),(R Z7352 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5470 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2401,Z2401⟩,⟨Z3378,(R Z7637 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨(R Z2671 u20 20),Z6900,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5093 u87 87),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2099,(R Z5869 u120 120),Z2099,Z2099⟩,⟨(R u113 Z2953 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3830,(R Z7840 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4288 u86 86) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z5360 u86 86) u120 120),Z1341,Z1341⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6631 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u62 Z3199 62),(R Z7390 u83 83),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4652 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1729,(R (R Z5503 u87 87) u120 120),Z1729,Z1729⟩,⟨(R Z2501 u104 104),(R (R Z6818 u68 68) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3451,(R Z7663 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z692,(R Z4833 u72 72),Z692,Z692⟩,⟨Z1913,(R Z5699 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z6968 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7764,Z3665,Z3665⟩⟩,⟨⟨(R Z940 u20 20),(R Z5124 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2141,Z6068,Z2141,Z2141⟩,⟨(R (R Z3012 u106 106) u126 126),Z7123,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3874⟩⟩,⟨⟨⟨Z267,(R Z4336 u87 87),Z267,Z267⟩,⟨Z1447,(R Z5395 u86 86),Z1447,Z1447⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4721 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1789,Z5547,Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R Z6847 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,Z7688,Z3505,Z3505⟩⟩,⟨⟨Z715,(R Z4866 u72 72),Z715,Z715⟩,⟨Z1944,Z5779,Z1944,Z1944⟩,⟨(R (R (R Z2803 u86 86) u120 120) u126 126),Z6996,(R (R (R Z2803 u86 86) u120 120) u126 126),(R (R (R Z2803 u86 86) u120 120) u126 126)⟩,⟨Z3721,Z7796,Z3721,Z3721⟩⟩,⟨⟨(R (R Z1097 u18 18) u24 24),Z5159,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2157,(R Z6272 u83 83),Z2157,Z2157⟩,⟨(R u127 Z3050 127),Z7148,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z3988 u72 72) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25662 ok25662)
