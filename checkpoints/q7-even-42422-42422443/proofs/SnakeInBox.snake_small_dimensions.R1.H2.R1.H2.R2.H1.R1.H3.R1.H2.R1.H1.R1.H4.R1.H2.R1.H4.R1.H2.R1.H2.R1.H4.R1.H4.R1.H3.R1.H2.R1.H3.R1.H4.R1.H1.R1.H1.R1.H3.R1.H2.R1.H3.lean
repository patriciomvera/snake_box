import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36807 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105473) (lf 8560117987306438590472) (lf 90117)) (node (lf 33537050976269) (lf 1080971124630487086) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 12885688384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 891817738975625228) (lf 843811) (lf 843811))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 6789140490831622602772) (lf 79791760533807327459983364)) (node (lf 6509830161) (lf 9664462864) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504451858438) (lf 105559559241780) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16712016073) (lf 1004411579561197604) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892968591) (lf 3440975) (lf 7748479277853414228004) (lf 13892968591)) (node (lf 10994736881380117200906) (lf 7084369463003828371480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714383) (lf 1135012667535917120) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 909824987639660594) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691175955) (lf 878287698908119056) (lf 8707773033276978577468) (lf 3691175955)) (node (lf 31339772796951) (lf 7896134290838605381660) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 105015977697340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 1044946171204460618) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335435) (lf 17248952513) (lf 6051198665889813790732) (lf 1335435)) (node (lf 103914654638229) (lf 107214598307894) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 16107044940) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 1062926485121916940) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3359023) (lf 7305712375291212873748) (lf 2885804043)) (node (lf 1400995) (lf 900799096754339856) (lf 1400995) (lf 1400995)) (node (lf 7047028745) (lf 6443139124) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 1004396186532397094) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187981) (lf 3490139) (lf 6936777503711955402790) (lf 1187981)) (node (lf 16040452267) (lf 1116976278525280280) (lf 16040452267) (lf 16040452267)) (node (lf 63228026200147) (lf 963883575726948428) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 1004411580903374904) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301641) (lf 10469269532) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1062970471157170268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 270359) (lf 13087014996) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 14630518874) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3440955) (lf 8117459186528457113620) (lf 15944059559947)) (node (lf 11745419399) (lf 702645110390882328) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063703115) (lf 100062001201206) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 138554573168874) (lf 990883183862710310) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12013756563) (lf 3211625) (lf 8707691962986127622194) (lf 12013756563)) (node (lf 63225610018867) (lf 113260167282716) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241820693) (lf 138546787385420) (lf 6241820693) (lf 6241820693)) (node (lf 7986896951) (lf 909832140706365500) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805780629) (lf 12482723875) (lf 10805780629) (lf 10805780629)) (node (lf 11511308769138242387992) (lf 14362001460) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725987057693) (lf 909801897895477256) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 6051198663690790535176) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 11208302727) (lf 3326229) (lf 7453331359479384997900) (lf 11208302727)) (node (lf 1564827) (lf 684626314640162832) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 837769590141796404) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1044957719029415956) (lf 1908841) (lf 1908841))) (node (node (lf 85771571798148) (lf 3293509) (lf 7453250307880231714852) (lf 85771571798148)) (node (lf 1515685) (lf 131951596797976) (lf 1515685) (lf 1515685)) (node (lf 51132458688525) (lf 900825484228100160) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 945860936517435434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 8117459206319666413624) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 7379562406379015110684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868569) (lf 138546787385428) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259417144) (lf 945864779774967878) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 14362632278) (lf 10537361555) (lf 10537361555)) (node (lf 67623924883483) (lf 105565599039546) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 1004384090159480844) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8707601867903835865096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 286727) (lf 8658067521) (lf 7748479262460251439112) (lf 286727)) (node (lf 85837127537679366701088780) (lf 105564055535668) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 13422395464) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 909804096918732812) (lf 1925349) (lf 1925349))) (node (node (lf 10268778631) (lf 3309861) (lf 8117306064141126238228) (lf 10268778631)) (node (lf 12953329821) (lf 819734300642934800) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986823) (lf 109957605818420) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 945860936114782244) (lf 7315742763) (lf 7315742763))) (node (node (lf 18143082815497) (lf 3162451) (lf 7748524313849688014884) (lf 18143082815497)) (node (lf 1053944579064422562) (lf 9150404799263056248856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174932113) (lf 109957605851208) (lf 16174932113) (lf 16174932113)) (node (lf 1974505) (lf 990889780932476978) (lf 1974505) (lf 1974505))) (node (node (lf 10268893319) (lf 107212047810576) (lf 8560280145480326545468) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 85768350105628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 127556167467103) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 1062972121162809418) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 7305577262904345001996) (lf 7158066364012550996100)) (node (lf 121508719763613) (lf 1080973874818842696) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730652) (lf 13825212494) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 860261) (lf 1004392886789505044) (lf 860261) (lf 860261))) (node (node (lf 5033517067) (lf 3162419) (lf 7305739396888977145876) (lf 5033517067)) (node (lf 1315106070263537698) (lf 927820694518611984) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 13490512009) (lf 1135024762163740724) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 860288695038050342) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1543675923) (lf 3375457) (lf 8707755006783841157158) (lf 1543675923)) (node (lf 96218744414351) (lf 83569326850072) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470404365078758055954) (lf 119852807913548) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980582643) (lf 945860937456959544) (lf 16980582643) (lf 16980582643))) (node (node (lf 10330320810210796666888) (lf 107212853116956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 1004400582565707784) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 1062977062656868447) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 6936723446222775697420) (lf 11074183301)) (node (lf 221199) (lf 117660831187030) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 16643981408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1004411578487455764) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 3350935) (lf 8707773011286746021908) (lf 42333143965709)) (node (lf 15503515783) (lf 95667712540696) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063694858) (lf 100062001266742) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211023) (lf 1044957720237375526) (lf 7584211023) (lf 7584211023))) (node (node (lf 29138736029715) (lf 3195245) (lf 8117459203021131530290) (lf 29138736029715)) (node (lf 63225878437907) (lf 10469769244) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672278) (lf 1080977167783460942) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 990896933999181884) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 13087801408) (lf 12416458905) (lf 12416458905)) (node (lf 12416639129) (lf 16643981364) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 1004418174752014344) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980353213) (lf 7305577260705321746440) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 8560181039900245147660) (lf 11208417415)) (node (lf 1826967) (lf 702640713149677584) (lf 1826967) (lf 1826967)) (node (lf 1459212463857270788) (lf 100062001020980) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 108807751488355205487820872) (lf 860278799299035172) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154255887) (lf 3227975) (lf 7305712384087305895972) (lf 3154255887)) (node (lf 15637880997) (lf 7084333434206809341976) (lf 15637880997) (lf 15637880997)) (node (lf 7315496973) (lf 963875879145537600) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132323242088) (lf 1044957720505810986) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 3539321) (lf 8560199078488010473528) (lf 86321931657349)) (node (lf 33538661834789) (lf 9150449837458353291292) (lf 33538661834789) (lf 33538661834789)) (node (lf 16644751512) (lf 1080981565830070358) (lf 16644751512) (lf 16644751512)) (node (lf 16712130745) (lf 1004423676470984774) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627475) (lf 1335392) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 860278797688422412) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8560054936911655288840) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138821) (lf 8657969249) (lf 8117459179931387346952) (lf 1138821)) (node (lf 85837127663781805736230924) (lf 13086916660) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 131954818023496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 1004418175020449804) (lf 1925351) (lf 1925351))) (node (node (lf 10268844169) (lf 3227943) (lf 6789149498030877360148) (lf 10268844169)) (node (lf 864779649611399312) (lf 1134986279256490000) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7896134315035445444742) (lf 119852807847988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 990882084351082532) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224996691971784712) (lf 3342675) (lf 8117477209723059650596) (lf 1224996691971784712)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 131955221397648) (lf 109957605916744) (lf 131955221397648) (lf 131955221397648)) (node (lf 8255332435) (lf 1044957721042681906) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 8560280150977884684358) (lf 14429642899)) (node (lf 135802102669491) (lf 981870487116922908) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 860268901815189512) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1044950569250971730) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8707529812508821061644) (lf 2483101701)) (node (lf 121508719730829) (lf 119859854393420) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 14630469716) (lf 1564735) (lf 1564735)) (node (lf 827429) (lf 860280997248581652) (lf 827429) (lf 827429))) (node (node (lf 13624254603) (lf 3424565) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 125355399856260) (lf 981863890047156240) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012041) (lf 138546787385396) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408012) (lf 891817740720455718) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3422773267) (lf 3490145) (lf 6936804527508742930474) (lf 3422773267)) (node (lf 1974447) (lf 1116976278525444120) (lf 1974447) (lf 1974447)) (node (lf 120410953375891) (lf 117654187327564) (lf 120410953375891) (lf 120410953375891)) (node (lf 16913465586) (lf 1044940129259290680) (lf 16913465586) (lf 16913465586))) (node (node (lf 10330428900450345582600) (lf 11678277678) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 138550143057966) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 1004403881100640264) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 6567671468958578475016) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 7305712370893166362636) (lf 1543577607)) (node (lf 86441664369572614215221262) (lf 1135039060579942512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 138555109113976) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 945860935041040404) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3473729) (lf 8560280123490093989908) (lf 9887797112474035109892)) (node (lf 11208532105) (lf 105563317338136) (lf 11208532105) (lf 11208532105)) (node (lf 981897982089117834) (lf 9150666024534118629430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1004400584847409194) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 3285391) (lf 8707854092572713254962) (lf 29139004497941)) (node (lf 92487031319405306755432466) (lf 783712100559470620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134423) (lf 9150548944137946316878) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 1044940129527726140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378259) (lf 622627) (lf 1946378259) (lf 1946378259)) (node (lf 16711688377) (lf 109963377180726) (lf 16711688377) (lf 16711688377)) (node (lf 16913244378) (lf 1044940126038065160) (lf 16913244378) (lf 16913244378)) (node (lf 1056879) (lf 6567779555349635563528) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1122313) (lf 3490077) (lf 8117513225325939146764) (lf 1122313)) (node (lf 2214830105) (lf 100065222246416) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 102260219002932) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 860285396368900132) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301985295) (lf 3162443) (lf 8560090981101837107236) (lf 5301985295)) (node (lf 1908873) (lf 864774695634239512) (lf 1908873) (lf 1908873)) (node (lf 43435743043599) (lf 7896134310629814681664) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 860288695843356722) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83572884127876) (lf 3391869) (lf 8560280143281303289912) (lf 83572884127876)) (node (lf 33538930286613) (lf 8043681221830785957916) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1117012562409160794) (lf 1794139) (lf 1794139)) (node (lf 2040041) (lf 1062958376529264710) (lf 2040041) (lf 2040041))) (node (node (lf 14698373275) (lf 16644333688) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 8117369107938839773192) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138823) (lf 17249050865) (lf 8560235080896750436360) (lf 1138823)) (node (lf 103914386186381) (lf 10939531316) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900736126696767540) (lf 688204) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 6936741465019331723284) (lf 7379382255801213173892)) (node (lf 352291) (lf 837748701165731856) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 113256140750900) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1044957720103157796) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 3490135) (lf 8560235096289913225252) (lf 9731940489)) (node (lf 11142328850567594852366) (lf 9150449835259330035736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 981894676372734024) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 860290895269298232) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 8707854105766852788298) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 11677368366) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 738665112055087112) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1062972121699680338) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 106501) (lf 3482023) (lf 7305649320498383061004) (lf 106501)) (node (lf 8117414157133615939724) (lf 1080977173353726030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 16912449620) (lf 516143) (lf 516143)) (node (lf 1941733) (lf 828743699524943892) (lf 1941733) (lf 1941733))) (node (node (lf 13624369291) (lf 3211577) (lf 7748479269057321205780) (lf 13624369291)) (node (lf 10847144912193109418018) (lf 6715317487938654404632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829174317131) (lf 864791190456238134) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104396091621) (lf 945860936248999974) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3228003) (lf 6936804531906789441586) (lf 12013707411)) (node (lf 16174817425) (lf 102265050841116) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 119853210615884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1062972119954849848) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 1597492) (lf 10268893321) (lf 10268893321)) (node (lf 66524279119897) (lf 13422362676) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 891817738707189768) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598973) (lf 7453115184498247565320) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4764917767) (lf 3490065) (lf 7453313345080875483148) (lf 4764917767)) (node (lf 1564833) (lf 6862873421732043227152) (lf 1564833) (lf 1564833)) (node (lf 17248559289) (lf 95662612316206) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 990873288258060308) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3178821) (lf 7305658340891777351716) (lf 702640716170477700)) (node (lf 1908903) (lf 10201235480) (lf 1908903) (lf 1908903)) (node (lf 6241755211) (lf 981886979388637242) (lf 6241755211) (lf 6241755211)) (node (lf 16040943791) (lf 891817740988891178) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 3482023) (lf 8117414170323392626744) (lf 46732801187861)) (node (lf 837769598262853778) (lf 85768349843484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116066455) (lf 117654187327572) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1062972120223285308) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 13826023502) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 12214599734) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1062924286098661384) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 7453223270889304653832) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133315338245) (lf 3440927) (lf 8707908114877520871436) (lf 40133315338245)) (node (lf 2214797329) (lf 9664299024) (lf 2214797329) (lf 2214797329)) (node (lf 56630687883271) (lf 927847081589604404) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 860290893927120932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222795) (lf 3342667) (lf 7748461263454904713252) (lf 11745222795)) (node (lf 58827831894059) (lf 1080947480969248792) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1135012667535818816) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 891817741525762098) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910035) (lf 3441023) (lf 8560181066288524214332) (lf 1677910035)) (node (lf 11363446580124630417428) (lf 963856087936237596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398212635) (lf 122606552866852) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018041) (lf 1004418179181199434) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537051025421) (lf 16913031292) (lf 33537051025421) (lf 33537051025421)) (node (lf 7010609527555859234970) (lf 113262583201856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 828739303625916428) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 7305739390291907379208) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155653) (lf 8658067577) (lf 8707691939896383438856) (lf 155653)) (node (lf 51129237020685) (lf 107214597963828) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187))) (node (node (lf 9740205138888510980100) (lf 3195173) (lf 6936714443421567451156) (lf 9740205138888510980100)) (node (lf 6510092321) (lf 131951059927056) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511622) (lf 1080969471201902644) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9150666052579048063176) (lf 909832139095752740) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 8117414159328276348964) (lf 7600842263877932630150)) (node (lf 102816082649227) (lf 819738700702728216) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 945860937054306354) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838659603) (lf 9663963152) (lf 8117513251714218213436) (lf 5838659603)) (node (lf 31339772698647) (lf 927827291588378652) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 122608834625599) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1044957722653294666) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597579) (lf 1157563659344281792) (lf 6124985642184786214924) (lf 1597579)) (node (lf 121506840682645) (lf 1080971125167358006) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472861) (lf 16643981388) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 1062972117002059788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033287691) (lf 3440943) (lf 8560090972305744085012) (lf 5033287691)) (node (lf 1466531) (lf 963849490866470928) (lf 1466531) (lf 1466531)) (node (lf 1646791) (lf 131948912214068) (lf 1646791) (lf 1646791)) (node (lf 9224444023324234301610) (lf 860285396503117862) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187977) (lf 3244381) (lf 6936804525309719674918) (lf 1187977)) (node (lf 11745419407) (lf 927825091759816728) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 981897974504865868) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 909832140437930040) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 10940022812) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 11677564974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 860280996443275272) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 1062970465587028060) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 8707601870102859120652) (lf 10000343173)) (node (lf 270351) (lf 131954482479188) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1004406080929234964) (lf 7986815079) (lf 7986815079))) (node (node (lf 42332338626571) (lf 3506491) (lf 8560181044298291658772) (lf 42332338626571)) (node (lf 15503581351) (lf 702645111196188696) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500821782538) (lf 927841585239539766) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 138554371817700) (lf 1004423674323501094) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161240211) (lf 3309929) (lf 8117414167024857743410) (lf 14161240211)) (node (lf 63225878454323) (lf 10469670940) (lf 63225878454323) (lf 63225878454323)) (node (lf 1531274456545771540) (lf 963883575726997582) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 7986667575) (lf 909830485197799484) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 12483584058) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 14630469684) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 1004413776705437704) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050813) (lf 6567707497755597504520) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 8117414146134136815628) (lf 13355786375)) (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 5704884297) (lf 864791188308672564) (lf 5704884297) (lf 5704884297)) (node (lf 66528037642343) (lf 1062954525352886292) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3342661) (lf 8560054952304818077732) (lf 1171471)) (node (lf 1351817) (lf 136349643374616) (lf 1351817) (lf 1351817)) (node (lf 59928551710733) (lf 900825485033406528) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 990896932791222314) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 8560181064089500958776) (lf 83418980840616371454885892)) (node (lf 33538930286643) (lf 864776895999770652) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711753881) (lf 981902372954128470) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756508728) (lf 1004418178912763974) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10537361547) (lf 14362894422) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 109963645616186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 860277698176778252) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 6789149491433807593480) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155659) (lf 8658034801) (lf 8117414143935113560072) (lf 155659)) (node (lf 85837127663781805736280084) (lf 10939367476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 13422461000) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 1004413776973873164) (lf 1990885) (lf 1990885))) (node (node (lf 13490004103) (lf 3326245) (lf 8560027921910960783380) (lf 13490004103)) (node (lf 10805780625) (lf 837748699420852240) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 1135017065582231604) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 945846088077295652) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035172900632860393480) (lf 3195219) (lf 8117459195324550135844) (lf 10035172900632860393480)) (node (lf 1053937981793255562) (lf 7084387477402337886232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174882961) (lf 927851480038883400) (lf 16174882961) (lf 16174882961)) (node (lf 2105585) (lf 1004423675128807474) (lf 2105585) (lf 2105585))) (node (node (lf 12282175639) (lf 107212048072720) (lf 8707854098070271393852) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 1080949679992766492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 860264503768612872) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 990907379560972370) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7453151215494289850380) (lf 1089541)) (node (lf 103914386137229) (lf 5637767203) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 136353267253326) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 860278798225293332) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3195187) (lf 7453313349478921994260) (lf 9597722763)) (node (lf 1315106069256880132) (lf 79171280338960) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147913) (lf 119853210615860) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 1004403883113906214) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812111379) (lf 3408225) (lf 8560199068592405823526) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 1080947480969510936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469814947858) (lf 6443139148) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16980582629) (lf 1004418177973239864) (lf 16980582629) (lf 16980582629))) (node (node (lf 10330428900450345598996) (lf 107212853313564) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 11677728814) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294605) (lf 828737102455177224) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227553884) (lf 1062977070374420584) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 738671712145571973) (lf 3244301) (lf 7305658327697637818380) (lf 738671712145571973)) (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 16912449632) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 909832138022010900) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3375425) (lf 8117513229723985657876) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 10200973336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 963870382258569270) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1062940778773078054) (lf 7584210991) (lf 7584210991))) (node (node (lf 46730922074131) (lf 3244397) (lf 8560181060790966075442) (lf 46730922074131)) (node (lf 92484965266054652776169490) (lf 131951865233436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248573974) (lf 8043744299713359953998) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 990895278490615868) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393353) (lf 13422362659) (lf 12416393353) (lf 12416393353)) (node (lf 16711622839) (lf 16912449588) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983244) (lf 990896930509520904) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104127525053) (lf 8117233999950018412552) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 8117477196528920117260) (lf 13355901063)) (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 1459221259950292996) (lf 1116992771199516724) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 13282196226605860044900) (lf 1004393987374891044) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301739535) (lf 3260743) (lf 7453286336677250744356) (lf 5301739535)) (node (lf 15637717129) (lf 9150368770466037219352) (lf 15637717129) (lf 15637717129)) (node (lf 59929625468941) (lf 105559559340096) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657386792662171752) (lf 1062954526829281322) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702645114753925252) (lf 3187075) (lf 8707773031077955321912) (lf 702645114753925252)) (node (lf 33538661834773) (lf 9298023790048298139676) (lf 33538661834773) (lf 33538661834773)) (node (lf 136353804779672) (lf 1135024762163822678) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712130793) (lf 1044943978019749958) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111123) (lf 1597536) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 119859250413626) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 747674510333100044) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 6936777487219280986120) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 8657969217) (lf 8707754990291166740488) (lf 1204357)) (node (lf 86322065875085) (lf 117660831105076) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 136352864600136) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 990896930777956364) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3309863) (lf 6936723450620822208532) (lf 110511187435657)) (node (lf 1335331) (lf 7084369458605781860368) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 6443073588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1004423674189283364) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224996691971768328) (lf 3424597) (lf 8560199067492894195748) (lf 1224996691971768328)) (node (lf 25841409253391) (lf 864774696976515096) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107815056) (lf 1135017065582329928) (lf 16107815056) (lf 16107815056)) (node (lf 8255332403) (lf 1062954527366152242) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159239) (lf 702645107102547992) (lf 8707908146763358076998) (lf 12282159239)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 666607518017028104) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 1044957723190165586) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 73733) (lf 3293443) (lf 6125057699778824273932) (lf 73733)) (node (lf 6936696433977169445004) (lf 13087014988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 786516) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1004396185324437524) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3359031) (lf 8707691946493453205524) (lf 11476787339)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 837769591349788726) (lf 15638012041) (lf 15638012041)) (node (lf 13429788191944845590604) (lf 1004411579695415334) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570453523) (lf 3514795) (lf 8560136020396645777450) (lf 5570453523)) (node (lf 1581201) (lf 95667980976156) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 1080981565829988428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16644980964) (lf 1044936275599810616) (lf 16644980964) (lf 16644980964))) (node (node (lf 84122774184073) (lf 13087653934) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 12214255668) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 860290892048072712) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025498287898684) (lf 6789032397843495747592) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 8117369110137863028748) (lf 2617319431)) (node (lf 1319067) (lf 5756068777307456864272) (lf 1319067) (lf 1319067)) (node (lf 12953559201) (lf 819750793317351470) (lf 12953559201) (lf 12953559201)) (node (lf 15638257831) (lf 945837291984273428) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3506497) (lf 8707854076080038838292) (lf 86321394720907)) (node (lf 15637733541) (lf 109961363914776) (lf 15637733541) (lf 15637733541)) (node (lf 1053955576127045770) (lf 7379562422871689527354) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 860288695306485802) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190542357) (lf 3375473) (lf 7305757431078695960632) (lf 46731190542357)) (node (lf 92487031319406406267060242) (lf 819740897712701468) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16577650887) (lf 981897974907617358) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 1044957721713770556) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378251) (lf 1335372) (lf 1946378251) (lf 1946378251)) (node (lf 136902151184537) (lf 12214435894) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832844956) (lf 1044909887320743944) (lf 14832844956) (lf 14832844956)) (node (lf 1056863) (lf 6789140484234552836104) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 8560235083095773691916) (lf 13745036271623)) (node (lf 2214830097) (lf 102264245534736) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 1135009369000722484) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 1004400584444756004) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9731956875) (lf 3195211) (lf 8707664933691781955620) (lf 9731956875)) (node (lf 1044936279761125512) (lf 83567984410648) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12322920488879339945998) (lf 963875879145603136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 1004403883919212594) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771907383428) (lf 3416479) (lf 8707854095871248138296) (lf 85771907383428)) (node (lf 31339638464533) (lf 900805693824106524) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 1135026961187078234) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 1062958370959122502) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 801717705861644300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 8560090965708674318344) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 8560280116893024223240) (lf 1204359)) (node (lf 121506572230797) (lf 13087014964) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227950108) (lf 14362001484) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3244331) (lf 7305676346494193844244) (lf 1138699)) (node (lf 417827) (lf 864770298930003984) (lf 417827) (lf 417827)) (node (lf 7047028807) (lf 1135020364117164084) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 1062954526426628132) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 3539287) (lf 8707809048879858073636) (lf 9731940489)) (node (lf 11142328850567594819598) (lf 9298023787849274884120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 1080973869248675912) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990867) (lf 1004406083345154104) (lf 1990867) (lf 1990867))) (node (node (lf 1253401) (lf 837753097467224088) (lf 8707908148962381332554) (lf 1253401)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1004392885984198664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 1044956072647655516) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 7453223273088327909388) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 119852807913507) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 14362083414) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 860288693830090772) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3277113) (lf 8117414150532183326740) (lf 13624500363)) (node (lf 10847144907794593103878) (lf 7084252369413516525592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435877294091) (lf 9150449851752004452406) (lf 43435877294091) (lf 43435877294091)) (node (lf 1135039063399416036) (lf 945847187588923430) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 3309923) (lf 7305739413381651562546) (lf 14161191059)) (node (lf 131954281660560) (lf 105563585773596) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1135026961187029068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 891817742196850748) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416393367) (lf 12214255651) (lf 12416393367) (lf 12416393367)) (node (lf 66524816023577) (lf 622644) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 891787499385962504) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 8117197971152999383048) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 8117396131735627300876) (lf 4765048839)) (node (lf 1826977) (lf 7084234350616960499728) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 95663149187118) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 3195205) (lf 7748380198661611896868) (lf 79174300680324)) (node (lf 12416508041) (lf 117657945423896) (lf 12416508041) (lf 12416508041)) (node (lf 7315497035) (lf 102261024522298) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 1004411579963850794) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 8560136028093227171896) (lf 83417800140907063963435012)) (node (lf 1089973376620322978) (lf 1080949679992504348) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 1135024762163740756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623464) (lf 909835989198389318) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 6107127827) (lf 688163) (lf 6107127827) (lf 6107127827)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 16913244316) (lf 1062972116733624328) (lf 16913244316) (lf 16913244316)) (node (lf 974959) (lf 7748371176069194350600) (lf 974959) (lf 974959)))) (node (node (node (lf 40133852209157) (lf 3473695) (lf 6125057704176870785044) (lf 40133852209157)) (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854519879) (lf 105558753935412) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16712016101) (lf 1004406082002976804) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892706443) (lf 3391821) (lf 8117396144929766834212) (lf 13892706443)) (node (lf 10994520702000933650442) (lf 1116976278525083672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893197967) (lf 8043744292016778559552) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 891810589130145842) (lf 1974511) (lf 1974511))) (node (node (lf 1677910023) (lf 3473791) (lf 8707755018878469062716) (lf 1677910023)) (node (lf 11363464594523139899412) (lf 981870486714155036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 50033349713947) (lf 105014367084580) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712016057) (lf 990902975072010314) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888187405) (lf 107214061076526) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 12885590080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 1004403881369075724) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 7453313342881852227592) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 90119) (lf 8658067569) (lf 7305757404690416893960) (lf 90119)) (node (lf 51131384569877) (lf 107214866432052) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (node (lf 13060808272824844976162) (lf 1004411577950584844) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 9740205143286557491204) (lf 3227941) (lf 7453223277486374420500) (lf 9740205143286557491204)) (node (lf 10805813401) (lf 136349106503696) (lf 10805813401) (lf 10805813401)) (node (lf 118211393167559) (lf 1116998268757737524) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 909817291058266148) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3490127) (lf 8560136017098110894116) (lf 1187857)) (node (lf 129204361715851) (lf 8043600154838469885976) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932169) (lf 109956800544840) (lf 16174932169) (lf 16174932169)) (node (lf 1974509) (lf 1004418177570586674) (lf 1974509) (lf 1974509))) (node (node (lf 5838921751) (lf 10939924496) (lf 8560235109484052758588) (lf 5838921751)) (node (lf 30239992635415) (lf 963856087936303132) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 122610311200831) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1062960575552520266) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 3162371) (lf 6789068428839538032652) (lf 1335443)) (node (lf 103914654638221) (lf 1080971125435793466) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365660) (lf 16912449612) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 860277698713649172) (lf 1876069) (lf 1876069))) (node (node (lf 2885902347) (lf 3457327) (lf 8707664924895688933396) (lf 2885902347)) (node (lf 1351717) (lf 79171280273424) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 138546787287092) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 801731999512805414) (lf 1941613) (lf 1941613))) (node (node (lf 1319057) (lf 3277149) (lf 8560136018197622521894) (lf 1319057)) (node (lf 16040452263) (lf 927825092565123096) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 113256140750924) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 909828286174543928) (lf 16846315699) (lf 16846315699))) (node (node (lf 31338296188949) (lf 13087506460) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 113261375242286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 860285394489851912) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889492573) (lf 1062972122370768988) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 6567788564747913576460) (lf 10000375941)) (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 138553095848026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 891817739512496148) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559941) (lf 3244349) (lf 8117477200926966628372) (lf 15944059559941)) (node (lf 12282290311) (lf 8855139800492854706200) (lf 12282290311) (lf 12282290311)) (node (lf 12175328513094859710474) (lf 963870381587464246) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 138554573168868) (lf 1044940128051331110) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14161436819) (lf 3342697) (lf 8560136024794692288562) (lf 14161436819)) (node (lf 32439284424723) (lf 117658213859356) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 945860937725395004) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393365) (lf 13087752250) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 786484) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995575837) (lf 945860934235734024) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980484317) (lf 6789068426640514777096) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 8560136003903971360780) (lf 11208351879)) (node (lf 1237135) (lf 702640710196887568) (lf 1237135) (lf 1237135)) (node (lf 6778691661) (lf 900819985864507444) (lf 6778691661) (lf 6778691661)) (node (lf 66528037642341) (lf 1062930883168428052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973579) (lf 3162439) (lf 6789203550022498926628) (lf 1140973579)) (node (lf 1908901) (lf 138548666662936) (lf 1908901) (lf 1908901)) (node (lf 7315628109) (lf 9298059838636526469184) (lf 7315628109) (lf 7315628109)) (node (lf 62129856946281) (lf 1004423674591936554) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 8707755016679445807160) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 8043645193033766928412) (lf 31339638579237) (lf 31339638579237)) (node (lf 16644751560) (lf 8855419057754612645974) (lf 16644751560) (lf 16644751560)) (node (lf 16712130793) (lf 990900782491205702) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 14631067738) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 12482871354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 738667311078342668) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 6789167505832317108232) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 9518673074317735018500) (lf 8658034785) (lf 8560136001704948105224) (lf 9518673074317735018500)) (node (lf 85837127663781805736280076) (lf 13086851124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 119860189937736) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163))) (node (node (lf 10268778629) (lf 3162407) (lf 8707601874500905631764) (lf 10268778629)) (node (lf 12953329817) (lf 864770297587728400) (lf 12953329817) (lf 12953329817)) (node (lf 118211393151111) (lf 5637767220) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 1004418176631062564) (lf 8255266859) (lf 8255266859))) (node (node (lf 1224988445433233416) (lf 3277139) (lf 8560181053094384680996) (lf 1224988445433233416)) (node (lf 1053944578863022218) (lf 837753099212242968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16107815112) (lf 963880277192114248) (lf 16107815112) (lf 16107815112)) (node (lf 1990771) (lf 1044940128856637490) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 981891930814890000) (lf 8707908141265799938108) (lf 14429659287)) (node (lf 101717107957927) (lf 1134992876326518812) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 630578720997998600) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 990907373118521426) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3227907) (lf 8117234002149041668108) (lf 872488965)) (node (lf 121506572181645) (lf 13086916684) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198940) (lf 138552290541646) (lf 138551150198940) (lf 138551150198940)) (node (lf 893029) (lf 747678908379611156) (lf 893029) (lf 893029))) (node (node (lf 10403029131) (lf 3227955) (lf 7748461254658811691028) (lf 10403029131)) (node (lf 10773348927598900822020) (lf 8043744265628499492880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1908937) (lf 1135026961187029044) (lf 1908937) (lf 1908937)) (node (lf 13429788193594314408036) (lf 860290894061338662) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3440993) (lf 8707908129171172032550) (lf 3422724115)) (node (lf 1581231) (lf 981868288093667352) (lf 1581231) (lf 1581231)) (node (lf 12470512453668838203410) (lf 138546787287116) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 138555110080740) (lf 990896933730746424) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10330428896601853558792) (lf 85768349704220) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 131953073193006) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 860288693024784392) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553852) (lf 5460866824533992112136) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1105927) (lf 3293453) (lf 8560054939110678544396) (lf 1105927)) (node (lf 778263) (lf 1080983770423492698) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000833945388945089052676) (lf 3408193) (lf 8560235087493820203028) (lf 81000833945388945089052676)) (node (lf 1368229) (lf 100065759117336) (lf 1368229) (lf 1368229)) (node (lf 120410416439435) (lf 8855401025763917086774) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004465171) (lf 3309933) (lf 8707755013380910923826) (lf 29139004465171)) (node (lf 92487031319406406334308386) (lf 136349911810076) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134471) (lf 963883576398102606) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 1004423675799896124) (lf 16577880279) (lf 16577880279))) (node (node (lf 6789122479188201341064) (lf 13423108168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 102266795671606) (lf 136901614297241) (lf 136901614297241)) (node (lf 105181121517887267174711324) (lf 990866691188293640) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872513899808129212) (lf 8559955857719852957704) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 8560199054298754662412) (lf 13356032135)) (node (lf 8191210140627507527822) (lf 95667175669776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221260487163908) (lf 864793387331960884) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13282160193960349040712) (lf 860280998322323492) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5301723147) (lf 3293511) (lf 7748434241857140441124) (lf 5301723147)) (node (lf 1515657) (lf 819738698689445912) (lf 1515657) (lf 1515657)) (node (lf 12249124504285601153036) (lf 1135012667535753280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723052) (lf 1062942977796333610) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 702645114753925252) (lf 3219847) (lf 8117513249515194957880) (lf 702645114753925252)) (node (lf 29140480991253) (lf 900805692481929244) (lf 29140480991253) (lf 29140480991253)) (node (lf 136353804779672) (lf 9150666042126304673878) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712130745) (lf 1044943972181205062) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 12483035194) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922204) (lf 1004393985764278284) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 7305712368694143107080) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335429) (lf 8657838145) (lf 8560199052099731406856) (lf 1335429)) (node (lf 103914386186389) (lf 119852807651363) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 138551887888456) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547))) (node (node (lf 13490069641) (lf 3326247) (lf 8117315071340380995604) (lf 13490069641)) (node (lf 303139) (lf 7896026197850478526480) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 138546787221556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1044940127917113380) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 3408215) (lf 8707773020082839044132) (lf 9731956877)) (node (lf 61026049810471) (lf 864774697781821464) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955221397648) (lf 8043744296414825070664) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 1062947375842844722) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 10200834072) (lf 8560235117180634153034) (lf 14429642887)) (node (lf 100617327796375) (lf 1134992876326617116) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 1004384089891045384) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 1062964973599031378) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 6789140486433576091660) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 113255335444515) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 16107044948) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 860285395295158292) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3424567) (lf 7305757411287486660628) (lf 13624270987)) (node (lf 30239724199943) (lf 6420169582758764707864) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 837769591886659638) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 909818390569893926) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10134659219) (lf 3539297) (lf 8560181056392919564330) (lf 10134659219)) (node (lf 1974465) (lf 10469408796) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 1117010363385823308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16913416420) (lf 1044957721445335096) (lf 16913416420) (lf 16913416420))) (node (node (lf 101715094462613) (lf 426019) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 12482723892) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 846751503112175624) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 6936606350433440595976) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4764803079) (lf 3440913) (lf 6936804511016068513804) (lf 4764803079)) (node (lf 1319063) (lf 83572547584016) (lf 1319063) (lf 1319063)) (node (lf 17248559293) (lf 837765192095268910) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3522881) (lf 8707908119275567382548) (lf 86321394720901)) (node (lf 1515687) (lf 10201169944) (lf 1515687) (lf 1515687)) (node (lf 1053962173196812426) (lf 864793388674187322) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 860290894329774122) (lf 16175194287) (lf 16175194287))) (node (node (lf 46730922074117) (lf 3408241) (lf 7453331383668640809016) (lf 46730922074117)) (node (lf 102816619585683) (lf 864776894657495068) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430036119) (lf 1117005965339394126) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 1062954528037240892) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 1597516) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 113261912113206) (lf 16711622809) (lf 16711622809)) (node (lf 138553297944732) (lf 1044957718224109576) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 6936714436824497684488) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133852209159) (lf 3359007) (lf 8560280119092047478796) (lf 40133852209159)) (node (lf 4362346525) (lf 105562780467216) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 900825483422728244) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 860288694903832612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956871) (lf 3244363) (lf 6936804524210208047140) (lf 9731956871)) (node (lf 1400875) (lf 83568521281560) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 981890277923520576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 860290894866645042) (lf 16175194349) (lf 16175194349))) (node (node (lf 85772108734596) (lf 3359103) (lf 8707908139066776682552) (lf 85772108734596)) (node (lf 33538661720085) (lf 9298059818845317169180) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278171) (lf 1117024657037197408) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039993) (lf 1062972120894373958) (lf 2039993) (lf 2039993))) (node (node (lf 1286173) (lf 16912449571) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 109964048269376) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922144) (lf 1004400582834143244) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 8707664918298619166728) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597575) (lf 17249018097) (lf 8707854069482969071624) (lf 1597575)) (node (lf 121508719730843) (lf 131954482479156) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 14630469708) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3309867) (lf 6789203541226405904404) (lf 2885787659)) (node (lf 1351843) (lf 864770299735310352) (lf 1351843) (lf 1351843)) (node (lf 4899528713) (lf 117653516222516) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 1062939679261450276) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 3359067) (lf 8707854084876131860516) (lf 10805715085)) (node (lf 11745452199) (lf 83568521478168) (lf 11745452199) (lf 11745452199)) (node (lf 63227757764691) (lf 1135017065582428232) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990835) (lf 891817741928415288) (lf 1990835) (lf 1990835))) (node (node (lf 13745439023113) (lf 107212585041944) (lf 8560280157574954451026) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 102266258800686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 860278797419986952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 1044956066809110620) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 172037) (lf 3178761) (lf 7748371178268217606156) (lf 172037)) (node (lf 8117414157133615890572) (lf 6443139107) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 1876133) (lf 828743701672427540) (lf 1876133) (lf 1876133))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 10847144912192639614982) (lf 702645109854011416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 900819987475267638) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 1004418176765280294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 3342691) (lf 8117396152626348228658) (lf 12013723795)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 131948912312396) (lf 6241820755) (lf 6241820755)) (node (lf 8121147479) (lf 891816086688284732) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 12215148598) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511308769138242404404) (lf 13825065012) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057741) (lf 1004411577682149384) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067049149) (lf 8559919828922833928200) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 8560117989505461846028) (lf 9597689991)) (node (lf 1269911) (lf 684626313834856464) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1135002771930906670) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1044940126843371540) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771571798154) (lf 3227973) (lf 6789167521225479897124) (lf 85771571798154)) (node (lf 15637880999) (lf 119856968712216) (lf 15637880999) (lf 15637880999)) (node (lf 5167996941) (lf 1135009369000935482) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 909832139498405930) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 8707709980683172020280) (lf 83418980732527781374738436)) (node (lf 1089971177395601554) (lf 819740899725983772) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711868617) (lf 119853210615892) (lf 16711868617) (lf 16711868617)) (node (lf 1693423836756623416) (lf 909835982755938374) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6107127819) (lf 1335380) (lf 6107127819) (lf 6107127819)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 860268902083624972) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 8117306057544056471560) (lf 974943) (lf 974943)))) (node (node (node (lf 40133852274697) (lf 3490079) (lf 6272631656766815633428) (lf 40133852274697)) (node (lf 6509830169) (lf 9664364560) (lf 6509830169) (lf 6509830169)) (node (lf 12027664488512367419398) (lf 963875879145439284) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712081641) (lf 891817740586237988) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222791) (lf 3359055) (lf 8560118002699601379364) (lf 11745222791)) (node (lf 10994736881380318601250) (lf 1134990677303001112) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16040714439) (lf 981890278326222912) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 1004411580500721714) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691192343) (lf 3506559) (lf 8117477222917199183932) (lf 3691192343)) (node (lf 1499191) (lf 85768350040092) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 122606687084582) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 1004423676739420234) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 927848737299611694) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 117660629778496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 860290892316508172) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 7748461248061741924360) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 155655) (lf 8658067553) (lf 7453331357280361742344) (lf 155655)) (node (lf 51131384569869) (lf 105557411659811) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 909832137485139980) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277828) (lf 3260709) (lf 7748371182666264117268) (lf 9740205143287027277828)) (node (lf 10805813393) (lf 138548129792016) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 1135012667535654964) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 1004413778584485924) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3539279) (lf 8707709969688055742500) (lf 9346855575561)) (node (lf 837765199679471754) (lf 819738701508034584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893181585) (lf 981894675969966152) (lf 13893181585) (lf 13893181585)) (node (lf 17248952553) (lf 990896933328093234) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 13087408144) (lf 8707809062073997606972) (lf 10268893331)) (node (lf 65424633258023) (lf 981870486714220572) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 127558314950719) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 1062960569982378058) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597587) (lf 3187075) (lf 6936642381429482881036) (lf 1597587)) (node (lf 121506840682637) (lf 109962102210632) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551351550138) (lf 13825114190) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 738671709124853780) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033385995) (lf 3506479) (lf 6936804515414115024916) (lf 5033385995)) (node (lf 1315079680977813508) (lf 7896134284241535614992) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15638012103) (lf 981902372551442484) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 1004400584578973734) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3318163) (lf 8707709970787567370278) (lf 1204243)) (node (lf 16040452239) (lf 981868287690965016) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668972429395) (lf 117653516222540) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16309182643) (lf 1004413779926663224) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 89620667072540) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 11677630510) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 801715506838388744) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492541) (lf 1062977068226936936) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 6789149493632830849036) (lf 11074117765)) (node (lf 221207) (lf 117658683703382) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 16107044960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626565) (lf 3277117) (lf 8560199058696801173524) (lf 42332338626565)) (node (lf 15503646887) (lf 9150287705672744402968) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519691929477130) (lf 981884780365381686) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1957999) (lf 1044926379995160614) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3178861) (lf 7453376416366379712562) (lf 1220629)) (node (lf 63225878470707) (lf 119857237147676) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 113256140800078) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 1004418178241675324) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 12886237248) (lf 10805780617) (lf 10805780617)) (node (lf 136902151184567) (lf 16107044916) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 945830694914506760) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980484285) (lf 6936642379230459625480) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13355835527) (lf 3473689) (lf 8707709956493916209164) (lf 13355835527)) (node (lf 1564823) (lf 702640712344371216) (lf 1564823) (lf 1564823)) (node (lf 1459221260487196744) (lf 100061195714612) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 66528037642313) (lf 1062972117538930708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973575) (lf 3211591) (lf 6936777502612443775012) (lf 1140973575)) (node (lf 12416491657) (lf 783709901536215064) (lf 12416491657) (lf 12416491657)) (node (lf 6241755149) (lf 105558754033728) (lf 6241755149) (lf 6241755149)) (node (lf 70926084186217) (lf 1044940128319766570) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657363) (lf 3506553) (lf 8117477220718175928376) (lf 86321931657363)) (node (lf 31339638579221) (lf 864776896805077020) (lf 31339638579221) (lf 31339638579221)) (node (lf 14362935448) (lf 9150566962934502342742) (lf 14362935448) (lf 14362935448)) (node (lf 2040055) (lf 990900776048754758) (lf 2040055) (lf 2040055))) (node (node (lf 14698127515) (lf 786467) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 12482936890) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1004392886252634124) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7305676339897124077576) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1106053) (lf 8658034753) (lf 8707709954294892953608) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 113262784528436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 13422559304) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3211559) (lf 6567788569145960087572) (lf 13490004101)) (node (lf 12953329809) (lf 79170474770448) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 117653516156980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 990896932388569124) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224996691971784716) (lf 3293523) (lf 7748542328248197529636) (lf 1224996691971784716)) (node (lf 8633913991695749628042) (lf 8855274908481676066840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13826064528) (lf 981894675970031688) (lf 13826064528) (lf 13826064528)) (node (lf 7986896947) (lf 1044932977064927282) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 107212048171024) (lf 8560199086184591867974) (lf 12282159251)) (node (lf 101717107957911) (lf 963856088607408156) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1004379691844468744) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 1004423677276291154) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 8559955859918876213260) (lf 1409359877)) (node (lf 121508719730837) (lf 117660831105100) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551351550108) (lf 14362001492) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315693605) (lf 1004393986301149204) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3277107) (lf 8117396136133673811988) (lf 11476770955)) (node (lf 10773348927598900822020) (lf 963849491537641488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646729) (lf 131948912312372) (lf 1646729) (lf 1646729)) (node (lf 13429734148749317144652) (lf 1004406082137194534) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 3473761) (lf 6936777505910978658346) (lf 5570207763)) (node (lf 1433745) (lf 8855419023669752184856) (lf 1433745) (lf 1433745)) (node (lf 12470512453668972421138) (lf 981902372551442508) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 138555110080740) (lf 1004423675531460664) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10330428900450345598984) (lf 11677319203) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 136351119769646) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 828737104602660872) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227422780) (lf 6051162634893771505672) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 6936777489418304241676) (lf 1006706695)) (node (lf 778255) (lf 131954482479200) (lf 778255) (lf 778255)) (node (lf 12953559225) (lf 138554572243056) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 3440961) (lf 8707809040083765051412) (lf 9887797105876965343236)) (node (lf 12416508069) (lf 102264782405656) (lf 12416508069) (lf 12416508069)) (node (lf 1053962173398212802) (lf 981884780768084022) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 860285396771553322) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509587) (lf 3342701) (lf 8560235103986494619698) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650899) (lf 8855401038958056620110) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 1044938474622804028) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 105565330604086) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 1004423672310235144) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 8707529810309797806088) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 8707773006888699510796) (lf 7305658333200028598407)) (node (lf 1318945) (lf 9664102416) (lf 1318945) (lf 1318945)) (node (lf 1459221260487196676) (lf 900822184887795764) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 13282196222757368004680) (lf 1004396186398179364) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5301723143) (lf 3342663) (lf 8117369123332002562084) (lf 5301723143)) (node (lf 1908921) (lf 837753097467363352) (lf 1908921) (lf 1908921)) (node (lf 1695823) (lf 927847081992372288) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 1062972119015325738) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85772108734610) (lf 3375485) (lf 8560235107285029503032) (lf 85772108734610)) (node (lf 33538930286629) (lf 900805693018800156) (lf 33538930286629) (lf 33538930286629)) (node (lf 16644636824) (lf 1080983764853325914) (lf 16644636824) (lf 16644636824)) (node (lf 2105593) (lf 1044957722384859206) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348640) (lf 860280996711710732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 7748434226463977652232) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 8707773004689676255240) (lf 1597573)) (node (lf 121506572230805) (lf 119859854393396) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 13825065036) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1004423672578670604) (lf 1892515) (lf 1892515))) (node (node (lf 13490135177) (lf 3162411) (lf 6789167512429386874900) (lf 13490135177)) (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 113255335444532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1044925280483532836) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187983) (lf 3424599) (lf 8117513238520078680100) (lf 1187983)) (node (lf 11142112669538808283150) (lf 8855301930079440338968) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16107765904) (lf 963880277863219272) (lf 16107765904) (lf 16107765904)) (node (lf 2023667) (lf 1062972119552196658) (lf 2023667) (lf 2023667))) (node (node (lf 14429905047) (lf 10939990040) (lf 8560280153176907939914) (lf 14429905047)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 860277697908342792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 1062964968028889170) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 6936714439023520940044) (lf 2483134469)) (node (lf 8117414157133615939732) (lf 113256140750883) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 16643981396) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 801722103908155412) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3506487) (lf 7453331363877431509012) (lf 11476885643)) (node (lf 56628540203047) (lf 702645108243398680) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 864791189650931766) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091627) (lf 1004413778718703654) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3162467) (lf 8707908131370195288106) (lf 10403094675)) (node (lf 1974417) (lf 100066027552796) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 1135024762163740748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16913465572) (lf 1062954527768805432) (lf 16913465572) (lf 16913465572))) (node (node (lf 10268893333) (lf 1335348) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023605) (lf 12885426228) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767885) (lf 1004406080123928584) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599005) (lf 7305541231908302716936) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4764852231) (lf 3457297) (lf 7305739392490930634764) (lf 4764852231)) (node (lf 1319055) (lf 684626311687372816) (lf 1319055) (lf 1319055)) (node (lf 12953526433) (lf 864786790262145070) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 990896931314827284) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3547567) (lf 6936723459416915230756) (lf 702640716170477700)) (node (lf 1368201) (lf 113259898847256) (lf 1368201) (lf 1368201)) (node (lf 8634058124478159274122) (lf 927843784262795322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1004406082405629994) (lf 16040943823) (lf 16040943823))) (node (node (lf 46732801155093) (lf 3457393) (lf 7748479288848530505784) (lf 46732801155093)) (node (lf 133603213631667) (lf 85767544537116) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650839) (lf 981902372551442516) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 1062952873400983612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 13825761358) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780440) (lf 12214501430) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138553297944732) (lf 1062954524547579912) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 7305649318299359805448) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271621) (lf 3408159) (lf 8707854071681992327180) (lf 13745036271621)) (node (lf 6509830173) (lf 109960827043856) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 105558217064500) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016103) (lf 1004403882979688484) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892722831) (lf 3293515) (lf 7305739405685070168100) (lf 13892722831)) (node (lf 32438747488267) (lf 83569326587928) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893198023) (lf 105559559405632) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 1004406082942500914) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 3383707) (lf 8117459208518689669180) (lf 1237015)) (node (lf 11363464596172608782356) (lf 85767544733724) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 67626206978123) (lf 105012488036360) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018089) (lf 945866978798223434) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237069845) (lf 16912769148) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260044443) (lf 12885524544) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 860288693293219852) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 6936804508817045258248) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204363) (lf 17249018049) (lf 8707908112678497615880) (lf 1204363)) (node (lf 88521223348365) (lf 138551552344116) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 786508) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3326251) (lf 6936777493816350752788) (lf 5033271307)) (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 119852807913524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715085) (lf 3391835) (lf 8707908128071660404772) (lf 10805715085)) (node (lf 11745452175) (lf 83569326784536) (lf 11745452175) (lf 11745452175)) (node (lf 47834460741651) (lf 113255335444556) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 891813887665029176) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 1080971123154092056) (lf 8707908158857985982556) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 747672311309844488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1044957723861254236) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 303109) (lf 3211529) (lf 8117306059743079727116) (lf 303109)) (node (lf 270363) (lf 10939531348) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1004403881905946644) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3391803) (lf 8707709960891962720276) (lf 1155085)) (node (lf 12282355879) (lf 7600761203478323494936) (lf 12282355879) (lf 12282355879)) (node (lf 50033081278475) (lf 963870381587398710) (lf 50033081278475) (lf 50033081278475)) (node (lf 131957302051044) (lf 990896932522786854) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161207443) (lf 3178857) (lf 8560118010396182773810) (lf 14161207443)) (node (lf 32439284441139) (lf 10469605404) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933397) (lf 136347495694412) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 1004411581171810364) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 13087719478) (lf 101715631349909) (lf 101715631349909)) (node (lf 11511308765289750364184) (lf 688180) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332555702301) (lf 909832137216704520) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050861) (lf 8707493781512778776584) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 8707691942095406694412) (lf 10134560903)) (node (lf 1269903) (lf 8043465042451602014224) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1044916484390510612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771370446980) (lf 3260741) (lf 6936741473815424745508) (lf 85771370446980)) (node (lf 15637733513) (lf 10201333784) (lf 15637733513) (lf 15637733513)) (node (lf 59929625469003) (lf 900825483691229248) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 909820589593149482) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 7748524324844804292664) (lf 83418980840616371656237074)) (node (lf 1089973376418857106) (lf 837755298235498524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430052505) (lf 131948912312404) (lf 14430052505) (lf 14430052505)) (node (lf 1693419988264484920) (lf 1004413780866187334) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6107389979) (lf 1597524) (lf 6107389979) (lf 6107389979)) (node (lf 67623924949035) (lf 138550679928886) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 666609717040283660) (lf 794719) (lf 794719)) (node (lf 909407) (lf 8560027915313891016712) (lf 909407) (lf 909407)))) (node (node (node (lf 9739988966106397196292) (lf 3522847) (lf 6567779561946705330196) (lf 9739988966106397196292)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106405347334) (lf 981890277923356724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175145161) (lf 891802892548751396) (lf 16175145161) (lf 16175145161))) (node (node (lf 13892706439) (lf 3408207) (lf 8707691955289546227748) (lf 13892706439)) (node (lf 10994736874783047434250) (lf 6863008534118911098904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893165199) (lf 1080969471202164800) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 909832140035276850) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838675991) (lf 13086654499) (lf 8560199080687033729084) (lf 5838675991)) (node (lf 31339772796967) (lf 927827290783072284) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 105014501302310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 1044946177043005514) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129505521677) (lf 107214061436974) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150619963546) (lf 119859653066816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1004406080392364044) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 8117396129536604045320) (lf 9445859000902036996286) (lf 9445859000902036996286)))))))
set_option maxRecDepth 524288 in
private def p36807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b16036865d092d4b0e07e80f900514b0621f874b03160e8295fc5df102a17c295dc8150b76054c952923d25754af620392bc8a6f118429b52bd8b764ad295dc275080e4ae60ea820aa56f20342dd92a510e709dc49a820b11ae21ca95ac28325394ace0ef878b0a361602958c28b03994abe3c983fa8beb177c2fa52ad8bd21592955c6d10d9e188a954c43f03160e72953c92d12c725944b152a58bbe09dc2dd85f0a5474a8c9528205040e3eb2952cfcb04023eea951cfc71f6a080c80552a1807a058494fd26308d914de3938536a5374a6c5a64537828a14da94ec5df102a17c4915844aa53730142038bf0a3c701148f143fd887a0ff294cc25304ba073244fc8c9113d4a5e12d826903994a56945828504ba08da949c13b0a714a462f48568a51f179c2f48532a51b196c32b87fe869f0a6c1a7528b850a0732944c461027614da8c1c53f23054a1e3c983fca10f4a1c843853d21114a1e2a0853f222d489640c9224a50b206c22d528388c214da940c64500aa19bc93fc08523b7250c421c927108522868ed88a0906f03a418d46498c921c3c1c38605057a20dc49e43ff887a0ffa93ec43d0f260ffa93dc1e5047149e635080bb06190ac614e863d05612c26584906ea4ef18a433750778dba1b64311506f853202741804c6b98d641bc26d9076a0df1364635506b894218a42364c8589f2135a635d06f09ca41aa584d1d5108d2bee5848afb190a318c1dd8c6a990b0ebc1d98c8495f72c2457d8aed07622bc293ac04902d549ce40287aea4e310f438c871d080149be01c88e0a4db10f438c871d07f549ae14c80a9060149a614e926891c318b4237489789d218b43448299013a00e4180889708dd217e49388e08e0f249c42f46f98e0e1be43ff5269808e0ac2933c6390f8e1cba932c7c90e61498e471886191922182930c4e509ce3efa92fc6090c161e7a44dc1590415215e40d87cc8e830a0440885df0d9610e407483d9125224bc4bb895910ea22844ba885712ae497418d810f02221bb437782f50c8e014c04e802d0d12189c180889d1136249c4af8833127222440068605057a06043a082510fc2073c3be83fea4bb1b2c21c80e9063125564b8897312a9496e4048448a4b3177c40885f2a4af48e440b87fea4ab11742f585e9092d494e05482fe915325ac4545251983e1aac625524f8c461ca435d524d828a14ea1c4c4370711492e41f88daa45310cc9145249806611aa923c0b109a149160f381e309a1490e2f4819100520784136524192ee228291fc5df0be6082491ec92b10db25cc436523b9022177c36484f50dde476c47e52398f1e1e3431140e18d321b8206ec0dd0022038291bc0b109a548d6124810ea4671e442e787cca4631b2c377522f81621352916c5df050648a42f9922b91a624c64998930a4530a0c22652278f16077c1f152258d9e1ffa911c5e7087a1e743ff52218e4e05141ae423d8e2e188c3a38732847708ec129823c928f18144a386b2855b18ac156521f8c96016c240521da352486e0419219910620fe4b6883ea42f04e4022822b02e5485602a819b0109484e0fa85d8a423048406d520f8f261ffa906c94b1109482e41388d8a4131f2c3604947928e25ac49b5207852a00dc15752058d0e1aba8f9c04123e5480e34486aea403035c109821f04d947fe23591fd8d6647ee46e894b92be252a8f9c11901b5225e8f98896906b238441a91f9911246a28fbc755032e0e828f7c0ad23dd47d644091a891e323c48f9c96b11b147c6478896b11010aae01c82990c620aaa8f7c019002202ac08d8099037a06cc13651ed84ee09442f8887512ee24a2429c7af022225c44b98852a3d7058c8f4c88710bb254442e48778b06094448f897310ed479e434893312cd05d63c8859a82df05d4009816ea3c702bc06b4777895a1a0c3b5c76b0eee1ffa35ac45f23c51ac635a85f90d61479634384df0d65478e35080bb09a54786057831d0615477e09b813504d9475e337888da3ae22328dac5eb0dbe140a44ac2a3236920de41b889491db249c47651cda39a225a8eec7e10dde25d48edc97712a523964b588f0904f209c47251d991ca475e4b5893ea3ab25ac44b51d3803e05ca4a0c8ab11e524360c6826c906320c448648e78c8a11fa415c82b128122be41888ae915720ac473488f911e25b445551d18d66473e47891cd92d6251a8e5c8050ddd47264b6888ea38f04e40b948f7906a23da8e2c88f12da22628e1c96b111922b645691c192be226a8dfc29d056146f609d8172a377044c8dcc92f0d8b256442b41918322065401446c18d8a182436041938326063c01451b78312061c0144cbb8f22079c2cd483b81d20442225c433089520e636588110bc203a414085f3125224bc41d8839123a215c4ab8583021e138c3764b1981660c7c187473782720d72398c7370c161cc2584cb0916320ee41d68b0096332c2465d83ab16312c261db83a9076a2c225f5d1b7080a2fac5f685a317cd46de5fd8bff0b4630028dac1390e3a0d728d9c4e709ba459a8d8c1e303ce13528d7c4dd09d245aa8d6c29f003a185416551ab84ae097c11c5063a0c6419c273918aa0c713a42729062a3530a5415551a780ca01a413651a5808a05ca8d1d1a3234a00b40189020a34b468c7e080371f59468e017803500763eba8d0c2830891) (ReplayFast.packedGroup 6 0x233c226539d8cb212529cdc1c302dd4e6630486190e654e5e48b892ca6af4d5c27953958c6a1cca9c9c91f12554e469839228a71f03ac087538da67a11b29c5c6c901d6216a9c4c9290be94e1e0f081e300514e160be81aea707079c11c53818e364a2243dc6c510f54dfe15983a291ff247c47f537d92a61bb29bdc1e524f94de614085f49073077c3c58838a6ef1f943f687cca6eb03443599373909e253a9b8c74d0ffd4dbe25b936d8d9a13ca390c7210ffd4dae3668318a6d301248df53678cde4d964158882a6c746c428148f791ee21f29b0c03901a14d7e34f830ea6bb1e6c1ff535b81d21b2c42d535983aa101c1065317882a4c5a9abd281021d4d56074810ea6a71fd41955351900e4b92998c41526614d3e34b8308921b17a4486534d92a223329a5c16902ce00a29a4c9170a954d1e03e8110909320ac42452eda5da1bb29a2c28100fa4d0e2fa92db035d25264158948a683219442a533f855e4cf644588e2a67701f40899339a37217d299bd24110a14cd613281cc8b071e2c25b8582a66703c427a533184ea170494e532f8f3a167a996c15303554cae0e8820aa65311cc993c743030a152a992c18b07414bee36492faa64703a498f5321808a036298fc44b260e043a98ed2ef0dd921ae48e886aa637062c1d15319a46a083298bc80908954c560f3859ca627197424a53118c5e4c3e903930da41a1aca985d24106311bc60f8879d0b391bae37887d10dd54c26409844aa60f2164469530585064c0e40a844b2603234c49885f4a5ff205422552fd9262229a97dc0eb09e54be63628110a5ef255c37752f58162037a979c20d247a4b92978c6c908e613d2977c8d512b94bb695985f4a5d721a446952e983ae1e0c28d8580a5cf4b94959c93112b54a0647e8850a4df1b3418d525b9062237a3d8d2e50f62494e4a8892aa49f4b8c91fd1b9022148b642f887c913f227c43f5225906624a290ec05d00be09b28ddd1bb25c54806128893c90b7043c376885b12b947b60758110a3c3201c2e092e4a3430514393835ea0d7003c00d81728e8310f43a04c85808a48024bec45f190925ee31c924e92f3177c8f648398b4a20e2324c2970c9125de24f928092eb09dc91f4973806248722f8c80d0be125c6219922c92db1784959496b89d249ba4b2c03320d5257e3c79224906f10e441b49598866496a499c68f24a50ab614a82ac924f0a848f0434b85360d2a153c295054d1136219844c863310e418c42fd85320bf2180c29906010bfe14c82fe924309fc41d438b886e0e2a15ec29705790ae614b82b885770a5c15d431b88720c6a18bc439062d0aa614a82a885f70a6417d42af852a0aba1a9c29b06a50d4614d8350869b0a6c1a648d788664682224c4330891111e2198446888b10cc22245838bc2160a279c5e509e515fe2f0857e90f3235c43c48d591ae235242dc8d710b50946499825090e324cc438490592662412464c93312412166499885890d324cc434488b9192222a427c8c9109d21164648844801b249c006484d924e2132487c927121d255e4ac89569207256448148a592b22292489c965122522c64b288b0922f259448b495192e625c248fc973123d23ee4b988fa917f25cc45f493992ee24e2419c977106524764bb891c91fb25dc47e48bd92ee22f2459c977116524964a88924918f254446348bb92a222ea491c95f124523d64af88f4918b257c462484b92be212a45cc96d117124de4b58936904b25ac412490992d624223f0c97b0fc124f64be87e0927725e43f0493992ea1f82302c9390c0924de49b860490ff24f4302487d92761812128c87d04a121ee43d825090f321fc128487590f20942419c87504a10036419800c905f20bc006482d905a0032414c82900192096412800c8be709dc2ef85f3125625cc4b887850f5d0f8e21a83e287cb10d41f245818bc216022a4c5e30a91152e2f1854a89eb179427a52e58bbe17c22f6c5df0bd917be2ef85eea5970a8496552c78bce4b1a95fc283257d4abe21e92ae82eb179c0ba528588764a12943c43d250d4a4e2309292a5c70a0492c5229902a48a2935c68f24d5491622f9244a48f117c923524d8e4e4932917c45f245d481e3179206a44f10d4913523788be48da65dc5cf19750cae220832a8a0717ac281430785420c1a185c2a106150c2615083088b2f179c2cb44d788be135a268c45f09a1133e22f84ce8e6f0a8c39b439f887e0e7a1d1c43f07450e9621f83a48a6711842994401887a10021fdc43d07f50fe621e83f885970a7c165430d85420c3258cc2a116310d66151835886bb0a8c1ae453b88c214ea29ac4610a69125622e84948ab717a42ad439d887e0e721d0c43f07410d86151836086b70a8c1ad435f85460d7a187c2a1061d125e22e849689271174249448f88ba123a248c45d0921134e22f84d289ab117c26a453988c214e222dc43b08b5167e2f3859e8b37179c2cd45998bce16622cec5e70b3946c622f91b0a58b117496252c1879a4b02947c461251d49e61509278a4430a8c91051f7887e47da970c6350e5d4b7e117816ea5bb06ac96dc92d10cb259443252d98b724ad296bc21504d94b5601e846ca5a74a7c0b152d18c261cba48cc933123122d64b288b4a59f019413652cd83ca08ca965c31f01660c2a964c6b70d72188a963c1ef02e9)) (q (ReplayFast.packedGroup 6 0x522c24f94852491522e0188645093e0154220843b11c6236c422882b010619b408286e3067552160189485291613a426d91a926af191424f8055110222244418827108620ac4738085010619b413c80eb0dca4d5aa45c0310c8a127c02a8eeb2916209c2408545291a2224441884310560214337819b0eb215a2a46c43d08760ab4155836d06d2387c7318d9d1ea9522e0188645093e015421f843b107a220449f8085055a19bc0cd83b90eb20f5c79b5485a90a52247c284dd1cd2387aa44c43d0882521e35080bb061d521627484db290a02bc05d8e06a90b10f42208306a90720ac47384810e2a1c4c38780850cda19bc36494071016246449e5481a6ca19b2a3fc689126d51f634784c4a8f7209444082aea8f318ac9b382aca8ef48648d454758bca03c41285473915620a28f4c12d06da47a2a38c4ef020a1b8c288546f887e1104a36c65d00da0b2aa35c03b06e6069c8f45469887e110426784d128cf184400c82caa8cb1a5491754638132518600c80d8a8bf048419d545d813e222442680d0a8b713dc35a447b8c8a11eaa2cc585245d515e0318494a8ab02a434784c6a8a7027c06854518e1a14b2a27c23108555136118843d087622de3e4842a90d322dc43481aaa87f229c42c81109d5b1c6c3964ea992961aca751c94b0d5922b60008003060222b41a84e69887a1104a194e2b887a11049a74d9d8456109243dd43f1c5651347568ea310f639a4133825905c60b846ce81cd1d52069c565544da87e21ec734944b887a0964130843b286a511c21294498f9208d2a23c63d24d13a8e21e843f06d650ac75154458c7649a2a21c4071769510621e843b084950fe43d8e69287701241585359813a0342762c84b110921eea168ea310f60db471583651d52259e21f843b038a319243dc87b05de259a758c7c70e61259e43d942d1d4610fc21d8ec50c5600fc156888911061c1c421885f10563ac44b384a11b3a072c632c77507ad259e21e843f087611b42358c7518ca31bc1a283a7087e10ec3ba8bc907ae203c39f819b039607143ae8d9d1c56259c043815b0a8221c413f80c926b1469611691a49d6310fc21d849928760f5c0cd80971b3a021402a8eb0a87b1f14398543b9d8a1d64a138eb189463ac2a1cc71b0f8a1cd2a1bc235084950d621e843b084d50ce0578306a3d305848f482aca8631d641eb542f893e191402a84809d7f00ec75cc1611bd347a4157487b90f6099c12c8631007e0abc441882b1d72073404b8091011237a43ac85610ee23b1475f86e30a2d509e24d864524ed3afe339866b093618fc24a8eb09bd33ae4715803f0c620abc444870710f6066ca1381610a823afc0ad81f504ce09640e6809124ca3ab410080dd1bd14f9e220843b06753ae601f8631055e2204454887b1d5250b475182a508764f9c3b8863517921ccc386871b1d7204cc1a783b1176d35fe2a6928890f73aa421f843b15f61dc443d4c53827605c243dc43f08763aa457d803f0eb250b475182a51d8a0bcc31582ad1102222444188a90e0e20aca178e2b284e01c421f843b15f61d646bf843d086211040918c5315e22bb45778ae714ae056c1c080e904fe04440ea887a98a710f4218843f0882067c0d29431075e3184629834f151217fc3c4870f01d2044433588510d96204c49c5431887a10c4220843b18ae31b454680e902222144920883307ba0c5aa17c04302e2006ca178123013150be24c84a924ee1914758542d887a10fca15c71d06b550a63e38426a84f10f421f8127025a0d6475154258e364a4aa11d1b926f1508636586ec92b3104c4ac4435886a1e1449c541f90264c7e13f931e8e431c94390541da54e1d8a9b6c0f126d94f1e14080eb278e17d2a0dc08524320abaa0cc053006602149258468a82f09f4a0ac1ab10ca24b42fa541383e21e742cd53bb900e4eea079c0f301ea00a2983d307089950460ea940f8f0a0f8aa06c8070b4e4b929c4c81511fa4e22a05c81526f15026140938ea80f05fc39e8548a80b18c4236486f92ae21baa01d251188d0e2e1d9817d0e7e0e2aa00c1970ab54ffe39e875ca33331ac26e84e9233104fe0a1813f04d94ff657286ab15c14fee406934384fa4d0a9fcc27b082620241da8448a7ef10f40f2826ca7eb07941ff53f380fa4e129f8c2bf06554fbe11091de917f22fc46653eda75211aa9bdc42126f54bfe14192fea7d707949434a9787522a5a9f4c71d0e654f9e0e281c305e54f960eb85af11354f8e12f92cb07fd4df649c937ca63309cc42c88712631478606491e0a7c303ac8f0c27323c24f7e8dc810ea7bb21ec08753db85024ce408853d98082035a912c5df02fe48942fa53cda79a07ac1ac53d780a60af29eac07d035d4f3691093cd06b54f4e34f830ca7a30544138820aa79f09dc8f053cd8e4a166a9e5c04301314f260c7839ca78f13cc9e2c903125d4f0e19f9226a7830cfc1f153bf8b7209f49dd53bd82720d629ddd2e524a7494c3d7538b84f24e2a3d8c8070f614ee6230845f0b314d2600d816a92034d2448053b783d609b29dac2b3106d4ece43288748be717042f948f789ea13cc32288f7098d4ec60ec83e2a75f033c9d6c84f11c54cae1808053001a22720a6c14d26554eae1d59344a75319bc9d3c82b11b54e963f987cca747010c90e8028a743494c972539f90ca) (q (ReplayFast.packedGroup 6 0x36767388de32a023894a81843d08760d8c6ce8e78aa070d041bf843f18cd5406738834106fe10fc1b38c66a9ff0ae42ff834ea9fb046ca3154fb845a037aa27d44f1d1d53e62b98c30a9ef182c8df4bdf87622f7aa79c1a729e553d68e182baa9e7128495054f18032036aa31c04128c553be009801f01b153b623791fb0d5d53ae00f801301b553a621e843f2779539e15b82f9126d52163059484a80f10f42209406a9cb0d0415982f2a9c71c2434154e180a60212a6fc3410cc20acc03882f2a9bb046c2578516a9b710f42208697280d536609093e6a9af1284235520da41a1abaa6ac6af28d2253a8f2c0d10b6a4792a69c08323b619b2a68c62f006246a2a67c6890d0e3b9ca448f7ea99b37bca448e06a9971914336406180c2528aa64c89d109a4d62a63c71b250521ee1d78a70868321ec16c8340a98b00fc0198d96a9871dc434154c1893a3be2a5fd24b08d952f6019846d2496020a1a0c87b059a0d0243ec8ed10f952ee01988e311b621144158085076649daa5cc6110d85519e21e843f08820c24a33830686830d04a5bc6290c623a521a0c34110f552d645a8874a967128493b54b1905619aaa54c639295152be30386110d7d52ae08d94a38086070c2578098a93b05fc9ff91e7a3ce06aaa47c6e30cd9522e34a9236a90b18643614c6f8c721f1439643438b0a14ca1a0c341068631bc3ac946f05ae39f474a849b0c8a365c0198055284e24fc4a18827108611fc04184ef020a1c142894c6f887e10ec6378afb07ae39d2637d4a30c7251bc73e8e950936523c738843d087e11040cd94851c4a259c73a87330e62184c30c87c7059639e400c8c6f061e39b2a42c12d254214fc399871b1d113dae01f949d055d3be602a80849b7f066c2b44343a95600ec1a094a328de3be46df8f6b06861284157888910be259471585411db23d94a5994ae868751bc1a14dbf9b7e126c24e94849b7f3be4a458dbf007618e421f84411ba2018416582af0c26222442f846d0a821cd43e28f9aa91704b402a948b28363cc4a5892a10a823e6ca59c775287952c621f843b295b066c632541b8076069ca0d54ab8682528c77c94ad29621274a458e5d12ce3cc4a558e2b1dcd52ae63794351ea1522e24e8055007e18e421f843b29560abca4587c51112220c4b2884310560214a13819b0eb20f5c3998afb0e363cb429e8f28a9633be4a51946f1ed639142508e2b1db2259ca57d46f1e3a31bca1a8f3a98df10f421f843b07b631b46308c6f07620ebc5e4856315dd52b6a3794851b7e0d0aa42c2d71ba136fe24d9485007e18e414a87f304c210fc22082af11022224441882710be20ac23594270eb21cc439987c50c261c3430c871b059624dc2cd804d0032018423f84d5097236faa55c6450c72127c1578883105619b433786e30eb252a635d94a58c321cbaa18c19b2861528ea51948f1ce2529473a89671c4a0dac73c94358f8e50d2a52c43d08760d8ca148e78a9473be41b4836d06ca5294a1a94a2a94f003c00d8170a94b1f1ca51cf1912ce3902a50c7c70e693be6a47946f1df23c3401f91a9093618e4444888310be20ac23694270eb21ccc398871b0f8a3c0c29e8f06a93f4d94335549d9106526e4159426a9274e3415743418682524c7ad5499a6ae0abaa4bc055292b069c0425493a8de3be4a478e711e2600fc8d4935705ae3692a48d3572351523e21e843f08820d6c1ac861328bf006c1654ef9887a10fca158ef89eb710f421f942b1e190d06a3783411ed63a547d3803f05ae374424e8f5b1c3213a441a92489eb751bc7b5849d007e3d6c7bf84db2492238c44582d5055e0d947985407815e0c3a7add46f1ed6127402a803f087e11047ad91a9001e220416588271b713d6e058946f1ed6127402a803f05aa46a479888891086217c0418085249204140d384e501b239741168f9a9b73184431f923709de11fa659c09d019d0d067ad940706820b5c6eb43418682523ca448cb30d12517a659c341291e32cc38687151b71523e16b8dbe9b8b20ac3364db9807e51bc21f844105ae36e46e2849b2352222442f846b09ca13a46e5948f1b1532ce01f9485053652421a0c03f290a0a6c26d868719660d04a48d46910fd5216a37843f088218fc32282cb00c236e2659c4db007e51bc157888910be11ac24d834385ae36e21a0c43d087e0d0c1a08cb2a8bf0b5c6d154079eb60b5c6cb4f5ba8de501c73e8f71007e1284a2f8f5b09b6520e41a846aa8d3222c8d4545f894200fca378441087646a444488851106210c42f894b1056492427284e91eca3804a3486e328bd51a6a3794891db21a24133843f0ff2110433686730d5a18fc3ac87a105960134042819b0ad217442c2855aa80f10c4a428d7b1d3651a4a038e82a8d300cc322849f00aa0a6c26d868708d6236447188db104e24dc4229482a80f00cc6bd8645093e015414d8431291239b43449469128621f4336866f0e1a1c54389870f10161b94744893d1232524423588d911c6209c4228481280e0212a48c43f088213942748e8f1bc6523e2c280b10a72135400d8611059551a6a448e6d0d1200cc322849f00aa0a6c476884310be239c2408085249213bc2a2819b09ca51a474785851d1215a438a8759126e24fca1353578066127c444885f249213a426d9356a91b04143718512a90b) (ReplayFast.packedGroup 6 0x37c46ee836d025a38c46f78aef1bee0dfc1578881238622a41a785ff0e1a1c5415e8e0d009a014c02d8d8b1c0210f422084a90a9a12549418611003e0c3a577caef0a8238d47094aefa85a37c47188def025a0db4318803f087a10fc2208c6718e2316c1a382af1102222c5774e5189b6387a718c12d06da38c47224e4b9066232a722c341087a10fc2208c6718e2392c62d4e31825a0db4318803f0a7e15047068e130e3638c46fb8e358eea4992718c34106fe0abc44091c3115223941a7834b0c0617fc15c82bd05ee0134029805b1b163804254854d092214cc27785710b0a132470345d9887a10ec2ec8e311c6a1504a838f069c6317647188e451cae150429e8e5d1da6394272bc5d91c62391472b853f289a3e6c7c58ed38c6a1c6c3b887329c8b3b4c7228e57a89a395a722c3410c8e18c401f843f0a7a394438d8ee31c760dfc1b282af1102470c15e94df00b6364472284a917a2118c5e94ee38c6200fc21f843b0eea0f5c398926703961e847318d910d12139425091fe9da718c401f843f08760db40968541055e220444491c30e0e51040fa823102b6066c63283410c8e3cb4a6f837f1b960af4020804d00b63d9408c84a901313b3e09080dc9c6339a421e843b1c621504a838ee28bb339a4318803f0bb23b3c718836d025a3b4c8f482af03362224383885f02c611b44b281f5093253f46d14ed39cd23b3c7738f131da639a41778ee69e2704b41b68631007e0abc444870705e205840d38da29c970bdc7254eff8c62318601f933e8bb318c401f85d918c2513472b84d910fd39064718d8191163c62630c0a9068211046308d8106da04b47208c5b1c9718c401f8297056a51ea720c43f17ad360621e843b28523c4a630c631007e136c23788e311160abc1b6944d18c117662ec8631007e3bfc6c08e4a8bb317647208e631e2618c401f8d809bd337a40b14e418f8e36722ecc631007e390471a8f1911022224484885f08de139472b82310f9217642b885851ca20f7609983dc9e3318c401f91a89c8318c401f944d18c236061b682af28722202630c631007e3c1c272887f906a11ba1eec7150a5907f6215942d03fa3bd47208dfd007e18c41b682af1102222442f94db1eaa0f7447084db1e825224a1c8ed487bb0f747348ed487bb390429f8f450e3615047a494db1eaa00fc3188ef506da0abc442894b1102209c344887f0f420f7243fc3411dc21acc7a084630b0a491c29984f70a8a487c79d43dd8d1214fc7a2871b007e18c41b682af110a252c44388bb110223948ea888b1b020d0414b8431087e10ec39a87310c1218d43ac877518c23d4478c8f410c8e0dfc054893324d6136c770887f18c60efc18a83dd07be1314404870f04f6067ca3a893ca9b700fc3188ef51c820db4157888129b63b54a1c853f0a823d147ca8f48a95b1f14a4ac6390e6950e61a08297087a10fc2208c6718e2316c1a394e698c314fc2a08f4528b23d220fec42b285a09641308c611be23774119803f0c620da415788811112222c38381fc9dc3136c34386b295df0d0414b843d088250e20fec12d0682540c1bf83871bee3b840fe83db292a37ba0fec43d087631b4638815303fa2bbaa4ac341052e10f4220843b068e101c62b9439856e0ad443f88250d0a3c0e04d830e9dc304b421f843b295a056a630c42b285a3182744c37f077d367631c86950d85318621e8c611d1238d41b48c7107b63672744c375177d3186318803f068210fc21d8c611c6a0dd429f8f030e363a24778877507ae1ccc157819b039618d44448da51e1a210c0298e8f89420212744ce350a823c1c1ba8631007e0d041578889110a220c421894b10563a2474787a10f8a3c4c34486b30d5a118c37194dd1b4a014ca4a4e8f874e0d0439887590ee23c3432394df0cd6369437194dc9d1339a47674c61868210fc1b48c611b3a14fc2a08e8906fe2eca744cee10c6200fc21e843b1d1e3a2434384db055e22144a586b3176a501e2048bb69dc3536c7708ee31f2b18e4a1c4e899e6e3e54775871b0eea3a24a034e8f9d1e5224a038f230c121864a89c7750e653a3e7708ed31dc63b7438d94590eea3a2630487329d071dd43984d9d9cd238c2630c369087a0f6c5da41fd83360f540ad8bc903fa544262ac8d512d110aea16843f087639c46f1842b1cea3674a898e25007a315429f85411d123a3c38d877507ae1ccc39881cb0c4a182431a86390f42365ca0394591d2a3a6c7368e8309421a2426d91fe98ab39e41b5812d068210f421f8441087639a473683db18aa318415b82ef05da52dc74a8d970942259495088db033620ac1eb95158eb219baa89d42d0856259c73a5511901e543e3ae950d92d223542265505901e11326ced42d1ce210ac73a8de3087a10ec212822b1b3a3892a80c573193d367601e812d1b3a10f421f843b084e1094a8081f511c62184a56815caa031f243e38e8f1d36513e27288e09b3b540429f89671c4910ae6f18d9d2a1a541421e843b085638942a0944e885710f421d822b08555436738834106fe10f421f8e791cd239b4a85c3db1799541673895051cf20d8c1a0837f2a1310fc5d95505aa0a5406744843d08765404747950784621092a80c5411c4a0114a8055058a7a1f2474754a58c125292a81c43d087e10ec6308c63080e2d4aa80c22b2379)))) (q (q (ReplayFast.packedGroup 6 0x2ec35084d6a4eb359c730951d1f56179c93a853d23fa3e7a93ac6890c5e25ac44b88e311ba0f64445894b240e1acc3d08429089e3cd41b28f1124c704e491dc71d06bd359e6b3951d1f55359e6b38035025e14fc4ae896aa3fb1f242ea4d6784063e7c0fa8d658bce174a6a8c7a10ba934de2f385d095473eac55184db1f0503be07680ef104934d61f384269a6717a42f395009a4317a42f385eb091e1244308801909ad33ce1f3842490ff00fc43f4cf189ce11ba674c13902e132fe38e8734991f0dc41b1836f1cc23c4493a8e98955b096c1318e61046a49a45564b818bce17ac92384cf2a3a38743428fab0c5a2a8c8fe896a95b703c49b54aad86e63a62049c5e90bce2ab40498f9f15b6358c2d58d3095b73e7c2f485e70b6e168c6974aa78952541a049caad01262a9c2f385d30ba23cd413487e90bd2096c3fb822d045e38747a9845b0f8a3eac2748c8f19d20dbc1d48e99197e0b341d14aad955a3e0c2f48aa31a4d2ab62f385e91aae17ac6a184b71a4d2a9e5bc8e6092bb498c0ae409381260cdc2f485e70bd625746a68d631a6212dc5518f8292bb2b6c4ae85eb0a1e0e9c2f485e705022ab46908d4b0b4a17a42f585630bde2a9c6a84aad95b60e9c5c085e70bd234bc4ae82810bd6143c2b18d271a6a168c5564b8192ba0a042f5850f074e17a42f3856315463e0c25b84d91ace2ab62f78aa7901a5072551c5e70bd6548a4aec5eb0bd2179c5518aa72a4e2ab2049c5eb0a262b6c69983a70bd2179c2f580931a5e358c408850d0ac6355c6b385b70ec64a9c2f640938bd2179c2f580931a9a549c6984093820a2b6c2f5850d0932024c6ea895d1cc200bc2518f6f00aa020441e8845104e238c24085f708da2de629f8971aa4a3e4a4aecd33102217a42f385eb12ba491c7c18b81096e25c42d18d2692e317ac2f392471f062e0425b80bf028e17a47cf822d12e22de25c0c0bf028e17a42f58d210b4a3e7c1168b8112e3075c4ba495d95b617ac28680931baa12646998811020a0e9c2f48e1d12ba34842d28971079e33c24aec8110bd2096c13186c90dde256c4ae893111aa3594972940d0b4216942d48d3719e62de421182389acb204436486ef12b62414016824304ee48ec2798055096e027c04080cd1a9f212c4204d338bd2179c2f58d4f1a663594a93c4b71f06548e923951d1c3a13a47d552f7a5ee1132a8bc81125c6540e95986ee99f7204c2234cf38bd2179c9148cfb0b4633ca56dc5e915b54bde97b88d0a7174d343d74eb191c621149c58ef89beb3874a8b86291d6237fca918de1007a549c23688db1056540c3ac803d2a4e11b447188610c721cc439987c50e361c7470b8e111bea0814097836b02c5548e70e86392a4600fc9b48de6aa4754b470895170c5254bca91884511c6251423695030a7a1d64a1e8e16aa5f3ac412d82630bce05bc11c87c50ba154b62f485e72a4149d609c9274aa5704b4950952983364a42a93c53f1c22549638d928eaa4304ec29a551f8eea15a2a80c46124993ac6a80951f2a2e18a423588db1056540c3ac8eb0a717236c41588e3108a236441386451c3e0154336938b01053816a908e04aa4717a42f5819b0386363c77c80851c0a014ca90d2c51bd9547e01f803d1bce3784a8cc63b26d15406a8e95012a32385aa8ec5e70bd6546e34a84ceaa33179c3e585d0aa2f17a42f584990942126c6c78e052a0f018c24855038c5217a42f594271c0a4b146f686470cde1264250849100c6363aa80c4d909ce382a3d9c8070f652e365c685a7170d53fe3ce81f107fd53f634394ed8c5a53b2389c7130f0a0d42a73c5bd0eba4a9c972531380da4c4aa6fc5df0b7217c4a6dd2a70eb9483e40c920ea99b0f241d15489a74e19b2a3dc13f250551d602d82baa8e31944249544d8c320c328fcc84d23f150e628c85a1287151063c88596a873165c2b984e11a5150a634b86c2a8031a5c35f533f8c5646a2909c7050d7d474634a84d2a3931a8426a4ee38d0e138c62d8ee3019d3e2e2778c5a819f027c27180ce9ecb15bc783881d0ffd3d260e481bb04d93d162e881e70bb53cee2e885db1e27079c2cf4f078ade1d242b34ee3a8e21aba72bc64700a60aea722c7a10ba1316e04f868718b538c63d092129c3f191424f805508fd384e344906e9c1b191c9eb4e018c8a127c3374dfda39220a26f8c19b0acd316e27184c4918b13a423548af8eaa5002456c01909a5223e04f868709c64744262441b855e106c4628884854f0a9c2fd82a911024754454888e854f0d3445688af110e0a9a45bcdf1116e0d9462d4defa4b611ba45bcdef1bfa22dc7098631007e0d0470f94cd1c62383438d89671afe37dc700837f0c96016c15782bd2392220a718c53d0266391270fce130fe6098425a859d284a383429e9500916f10f421d822f116d37be4b3803f0c620abc44091d5115238c46f794cd11ca470c1a08df706fe387c1a785ff0e1a1c5415e8e0d00b635fc7004e1f85420d04005800702660af470685fd0c7e191c230871b252638642b88635098e188c26d86971c3d38c61a083db111e0dfc62dc9671bed2bbe38d85852525223e1a6834b0c06002c18045d98c620aa2215c80f08920c3e62a875c85730c3c44082af0bf617dc1a7888f05710c3e8e188a929fd07f60fe842b285a0d0401f86310bb2) (ReplayFast.packedGroup 6 0x3d4c0938139001a3c5c4498e449ea7211c41e8f359d3217ac0b9817103ea066c06580851e23041424c850e9d93015c764888105c63ba699f8e9e9d93470c4548ec900ae09a43fb82ed05ae3ce41d18ecd112a191c15e837f1e2d3b26a968f9904d21fdc00382ed1e720b8c16b8e9f07463b3444a8f1706ca1c541bf834e9d3317a42f5805500a63a067ba92c51d99398611785e723f9395625094ba9c8b0dfc7064e2f8c8e19b270ed41d0341375631594689b0f048c2874d5b8c8e19146a4ce6b258a3a026a2c71d295934b624c92ac9a3f0a0c40a844d24564afa647d3ad08d52e162f48b81895e072c2b64aad955a06825bcc5e90bd61264250849100c63652556c25b04c602fc6b28233154f179c551c7c90ba128ee2f485eb0c8e191471792c51c9128ae0e2929090ef17a42f586470c8a3adc9628f5e90c71d64a1341ff89ce00e40ff8109019915d62f485eb154d149607593da8a4715e42bb920089e3048c28a44bd8bd217ac323864508ef3b0c9628f688343015c2ba8877034211da23cc04d0bd217ac96284911d8612940298dce88ef137401c80570c5254947c7809f0bd2179c2f584f11a4e34a468f8a2b08de148c29284bd11b2209449b804d08ee11e2278c4dd2a4a3e3c2f485e7183a146c60d41a190ee1fc43148aa30342549401c862909c2027c2f38a3d1b92128423588e3109e28ec27880d083431384a9280bf0342218c7cc4aa38a7a50e251ec5e9038612bc2b34a3b89c2027ca9285e90ae616bc314803901a2213c471846b093212842b381c31b9128d634b86bc927720449764907a5661bb2431c25b04c6179c6948d2b0b4e16a4696886316ed21dea928f791efa14f42738c1890c71f1c11c457b863a0b2a2bad525017e096c13185e71cb6393c11a8e550ae615d429e8b868aeb393c72d95251caa15cc27087f12872179c278c5bb1a7112fe01b91a8897715cc1ee41a189d600e423788d911c62374472884f1296068223cc63f24aa3da223ac13906bd068604f8687098e027c8f240a3a6b24eb447040a18bce17ac92340938eb6258c49d40598bce1f142eb4057aa4a3e4c2f3805716f214f47308f9f00b250347a9405980b23a64318803f0bd2024c0cd85690eea3cd4a9b836f01420abc444885f154611aa050d5251f26015c29e941d1f3d016602b8b792876398202bc05900ae00f401f8e6128763a6202cc6250c5a18c47d58e9905c209a43fb8f3500b23c441d080a106ce546473040a19e6a319c1bf82cd1d910166049819b04b6098c38e8735295a51143e38f9f1c3a3d4c11c8207191e2d5a02bd5372a4a3e4c049819b0bd211b4471888b0ad21dd479a8057024e04bc0998e611e221c741af8171008a012470e8e99055e0aac1b78ee907ce3d4a02bd53708da236425f8a3d1ede17a42f385eb00ae351451d8d5701de11dc4128059014a029ca9740598bce17a46ab809302fe17ac6a2827d1b0e177443c8907244a1f4427984bb1a51015ea9b846d11b228f47b795251f26179c02b80590aea15ec7cf8f831c8a2e0202cc0932a7612fc13e85e9033615a43ba8f352a4a3e4c6c385dd00b215cc27885ef095e24a46ea81a110650166049827d1212209ca928f931b0e17747c1936b1dd20a6407780a10a5617fc386871509023c44051871100b221da051c5e90b42169c2d48d5b170a1cac9bd8c9d06be04e455640a18a4611d202bd53b012617a40cd85690eea3cd402b8e61034e12bc6ea4057aa4a3e4c2f585e91a86148c049817f146a54dc23688d9097e28f47b7827d1b0e17742f381470142015c02a8479035224dc4318685106615ec2678f828143051c04985eb0bd2350c0bf8a352a6e11b446c84bf04fa361c2ee882503ba35240d488631066028c050952faa5e3e0a6a4c5eb0bd2350c049827d2a6e361ca5e80e5244a204440a8d49066a33baa9ec05b0c9611fa51ec4a32a7512fe2f48093033615a43ba8f352a4a3e4c13487f70bce17ac6ae8d591a8e28f4292852308ea3dbc96283a319920eac65044758bce17ac23b8475104a24dc04d84bf0d0a135c7c1553b8126066ca9cc5e90acd54de049819b2a6b17a424c8566aa6720c4417528f8bd2179c29a928f0036184c92a55318a1e0cdc286552fa6d63ba2a93c27d101a4b94a91d2a70ec1493648b88749acf05fc13e880712e34b74972409392e23e4c049952292e3024c7cf89711ace3e0c26d85e90bce11849268f112a5a398401e8541025a2384471886102ba0584101836d1c3a511c74c537580c64952049c9711ace3e0c26d80930bce174c0fa93751c3a08b4730803d16f254944708d291f26238c292886102b94dd62f385d30ba225c43168d671f061a1c352809f00724dd2a5cc607297125c64b88fab283a548e7cf8d671f0615cc29e8d671f06179c26c8d28a83b1f1469b527589ba11ba630cc6108dd359e2f485e71ace3e4c2f5927509ae007c29a52759ace3e4c30c928e9acf179c2f58d67248e38726b3cd671cc250ec9b58ee9013a54747d586890bce3a64317803724ea5074a9185d326eb1e847d581f515464dd2a91cd37283b3d4c7d580bf0fe21fa412d82631f3e1f3411c87a9040e2d3a93acd671cc254747d585e724ea13ac7cf940d845e174a93ac0372a3a3eac317936b1dd2027493a81f523f2034293ad36b24ea3ba29b5c5e70bd6)) (q (ReplayFast.packedGroup 6 0x3aca1e0cf3f258a3aba1a8c22d0ba5069677e92c51d4d058632386451f2617dc1a88d3302c221dc0d28381025e14fca7943818bd217ac75e92c51ec5069632386451f26058443b83510bee1fc43f4866103422ab45bc8e051ab612f409c8895008a00c40cd837d02e60abc115822d110e22ec1df87590e6237d43e6419f8bd2051c94b856882c305841a88645078228ec3238f931a6619142ba8f630a7e0e040978d830c8617dc2ff86010bba54e424c846d2542236447181a5033e2424430852d0a56058c2a581d7123621e40778c978bd6325a0b0c3511a6619142ba8f63078228ec29f8381025e17dc2f5819b02c2217446f846d093202442874381870200ec6ad43c1838612f21c0c6470c8a15d41688eb286a3191c3228f931db628ec1c08eb306a200ec0178d5b05a236f21a8c6470c8a3e4c76d8a3b07023acc1a88d5b05a2191c3228f931db628ec43b81a723760e0457a86451f550e0632385f70c7e17a42f385eb258a123c92a85751d4e368424c801b025a069c950853f0a6a3af21a8cedb1476191c3228f930bee18fc2f485eb055e22244218351258a15d46d081a71d010d4632386451f2617dc15788831056221c45d888910861c1c44088a91db646ec51d85ff0bd217746c18efd025a0d441a7838123d221dc0d3815b2522159c0ea8759093219cc1e080872836204c203827501ce392c22551e98c8e19148f2c2d71d6546ee51d86450c8e066c94b85751d663bf41688d5b23d23eaea92853f1ec53b6e13487f70742191c32285f70bfe18fc3308147155a54b46ad84bd0336070c43b8031055e220444488a910863a047598efd1ec604cc1a88edb094217ac0428087009a041416583310a293b6e32386450c7e19840a38aad1ab6066c0e1887700623a0475981a11c0a12640428087009a0414165831d1db60f6c79f8f9f84560372740c5e90bd6123c92a8499009a021243bc5e90bd636f49628da0897b191c3228661028e2ab46ad81a11c0a17a42b38499097a3a0401f84990bee0abc444885f0bee179c2f5846b09b6491c43b4f938bd217ac79092c51d5538162f485eb1c093e0e8e1883c9ef301140b84f75807e524a6adc5e90bd6356a7b7c0af0615249e34b89269ebf18e4a504f05aa5a3ba4795836506de3c1490b8f469beb068472d8df49dd31dd45154e678bd217aca834e4f9c9e0d941b78ef69c9f3c6c1b48ef29bc3211447744bd9bc21d640d080570bce37d4a3284bc9c6714f4a7c44bd807e18ac15788891106217c415846b0cde21dca0e84d9097937862f48de1094615926f0c0570c562de4a9681a10bce00fc6fa82af28ca2224421885f08d611b4a0e8de10a7a3da4948819b03863be46e74de19f1e13647bc4b79955a068402b8de11c5238cc733862b16f200fc41a8e4e9cb717ac3828ed09c9f179ca328e4f08d61364a0e8e5a9c67015c5bc8e3300ae2ab4714862b034237847748609007e3cd472784db08d63d4e6ea88e29e6b179c2f580b109ad38ce34386891c9e4dac7194ee9955a38a40d08de100ae3ba40508e4e9dd30a543158a3b007e136c23588d9126e1c3446d882b24ee1d643994ed18242144a6b2c22d1ac93a6614091ba9c3b070c9484d218532189ca3f4aada8760684a238de08c0b1c1436041a1834254740d080571d323484302936b1c66189c01c84e916f22ab4235460580ae3a6469081a126d638cc70e8e291cb618f427586891476189c01c8b790c0a47fc3868ee89a433a6470e81a126d6015ca1d8e6f1a423a4c2758689013a189c01c952d1d1a14f44b5889711b2238c46e83d91212213c4a5926301a21acc73985b507b934869b58e6f09d200e43138aad08d628f424c849b094234846de4aad8d12027427480391559251e9d392768c0b13a401c86890532181449b8947109623649ac85c712d53a660d08e671c3a3a7c2f385eb099e38c630493689c3b068402b8e1d1c623a647338e811da254b47cc4e818bd217ac32386451d013b462f385eb052a18ac79a8ed10d0a133a79ac0370c5647d2777c01f02d53b468ea893720de1c541ec92631e2d3926029897296f32de424d8e489d3338c401b80570c5613a48d486890bd62224442884d129632cca4686ae9c6306849b58e1d1c664dac77780571d323b4431585e70bd6133c34286090c3238c4442894b0d663ba63d087349da3179c27585d31dc93a6601b862b26d6179c2f581f51d3208bc77284eb2352222442680d10136134274cc1f5006e4dac3f8826307fe3b5c74c8889240e0da49318ed09d3321342f385eb09a2026c27480d09c8b0cec16a832a9c6300dc79a4e1daa3a068269bc6390f8e32fa556c5e71c6106860d085e7155a38747228e991dd2138c01c809f0d0e015c3138d370f421acc4a6884d01a207d42e94d379a6e068279ac62723513ba601c80571c8a189c74391a900ae3ba451e8dc29dd3222442f862709d23b2625092489d3350ec5564e3191c62374427894b01a238c43594e459c8a00b401b8ddb05c63a7a722cec91bb63a647c4809f00ae391446c88e3108a213c445933f1d3e012479a81270272209414d8f169c8b3b246ed8f8900ae3a6404f82690fee39148e18ee91d3e012417082cd1e720e8c76682971c1a20941bf81271e2e53dc1ae4ee98c561374a6b4e4591023ba474c804905c20b3479c8ecd052e) (q (ReplayFast.packedGroup 6 0x3b4a92846785aa3caa02cc6290bd219845568b791bea54b47cc8e8d007e3c141578f6b26ae1d646e481c30ad100260278661001213c402c8b791bea3ba474f8f390a420d941b78f17242e3d6202cc4f1001200f4027849b0c520f0423688db1056237c49288e31116218446c8909017e03b402685e70cde19b43ac86e3101615cca32863900b214ec1a8871d0e5e1e843e2846706e60dd47588f1b05b636da2b9c04f09360134314803d078211b446d882b0cde19b440588e3111603b474f82af06e63ac479c82db1bb5119e7438e9308ce15cc26c85cc8a7718e493387c70c321af202cc5e728ca04bc0b182af03ea3a1c02c8e9308ce15cca2892668a43126c31485e90cc22de46fa8e9f007e0abc7b588890eb2210c2b4819b03863be46ed44f18012013c24d862901da198455683c1007a11b44718845059e0b44a228ddb292e3ce2004c00905aa03b2233ce93040a39ea1a8c3511ce60dd477b435186da0dac73d400981da0b34027849b0c5217ac330800906a22de401e846d11c6211444591a91cee048428784af292e366a1a8c49b0c520d447ba8467006628f46cd4467893618a4026846d11c6236c422882b0cde1d649488a3d03363be46cd4351893618a402684f11cee0d44272846711c6236c422882b0cde0ee451e8d9b00663be2278c49b0c520a5601f81f7906a11b2004c04f0cc20f0429e8b79008a0a54004835109e23cbc1b2836f1e1607dc7a644f1808a398411691c71c9d0d460228e771d2639841168e7b02e60d8c09c8e72852b00cc01f8d9b1d26070c116816e801314f424d8629009a179c14a8351104e13c449b80090902146c50a44f18bd2179c28e8521194d0d462f38881055e0d4474942958c521a143438f351d0e3dac157875926ae38746e140ed809a09a43fb86610a7606845568b791bda39aca9682950c563af43008ee907462254753871509e237d41578ecd110203b449b460184d21fdc7748eab07460d94300453b809e19841e0853b0c52126c278846d11c62114335870d10c64a8451d87590e6618f473583731d56190c4bb4a3b8c520f04027849b0cc213c4236949b11b519ae1e0804f09361984278862908da2364484853b2a4a3af429688e310c2179c431815d03ea28ec33585d51d85218e1e0804f09361984278862908da236c415819b10c64a42335c7a10782013c24d866109e218a423688d9121214eca928ebd0a5a23744a58a3b1d8619ac3e28eb71dc23b3251dc3c10b5216cc69549779df23682335c04d26d654747508d211d9914ee2f485e7025e04b475e95011d4d13c601e803f155a39aa1e0c53b07820dd41b995250a8214fc7c78f471c6a3caa1e0c53b009e13c4a92803b0c5617a429f849b1b920f041578775111215a4421921489e314ec01d862b055e13c43ac897689e3220c415862b009a17ac337866b09321b8c27849778bd221de2b487e9812e1592321c5e90eea2e0229dc53f009e54947468ebd0c5200f416782d107833cac0a38dc9252e0f02295c63d2a250f0694881a70eb225da1c0cf2f1b9e06960179496809f0694759804f059a0e020d2c04f07021984556863d034a14ec43b802f12ca238c46d884510560f04948819b0e66184c74043c18a7621dc250804d0eb249da0d2d28f03490e062f485eb1a9103b634286871e6a3ada027c04f01da14ec43b80311ea625920fbc22b238d03b633081a11c0a2de42f485e70bd654b41c080ed258a14f41a88f6881db19845bc952d0702068470285e70a7a0d44761404f81da013a0d2c53f0701013e0d2804f03ed0696097812d0a560e0439381a483ef14ec43b80310c560abc444885f0bd251ac75c8f93033611b424c87750ad9013e29d88771afa0dd41b9836d1f26069438e87750a560f0493282d51d8607dc696804f033605820fbc53b10ee021e018933e809f00c42ee88890e0e210c0ae8087010a09cc10181f700a2013c9ee43c18bd217ac1e045758c560dcca358007283514ee2ba91e48a5717a42f38127025e14ec1c044bd8f8e1af2077c22b02dd013631f86470c8a03bc43b9375009a12f43f48f92897b4dd425e404d8c8e19140778877009a3acc29582d11ab514ae1b982db1f2506962f485eb034903be322864701de3ba451d8775094200cc6be86430bee17fc2f485dd2a4a15a41c0819b0a7e04bc23688d911c6242443088450a5614b40ae81d7010e02141398051009e49342a540ef8c8a191c02682690bd21fdc2f586611f2603bc5568b791ab60d943f492c50746180644a8ea681df19143238f9300e2051c94b81a70c8a191c25080331afa17dc30085e70bd6549494883810eb214fc097846d16522c8c59388d911c6236c0778861108a20ac0ae80850ce6075c2d48051102225e23f4c04d0c8a191c33081a1155a2de47028d5b06ca0dbc77e92171e7d05862f4951e809b19143238dbd009a03b629f87e8809b36f401e86450c8e05846be86430bee17fc300863f0bd217742f58775170a11b446c88e3121221846c192c524aa15d402688772a563a9c6998381025e14b429592a102c620940eb817f0a96068c64b80ed2499360e6de803d0bee058432286470eea2e1423688e311163acc15782cf1ab52e16322864702c212845c288769afb17a42f58d83258a35f26dec1610cc2246e7748b788fd354941c044bd85b6) (ReplayFast.packedGroup 6 0x20a2a6fc59d0b2e07ac94154d7a5d62c9aa66c473297f1cf42a554bd902217d2a5dc8110bd952b601f846ea943477c0cc549b987216f460c53b3a76606aa9a1c815268552661da83af1765525e8d7905f09b64162a49c411251d52463258482a91b136c470548983e207a429c5483832e0e8aa3fd4f5110151ee00d8098a8eb407c24e9192a8e31fbc3f3946b88421f329dfc03f29053a8e7518884821746e408551f98c9651d28f8d19b09ba41e27fac141277d3f3e01b91f9196508fe7e7836d1fe908468f884c6841f083c11f8210836300ec8d441ad836209040d652b783aa056495b5469848e082aa30c8b51b0551462e093cf247a08422f9c8070be52a4e54983ad1519445682184dd222950e6406924ca83b07c42005111a222445426c911ca837014c8f454118c8e395c446c88d0cd911262248c550ec1503639f8ee0a7e701ac2aa8494a77f0fa41af53b784fa4eda9d5c17d27554ede39f93ad901a536c2fa53a792c61d729c4c15715354dd6401875ca6df223415e53578e7e05f49005355901a4cee13e85f4a5d3003ca304bdda5d22f741d48c04a647136c92451c5a38a0aea98bc89311da487a7ecc4db1fb13e660088f98a5db304c1dd8bf4a5d30eb41db8bcea5ab2f2c3558bbaa57f055c0d55275850649d294ec23101b94a3e95f922b11ad49d640a930111ad499e8ed8082a4ab12bc28a524daa4617d2925c2bf0745489615f8e80a41f055c5a151ff8eea15ba8fec84b112147d639f8760a223136c2729110a3d300cc8f444ab8956018ca3851e9810647969259248a3774a9c2fa517da2fa104c2028bf2a2fb2f842068c06a0c3136c830503b89d2136c81d506789ba419a865c0af01b53eae2048bf69f33006404c4f93827a0d727bac0330942014c72b8f8301053dae02080da9ec713e491b4f5380c6124a7a6d48908d53cfe4b0875c9e6b02dc1854b8580622e12797d52528f53c5e13e92249e0b09e499d497d8d3225f277ec62d23fd22dea1688b68ae7168c2b94ee19006537a76dc4db29f93b3631693569d9309ec9c44ec386e6506a75ec807277d3ae613c93f29d6f09fc99145f3881a17ca589c277162520d614088349d6718c432145218076148225ec63909793ac601c9274878318a41e04eaf887a483a678c03919e13aae3168ee09d4f03c49b7458383be160a750c27f26a93a26140929c9d0f16bc97445f18bbe17c2708c6311c213a060c594cc9cd7103ca084e4b84ea4c5a499c2991265235e40a88d69c3b051c5564cbb8bce32ea708c03f08d5381621781e5080137fe3148ec89bf718c42a086429beb027434482fe9bdb161426a4de9a3be05ca6dec043038605c2327c64d0c9e1ffa6d0c3651d11360e39f83889afb4b949e284f49af3007c009811f044e03626adc1e70b35352603584909a5b097412a8234994f19542494c9780ce09b2630c17104692e3632382ba854f0d047988ee71e1a0f6c1bf82a6970b51dc03f4b818e420d7a598c5eb01ee09b2593c27b03552c8e14f845d0cba48e2589c5a925c928f627284db22f928ee51d8a3d18f605445894a3d82b2054c5784a3b95762d540ab8b62942b146c2d790ca86ef0cfc1bb49778d4202ec2e784d490c71b5c311483581d24f7c971471181d61b2427a466b8172163426a4643807e3182300c0af061917362f393b68afb0a2422d457392da4e4c2f7454784ee082a296c3b1075e2cc2233c80d27fd0f0624d92d4870317ac0908514859f04bc75f41f7807637a20b1c22b23c503b62b1873280b32e345c4400982c607dc02c8009009e126c31480ed0cc20b3c55683c1007a04bc2a3846d11c621841688db70702363a167c16303ee0164004804f0c52198429681a11bea0b3c6f38dff1c46119c01f836f293114b6027849b0c520f0401e812f08da238c430888b0a4239ec6f3838186e214b2167c6610af9058e0fb80090cc20e042b984670afa0e040fb80590012013c24d8629009a0f0401e812f08da238c46d8861111620ac290866f059e058a2beca3d16f115ce02786290cc200cc2a381a11bea379ca488e228a8f00cc027849b0c520f04a5f949688cf013c24d86290cc2363c6cd81a1006a14841e0938c870307dc1d380590012013c24d862901da01343308aad05a20f0401e812f08da238c46d8861108a20aca4b866f1b1e1d6493283810406058e0ae83b902c50b3e2f381f523fa379c1018e9283ef0024027849b0c521984167803f08ce37ec0fb81a089e318e434b84bc88cf0b3c01f804f093618a43308ee916f207de1e081f6859f0024027849b0c5203b433082cf1bce2ab416883c1007a363c23688e311b621144158466859f013c076866103420f041678e7709e20b446d8452d8402058a278c49b009a18a433081a1006a11b446d882b0cde1d640a38071252e4a42167c04f093601343148661034200d41e0846d11b620ac337866d1016238c42288d91212209c02c812f0bba0b3c6bc86431b36015470f8ef9090252f4364819d0346151c9ff80eb12c225a443c89390afa1c4429642cf859e03b2233c04d0cde1d64a948ef880b30024a9280ed1c22119c33081a1006a013c24d8629078211b4471888b108a03b401a94971b9214841688e8c8013013c24d86292a4a03b40048059078200f423688e3111613c41668e8d0a430dcc15744f18012))))) (q (q (q (ReplayFast.packedGroup 6 0x3052977c6c925dd507e075941e939b27344e78028a80f2ed4a038bcaabfb1a7426755fb8d261af2ae0c80b2b8157e616b81cc874b0b541d25301901e19e614193008ceb19e433a9238abef2b6c9b6931d920a229a004c00900ad0b3e409931d088d0596318853f059d057e0b2800302bd41c62a0853f20e1193632694c2abeb13e435a4b658b76168c5b255e18c62578267fc80b19fd53ce1d994f2a6671b3499955f380620ab2af8c62f097d54a63c89528a9071d54a414f638d323d8a9f5c42127d5148e2f08522a9cf200ca735057a0ba126c82b55d3aba652f2653c4fd194d4b6e13e92da949b292c526851b148557be34c84ceab8f2fdcae38b3eabdb02dc1f8814103e557ae67b8b630b5233d2491c46f0b96248c46e55e98b6616fc6ae49079022241ca5d52e790224b9c376550184ee054ca8055e789d23bf2a87d50f18014bbe9779308abcb12847d94fb79f6e126c7de547d97f6347c61952efa5de56d2963c0a928f9474696391d0abc7065c2b4538d8bb218c401f938ca54304bc29f92a0a67b176499e8e10abc318b4314911eabbf04b40978fee9c9318ac72455dd80a62e12aedc56f0aca06342ad521b8062486c15755d980aa014c89441458e4e0512aebc62f055d5736ae68bf4abab0eec58f55d39022540aae8c4ad05e5573e9e2936c9a5316a469455cd967a101c5f1444984ea1122ae5c1cd031a15928f3c3b323cd572613d83bb2b79571e2038be4ab8b04fc29a55c3802a008406f55c1a97a199ca8155bf8cce1bba976d2ed15a5151e0eb85a90a8d56f6409844c99971cf466552b38c624efa375d4bb25661baaaddc49d20d156e614f829d05e556de40a9301a60248a2a87cb49080e2fb2296c80f0eb21cfc296950ea8c34abca309286ab6b204c37652f391fa4db21bbc8b106ed46ee40691bb08cd140628081029b071a6427c84ce848f360c12383e2a3330a049794c6b98d6139c8cc52f3819216fc97955b3a34222baad8c05b057906b603e81acab5f0ee49fc55ad890a156aad5d15d09b64552acad56b2b2a1cca62acc5527fd56a62db8542ab07429c89c836d21e94b3e14185f4953f25443d547fb8ffa1fecac192cf05952a5e4a486ac8217042c9724145828a14e2549ca9715262a7a54bca97076e0ec45444a97952e2f22ac4d5890ab5569e0c5958288931cfc1d88448a923016ca4855a5808202626bec8071af929ae5358413082a2992535ca6b08222a42ad1c48d00dd51dea3b8084952b1cf454a4489891201baabbc6891df92d4eabb8b52aa771fbc3fa953aab43126ca654cd38816334aacfd17509d24172acec13b02d9566e32a84968f631aac3d855998e3a0d7267fc80d101e33fa224c80f089103d607a806e861f1cf4187558380d2560a666c73d0e7e3332681c4171a0533f62d78cfcab2f195424755958c0e5652a28c27728a1565630486e099971cfc66555938b9216d469c55918c5a47a25cbc41108262e5aac7c73f29b5560e3fe87ef0ff61f9cac1558d8d32134a8c8c49d2321562e05680ab04d956260338492ab0f1a6c1855585816e09b2ac1d28d0595560639e955aaaff2b0c0ac8af6aafb4f14972557b808a3bbc06f55018b765402abcc177074932462de85a7192125e62d481d712f155561dc9554aaef05440ab8b5ca65b09c499653a78e7e4e9aa34c5bb28d155d620893e4aae70eac5e75571939e27343114971900e25c2239c4730bea4f14999556f82724692ab6d4ff0ba554e62dc9538a9270edca494ba581d22e92ab5c6130c321b8225bcbbd096e2f0a8f3c17d0e7e479aab4c3b51791559e9f483a0a887559ca218b34934b10444d255678822101459c4f3587f63cd41fe546183da0c2a9fcc80702a21704a344875a8c221d2187c3bb061e4fe2ab2c4a30ab5226e0ea840b113525c613e81570b7225c2ab1c27d1dc1558634886bcaabf0a7c151839eaabb1a6c7b752a7a54e1d7aa34c27125ca24b4495886510da51a40d5555b886a1e14207896f0f5d556634886be90c71b6c43152dba5b606a2833d0672301555e20b8b3aaaab055c8f35553858201baaa8c04502d9553e5fa83af17a155364cb89990c4527ce4f889f30c4527ae4f489eb0c4547d61d891f4a5bb09f40a992dd2549552e3c581df0b01443624e910c8f9f319c5658ad902b22aca3b1c71b0e651d7e3b187cf0ebd55164039544aa93079c11a5547820609b2a6dc80d0b6e536a926c1590a85090639f91f5067e49344b082411166360aaa2c5bd0bd9550e2db85b918495506059830aaa7f4f1475348ffa506167a2c1c58311fe3a9aa9dc59f04ba156a5a8c15702a62d42480c0f1030a11cc3a18900aa73104c9475537aa6e0eec1db8acaaa6f2b441dc8bb6aa5f04bc0fb552b882a2d22a6dd4db0bd9083e0a9820eaa53173c98a51e7a3ce1d72a91c80d0be9547e0648b3caa2724b44898542aa034b742f753a1832e0e92907c151082e4f3c2e0892d1256219443681a9048e151a3d9d3a10f65328e0c2854896b7328c9078b5a994705440a98ca2a41f055c5c54c6798ce483c59a4c6782a2054c5df487390e64b925a9cb5302a6319a6f0c055285e378404154fd883e0d7aa7cc8070b724b92480c90109e92cc61438b30a9ef0ec46264c61803e078c63054cd82fe53324bac24712e953d612e83a4a9e705f46c14829907e) (ReplayFast.packedGroup 6 0x12844a38dfead1b16140a254c9a992384ab45c28d2c1509063338240ad1316340f956878cba0b548fb82caaa3f547c53b567989ee3522b39c7670ac9591e34e858b09a958ae27b93d28d4302ec350830aac4b1c7c29c5615816a13ec26855b38c26182c34155858b1657f2a81c58d042e174aa7dc4f709254c7698e8e1ea9e71c6c2c28538a96b1d2cb1554a18b76347aa40c17d296a53caa3fc6b3239a49aa106c1d5081e0832a1fc81f2ce55066ad991f6a77f182430c8734a73f02c490847cb887a0964130843b084a1f2c2135375808a02c4a7d5371867e44e296bc5e926e133c639083608487477c0b88173036e4b5a089c53d0c6233c2086c10d0486044a9b5c80b119e23444b189572c4a1d82120c81104814d9621b817d10f14bae2518502a38b1e4c42b4fa58c0e184c39a4247881a091a7c7c81f2cf13df60f395290b9e08dcb2b82389ed30c1c05995849e1703a4365943f106d3b963658ed19022540ca864ec58b0e14ca749c145115d399e16b94829643399cab48b209ccf0edc1dd8af29c2f09ec9cf4de38266591a33dc6770cf6188a45bc8b71bc537f6a50826c9b9f1fb42ad4d85806e0abc76280ca9a671844304868292c30a84b0a49018e960e823d9d38704650aee6fe82ba8bbb4bac0d544ab8c5e4834af8447997a62fdc1d88c2288ef09ec13f8a6083471b3448040a78d121aca050d37326b1026e7688057013634cc7338dce8137029c2558e931da22ab401e80570c5211b405088d90012179c2f581a3013613447be84dd09b62582053c4ab1d263b44556853f1e15028605080a71b9d068e2558e931da22ab401e87b3052e209423c805b1ed1029e25582e31d25028676880570c5212ac7498aad007a11ac46c87b308ee029c7be936b01423b9470b819d8532027441240a788ee3b4402b862909563a4c556803d08d623648e187b3009a36142ee8009052e506415d882523d206740d180e9013e029c9ee4f0baa4a3e3a768c4ab05ca3a4a255c4ab0c623c2c6e78d331da247149df85e70bd6491c7be86fd09b63e928e2ced10dc63c2c6e78d330c62015c0269481010d3b4625585eb1da13c2e318803f09563c2c02b804d2352220c4158e670cda1b8c2f5811b0a25399e24c849b1cce3da2785c4ab0bd6046c2588f0a895747146e78e17006e18c48d4888910be12ac75893651ef912ae3fb85eb2a4a3e3c29f81a1095612cc3b895daa6cb25aca8e8fa488ef17a42f5805300aa11da8e2ce17238a4d9426e8f7ca6cb54742748fa4a38b18c469993be9e171c2428a4d33893217a42f584a1093a015c0f78f6892c3385c72d8fa4916718cc37f86bc8f6704bc0968f0b1a663e3a2fcc8070f650bfe45985f90bee471417f48b3a35222cc44085fd23aa0bfa460c62b010e4d9470048b3a8fe46a2123c3ad067e1cfc3c2824712c24dd2123c8b3117a091a1bbc37711815a162e08277277548aea86922b2b795a0e2d6896c90d716bc9f2886b12d9247e07493dc922b247c48a568188821b743ff41ef8ca2123a0f5c1ef03d5594e0209652acff02d4269567d82a23282b3dc6390d7559e61e3857caceb07c499785372ce959de0f896758f3a0ff2b39c3d3051a116ab38c53f1f2d598e22f86392cc507ae0f58028acdf09942ad566d84be167ab35c7910b3d4cbe0f8932e8f2b1e543cc8622acd30054012816c9ddf00447775667866e0372b32c5e50bbe351a6f6c54d0b0a37b430c8532800317942f08000acc71a5431156618bbe34aab26c0392c9a23c4235565f8dee1ffab2ec5e50bc202a434784c8acb7222caf856598086070c04c56578162595602280da898702c406d400191d2209c47a88d909860004235564d8bca1784b265653816200a2b28c82708f9593e2f285e10d0e130223dc5e50bc611eab26c09f0985496e92d964b8bc2178c0978528ac93209ca1741d980aa11f2052d1d5014a0c040ec8824ac8f1c541a756458d0e131a9cbc02d01054c764778e559116021a43ac64700a6236472a91c327ad152ea5e93970a9504ae078931c825304ac094812d10e9590e394872b10c5590621f874b0ffd472605d91c8a7a701b4b2051a7a34e0b2a886d3d309424432b20c65d09254f4e7ef849b1fad0fbe1f793d2ac7f1c841ad563da1a61364864471f8e461c7c3ff563b89ce37fab1cc7190e2e1ffab1bc77324c9315613f880f18aa1132b1ac63d0e6958ce3c98400a4a7201c2dc878524a617b2937c0f124dd19e640a8678ac6321b44668444ac5f204c33c47458e8e1d14311562d889a092c467886527a94b2639492c8a60f09fc983562b879a4c6a983d307022158a63a59224a97f05fca5f53d584f24f52b13d2eb2b795436408937888cf20341db950d08cd133626685028eb7202c9bc892d125e258c4ab875b2c4b1f6c3775623877648a23e5c7cb0469028e27480a2a4871174031808d2485588624795972c3f19643ff561d8c9e1a0ab0dd3811975586636f9596ac2f05a40b38441258609b40f1934aac2b0a7c1955613a4f20caaafcc2d52bf1554e044955280cf019c24856118d9656fab07c40d08263352b06c27f0895228636586ed11420c6aadfc80b2b7d4c76366936d263a0c6ab05c18b0399582617882ef0399581e31a86830c264e52b02c71b0a65580e3098682ac032fec5df840517cd57fe5dc8bf50826)) (q (ReplayFast.packedGroup 6 0x27ac4fc85b92dd64ad2480c33113fd03de4d589ef01ee0cdc4c340f7820a240424c80f70a2e01c42a4861f0c1a186c30a833113fa1b14497940b13d503de4e681051202126407b83a72dea145c33e83310a1e5adc12f825704ca59ac4cc80230c360c2cb7a861f004e18340e685d326d24dec1af82f3258246b24e6c017020a008c06d89010932117c28b870518d627524d5c9ab020a1b8c2a4844312021264b7e833a9357152430f860d0c36185400b845f130e27ac1978283260626cc3658121127627548df89b906de40ea2a4c9c9066615244c349a9ad9627ba4bfc5bb11351526b6585491202187c306861b0c2a26cc4f780e913d63b94140950d125e1b14250811092f3245c99449019202273a00ec027003a008c00b89cc92035bd42b180f70c3e183430d86152a99076e3e286c281ef03dc4d496c882db1574b7a40f783b612bc1d396f503b61a0407b801d0c2a1524165897e81ef187c30689a90e6a5bd40ed8681074e272440f833506fa157407b819b0eb2187c013860d0046005c22f84612d8605b406b835f237e240412e82552cd6116c3e387c92bc231ac516908712f226ac5188a15145d26a60ed96f50aba03dc1da8a051422283450d92bb13510c5e3658316941b284c13d8a1b260615cc20489f908be54a450b49fb92424cdc41b497986e614841de88b99172220a0eec4a12269076e22e846103b622bc6f841dbae1226fa07bd705075e0ed407b8a02839f46e449040f7adb65c141da827b0866118422f932f08ba22bc0e78989142e284c0bf81db0a1203dcb8a8a1d0d8e283450d85a512f25ac44d491d9143d076e4c4832f141e118422f932f142e09ec4fd8a1b102a17d4a9f8a0c839f5b6cb8283b504f60e9c0e781db09de0cc450e9581102607744ad86ef0cc2291403881110d8a49aa522c2bf12ff183400b96ee83bb24c4a868a1a83b7073cb6d9705076a27ecb8a846108be4cbc22e88af148a284c0bf8a172e1e076c0ee897f15b6229c498970c92ff0f644bf926b925e5c324bfc6cd12fe1b1450d93c724d6248444e807300ee0032b87c27b086620cc494970da6f2286a18bc2b30635073eb6d9705076a0e9cb86846108be4cbc22e88af148a09ec21989fb1426283c0bf9715062e073c41989292e1d0c5eb8a96f52e260994b8582b3062e5c444695715902a286a18bd60d062e5c44453431788060c5c17a927d2dd6287ab89c45d08be5adc2818a1d0d8e1fbc4099713114e234c18c960d05ea100c1ff5713ad6e2874409971192625c3e9678a1aae1b5aec50756dbae0a0ed41d7819b2db65aecb8680eb141d5c360cd9705075e0ed4b6d832f13115b6e230845d140622bc4fd96db0acd5c2e3a583a2ae130eac4dc5707883a15f2b82c3a72e06187c3068734ae075bd44e4881f0a92008c30d8793083e116c129830b07fd31561db8c54adff0a341e296feae030a34b7fc81b083e116a8f2c03323c95bf6b5d8514aac71cfcab156fba366416ab7cc27923cd558e1d99562ab0328743648a0ea3170f6421651818bc6560251eca3d230213648c556f78932145a414c82901095bd630f860d0e655bce13d95bcade31fd42ad532d82fa4cb228dc51b19455b1649485eca3b35aecb62501ba3b23802808d0110936406ab77d1bf05e5119e141846681ef117422f80f6addb1074b6f48d788260edc46b56eb882626e2b74c6cb2b815b9e04892b088e71b342394a458bc6178452252b9881e4ae2a5fce1f297d2a7e54f892a81ef03dc28156e590124c1ab71c41f287d5a8e0eb96a29d63032441a47838f0620243d74e6b8c623ac245fc8bf1cd537be13187fe897700fc31884d91bde12eab70c74b073d5b7e0f283f8adbb178c2f0852e90ff18c443f49a5934a26e2b6dc0e901e226242838a0eadb31b8c2778514a9ab00c431794d4adaf1a1c26d86aeadab475493556d390ea37fab68c7c90e694c8e3169322ad9f18b435791fb249147968f28084ad9b176c63555b18c9656c24fec27f13fa044407196b693fb24848f689fcad970cd44e456c986662722b63c5a50b055b16011861b06164deab35c45f08c259aa9efc281021d4ee614093df25c93a1e2e08277100e3a1c9c992e48a930cbc2a4498d85024b9a4c5c80d0bd926064c585bb0b4626049dc898cad870a2421192848a930cc42a456c1a30a14f48c44549ad76144a28fc8250306147c2a456bf85020444b5ec6c5125e543274cc0c91d315aee36f845d08be040428156b984ba095411b519da33a14fc86856b788ba117c3698502ad4b1dc49ca53b983ce4ee2516c60d0c36117cb528a2ca36b04048da56b5a47646840a08174ad671c8c29956b18d564b9ab57c28527ed445681d9114aa930a14aa456ad8c721afab55c7ff0b1e5892b54c5d718d55a9e32c875528ad5a9635f8c6aad4709dc2d48872ad433e9c2748e18ad3f16942df85b7170d5a7627484dd1f095a6e34886930ffd551eac59546ab5f105cad742958c620a52b4cc5b90bf12be65ad8ac502b22be2b4bc71b0a713716394872b0c452c6e44185fd1b892c2e58d840d16155a563e49634ad270c2c183869f07f94ebe4b58039275d5a46845836b21e15a3e01e846aaa4700e47a6c6290c8e3d329e2c7c52cf54bc607592f112ab4f14a8647ab8502548a374c7ab12aa1ba294fd29f02bd4e863aa93a0928f) (q (ReplayFast.packedGroup 6 0x2714469825102fa0e0caa6913901220bbc7f591450c562e121cec96106260ccc1c2c2a3053e4e844f085df12c210e4310860f0c3a185c4e392ff11a609440bb817f073a0f24aa6402193d2268c13b82a3054205ac95789c303aa19240108015130a035c1c288a1119a215c82748cd92c20c544c280e90bbe10e41ef88cd137a26ce4e28815132f0cd44e348cd8bbe258421c82a3053e4e844f08335138e205497f8a01119627f44f848a1802a008406b898513460a7c82488578192274a1c2c961130a03a44f485df04ee0a8c150816b255e270c0ea82f90f420c4414f89ed067620444f19199137a0e1442b88a1224218bc19f930e90af278c4de816b103620444b086cb01d2177c15182a1255e270c21c86210c1e187430b89c510ae05f41c1954d079e44e242bc8110bbe20cc128892912a6230c97186ed07c61684352877d0f990e164b080e908720a8c14f9049209e0e149ee478385460a840b592af13a91926324816b12c20ccc19a8985134627a44f6925d0d96204445392411262254c9718b130dda16844f286a50f22215a324c9e905460a840b592af138e268c4d985099332274a223c96106220cea1f2c8d308890c3e2da93d085270f8c32483e482d726dc0b589c713ee26e418789a30526392c466895105460a7c4f596e10f0626f44f28a050a12270a149ce4b119622f4469887104ea0bb417789b70526270c28489e527ca2772187c16b13ee26e44e388091406270c50683a705da0bbc22388cb117a26dc149c78510120a8c14f8293137a4e8450083c913c227c4187899685272584151829d05260a7c150833f225e439c890914507c63fac17c82b5010e00c40528880941b280c4e1816b13ee26e44e382a3053e26dc4f58a052dc226f2502c3a926e1280e15182a12dbd26e64e382a3054226e420a83f903ca268a500c2a3053e0f2cb7049b99372271a4ffc7392af127f639e893893f3234c482936c939f1374397c03926b105ae0b589e3137905ae4db89f90c420a8c012829d0c1e0a8400a872f103e50fc2be845b02d6094c1fc89cf2b060eac4cb49f987a227ae30786210e5d278e151829f07860e7c1ce87e504aa116a4efc2892705192617c864893630a34942496193620cbc4b049d9a74215a24eac9b71386102c4d149cf936e27dc20689c2939342341b390f292c326c44b083310a2527161ef8385070e48024dfd633084926e620489c29367268c20389c2935709fcade49a984fe4bba4b0c1010dbe25824d2c78b03be09e44059356922b24544b6499f91aa392a3c1c5b50f052676310860f01d926662df92b48a1307c42844991901e4c1a4c7c0170cea1be20e7c1cf281526262a69312930f0ff41fc89818d3e3dba4bcc1e52dda0ffc39287e306ba0f0c2be495d8ece1dbc3ff4959a956046c8f7805f00ba3212480d6a72635219e2a0853f22d9187e3a3865e8c3700f4097895d08d91856404938b088d18360198efc8bbb16bc2e385bb1ae5142e13b827504e62a72284c2a305421e74200410b84ee16fc064810a88c3167c2cc87910bb5117e40992f688bb18cc35d416d893a126c8064017802e26e207bc27b2c4e2c9a013c3d32d85008e140935a803b2044a0b40178c3e183430d861513d65bd400e816d0ac6005c40880f713c6277c4cc817f02ae505a00ec9cf002e1b8c24c801d0a2a5aec00b89fd13925bd44d9898701d23b94a8682810cc224bc36283d11356044200ec9fd2d91005e07b96f50c3e183430d8615002e1174230801d004646fc284867d135209ec0138071221a117c4df817d13d649d440a83752829117e00e8509004e008c03e83371311009e4d4802308c203dc0138a0302fa4d0c50d402788c226fc011827b0c3e1184013835d01ee281443288cf12b2117c011827b140a219446780f7088914262308a230046007407b8509132209e403e8eb910ce1b1441d8a012d7647b451c4509866627fc4e440239352007423096f5133215841ea89ff0046277c2858815050617d4284892d140625e4509450b803a11845108a4903462402284c61f08c2009c1ae80f724ea54e422fc9a5080a27e49f589c48047008c4ec401d8a160072011c0f70046005c22f850901b60cd44e489fd13a9142eb7a856302da118407b861f004e005c1ae81710a16288c5258a43149e267c50e818502ae26044b889c914a20f44b81909d067e2892285d6f50ac605b423080f70a160cd44e489fd144229244ce84771482286c0c2898f02ae1772502c0f7270927fe52789fd81ee19e24f7c5b71a3d1186b7a83cb08c1263e07b861f0c1a186c30a922913d5260607b8a43149e055ca6b922888c326a4230833713de263c07b8d1f0b4226024f7c0f704fe56dc07b8023002e117c06d89d594661c14a4b4461935211844cf827b01ee56dc52749cd9ff2126c80049ab81ee11742a4c49d0942458a230c4612dea0f34b148563258252d4011861b05ae0cdc18585492c16095cb5b850e8a93187c013860d002e05cc931937b0e6911862a48461012e28a2230d6f5079a117423088af135603dcb7a845d08c229348af8771093645ba4d5d6f52582187c013845f08c226aa2a4d6f525820f3422e8461115e187c013845f0ac628a42a48a4d13574cbc1af454981ee1174230915f093a3ff228dc7430a3503de07b85490c3e183430d861513be) (ReplayFast.packedGroup 6 0xd461f382631de634a404d82690bd21fdc2f385eb0e3a0d4402b800905660e8c44a835d003e006c3f88ec51cee1f2465f86070c1218e424b84d71e723c8479384db09364aca3f8c3e704c63bcc38e87f704d20d4400482b307460d7400982b086a318d41f382631de60b9e3b893e884c70f9c131836b06d20b9c73b82e515590b9e177891a84c70cf414d83e70fe2098c551812d154e3c6c1a883fd2a4a0b9c7a38db70e2a00bc174805700120b9c6db8053009a34a404d877525224ab4295943d0336126430c8f59010a20f46908a0d1dad2a9e6948aa7013538fe6948e3501352a8e1f38d2901362a8c7218e3f2c6e2de2730c00f2691390e6948e6101352a8e1f38f1b1dd2390a1f3c3e705ca00241f38aad06ce0dc415983a71a52026c2f38e6f15463bda737c63d0fee09a41d1871d06ba004c8df4e4f893a4aca1f3c3e7074e09a43fb80090c6a1dc425995671c9d0f9e1d387f704d20acc1d18e7b074e3b14694809b0f9254942f392650ee217545bc81f504620dcc1b38de71d1a39cc01a871d292a0d6c74f83e71cde14fc0514e7b874e1fdc13482b30746393e1d38d29013622547308e4f1ce60d8c73d4efd807a00cc6ca4ec59d8a3bf471f836f1c853bf61b983751e353b1673b8e2906e239ea321c63106e6190a65cc3ab19713ae601e929e83df17a42f584a703dd3ac6251865e88df18a401e846e9be312646f84e5b807651e2259c26904b61dc494892ad096607326f7c771186312b495645a79872169c6184c458b72168c6224d3b866a109a694cdef183e34a42d18c189a5337bc2f38c1c992b09f41dc91ba96f716a42e08d3a8b6316c464a446788ce2fda5bbcb770b7634a25bbcb7b0b462dda705c6190c161afa6f7c4d91c1654746f74e0b89ca3e242738e5b1c15013e0298055009d388e00794f09bdf179c2f5924709ca139c7114de18b7a347a6e2c5c70f5d33ee403934499471d0c65147038e06597a655d3e902722254a5a8170992f406ca174c9183e21e74a7f83fd0d42488499745b19922324c2d88caa990b202475b4c63900a1aaca104b85908e4d62528c0870062220444488832386210c51cc82b1c1a0df451c430f83ae0c3a526d3a107ad28be5268335145d29363078621149a1cca120c3ad0481293e40886ee949b145c340896106220a7414f833b07a2292e25782f2949303a45094a45889e0cea3b9c7732729290e2df8eb0948324c4a864a398cde50c40424a3382fa05fc33849ed945e0cd44f64a3188064c12517c9e90042100c516d305138d28a631a8734944b01ac64b4a2381924c623d6c805076e1eb49a68cfa944307c43ce94130a6e0ff250fca0304692876a3284d50d3a1f3250dc285253208ca1bbc3772785285e07f8028942b52249434a138502493a43ec87d08fd243e487894c8347315c63a8c7918c6068c63e4a11a8324f4ca414a0f8c46257c34146738b7a5ac2338d3172b6117de33985f70ce1195632a961e941b470c5c6882506223c0a48ac9150a35005e00b8dc48cf7005c33d4a05802e594a3cac0170f2907ae00b81ea8f67005c3d94a03802e4e1a33ac0170ce9280600b92c88e8b005c3a249ff802e585a4fec0172c85218e00b886281e7005c07949f7802e4d2a4f9c01720ed27c600b93a293d7005c95549e5802e495a4bdc01712f508f600b823c93c7005c91c4193802e064a4f0c017236d064600b81908053005c0144623802e188a012c025002a05c24eec5b90f5d11a601c846893af09846f749d584fe11324bfc27712fd12ee29e84ba8f9751143e549d380da5a1a4e2c4dd2c99270e141922a81fb03f4aa9464d8c6a1932466c27d119926f640a92ce8e471c8c76249b9878a5a2a4dbc62b0a4111de14184769367005c1888961258521ce13b8872934b0eb49d3499784ee483a4c2c27d29cd23362db85ee9143105c9fc4857893e37823fdc71b1e5d1e0e2e295e88caf195c3fd464987663ae2244c0ff09110e7613a9574870b203c8fa416b87724eda010c02102d627a44e98335138e4ad42db89dc80430e14010839d050e183c30e86bf13a604841ef439d8b420e740b589c7256a27a21cec333070905ae4e9861d0c1e192437186bf05460a840b592af138600841ce828712c2188430b878307be16842e789dd13ca160c4eb850708c655c23c1c121073919264f6833707390f7e11c91b118d50e761ef839d080a26da1cec39d138d111e13f88510d8a490446888370fa211321efc2a3054205ac95789c2873b0cd41c2c2a3054205ac95789c302d6008422396c305123df44b084390c42183c30e861707a20f3c1e1898513da27944f9954d137a03a436585e11349008e408802287070eec33c433986d2423a010c78313d2177c4d1827705460a840b592af13860754324896108720a7414f802121ae439c18a8313067227b440889c5137a278c1c2433985460a840b592af13860a7487383df12c20a7c86b8313062a0ce44de89970bbe258421c82a3053e205497f88d3119609444ff89388673258418983150bbe10e44d9402193d2268c13b82a3054205ac95789c303aa19240108383073a0ce4307861d053e570c4e986bf209213a4893450984ee49621cec9a30a12271a1c1c1050bbe0a8c150816b255e270c4b084390c42183c30e8617062a0c4c1ce89bd056a0ccc4e3881525fe)))) (q (q (ReplayFast.packedGroup 6 0x1dda65ccc8119722c5281dd2d70ea2188a544c73f075a4eb252bca8d14ae0ebc5445039a072126c820503184fa5a627c1cf83010940ae13e8a5a8f371e6c311501b8e3e3cba809c4dd21913f3681884db20553f267e48fcd093a430a7e4c4a109363f223a7c7530e9e188a7f4c55325893f9e34e81a09e234b6c99d4d1b86da45022f4c80b101a346a110c5e90442085478843ed87da109277ec3ed033d1db63b687790341156677e906480d701ac2ac4f898166040a7b4c28504653d966d984a11ea13d66a3a84a10936404a0eecf5903ba3f9a7acc49b093a3fa23c6c6c30f1a188a473c8e722b93d260db81c1033d3bfe0b68efe9e8f579482e4f39815e261c18348e791ce4632795c4610ba53c9e12f8257046d3c86113821b033d196e2ab865b073606642b187569e371dac91185d09d7f0dcc75f4f118332067a781c63903b53bfe8bc84a120092436142890c9dfb12847da4ef78f7e1fda779c7f70c453ba6029864729a53b5e0dc81c7033d3b163ff80da9d5f280c0cf4e9f827200a208ec11d022a067a52eca5d1d3e295c0ac8a529d3f054c0ab8a6494bb2974547815114cd32ce65990430c4e4102659c62b0c5e41e2584cb0919653a365ee8bb3176e0ec45e44e7b8d9a4f1a671c26104b208d265ecce3076232f273bc6870955084634382108bd717ac1ae45938b26275a739c68928fd16763ca859c9cdf07b40144e6b83da38760f480288ab315649ce41bd808a06cc0de87ff1c3a0364109839c9cb7573c9e74e4384ae4cd2702c43f0316067a1fdce0507f538fe26587992cda140a714c157076a205420894689c3b28bc3ff804513ee03626fec1a10012329a0b0c5c702c137c631894ac9bdf26cc1954de9863a1a826f3c4a31311376e0348065033d3726250938c91cf42fc80783a722f6015424f8dc9107a211441388e3128a239ca17854509de1914807849f028e18a41e09277299614fc3ac86e3230e1c6c2b485132506061c9584dc980aa127c0d3802f0109370e95494830a6d36fe00f81709b6f084c0cf4db1816e067a6d4c785081e5a126cdc28903ca10741194d95982230243558c149b1f134c268869d0b35361e44585209b0b18e4a4a93bf0e2e1c6438186bc8df31cb451287170e321be2512d6030e5900260048a248cab002432a4a0f8012283a381c0090e0525660048958931f00244c7495d801225726b2c0092c7d34a6004954699e30024b4d4c3180125aaa5c0c0092c492de600496ae955b00246fe42438012090a553c0091e912a8e0048f689457002467849ff80125a024f8c0092b8927960048b8092bf0024b0e483f801227fa3ffc0092b151c7e004871e8fef0024b1c47af801258823bdc009234d1dde00496408ee700246f4464f8012193a37cc0090df11dae0048eae8e4300247b245eb80121c822f4c00927dd179e00493f6827f002409f44b3801227c21cec00924390e06004895e84db0024946426980122792131c0090ed5096e004877683df00248ef41a180121ffa0cfc00904d9058640187ae813709d42089631073901fe1e796c280af00245128492809f08046c24009801212bc00485eb1b0d0136325893680130024027804d028e37bc02b4009809e00241d385e9093254d42b292970ee2051c02bc1a10136363a027c04f1bde0e02026c25b04d200241d381cd009e098c259929100ae2de43ac804d1cb5013e3b98d9b001201fc02781a7155a0582027c07f0ee638a402781618ee2015a03fc7730fee01fc02b81ef02c238a4a9684ad2bb5058600483a7033d01fe00483a704d217a412d804f039a15a2027c7730cc2051c0d0807f1bcd002600487750ee6013c6cd800902c230c402b4161945638a42f48dbf1559013e004804f02c20e0641f805682c330c401882630eb21dec551404f8bce013c6c7826302c23bfc1c045e7809e363c0048d950342071455343819cd625ac6e1951d1bb5013e027809b9a52026c03f8d9502c21dcc6cd82630bce174c0fa8381111217621c0c03f04c617a4383885f02be37c4a0241618a7e54946e4404f80120e04027816080ff34a46b2809a809f015c02780090ee6098c2f5819b038a3bf45bc8aad2be6222442180851e2201fa556c2630c52128495095251d190e062568380907f18c4131804f0942486c082883e954f1dec948483f8c62098c2f5804d2be6220c415948f0a251fc6441882b29950e06384838080131dcc73b8db1006217a455385650ad212640cd800903de3c8477c8263107e220c2ec400984c6015c00487f12be52a9e3ac87710062098c551c057009a1284a3c47738ee60b9402b477385c219845568e1d04b609a40e6804d2a4a17a401e86291546372429f85670ad212643b94aa3807a096c13481cd009a17a402784a10ad21d6493b89431086217c0428965034e14fc7954a0d8c261cca1a8cae102d62f6a131c2631c7e0d4248dc4e925651fc690c8a0c84c70d4417682628ee71d649d4846c84c71fc41a882631a52026c48d8db71b3636a41ba871d1b2a04e48d28d8f0ee6068248dcaa30012015c1a88e43123654941a885e906ea3d1c3ba92ad0ad212640cd8aa71419390e02b804f0fe254941a885e91d1a246c0178775255a15a424c819b010a2a9e422853f11c62592551c2ef06a1283601894e0939f211c4e747f185c20d421f3c01f0619) (q (ReplayFast.packedGroup 6 0x55a68ad8ff7224600cc7a655679fee457482a8e3f226129861398a60aabf0a0413b8a52aaaf555c02391d8aaaf56ac26191d8aaa7097c037527fa4fe19b2aa8c4e521f54836317920d055d1ab631686ad08d9553603e81ce9d473a8c8d45547a56643d2aa1c7c50d8107ce00d81f290d729e460d8b3f183a30645dd8be504e621aa94ec121253919669e98658aa7f4e741ae55358f7254b68af81a090430a34410845a80d701ac281552b8f92176aa92c6890955458e3289162860b0c14195551d8dbe46d408096128b27164c0cf4d498c9e188a32cd483091e352432c83a2aa331b7c080832aa9e3068432a875683e700640f98ddaa9cf18a431691749ddf00cc01e8fc48d37048428b41358d361a7c131411daaa23bbc09b8135023a4c8206fc0af01bd538631c8e0b0e65535e3238946a9a70c84ac354cb8d8a20eaa56c6cb1275527e0a083fea9374e741af5495903e15f2a0ac28f103e116a819d033040241ea6bac19f027e50525c9d5bd089a33fc6ba45dd8bba16e45c951bba3762ff2396cfe70e59523e4038524a40305f466245b18b6248023c1c78317114a7e0f593489f572f946128fab253d2af60ac8157157952269ee9104a90320444028d608cb71b7cacd422984ba196a10ec229043a067aa3fc1eb0b3d51d6010822b2cd151a61ba85d8a8cb089410c819ea79310fc9ce93c8a5a700f496944a9832212a42ad539d827a4e729b8d3ef0d814d9e25488aea36707bc0b8513fa92e416688a83731911404e8d996fb09b241627e6d0b121fa0db489f4c899f9a13a480946bd8c7233c43da86bc98eb18ac9b391a8899f1a6426745d7991219e463a45cd8f721cd22c9c59326e1064e21f81930b9a067c0f085d6a43b566438e8141027a48741ad545f8d3213529e2d3c50f8a52922eac0170ba94c3e40d930ea87b1cd47f3d56b0fed1a6634c8fe68a6b161429a4b098d122c22a18c72b04d14b3e9678bf4a83b173c11d54158b1214e2a03c56923ee5a344574b758b7616e45ba522b807248aaa02c65f04d14bde97b8ad0a7f3308c56a8bf70706307a9fbc25904654fbe31c87bf27cb33c435f53dda7ba0dd41b490a2a7bb45141b690bca753309460f8bbb167e17cc5f2465b84aa08ca034c0690cb5013e1ba804ea49b171c9264dc5882e37124acc4af12b1186e29f861a93bb201c4ee52bf84fa4afa71fc4e927511ece01087b2907f0a1441f45c98b7e17225bdc5bf16f5028e01c80a28daf1b5c71f53d1901a4a923e5c03f280903f6a8c87ca811f062407e408b811e022c04a8a2f00511ae635c86b7066e28bc311426d856609b2921c28524854ede40286e885770a5c15d53a98d125b3a929c4372901029614c80a4825310dc0944979883a25e2435c40b10d510362069252a74f307c33c8bf6a747280c9ec5017866e28bc80b4d019a0233ac2e18cf69a070e84aaf81929973340c5b447278e4e52248d04c699a7e324c1db8cea8d5b47ec3564b0799720ebe1d78af707522c1a1d7c3af076a31a28b3c4db22cd4e760a0819ea7173cdc2748df6a70f28f41b79110a70b0084079538389d2400a224cc8118d22f242248b588b9317142e48d60a2ef45dc805501793d6469a7dcd0171f72136c7df501789d2137480b5177a312440c4609176a6e304fc5c04b6b8cf216f42df8b6a953f201c54f92e497a3304c5fa83b117a14d6ea9b8ae32ad23012994cadf18920eec60052ab97ea4ca4955503ba076068296cd2d917c14c5e5e59317176d45f68be9406a5934b24aab8c06a6af20643e652d7a5ae30029a6d10d1f920dd477f534b981e19e45fa5349817213429a2c0d301aa00a29a1d29118654cde60385bd17ed4cd62c385d0a6532cf42088bb8a62f105459a530f8f220682981c67918914bde33c8adea5df1fbc3e652db95ca16f456a52d9ad8e2ffa96bd52b18954b46407880918a14b3e60a841516794b262098411169d4b1660f930517ed26fe4df842ea587055c5fd52bb97ea4ac69828c0e84db0d0413652ad978a19e45db52ab97ea4a8693a8c0ea0ef491483b529f984a2fdc60f92d918314a5e2c585d0a523550ca4d4c418b5a3102946c1eb0b3149ae5b295ea817b097405e8192a4af1ae435b87450f6a1c0a45bc8b703f9493e2e08b6ea48f527c1564ce799ce4c14695523996ee34e469585af16f92ddeb4f8b7686a704cc1a9522b807a40823a8c7510cbd487621e819ea437008400b4b938b462e4a446c647111a383290cc62b1dd1387655180b71c39483e30392d0a403324c68f8c76a3eb1a7c0d051efabfa5aa2830c4e920c1477e80784a1231947668ae84e920a9337e68492b519bd46de0378a02a1871adc35c89e321851eee3dd86930d8521a613c8a68871705f4434838aa35b075443951a78d46188a8c3c25904ce07325a8c0b706192ad631986be8f372d4455a815915cd1e5e31a87b912bd100620087970f3545ee05885028c6f18dc9b4498b9262262a8b7c1a702c93bf677e8aa2a2db3b5c7cc479d8f3a50725adc2190ffe34a400780da8e3f1c7c9414b2b860e0c240088609237d2be65ad8af91655458e0048494a2bf1fdc39986070ead45061438234a27309b43bd5135a8be0d72897c049237a3caa864d4df0a65430e3a781a0a11f1fb41f583a09f6f3edc25095baa0ef08746354d1ba1fe346c8595043902e) (ReplayFast.packedGroup 6 0x571434f8a010c3e1ae477891869a770d8c1b78e708d3f1a7c33e806f103a1ebcae282f30032158419a83370ece1caca1d9447237e461c92b8a1b002225743c887b728be31ac43547af803219f434f87af1a760bcca1d94471435411e10a9298945731ac7d547af8cfa01bc40e80190ac6158434f842d287e28ac3f787fd0da61ebc1f9917d1dfd28ae03780190cfa207417995d52876461a34fc06f0d3e57143b3876a8d3f01bc33e82f3087a555a1f9d2cf25750f9e34f83f307ce28aa7a3c7950b3d19f633e806f8e1201bc778d43b05e53ac6a4b93a680df01bc00c828525323ac450d926504693ac6a23917297a72f4c60d8be5122a30726e1c2852b9519fe63592c480df1c1433f849926de573c0374a6b973e4ccc5fc406f8e120cdc19a867f0932599c7a3854900de29ac82d8ef080df1c2433f833700de1bec2a496671e8e0cd424c86e314d6416c9bb95690ed6571a535c5a10a1e13dc8d790468cff19fca4185650e0a006419a806f10321c241798a6b28764a648c38425056218f439980110fee534c938467f866a3a3433f4a6b8e120bcc0378819066e28bc53593770f9a18f43f78eb113c529ae38482f300de141400c881928764a648c3863d237e1ccc00880130fee5634b01467facce1c2400c819b066e1b8c19a8a6b0e0a19fc82d85a109a24b444f7947c8cff1c2419b966700de0cd417986e30032066c53588ad0df6206433f90470b4250ec94c855f24721e440ba81a11b86457a823cbf71a3e307a535d05d1f66411c314803304bb014c323927e80df1c1403796670e120cdc19a825d23de4b442688a6b26094b4654080c9169129ae9648a6b01922cd28f7c4991f6e143c09bc4f72d9901be19b8335066201bc45692cf174229dc5fa92d11d6d01be217825d0e120bccb338019066e28bc2ed8c6b0a0a128c25a86a100de47bc09b92d714d64a6c3d58929125e23f4362916b01922d049b68b3284bb309459f8c1f26622fda09bc5db20c501be12e825f253204dc05c806f009200a2535ca6b14e946e68dc87aaac07157c2ed85d30f22531c2cf418f831e08e2afec0b31e91015e27f8056abd3300462483b117b10e161c28b36abcb1d3c98d4c559776308c53c8c1b18aa2fdaae7c3351d1956065eb8c3707622feaa6bc9e1251550de0598db0a80b2eec61183b717ed4dbea418564a36f06dc6eec7ff264127363ce86a1265d22b6a8f8c0889233d642748fb6891f123c2488611115915262a489cc8a5b153c618418fa35646da00ccddd0a5a006440e96e12e16063caf2923a8a5b14b419a8ddd08060ebc5e78bb707562b421d7d305075d495e3b387c919da1dac1308259286d377600c8ddd0e965b84ac092569bbb1c14ae7852d2b0200643ac86e3066a511c37d95e90e5650ec8df80132b3250141308259087a0d049b78233288628ec6ee8e631cba364427494d6a80b00643959581066e28bca02850f0ece09a4243861ea80b1cac19b8a2f09461d9ca0255e98032560429695cf066a1d64371863d237e004cacc95e9087a45f49b755e98032555e37d881d2ba914b6ac080192aae14b2af2c3eb0df61ddaaabc74b2dc2495eb85818f24762dac6c2c71d2c6a0bca5b5d5c50ed514b600c8337145e14b4ae78b6b01fa495c6c24b6b8a5a573c00c8b6b288e416c37d8335103a1f243b38f1b084d551627d819e96d72dac2964ef188064b12676c7b912b914b600c852d2b9e33b438295c5103a1cac934905b0ece1edc9c581a099db1c14ae7852d066e555c19a8331288e416c8be8c910ba116c673a83691de114b6ac080190eb21b8cae79545066a55a42d895c5288e1d9c4ae876b0f6e14b4ae345b1866a0cc47d58c910dc65604ab48ced0b62104c5fb55d58fee58d2ae7d58105e5571619b8a2f2b871b3c3688016a6df0d046d98f651ea23bd402985f70c8e0dfc9b75545868236b4a6b8f30890f121c2458566a47f09e403e80e9247e5512addd23f267521ee43d8a54ab6f301c33c8c4a99db33b433c8d40ab4759dc2e84ba5a3da2e94088559b95be4c14568487b90f629d2aa7d54f15a555a68ad8ff7094255a2ac5c699245d03fe0ca80feab0319f400c556b85024d42ab3d4830acd548e344920ca2f702ac8bd51fb89d247eaa76c4db1ff503fe07f95a2a3eb39a48fa8600a7074e0c7d94019803215ba96cca750cf22a028fdc03929d945ce38482f2a0bf47ec23540198e0a006205ec26501791ae677b87b50caa1ae200cc019066a4d6a00cd2d9003255ac932905ba0b6139c2749172a0b7417c272905aa5b300645b5c403066a4b1233fc3411e62548c6fb4019866a4d6c00c452da87608ea268cb3b019229d200cc3352b02562c38585052ad619fc24c949706620bcc5b58e7b2ace48cc2688011003250ec2b487b3290609bc296867917f24b645cf5567a92e2dac73d86e322fa559a73dd3f529fe57f25b5d497096a1b8cab3833716d6396ca87929b0cf220345fc8a751cf62e7a72dd27d29fe4d225b5d497096a1b8cab392d716d6396a8f7d4ff23de0ffaac5c5052ad61ad419a958126b6525aac3cceb2baa34faac0c33527f114b65ec8c010a5a3122abcd4830ad1396e371956725ae347c59d8bf9180e396c5cf5575809233a2ab8c92f137945ae9ef94091749459e8b584e522cd55ae33f944705e545ae8b984d922d5))) (q (ReplayFast.packedGroup 6 0x17a25bbc5db28252d9e19b94e096c302dc1f8944d29351fe667e8b6688931fe42ad42418f862dda0f4c2d5065e07140dd828b2c120b841ea83cf07920cdc08b81e9048216842e993c5192200840e2804b03760e9c145833716c2128c07a81eb033e07f4224930f2c1e51f4a87958f25352d8601085650a1a03fc0f5819f03fa11245b0960108c6571a224cf551eca246c73c424183d20b840e281bb05165824197811700960b541ea83cf07920cdc1208507094603d4a7084489c3b0e9c9564449a43a008439887eb154e112494f92af18d64c3a224c1bb1c3a2a9a120c731243a53841d3844922a2584c33c8c0304821a846358bf6848319e495792ab0482583a224c50d074e4c5c2eb844919f14c5e0e283a725564b149a684f720c1267638e959283d30f3c2128117087a2a9c0f481ed03760b840e2804b05aa0f5498b84a301ea26740145317866e159428680ff0052334e30786210e652d862eb950f0cf2334c5b052eb87e24baa3f5c7eb274939ce26d8e72a5934b2498b5641967a10445fa4c1bab9a4a1c96744679836307c2338c22848330141208be0ac7f139443f4fd99fb23f82aa9d34f146945467469150aa8319e459d553f9d1a525c987549f8d420c2ca69861127e6140a2f4c5e91d1a1522a44d3dd2d225222a3fc58d269130365f0840b167517a659e8c13181e30342f496a2a0cf4c4c19595192b2d41868309066a8f751ec83c84e520e951ee27484e7233d1d5ea548e0b0ead4dae130825f26d51af63f687e30d794dae9ce9598a577184c305868328f5458e8b18799a6260bca2cbd41324f20c343cc85968893112493a92bb18ed32be333936a88932f242248caea2a32f1c59a8bb9176e2e645e486cb0cce09d422f44498cce11225ded53f2a82527a58ad11d21a60db48a8447788ee2ef254ec477162a09e454e4a958e7e2a52530c27114c1167e2cf955328fd2c5623b8bbd1629247e13c891ea18b139426d90c4a5b703741138ec4a0571dd438294e08eaf52bc3ab93ee9a034cdc6804d07a5b62b7a5dec281205517ae68385ea8b072ef45dd8b991786160c5da48ff8ba23d1479d854d11fd58e694885c318951ae606e80450d7158de5db8d1f1789546e36f851293ff03a40788a7a820702ac08147538ea627fa987d5c7258935362ef85e30bca3532974c0170e8a27fa861c26d05953e262b187308b67546c64040598b660162223c4471d412d565aa8bc886530ca47c45077a206450c1b2915894a318ac52840bd817a5c2a73dd4a92cf61dbc3b38cf096f7404c95990fa943b10fc50e4a05a5d228122d9cb7b0b6534ee35a8e7a8b6334ec2d84e5b8d6a396a3a8c6db0ea10c1621d930e81f303e41824e9f85463a7a149c7d50525287640c90c28f5b086483b47978f861e5a37cc6350df117760588a1c8b5b104c3d6405980b217742d643e7a9a60f9a2cec59d0c164a22b19c5c1186558c65cf8679175558a65018238ac4b0b0c1955621a49609949f855d1895e5742b0fc2d52a320ceab0ed4d30341527e1ae949f06b5585e853915904064152b09cb4908223002a30cb3b16922d2c4e18a62a69f1a5ca30934e8717583c1c592f6ac1f2f3c33c8bd8ac0753ac06e937b06c10f9e1f381a0abab0f3c4d855cf84924ee2aafc27d2abd564e1ae835b028249f2ab6c2bf067555a6a218bb6aaaf0b549d04327864e0cea5e0c04529d605c25d9c3c92c151cde23a873703162de248acbb517822eec5df8bc3122a2ecaaa2cbc915962f141c18bb6aa430afca414ae795ce2f223fcc7e50ff1546e1408a8c9d3316fc74c54f5852a43d2a3dc2cb05e54dbe024877295cf1ebc1dd8ae696ab2d541dd8ab6a5d74e741ac45b3ab2616ca588cb1117910b3e3eb82cea57716fc5aa527fa7ea55b27f6cff504691676a9081e70b3935ce009947a8b2715442a7859287d70e441f581a09a0f10f41ac499181d22642502ca2f29de2812228c45110452dc624d8fec8b6735042d98d7292bf1ed43df895e8e9f1d3c1ab94f5250d2dbe3eb92e696db202c37645af901a1d722d5c5ab16da34142d78d068b5716ac68785b316dd16ae2d585c516e13f9e1be83d685f70f6c17d4e61806600f47e04b95a47239825bbcfe70e651e0e5bb8b950f0549ee63d8cd508162d8a2ced2892a42184c2ce4a4d949a15a28fed2eb0a2532e68fe9358972f097c12b823296232e5c65c4b0b961610142098b10942f03ec50b4d6d8402422a668c73f2a2133366668cd10e8635b28e8d1d12a351d462458750a4e319acaa25257838a3da291cc223042e067a6dfc0111b7d2a6654d8a67080e2a6230ac4090c292e2e04e8105009d2bd657a8c7b070632821fac19f07ea526a4d4cb8b16c6299c4d48b7ea3df1e44b5951af840241d248ac5ab122933e680584a123113376b078cf9080a33723c1cb770f0648e28b9c28522e52e5691c85ab0b8a2e422ccc1e70b3116b65ca85ad172143868708144a2e708ec93d8474a2bf128495950e1a9fe468248fc439123d417e064810c9ce3409c26e90b69a534d64068809f21c11fe63f687f50ff240ea62fd1032106080c81b4ae989ba13a48cd4a0185660d04113821b1bb61a7a34ec69d246d1ebe62b8c5f07722ba235cc21f1d891a7e113821b1a5119f682f86ae80df2eec61183b915a9006619b8a2f003201bc40e867d0f5e) (q (ReplayFast.packedGroup 6 0x298c14092e5125224bc9208957066a0f3c5a5832d250a2ccc20f843901d220d492e94210d96584459c8a13018e0c6ca8b8b3d0c8e014c2af8085168a20f439e8d210f1224e2728ca630b7a201c14092e5125e255c631832d1665381e34a96ac87df0fbcb0e4c8f8d120c0250cc039191e4d82505c03f245522fe45f8e4a94135a747288e06934f00842018a09141628644cc89a69dfb10fc57d938a944b18d451247e78fce4bba778c53d1be13ac60d083911ac90bae16982eb00313a4e018947696f30a844f08b789cf705a40b382a10052280cafe4b79861a0c2c4d98b789cdf0b3400c4e5b8ee212b437c4dcf8e0a4f9a6d8cb9b179e073c5384d95a36a140c12f825704ca373c89c4cfd8ea21e5267cc07d25ed082613980c9041133962b795650ad115b62aa856c99a7020c8ed8e00981b20346694af7981a2bdc13d8c8099a720446264c1b8fb650e25b2c6070c1644d23fccb650ff1303613e828315e12dee5a4930516752a8e1148b7b154530265e28bb7177637845e54b7b8452179a5b0c38f16c2067a515c0150add27e625a89f893d34c0c60249cdadaa24fa286d443181a55a2145c5511e5d03d65fb928f183d0246933866e802b005419b84ad03d1005600a943b012203d41a082b312ce0bca133c43b2589005600a80f504c20a2c7b480bf04ce5b9c233c2e103f90a2e04880f5002a0a2c07a8267002a4a2c1308e3522810a2e05f80d5056207f20c7d2b518ed03d607a8337031e07a63b89606831f12b407ac091024200540c7816902ce03d408b81c51e92078c0f48ef081eb00540c7816902ce06dc23381c501ea0a2cadc811706663d241218b7903ce5094286873116ce15949bb855a8a1b00540f381e3022e0cdc3b7876728be143428186db13fa28aa3abd3eb2b45119e11793852471063e0c780150eae0ccc233828b065e005494c91412c16390c0c785610ff61f242e8921d139a109a3abc3d51435119e1ea818f81ea0a2cae5828b022e06ec0cf82e105aa012c00a80f5066e14342b280ff19a6280a07ac56301ea157c00a83370a0e048408b83330eae063c179829f02d206dc7a48b792472079c5019245058a119c48a418f802a05a408b812105160a7416684a3048606dc91c818e8eaf03d400a812114364a64932914088cf1d5c635846681eb0f3c00a828b094607140dd8121022e0b541708aa701ea012c3d98a03080627a2506c62f261a57c24ebd06106de525a4bdd63926851e5e32a84948ee7014c7fb46db8ede1d9c678897b1cf61b6c3da895c8e5b13e41f4c0b907d2275a2f4c09f2c890056048801487fb3a4c8fb43f188222efa05bc0b70b7616e45a7401582420052120c7c10f6e275a0f4c29f00da00a205bcc4b0b8e2d2200ac117002a090425681e907e20a2c19780b7087a0c1c1fbc01123a502de0db8f49154602dc1fb94d304c50fc619b8d33065e0c24185843d016e3d220f4c241095a07a414587712b95090600a811703d20a2c19b832f07e209042b1850d287618f40e685e9293d0fe631d940084830fc41668015065e0ccc08b81e905160cdc1fc8507287618f48c3824110461cb2120d43b230e4a64145960b066e090431e82a103da487459589e307f9090631e824087f31434ae58565009203fc1fc45e9802246fa2cacd1d260a33921fcc3f9087a2caa1fcc1b7054207bc7a48e6f15450fc600a832f0d42045c0f4828b066e0bcca3383f10ac2158c989850d0a06569c6d894d287e307a408b8015065e0bcca33828b07e20bcc14581ed07e50fc60db8f4915463bf41f883f727323cd21f9c2b30682582c94c877a87d3165426a41f1a90652d42b24015822e07a4199832f002a0fa4a1d95d105660d047a4943b0ac6141c24c8f8920d62d9c0f682cb03e245449bb932524c653fc72d878318d650145bd41f18806499421281f1269219fa1f4c0150abe158c0f4828b066e582c8c38757002a045c14581e9095a141c1978333230e4a64b0585631f124c3c90e92af2a7e07b43bd82f30c7a46fc39980110c32134a0f6c6071419005619781e9066e00540f6802107d250ec31c86c120d61efc3da83f30ee20bcc13687670566005c1a08cf087e715949f4873323ee4aea1f4c3370c720a2c8c395cb0ede1d9c9f241ed8f8e1b0200ac1e9022e0ccc197801503da4b247d287310ac21dc41f4906b092a3bfc1f943e98e621dc47d2828b066e07349f988e71dfe36520f6c1e9022e0ccc197801500420cdc1f4943b0a1a07b42b0876f0ece1dc44fe82f305664c4c1a085031e92068434c80b90f2213520f6c50d287641ac2b281ed24c617a48fb84f725763a3467e96a50a9107b6a7f927d255e07b42e993e90c12135463594051d610fa60f4811706660cbc00a802105160cdcb0581cd2532461cae5921d031a0fe43ac87670ee21cac28689fd12ba09a43db87910f060fa4166861f2cf231acae38cf918110fa61fc916322ee24549a68c1a802b0a2c19b850d085e109421e930f036e1dcc00a93170f2e0fa298bc9fd19d94c3eb059299243a26fa955c79129bd4a7eab48bb5145a2f145db92bd16694a6e1d88bf8a2a3540c2e985e90b124cba516cc33260a2fea4f4ca2d13d133f65e8934a9923311c3338c488bd34c3ca4b9061222a0dbcab443e98aca051c2018425087a090c0cf804903e20fa417991f728da) (ReplayFast.packedGroup 6 0x1b3ea2b87988a3f17142df8c3281430bbc05044f3903218d43da86b70de63bdc6a4447fa442504c9e6442da2aa455c7199158870b005428b429f85660d0414f9430835b1bf455a40a185b2006203ccb490142212403c8f2e814301e45a58335167626f4494891d0cf202845a6847f166a0ea459b40a180f22d2c19a8b3b035a19e203cc079169a0e1455980150dc6028459d9461035b0edc59a40a1885a1e8403c8b4d070a2acc00a8a63050252f449789570d8a24a4920881111da0cb459981ad24ba03a477294210d12043c33286b3005a0282216c079169a0e14559801514c60a04a5e893511aa2d3c59a88d709e62cea03cc385156600545318281297a24d446a8929123a1b8c2168b3700f22ceca3083a9166901e61c28ab3002a298c14094bd125222f448e893511aa10b459b8437248220442ef8079287e100c279841f166a2ce49e18b47060a1ce43a48b45030a0cb459986cb24ba03a449c83e1106513ce5a78385156600547288b3e885b20441c28ab300f2062c1e6847f09e650fc40f8777211e10b2279c3851566005428f8a6288ff0e14559807920861e4c3c88b4316722d1c2d1896d08fd0e165a4827d0d9e2d3c403883b16960e1453194bd09e624d419688d50a3f2cec964960c89e72d2413e883b16960e1453194bd125e255c3628929248224d427986cf169e201c4d08b330d96147c77244f396921b3c5a7880726aa24b44b184f3166e0ecc39f875c89e72d2441d8b4b070a298c9aa893511aa572459d84f3125e1b14494924104fa0df41968b33035a1b2c92e883701d23b9403b8e0d1972043a424d2c916f5117e403845f19f520ee5a4883b066a550241dcb35076a3cd2377c92f04964be2367c38516921b3c59d89bd126a235440a8a6310922752367c335070a298c5a487a104fa26845a588112a1a24a4497893524821b144ab86cf065a2ccc0d686cb284220dc772925d0c4e38348a88689112213cc75446cf96920e145318b432a1a24b44328b350c9305f41d592be88bf092c9ed438586662d2419b8b4b16762124b17427b84f61cf41dd9510868b54d439841ad90762cca094c27900fa203c1dd962d260d01e63638129167a01e45a6834516960cdc36986d514c62d045998385156601f413c91ed10aa2144432891724821924a668837166e2d141599483074e319c0d6438596920d145a586d516661b4c5a0833714c601e45a68129167a1b1c3fa880d26f21494496892912c6490447e883726660cd4159849f16763a041c2434580f22d340948b3d0d8e56fc4ad8931068a298ca868b48868b01e45a68129167a199c363801515660ccc59d827b0776117a03ccb49134601e41a28b4b2b861b3a1a2c345156600545318129167a268c377856113fa2d149788b408ddf01e4367c0b7168501e61a28ab3002a298c1408129167a1b1c4d186cf169649649738929125e49044ab856116862d149788b410dbe27f45998b4f01d220d418c8c63166a284c206807929911b3e36795c5169d1b3e1a28ab3002a298c3698b410daa2ccc1408129167a201c239847f8ac22d12094cb490dde1b3c23f8b41002a298c0758281237204a408746ef969a158c367c3451565147e8a89420868b2d241a2851f16990d165a48345226a2d2a1a2c27d0d8e570459e916314c6543449783450d8a04a4a04447f89de1b4c5a4847f068a298c00a9163156511fe5a6847f14c60054559851f8d9e2d0a23fcb4d16961bbc2b18ab2868b11fc13c8b410dbe2ccc07486d316961b1c4d085df07064d5459d893b1dca24a4497866324821b1492e883727be0444279809d0d1200b402980d12992211c8e18825014a0af41a2925288ff2d0436f8b3301d22d2423f84f5a3724f7a23fcab316821b7c59980e90da62d2c36387f50502570459e855f168a1eac772892d125224bc331891724821b1441b81110566014c01680851d0220f459b882708fe4c9a094c281237247b401680eb101a177c36389a10f564f1c494809f248223f427a80550a3e2acc1c18b3b09e6034442391c3104a05e44e783b30252505a4e7c6c72b620cb441b8b328a3f1eac4968917013e00b44d0855f168a2d0c39e89cf01a2147c42349cf8f5624a492082810d8e1fd42db84e311da4b9c59d8b4b0cf20ec436a8b3716664ed474046cf8eb2273c59e916314c61bbc03e8b4b0da61b3c5a0948f169d273e24c827d0bbe1b1c8c38b4b066e1b4c36a86cf14c62d045998b4f016e03ac21c88072ad635f49dc8525278e24a402a802d248220dc56d8a330d1e20cc05289cea30f1d643778a6322c70ccc59d867910930ed459a46ef84fa204436389a12a1a24ec494892f126a490447e86c512ae1bbc313915116661b7c5a08525278e1c44a04807709c6027c700884901a14546313827d0bbe10e4074883724ba4f7c08880530c8e1a24016809d00fa19bc49f91c3104a02949eb818110f11b3e5a489a30d9e1b4489a8017169944d61c18f35866a2cea476c8ed1e5d13ce2798f2f866a2d2a279c4f3156623b600a8e51169e3cbc2db8b4289e723b479a832d166613cc1998a629e6b0f3c1e18ab3166e23b60b58b3489e74d5449786c504fa03a4088807327be2cdc4ab892911fa49044968917101a50843658ee509c613cc18d866305660af4a418893168a23b4a5f4f2f901a177c0cd8015051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12642af85630c364654b0295291d5935f644885169aeb35f406d4a018df6145a06dc12101b60372295c1a7156d036e2729197046245fc11381f502423c0c863803d0c5a3dfc89590151d72118c29f8d75232a1c6c29580db222651a44408889104e1c1c500856925061dd40939169034e056a500d1971efe44ac80a82650a8a15348c780551401036e38d82271efe011c06d452b86ea0dc4889852b22d13ae67bf919722564054118917f03ea3ae48338f210aa215548ca918f025e12749698375288e444a75cc5670ad212643ba916906e2069c75c512b895e48aa833c265232e08c48bf81f5007a3dfc8339195225645a47f692db008e444a895d195025e1dd48ff8ce509321c5c969852b06ea444a833c54504ca465c2a6918f00aa127423688d9104e280623e921f09de44ac1918a009aeb3dfc29f91950e36419c6ba4f078bb61f043db8f0703413c0e7bf8f0281b7036c96d80ab0515471600a833727f9084631782109a5f1fac69743858ac60e126dbc62d2dad2e4e31495a08d731fac35c43f58fe60fd20dec7eb037925663f58958953b16e497445b5894a16d2035c7f500d5133620f91c481f703ec2664a6184a64daa23bc47715391b6613b8a608653019419440f98db203e2150c3370541035e02280d70e9f087c3f58db68327004c0c94725a4522e4a310c6210e9d14b6296871e8cfb18b433e43f58e4a0fd26eec7eb1bb94c5e2a78342a61f24a49208935087221e418d817726fd4c363e387c521754c1e1249198a5d309f49a84a35886e200c39f87e0916750dc18546978dde4fea278c021050a58a2150c4f10c721a5c1508a35116638ac3da87bf0c9e188c38e832f269d28d619784f10c7228d497493e92aa54ba61508639102e1a5c3da92e9002e09b409195530616004400f91bf2b320f2c17940b780f202dcb198c38943f0a1450f530399f24b6297ec28126722d2297cd42327bd4bc65fb8ba3039e307a6bcc0410232130a09fd4590b0a1864b0a85391af204fa977c4a325c313dca9852bf808e4e7a95dc053006618b46ff84a10c8e23647a691e923ca251c8e186e704f2479c70652a793c6096a2dac4f71ea50846271809f2be2084434384e310aa16d45064dd59baa23e2947c49f0fe1281619b8e2292e702c45178041140a48ac4f08f208fe301540188e93235225cc46087f104f22204405949d2c9149f602084c2a423011c90848438c8e014c018933f1102470c15e888310562224421862b094252cc0418e2f05d6499e40596f8a4a740ac179524589ee522a91cc05528e650ba390c6d30e413c4ea9d8f130a061fb4b374cfd99fa40ea915d5a528c6017402f8f20a3fb097c12b8234a3b708ec03c51a5838a47fa833c71b0515019e989951900ce419a087c10f268206aa51cc8d911c6236c8e18845147135269bb87e704d1292e27d8d8e937f1f943f687f50479259e1168ece8fd750ec09087eb01430bc405093e68fd710fc44a8967137e292c1ea8d49234a1cc481587ea9497536419b8bc092cf0d041598a4b06820acc022896705e6070c08c8d7302e126fe7348261087608ac4df51d7a99e3e9a512c771144931163b8856e988331146208c4a8833201440984188f13475c70643498f120d249d851d38c46257e16395e489e718e4279895ea38318045a88232a3731e848be418f831e324a8dbcaab256a2a6a8b7c0150675143e00a8563145e45bc0b381e5087a3d240b48a170a1d45be1ea8285087a07942b18561002a145ca98881d0da645bc76b80fb23e608d4b398f1aa2df158c00a85170032158c00a8517050a45bc3a38b6b1f49461e18e82f2a2df0cc41f95123867a4b02147c81b051d1dce3b99122851f0a3c22d516383f24eca819d03321ad4546138827515a110ce21b8433179d44d6a5490be9e0708b408ecd2f02391a463e28f03290a52e43488c6f21f318e43c6895c8d3f388c34f80dc8f1b1a4c3c650c589d256424e9c9d326253fb61b9916e9e6b18d4a614f2f840201e277bc6392bf655843b694a89de70cec22782f29d531c1428b4ea38086070cace4e6f80aa12749cb4d2f838234ba728c4a32c551fc63158087093e1fc2719c62b093e01547494d7d802a03726a4c01502ce53ba697c015236d33ee32e806d13a6128c24a4cb994de29541d58a7091230b844484c818246528a63fd5f10956220c2fe94b081a302748e0884b1296384c068840f014d02e605c916c80af089402b9464968318d43b88b4125c12e06a2f801f170108f60d0895d273208f2575c4a30add2b9e8fe85168f5f2b9c3d783b7076a2baa63ed2fd24b9319e29f92d296f7048c28b4b4fa10214fc87c4b4d8e3a1cdc67449f193e20a142b449d793ae44525a5d2a726a92d2608793df15392d1e36595d28cf71ca433d4b45990231b42d98c7f0ae631f25a1c26127ed2d063e087b70fee352259fc03b16790bae0298e9285d30ba41754b3d8c5e3a8a59dca2f0026006ca758a1e967353ac1af4b378f2651aa59acfed04752cce0f6863d1de5296e546938914b52ad6161865e95674314b1e4a638bc6178469749cf86760c8c17949a38516067a4d0d3730e5d25b650b8f48874b0e941eb48edaba215aa46bc7f50ffa4fbc3f3489185c639ba42ac03728ba12fa424c33b10770f44b614799a6b24dcc053406b84ca01aa379c3cf0675) (ReplayFast.packedGroup 6 0xd0401c8f4d093618a421e84412be212ac63f9525110a1a14343875912960c2476e86b11db216d43d0920e84c3100c74d84e904cd03f6050818106820acc07e82f2846718a49f6419da94e528a07ec7f3017e013c07e94a719010606027943b289503f621e843b084a109c3e48ce28123013c0508341087e10ec029818105c222449f38105002a067405f82330c52128404891e90eb22bec07e938a84674f9c00a82e11e6250ec72e8f5b06820dfc21f81a706ce2bb20cec18111224f9c050819d024238620cec015020a0b841a0843f087602443ac8afb024237da0c0c7f301420d04038804f056610fc21d8181033a041400a80910eb20f5c179419d814252dc0278181033a01c41a082b308823bca0cec3410942191c01986e3202a19b427489451116021c3828e9a83033a540c080bf27ce373c37196a11f4e475c2554181880610ec19b92c5017e5a8427392091f35013e0508341056622dc119807105e602842a988b71c5608cc1a08053006652dc3fe826b086210ec1d38261030236247a88ee71d2a027425f870505fe22044448313033a21347228105009e5774065827102f2458a0c0c5530d4a22dc7158261014208cc1a08053006652dc3fe826b086210ec25083871af639e4736809d0e0a3914082801501063dd40488ee9107a21041898315238606744258b6d1c1a0604065895b22a207e4128438786821284323805308762942130c8b70fe508ce2a98e2b046609841a6c2a71b590bee0fe87eb1bed0a9e0918dce84c302842a98e2b0466098445b86a5068210f4218843f05da53146d98d971aee368c99f8881110e475446382a70fd653a46c58da5013a0da41ed82fb179a0c0418a8705070e1a345f7841926f90a9e45b8d971b66154c7158da3014252dc0fe8d911716373a130cdd105da3cc2119c8b7014252dc1198f511d2a00fc8d48881115250b41b78ee7074e0d0478682a706fe0f6c301834c846708cc0828dcf0aa508ce21e843f285622dc05087f3007202fc1d3843f0876283443d819b04b2070c5498759046622e212cc0a129c908ce2d8843d04b2098421d82332a1e2a645458a8d257a299245cc3411cf23bd499f88b91b4121ee21f843b10f528361d383410566048c1794a0995f6005454948b78aa6028417182e111224f9c0828015116d024602980330c52191c2508090916f38ac31d8341087a10fc45b8a091ea23b9c798943b285a397478681a706fe0f6c57f4a098682014c019843f087618a432384a123d2020c42286bf1c16251434a866f0eb22bec7918c6f09b23cb245bc341087a10fc6d98dad1b4650b46d2837f2a15154e12c8261141a154c17182e111224f9c45b8db3141202fca1d82331e5e3642504c8b70242362a45bc015020a0d043238629087600cc02984a123d2020c42289450cde1d640908efc8aa71fcc5068629014210f422080390aa63d5473c84e9267e246c4428f651296048c9f386e32406481476a94871e81154e01c80bf141a18a445b8e9b267e220c41585530932128424d8dd71ee238940918063141259645a14553941a18a41a0864700724cfc441882b256619bc336969d0eb21b8c71293e70aa604147244e25941a048c9f386e3129b2e4c9778f70916f283421e8441116e1a14344868706123b74736891b09364bbc76c48b789d200e405f8a0d0c5209641308e69129a253c42f888b1bfe11ac99f8d97024622dc1198f2f1c4939a6506862909d210f421d91b90d6528360508fa723ae02847348f511d2a10f421d87f309d246e45064e6981423d4412c826111224f9c0908e19287608cc7978e5c96873a6c7c28e630402215245bc49b1cfa018ca5147f3916e1fac0fe40a18ee212b451580a08aa7246c9598dd709ce4f146e54467825a056a120c27309d2480c6fa8e130e5e029c2e38805257221bc918421d8e3635fa0edc4a325de54c427e84ff043a59cc2b28567262609043b78775070a006478d945703863b5c303861103b60b8c0fe80bf2d3a099c21d84031686571a10ec4a32a6213fc27e92ef0a9a15542a9848b04823cac233856f0ede1fcc0cf821d1e422cc44ae82890042145c3db8f1b0ba23d1c31c917d20c24b123f9c56f1e56110421f8259087a1fcc79d87c50f92486ca1586a31cd25a4c6df823288cf4bbc2a684a32a6213f42a982411e56123427f80150a2e24343f9946f1e761f248ff8019234a495c05f8466a3ff0054b2c8f69017e0b8c0fe424184823d128d7c7f52a6213f4aed51958aca159ca9883850da625728c7c7b70f8209b2863c54d298d14d62a68534a0cf13dc91b4e738c5a39ca6f6c4e3240914d629a801f1bd940562508f4c840b4054102820320c940568d791889eff05fc9004f03851208ca669c6952425127e24f805519a52e062c28d8317013ae60e5912a95472e5c5514c2d985a04ac5d84d75a92e3ee40d38c889a771cfc5ed4cf19776105c6124ae98d960c6a311c62313c633c43e648ff8e3a5b4239bc139238e05c423a822f1a76285c39b461b86fa0b2a06dc4db01b505162e7814481b71a9406d8ae920d9036e06d819b09ca465c78190c7007a35d40fa823122fe186c889946906ea220444488270e0e057c0ad84630a7e001c09391952d2e1c6ca6395290b0e23fc2a2855f231e11f427795308c3707d400a819b1e06431c316863d1afa)) (q (ReplayFast.packedGroup 6 0x25b602791388edb013c3b6490d809e24324aec04f1bb525360278dfc8df3013c37c4009809e002232ac04f0ca9249e0278a0e8e07013c38148c7809e263a45fc04f12b922e60278d64916f013c61848b3809e2ab2121c04f048522b60278aa690f7013c4f247ff809e1ffa3fbc04f0fed1dee027877a8c9f013c32747fb809e1fea259c04f09650e76027839c8703013c1c04269809e09a2131c04f04c5096e027825a83df013c0f741a1809e06820cfc04f033d21d6027901a8ffb013c4d1420d8b8209dc9e7923d04191fce1b283732146126c85047eb86ca0dcc85146ffa41637fa36ac2652b111a163ba845a8c9709e49a3430d87aa0c322ead593255d0c36027872b102e005451785630ac2192c2ea81a104d233b43c9878f0c3e50fc19d8067061a2d4458c801122da5bba325c563002a28bc23a804f053e33b4a1f82c322dd17562b18015145e11d64fe851486af11d4a1f864b009e0d5c1e6874b0e564b0438e8015145e0e048e94357a5821c74514804f25820d5c91d80130282006c9318475287e45f42b0833d031652d400a8a2f0ac64c4c3428ed70aa63bfc5f1807917ea22fc60a4357a5820d5c39a85d505ae52d22eac6ff0c6a18f4304860708ea50fc28792c9296a1d2c00a8a2f0eb255b440e8563244615842ea93130da91bfe23a943f296a005437d956c88eb062c96083cd002a1c742b1876f0dfe11d48478a010eed11d6146818b296a4b0423a95f88dff4b0438e80150dfe52d43a580150a1e10bc5b5956c8dff109c212835f08ea1f2437f4789885e1c4e28784268dff0a1459d46d5816e45da346c2852bf11a1612b95f88c9752d400a956c8b6b013c0b38169042e25b22d8d5c10cce306a2a9c04f050a3aba247c1f5091e2c7455e8af2891f05440a98c8c8883013ca1e443f89ee123a21ec04f0a9a1fea21dc2850f65106e0e28c52870f0dd401d841a8543471c8b98ce880b70e1c7e382d7070e3f1c171804f21260e1c7e3843b054242fc841843d087e42d402d864b0aa642f448d902700824acc27284db219642ec85b90991e320a5444088271a4204fc240851d217110fe1c38fc7094a10f4841803f054242fc3168e4108d6136c97090b6887b0e1c7e3843d05e242f221ec49921060a8485f862d093642d4220843d21323c64442894b087e480a21ec499087a10fe37185b0887b013c24d90b508820e1c7e38063093210ec15090bf004210f427b84ff216e1a1c2559027008202bcad293a31dad10f602783871f8e1104031843b054242fc0108f532a0e184497790b70d0e12ac81392cb015e569492193d8870f16d4841843f0d0a0a8485f843d204e13a42da8387210510f62da9083054242fc34685b521060b9485e82cd212621d421e468da6461a32342c68521791a3695f90b68d0b16d417290828b6b154c85e84a1054242fc04392b31d9a110485a45b18876145a2a9c43b0e1212b428b4441854242fc26d92ef216d10f617090a68877048c7e3843b087e048481382a1217e041421e443f89420b9485e443b82463f1c21f84990942127485e90b50c6a10ea21fc2a1217e0484813891b210510f6166909300a6431221dc3370ca2530a218c4f92a610a8621882a108323f1a218c2a1095e3f1a20cc70516f50dfe31c9400854301c4150837f05c20b54929437fa14e0a8485e837f204e01c438281210d820374a228e0b0a2e5b0c84192530a2655b449384ef2c06427c1b295f31102209c70f84a321690dfe15090bd06fe420c31d80bf19a639c41c3c2e1059a429cb69909286ff0a8485e84a1069e42ec1b1c4e725650d3e382954285431bfc3198cd3216e0bc416c82e505420484360834f09b24c32150d0830c62409c738834f020a0a847e79098869f424c1a784991d510d3e02790830c623f1c02986a50042384499e91e511b2470c37f82ef214e0eac3b895b1226a42d425384f2869b22b400a8ad2869759045dc4341809e22ca18ac36f06c60dc483f43138112073217fcafd082a2ada17dc2792c4e4f5215cc6470f110aae06d911e854f02240468e6a84d71b54a8d42678bee36044a242619c2e2c9a12cc0c11049090604e923883fb18ac25f41818e7e16ba096c1c3033903f6044808d0051028631689a12405024631880392352222442f896b09d222144a5884d110247547e782410e5d013e050809101fa3744171804f03fa1fac70c404f8142024407e8dd105c63a541a0804f1cba53a41768f0d1e620dfc1b29508809f03f405080911ba20a9c01c80bf01fa028402780911ba20b8c74a8d8908060d04b508fa723ae50b4786836d025a17649068dfb262222047cd8805115238d43898f3124e60dfc4b782b9069e0d2c365870f086903f607e82ed04c2096407e81810122013c6cb8d91286a375c274887f0a8238d46e5426181fa024402782ed04c250d46eb42618122060407e82ed1b2e096448d84992349096607e8181012207f43f582ed1b1503f60c080fd05f6060407e8e75012236b405f825927163cdc48d95f110fe126424d88811e3a23940918063294638ec29f8f290a9a4bbca838f8b1e45096607e8091069903f60c08259054e06043f980fd002a096402793e70dc610f4220826104ce13a4b4e94871dd60aac441882b1299099e01c86e306823d3424d81c304ce398c7b883731d6615040ed8fa084cf) (q (ReplayFast.packedGroup 6 0x126438e93e9272a07b431c94fb1eb10a86931871d238e0a8467484210a1e1cc2493c49911d60f742748926969b22bc6b14ab18bca17842ef8d52924f498c44a8727124d28fe5a691c68e4f1c7409c889525121c9c3aa81972a6213e427d88b7033e07043b7856e924f17942f0941314c6348c491c4f7115d23ae38e889505462bbc39b80112c8e076c24c88af009d1e5638d8f5e800b0014b28471587ba00e424d87948df31c8c3cb46939ee62d447ae458d81922ac2260c4992a6111ee6fb851288bb18e434a8df70d7d076623d81d91ba50f761ee8e210982139470a81db1c061a4c6c6803308fa12744778845242a117470d84ad1889117626083dd1c42139470a81db1c061a4c6c6847d11d620c4316845d1bbe163470786f90ad222bc44a8df30dff1c5409996dc8df3178c3ac8c968deb17842ef8d190ade162c45f44c189821a4c6c644c188ba13045bd8e1b07ba38846ff92bb11b237ac41388e508fa33ac7018e511c111a4e22e8ddf025b048c09644c188ba377cb30869309821f2470a853d1c1e1c6c09d8d7f2d4a36f47018e1b1f6e363437f847a8d2717842ef8d3889830084b3085e50bbe1e4469284c113fa22fa260c5df192611746ef87dd048a09343e98d3f2aaa2c7c0e289b118d237e21eec45d1bbe18e41ee86050f8a1ed43df8e150a7a383c9c0854f08df096c0d043dd8c7211746ef85e50bbe0f749c0871b0a9e11bc3da87c70f7e068401088631a8d11be22e8ddf2702153470185df16f63ab470d855d093634421eec63908ba377c2f285e10bc6383c349846f11b2209c47289090a4e0f7429486030bfe1c346f9800709820a8c9f4926309063824b3187350ede1e4c32a8e028d2718e43498e090d2a0e6c6ce87b50f8e1efc8e8802109f208f21cdc6390bca178c2ef95430f8a1bd437e8701147e17446a3839b1ab11a4e31c85e50bc6177c25a84d91c2a550c3e28f3b0dea1bf43808a3f0ba2351c6ac8693073511be22e8ddf1be250ec6f2445d88ba38542378e1b095a2dec3b887a109e63884327c5e10bbe150401e862d09ca248a237c45d1c2a11bc70185411add11be22e8e150bc61504327846f11b22424b258e0f0a9a349a327c5e50bbe136437c445d88ba14fc707871b0b1a386c256863516f61dc43db87c10f92159432780210a9e249a2c6c71b03b6380c24d847b11d223d47ca8e2119d63824a7985850686007c2e8854f0f82283a22ec03d1c7636347158e030b1a38843e2845d1c3635be24d83c088bb18e437e84b12ac211721e0cd6f078116363168e171c12163424c84b108da35bc70d458d8bc2177ca988d5d09f616342c5896f0ade13e445f4e2b8bca177c1a78e211c2e1be67158e0888bb1bf437c845d0d26098a71dce3b03b6380a71dc5df093a11f441388d9078234442568e1a83b317942f181d89c5713dc6a3474f80be01743a74e259b9a13946ec4e1f95323b3a70ccd931cca393423e84db000125ce08d897309f654c270bcceb11e25232640c5e50bc652423cacd6f118916262c487fc84b71bd4aac41ad8dfa18cc0d694af2ab21a4c12d439b934232042c587950b0e19741cd4d6fa41611ea42dc6c10fbe1784122824f0fa6177ca948d6f10b62ac26fec49b08f51a6e382869a9bf7592c09795329bef17942ef85051851376e62d91cf1b6d375e01c88c58c5a231223ec5e50bc6015424e847c99d7136cb2740b9816a02e25a8c5e518b6596c47c439b915e2d421c9c39b07260062423c5df19d506a603e864b268206a2354c6cb01d21a9c35485df106a284c971802d1252490445e925d15d253249ac8053086a211c05282929ba34b545e34dcf81b647c26e5c4e921fd36ce9598fd281bf011411680de9b5b3c9c6d04da58a7a433a6d1c50f22f9368600a8a2f011a02242a94d97802a28bc27f80630aa53656aec80849b230cc416541af80fa09e4496892f10ca1b140d7824b0c95362e1e894949b132ca4b3e8b88899f06843c884ce9b0309f4a5e892d12c6202c9ff44f38f8e0084279465fa6ee197c3114d7b864a0cea6bbc6dd06750f8e0ea83e28dbb1b74b124d6da44e0f8c0ea8b869acb47340534d498a1601e2690c15100b533f68208d6d2209013e02791949703013c5c04ced809e44aa671c04f1d7132360278f068c47013c311413f809e04fa4dfc04f137d32060278cfc9663013c5984721809e1c8263fc04f236530c6027916c92e7013c4b94c1b809e35225e6c04f254d13ce02784f2823b013c08e4057809e015a05cc04f01711a7e027869e977b013ca1b4b5b809e2d6a599c04f16650d160278344847b013c11e49f1809e27c25cac04f1ded1a4602786909683013c5a04b8b809e43e21f7c04f07dd2a8e0278aa296f7013c72d4b6d809e3ac23cbc04f0f2d2d860278b6096a3013c6ca4b43809e39ea36dc04f0db52cee027952c964f013c975428b809e0a2a58ec04f26dd0fae02783ea95ff013c5de4afd809e4b6a1f3c04f07cd164e027859295e7013c5ca452d809e14b2576c04f24e12ab60278cec954f013cac54a99809e3c82545c04f1d89299602794f08e3f013c38f4a29809e526a0f9c04f03e504d60278134941f013ca2f4a0d809e4e7235ec04f0d79279602794648d33013c34c44cf809e133a4d1c04f26e12686027903a8443013c110498f809e3d224b7c04f1dad) (ReplayFast.packedGroup 6 0x178c120964b0a52149c0058003000e049c30185fb0bfe1c3423684830932126c24e88e911ea132417496a51ba50ba60028dbd1cbe393410389731cca513c72c42419222242c44588ab04820b4e6fe8c8105a60bc416ec0051cbe3b1c08d806085a7320423e8d9f1b260a846e9849b03b10a8631a84ad0ee2081c16991a527d237646cc8daf1b4e00fc1b295d68483242c4558c8108fa24444458d6f0482374c6cf8635095a1dc4103865305ba376434182e91b5e18b42908d98848300f46b7890b11563204488888b04823b1c16882db1d2e3ccc3188520848312bc640800505be081c7658e17289e3ad44b9847d1902373416f8ec0840f1dc437e84f31449030e2a6950709fe10f2007c53f2c9500162ef85e1001e001468c84b30bc2177c0078d5c800b17842ef8005001e2e442f28d5307ba141c2c68d38801f0904061800507ba177c064800f066e11742828aa108c62aaa007c3dd018603242748207001e177c1509543073639942c2967115550a862f285df185200542838207000a0a8427c8c8c85430f7427484dd000a3e1c3e285da818700142f285df16fa2e0c0618a690a0e0a82061c3dd0bbe00145be84e90bca2e0c4d685e3171e081c0078039020a030c23d851707361264aa184850b0a39947cb8f732ce237ec1e080551f5212c46ec447b800a177c2f28b830a0a0a82103c20707ba001419b847a897b153c0d0445d8bca177c5c18d2501922aa2103c0050bbe14c400a858b0a0e081c5be82a196e6118c5c442078a6200542c585df040e307c1ee84e708ba0a847a584cb0979162e002800f07ba17942ef8b831a4a2c94b3284e702a63962103c00f07ba08041038e588a6300141ee847b8bbe093e9688c1e809f1d243b788b70ab50016027800f0fba1784122824f0fa6178c2ef8005047634b4201847b054234e469881e72a922cc411a8b1f154a0a24423844b11a621643258d090aba34fcac3842a88f7003c002823b0bc2177c31c87c70d861eec34a931508ba34e2002c34f009e177c002858b0b9e11ec6958d090a62076c00783dd1c8e14fc7b08b7b0b0a3db434984a11cfe0b8c6dd4531809e00142c585cf0266177c23d8d2b1a1214c438a849d0266003c5bd8e5f1ba614fc0918f911402145c2c3854f0e160682298c00f1cca59c429890c716f63dcc245c49b1f5111ee00783dd0bbe13742748f871cca13dc2c28f732ce2344424d8b7b1f510016027800f07ba17842f185df0a0a00146b18d3909d20e6c73284f90ba21edc3e08d5d0342153cb384005809e141424c85a103ea0f743ef87d90bc6177c2e7847b073634c469e8d41090a00147c393b70c522712002c3dd007217942f1862d118a271446c8a19000a3d7223dc5cf009e141424c85a10bbe13dc2c29403001e1f7c3ec87d30bbe39947b996710782357c3748d60809f003c1ee85e50bc2177c6a9848b1a4a54c4274847b0b0a173c6a3804f2ce2399223dd5310bca177c2f08d5303ce003c8a0847a8917177c2f283dd1a4a54c426e84e908ba3e1c6fb9542801f0f742f285df001e090426e84e908ba3e1c6a286390f8a3c042ed822f0eae3d0c2458cd728520f6c76f448b801e090422e83dd09ba13a47c387c51e8a176c35d848b02661414360448b845e008431c8f951e8e122c78946f5921a05a450b46bb8b1617842ef85e51aa6003c282839b1a71162e2f085df1aba3464259c4631a7111761ee84dd09ce3dea1cdc3dd09ba13a42738f872a863dea021c5e5048a1f4c2ef855f0aba2c948f38d54801f003c02182a10483177c60f41939ae2479c59640438d2a090431c80430e364a24a1287950b1e00844d089eb2ab1010e34a8241001e010c0c985051c0d090631c87bf0e021aea0c9c00f008613e409986950c7236743e387b500422682099c5e30bbe064c68b40438d2a18e48e886c2801f540c09984fb09f2010c0a3898f0482003c22e86950736118c37a42418bc209143e985df1a722c7c660858b23ce22fc69f400f826613dc577800f07ba13a47b98f971e2a1bfc48588ab08fa32046ec82d71d9504ce577800f07ba00e42f285e30bbe1ad40ed9531146e3494274845d095e12b47b98f971e2a3bb47d48dd902660902027c6951bee59ea021caef0086353497788ae80872bbc2f085e309ee22bc021804f14c6118c6ab41938bc6177c69884631ab1013e24c8aef09ee22bc2c5804e80872bbc27b88af0bc6177c68b8aef09ee22bc27d84f9001e0f742f085e30bbe14142838a471a62540c6b18aaf2a8613a407d80c91ee63e5c78a8b8f0dfe173c111890b16f6064c25988ab03b1003e1ee85e10bc6177c15188950e3a498c007804315de1cdc00896470e4e23ac27c84f70a0e22bc6988d63155e03245c785cf117e1cc2475d47f09a61ad430488ff26b91c9ea988aef0bc6177c27b88af1a2d010e44a9263001e17842f180430e4e504c55889231a29010e44a926300861c7494488eb0fba1794122824d0fa6177c2ae855f1aaa2c94b329555193123ae44a871d24c6010c94487550272051c12687d30bbe13e42af855d116e1174398881b26520a8458f8261108d0a861ee84e909ce3e8a021c5e10bc6177ca098ab109ee2d32007c92711d6498c38e88950542003c008804316a21d2c62287350f26205c821869909f2134a622c6390c6a3ea42508dd896a3)))) (q (q (ReplayFast.packedGroup 6 0x3c73f8f6d013206547b081431ece15046e483751d063cf43d087c70c9e3dca0a1c001001e1c6c02187751eda026425082d11cfe0014637813f1ee609147ae404385a200040078e7f1eda02640028f1f00863d9c4b38e47032a26dc7b088811f2a04fc47282d2808700040078f1f1eda026425082d11cfe010c72385410ae9010e021800501e74e042a880f30d71010e000800f1eda026425082d11cfe000e7b0853d0005003e021800f013201c416884a303b6050c0d28f9d1f22093415781cb1f010abe00280991e663fb472f80450a7a00cc03884bb1c2e3c3c6229263238e33a428793e8849b06940218f910132003c0ed8f9d0a7a0b4403884a30396341426c8f80834b050c0ed84a30086003c04c807105a2001425081cb034a3dec157869b1f45069625080330bca17842f181a50a7a25946e488d911c6236c4728909108a20ac29485270016001c30185ff010a132493b83b91e49072eb1582f2834b3ddc157824c8287076c251804301320b4400285e50bc2178c74b8e8b1d2212840ca853d1c4e01146858a271a1a343c24684f72519010e007809900e20b446f382f2801f17942f187750946076c8d280431f3a397c2a0800f1f2215348638d430ad6050c27f88ac801f15041688e97013200cc002800f1062237c778944f09b23ea49228f808087128c8d281db0eea02640d281cb032a396429e80428397026425082d11ca63a2c7c6854105290696251854d0ac9026616880010bc2177c04c82ed1b76366416e84a303b646946e68d930a8237c446f89250b961e8474140998002001404c8daf03963c7a04cc0990c520b4400081a51b7636640ed8dcd05b6222442f82dd1be23bc42a08dc7043a364a16ec0011b76076c6e680051c4a13649228dc085b700142ec852106ca0dbc6c98da7242e36d2169cf5d19d63dca0e5c4af023604ea061c4af018502661688001000a3db46e98e970946076c031811b008218c47ce94ab013228bc0568e5f0336072c01485411e66049c75f42d1a88e001209dc0ad0275065629f925b12c904ee08d8a2f0542129402089e127b2365ca9840f38276011400a959d28ea084c10f934501e606540cf42afa64623c467542a1894a018cad240438bc2178c4b288d92386242429486ff024e38dcacc837d071a010a120c74f2795000e314803308da3954471400180061c6cb52800083b31c6c002929d2a621edc3e0856500420762000c00109320014120869b0915090600082a10482126c31680db1f02593c47c88f3111622ac1698c811d8e0b6c1688f330a423a5a120c0030002090476982a1893612746e942419af20012001c0010932000c002849b093a3e446e3820705be010408d8f971d76320447488f519d6130c7bb411f895e25ca000c003023e09047bb824d0c5a136c12280011d1611f41718dc6849b001409080bf1f2e3b3c382885a848b136c67588f11c210906001811f000a02c412091f31b8d0906001811f000a4afc745803f0c62048423e88ef104e211444588d90f963be4157819b02ae53ac7bc8e5283b3218c25e41a5833a001208fc005023e067608d8193895e04ce8f980ad815602b4618411f8266047c38d80050e661dd43b88f3303b2374c4778033108a3be40d2819b1cbe01146294133823e1c6c31486451bfa209c49f95150e65047e31286350c7a047c0998c811bfa07647638e9705ba384416d88e31b0e3cca099c5df104e236470892491b3212bc684411f826637f44a0811e826718d431c80051f52036c272813f1f39047e31e86390c121c6c0028dfd11de209c44588d903263a743e5819d1f0e02c491792370266164427d85410ffa399408f821f2641067600284d92cba3e8c776929d12ce02bc7ab8e6506ea57cc8f98dd8832737f4477888b0c7a001426d84e502663dec742929d12ce3d0ca348e4c826737f4413893f11b223bc44588450c8a18f431c8609000a1f74122824d0fa63d8c09f922f246e3a442c7859109f600fc3e588bf02663894af994b32aaa3be2099c4af12de15ba06cca2f0d21010e7068e2c8007000c29e853f0a32010c37f89111216222c45582d2808711c4002819d093a11f4477888b04820a8471b8e590546010c02380871c4d010e23e882711b237fc314849d00e211c400285e50bbe036445782e7032604cca9880431985064e2f082450fa6177c68c8ccf0abe15740c942e78c52127403880050bb61f1497a8e1882671b5c1138f1315da02c40c840d9800a17842f185df026635346b185050a0e550c6b48e651c321aac0588d6b19760362150c0050bca17842f1804512ce3c2415188950272498c51f88af2826285c6a54241800a09044b38f9d1e1218d417342418bc2177c72f8e371cb212b45bd86350ee20a8ca9887b70f8246bc0998d190dae26820cec2e9033a220441388e51bfa0a820cec2e908e200142ef82d311d2209c47a893f048218a424d8645033a396408d84af253a145c6718ced02661b8c71e8821115e32f4334419d8386001408d819c85d300146c989671b990906002824105660a846c98da71ba6011431a8caa854300141508e5f1cb212bc10389731cca33ac72642a1800a01040e182f119d23c3a120c0050482010416e863505be38b46558ea48483364c6e982a11b3d000e00188d911c6209c484888b2c960b4a001c5e50bc2) (q (ReplayFast.packedGroup 6 0x1084931871d0f922cd412b96b506be007c073897d24f20d6c16e839706560cec3e187b916da004c00d82a3143e0ac406a85051ae64fa431a82f2821b1becb0f851281cf1c74072842106be53ac07340eb863e0c1a073c0e50842498c38e87c906be004c00d82a3143e108c16140e581aa1c7423d860901ca46841af8cbb003e039c075810d09aa53ac9ad84ba821b039408687b70fc6120c38e8b38821b11ec07280eb24c6182408687e726ae08ec79386011c89043607280eb0e3a0d6c1c887c103421bec135833a81d71c741ad828910360f0c22d40e78e3a03941af81e124c653ac7b440e588f6182438e937b0f26079425480e709160392073c289065a0f0c57f40e581ca03542b440e58952035423d83d707220d5416a83a70f2618f438e833d096614e40a282db24464d5c40084b7062206ac07286791002146423b8c0517f6300c56885f50b62055c49688b112260de4ad492b281cb146423b8bc90cf217d457a8c83125a244c07295a918ed039623b85f5125e1b1433c8a0715e22f242a28147283a02fc52d875b25fa05540a58f050cc6039c07580e5104a175c08682bb18f2220424292390bb243620d5c0d509520f5c1aa871d0a720b6c1c89223100205143c99357074e0cf4600954508ee1c94468895711a621644678963116221940d580bf189250743af875d028e1f6c1bc8c471922246cada41ab88ee12f497b92d90356092c5a444bda5ee055c61944b78f2605149ab833a896712a406a83d707220e3c67244a983ca1e4c9bd847b0c7a18d430480d50e3a0a8cb61848b27c612cc16b84b7060655e47c9835d24422bec0098d730ad212a49bb8977153212eea4b81a4896f5b0c3c9937b06760c2c9ab801f1f3205141ae93670ad112ceb61918705e60cec5b28819072e12c637d81a089170a149658e052439120e59b9263047511f607492fc88f703549f4446f8f7e1ed431c828708dd0b2600a807f06750a1e38b86390e66035639580250f6a1f1c01080d50d6e1d1438140d5902e00943da80d50f8e0084395823c81ab0094395955881a70cdc51789ea804b02ac3dc84210e521cac40b87750ece1dc445f95c5026a2124012828701aa034c08a8119288e086451482f31a0625b209ac31112c227ca012c0ab0f7222fc3b387712b8a0c343e4842310920a1c09a82c9004a27f4ac682c285931dc43ba80ab0f7222fcae288490592048cadc42c98ee202ac3dc88bf2b8a21243b3830d13fa1f248a084230f5a069209ac01118c102ae394872b102e0084055879326f6143c3b3823d16d627cca69955d109236fc1438aa281571dd440b872b0e525b0c055813505a608ec3db82c90b4248cc010823d13fa27ccaf781a520c2525c64483710b050b265cb8da1143504d6a1d80ab0eea0084394872b102e1d9c09a801502d20b243db81a113e627ac42442c98042306c27880890cee0b2417941358ece02ac3ba96c3102e48cc09a8dbf102e283c161cc6b034904d6055872b00421d9c6df87752d86205c91987290b421edc50781a113fa27cc0d280f993ae160a055d44701561dd409096c300421cac40b82d900ae0cec6bd82c313c608f2055c1350eea5b0c01080ab02421ca4395881705e61d94463833b0cf627cc3c786990d4502ae09a87750e521cac07c8021002e0464b6191f3015619ec02b8d7681f30464308878f23e649f407c9017109104d63ba94472866180418e80af026a47cc179445da52a5ae46d64001800228d221ec001261d10d6000891e885b00049be441b800247721eec00126c9024e000809287830004aad43b3800210d2128c00104a10e6e0008832871b000443c42e980021f82173c00112790b7e000893885bb1f0c3dc81a0825304a460042db828a51c48d042d384521f2469642d1850a2ef45bc42afa2222acc1ba8a3c849b12dc5dd424580a6191c51c420780be4f2a0ecc1690aa5072eb05818b00822bf20d2cbbb032b2b5460f8bf7076a19e20b2c4ff033d050e4068a5504fa05f41d9819502ca24b42f88143150e069403c92dd14f9069621182891efa29fc2d18a7c82871cfc0a14165901a05920cac80d02ca29d4467962282cb269453741439dc229f2056c81112ea540204cc0991a3a2dcc2e38d1081332dd49278d1280af1dd4021c0430f6e1ee419b8a2f0e56278c39489eb00ae256425780ad27b25ae47938da105ae0a8430f40578e560cdc517804313c600641638337145e1cac02189e30e0a207439489eb003219743c987ed23ea49a43c88aa70f6e1ee43d095932cce5b0ca75969700ae15742b18bc10132459c2168c1917762fac5e94099922a4e1c18a92c480af0cdc371953100ae45ecb2a92952a9e07748868fc91eb21a2459f40578a924d2a021c72b0e52207419b8a2f13d606843a387770e0a010c80b833724fa388c6c8801880871d1c19b80af1c4647cc2bd8018801f0f2c2f540058432015a001cc15150e01f45724001800618d400086510ee2129ca7140018002001400794471cfd003e000800500061dc42568635001e3d9c94e896716f63cf4723856f03b20dd40cd81651ec1003e00080030ee218d400787631ec1003e0008003095a081c7b984e50ee218d477888d912121bfc9f48efa80070b44000800f1cfe3db404c80050942010c0a18e47008a259c7b3841b0005050e02182d10002) (ReplayFast.packedGroup 6 0x47543448e13126e0f641a3870d06c242721b1c4992102030c8128363215d030e0618499215e0a8485984e50832030c15090b3093211ec1bf88d911c6470c42282e301063f1223dc2e31ddd0a8638286c108de3b3a061c69b018607a638481e8818742bc23f853d215a11ec090848b070e42a415081c701850e1e1c390b0891742c484090af21661394241d15f1f890e1e24d838688ff42cc85784e508f621fc840447ba15e42cc27282e521620b34171909125763f12232c4a107e110ae3148421859a506c8484419a5664202204c2f11f890fc61718fc487d70b3484843e785ca42021dfc2e521610eee328810e873312bc20c43978f7e06821cac015145e181c308895e87230bc4858438f89320b8c1c3d0b321024acc1af8294821f1c2479a4083817e0b9416690b12122014c72b8e0d0106021413c80e902fa043a1bfc62d08d611b41afc46509d2136c2728463204a42ac85781db023e4a748548fc500420d7c85892bf0fe242021afc4ad0e120b6a193c1f5231502b60a985bb01590a1e01c8033007e3eba133c4a71e6909366158ad707762fe2115c3b507522b320dec0d5037907de1439376837b0e9cb61935a83630b34abc41a58f6e1f040d04199874e19e20c9d5c72609059629b948324410476382837e80bf13a401c862d11122214426885f12961cbc47085c7014d01760e1805d00be2bca02bcc47260a300a021c3b5178d00ee1da8bba804b09fc215400f866e1c241988a050326003c1ab83d50032015c165400f801e0cdc06e8335004a00ecaff8337066202fc08e403b80860cdc384819300762f047e4403b866e010c0c987090e0a3d64198881d140a1bec448835f13020774344910d02ca3bfcaf0833501ba07d437180bf06ea00eca918b3d0f4e06645688c011e0a29d20ccc1b1110247541ba8409191e002c23181f682cb0cdc021819301ba1c24115819902ca3f220ccc3370df62ab405f8331001e0cd4201811d8b2a04745fa416588061c14198881d0e12281419b81930df6010c448835f13020cd437180bf221a3d640ee803b0d122cf408e8b9f1802059453a411da60a20245d58eb71501003e19b804303262074382870929d6037450283310eb21b8c05f84990a0a157408186fb066a22441af869d1302003c115823113ca06641be83cb037a5784559911122ce0dcc2908887110622ec41583bf0bee0e1a007c33701ba20743848705066222441af87ed004a1a7419a849929d61d64371811d24463c6cb6f800f17820694559911122ce0dcc133897b049a465a0decbf714f2307c5d1881508f900963828024823b20743848705066222441af869d0aba0cdca75833509321d6437181bd12ce1a7c08e83cb033104763828331066e1b8c3ac8709103a1264a75871f037a1a7c179811d072a45f419392c4837b3eac888897b03790e1e0d380db203d0d7e3bb876d21860bca193c05b066e53ac38283310e121d643718a3d0d3e06641be83cb11ce56ac06d85f7127e2514454888b136e439c88083671bc506f613380db233d0596403847c823b3e94165404389460cdc02181bd023a087c109832700324c4c9e9855502c90c9e19b81c51781047608e8043903a28142518ca70e120d7c3ba8705103a0e3c0d08337094604ec05f801900864c4c32e8335059a26240ed93bf0fee15842aa832701ba57842cc879f03ea27941ec81a52222459c51e8ab306de57fc1c38acb178a29bc5db88091e09015e02b8fa4871f1a64833435f8fda1d243cb424180ba140a0a1ca8514e2050c54041bd837a0904a3141a3a60a068a1aec90f0d5d0d5696493f522f90c9e2ad84ff0da9035e160883e80cb06dc0e087ff145e34bc06b806513ed0c8ea8f84aa860f13a443f42db8ee2193469995b316810b0e05793d885771cac39489f3208506ae0a8841100b5063e5b0921c82970ccc0a5415587e22fea0a5c01502960cbc0aa83d7071e4e64092834082ab00540a583d7071e0e4405e90e1002a33920a5c0bd0e3a1da440b83cb06ba564c00f83e6821b13f4acb40bd817a00540a5871d1fea1f243e384030666048c0aa8121024a045c91d819f0842065c1ca839902de531c16e8175021a12b46c18c6b19ce1e0c0c78abd1f96434c86892bb212904360cb80150acd02f6086814b0f8e039405e842506aa33cc38e8ff50f921f0c3dc82a3057618f48df82cd11220044a41833b298e1d4c09a951903550aee08680bd0576052c3e187b905861ddc16e8755072e23b2161c6fb067655b436f95d10a2104363e380e5017a1094679814b0f8604341f540bd889e1c74a7e801b003e004c3e4841f2d6a0aec3e380e702960a8c2298a0d2c2a03ac05e83970646140416e40bd856202f4a4188ec85771f1c07380e502961c743e482bb083e53f414683c524c65ad4506960b2c2a0b5c635948310d50aee0a583570f8e039438e8ff50f8633cc212835527d218d431e82bb05860b743aa839705b621dc00c42db867637bc04682f285871fd437d8d7b26350aee1f588ad0df60c9a0d5cd8f234d052e38e835d0296055609281171419052e3e3871d06ba007ca15841f0f9211fc07382a30f921f0c3dc84030cfe13546c18609047905165638abb076e2ada073c0dd01cb1c74072842106be53ac072842101ce1c741af801f0f925ad406a81452732135a0a2c0e50846))) (q (ReplayFast.packedGroup 6 0x5427ec7090a2d13ce350906c89e30e3449a44d782de297402d8a7514de132e208807886a30f0c1a8422984524e62232c40b08c9114605f84508187138c0614065802a0192050c4e901410c4e0c48312809b0a5c02643e98d320fa2252c61909490c5e008831681d702cc07540ab88de02aa264c46f01c9094e12f825285170994145439587920e5225ec541230512ee0298a50896f08945ad44b3853a2cca254c6990e59129e2c98874894b182c310425384a62c9a145c2550515124e24990d10a7a4332249c5412339123ea2b848da6260062245c3e714dd0bee2de87b0849701f4b72824b05f50336066807888d301e40b78468819b05bc066447fa7d60cdc072447ba5e211ea234c48f01050b2e19682ca862f007c0578dee858703a4750931f10a21f44985416386e60dbc02d404180820b0c0b1874f03dd0c3e0748ee52a1a19844949241062e0bca15ecb4518f5096656383b516d108ce1da8c06840f05ac5cd412d825a282a0d9c1b3040d03de07b8c00845305bc06a93be835f1c6c864415d8c8a08ca066c48f00b501ee249855d092d00d601a882d105e2094425885d11b203340ae807d08d101d6403827d045201d445081af00f20af4199832d066a0f0c12c8a830cce01ea15ec229066601d440381af14e205f44b88a7c80eb08a4403819b075601d41998cb926f224bc362864b065a03a45cd407584520ccc11483a700ea01e41dc847f00f72a1440f970714e6103453e4075900e4cec495886d1252490411483b908fe0cb41d5827d082e054418794510b82265c2f98873029a01ec03a824903a6122c542898314da29fc539881f0e9600349118893113a1b1c18d8319057a17f4837448b866608a223fc229100e01f49bc8f05132e24a449780bf00f222f4362864b0492092c0748f11028e0d9c1b88d9b281e0cb45ce4229900e1e840cd847f00fa4eac9bc8f05035e14944cb892f017e0e9c9ad83b517f201e43628bcf0c961d2c12580e91e222e7c0a386df24960afcb1082291a6a5b8223fc27d08fe0ed453a848b090511fe13e847f2c5e4b64245cbf70d5652b41978b9e88ff11fc241cc03066e29d223fd53908fd06be0d7937888ff29f419b8c3488f7308419b8a7886a3311c6268351178d064661b8c33177e2f5c0b58ad8805306440148a17091a5bc4281446583aa4f02228c1470b42080c8ed442d80b6317c1b9961683df00848f180af0426087c74f80291e720c7c0f7442b8ede1f04756442180b6560c1b9836721cd0906031824088331c7405e87348813187430786be872f1ed41cb43f184764a8c03c43eb802a1bca1f3c0c900f10f0637b8a1c877f05bc51d808287331f3c0b78082872305bc3e7935b01050e3e3a0950c8713450c101904e870f1cec3bf880305be3cfa1bfc4ef111d0d8e407876112d223544ea436181b643521afc03f1cc10d1e88d84e920790b6e0b7805a84cf2e645e28a6f1dca2f1a12cca6d15022d1c54142519a5a4a2a0a7c035029e09620ffc77908a107e605d8597239104ee35f85130d2a46d208dc5c5174d042662085a71865041e074811125024db2061c62f10a9020e04190b30e0a020c85995430185020e0848eef1f8a046c85884a106fe238c445884511b2470c0839025010642c499f90808237041c81281210e12145c172908102360d7c098c4990529046e17287092102041c81281212dee4aca084c3910cc21a941c78107204a046c1718387027642a2083c62d018613a40fc81071f8a0b8c840826710aa07d4a95410783fe42c427480390c5a38e42508dff1236236447190812386211421082cd0212041c84882970c8e40540298e0d1cae251c042817d0e7e0c4416d82f50d42497485588a3114e027c45a8251104a04c41c442db83fe42c427484a11236420416690910c8e251c6ff88d92386383439f8039202a1b94373862d11ba252c471884f23aa030c2d090970d120274180872f0782029a133c1ff21623f1485582672152126c274841884cf129497041ff8e120bc47e281ff093a42a4328826683ff246c1f341f983f207fc20441f983fe3f140fc908109d200e485882db0932126c85492e12156027c3438dd5098a13bc09184ab0dc649520ffc1f9210213a40ff915f216107fe0ff90ab05b6127497790a885b713a40fc841883ff13a40fc90810e12429c010862d013e1a1c0ff933d1432105c30641ff8186126416d41f987e2429c27480390c5a38e417282cd216242442328dff0856405402988d911c62374084810723ca470c42780d11c1a395c84b925d02fa0c4435088a7215609440fc945281870e647e281ff2166030c812803906c20d8c8588465118a236c41588d9238618b485784e711220b342109091020a0a5c3238e0d1cae19bc188875906760ac40098731068e1334595909687330b8c1b0436385ca0d820ffc361077e0d8431d8cd321560e647e286a5018640948578e3908ca0fac04f963b11c6213c0ff88d911ca470c314803909ce191c0299015283638345c6894723ca202c083817d0e7e1b2c21685230d16131a1b0c361215211ec3288363021d11ee85780c3204a139c84090b109060d84854836325c20e6485990af01864094840821121550d8685780c3204a139c840847b1f8a0e641b090b288f7393c84043618186409448d849d09360e447e2434786fa) (q (ReplayFast.packedGroup 6 0x7d4623818d0666015a03fd23d2571015e6238c21008630d42e2805715c2054c13881f515060af42f7892b125e21b436292350411010e03c817f189a010c06a8c4e808701e40bf8c4d0086300c144881f00ae2b8461a807f074e116cb83840317de1e1475e8c4680ff072c02b8ae1178e30d40ab807f187a359c62341cb83963082021c05707b6010c57041d98f0a18520bfc17f188d072e2e18c3482ff01fc61e873d00ae2b840bf827d101a2f1caaa8c34831b300c18c92b480af30d400a8a8300fe30f44f6818d00f201941428c470502072c6018057137a19e4201892d125e0e9c48b86c503b2313c22e85cf188615cc28d8bef17b6062c16841d9872a072e61a818d00f2311c0e5841d08462f1c5f7840d189d072e0c68079184201fc61e943f189a1cf400a8a83188e0a040328c3503ee313c0e58ee12d72085c11d83a72516078c7b5418d986a0054541807f187a07d461082bd188e063414f8c4f03963a1c0ec820d1886100c5108bee853f00545418273186a01fc62385bb0bde24b4495896310da06341468bc711362fbcb7f841f250a5b8c66683a70b5e31320c6c1f50632015a03fcc47186a01fc03c85bb031a300c68f829f189a0edc5e3429f853e2b841ab8bdb07522f1a0c6c29f15c206342b08c4c831b0b1414f8ae1178e16ec00a8a8305024f44495886d11362fbc20f95d480ff30d4162829f15c201fc2d08c2103ee300c0c68d1f0eaa1d24a7b8bda83ef009cb618c4d074e0f1469d94da80ff0b1414f8ae103ee01fc0c6c29f15c20b14164828500ca06346019609244a0c345ed8c4d076219e20fbc2c503ee100c2118056858b313c16285b918690b1661a8c4f065201e414f8ae1002a2a0c2a28bc7100e0a042fa892b12a221b44968913082e37141628159249a05342fc96a30efe1e04297862d06b90ca614f8ae1002a2a0c1408329074e347c60183d3078a31345ed940d18690ca614f8ae100ca00545418281031a4a2c61a807129f224bc362811101c6368214fcc47078231341c18c0303360d4462383c1189a4d5449492410706300c1ef8a8304fa0a7cb618c4f089230d4ab18ee117b61ce43ed819707465484159832888930f0462683b9178d0f7e1ef833318050f7e62383c1070631321e0c3c10666300c02183db8cf2311a1e0c55d18222a0c03e8c47053e0f0433c845f180620ec62743c18aba311c608829f033606f46278075178d0e56601805708262f1a194c83717590a7e6238079053e313c5e395af00ea31342ae8c10853f2f1c03c8329072a0eac5ed83a729060b1c03c8c47186a38a46018333077231344f6855d08ea0a7a1cac079188e30d47148c0303360e641e8819b073201e46238c351c52300c0a88271189a30348f383c317b50ca6623815104e21d543a48bdb189a30348f343199806132c5e342d1839a01c4153811101c6067a0e5cc4f100e0a042d085db25ca24b443281cb15c21cc45e3840d0c922fbc5ed841d1f1d072e14085a1100e4b94495895103963134a1f850f08062fbc3c289dc83970a040828bc700ca0a24544840d17b62fbc1e281cb1b350b1620b81d8857b0f9c610426589162eea121c453067508de1968ba6845f1e6c5d3421780ca0a1411b41f18512079c4ef8115046d07b641b932b06310766403930723c106fe1c0876b0da2486a0dac015037e06d46ee4109a4c204220d1c47725b227a4b1880e916921b1449788d10f5654146004169801e15a20b3c0651781045610f8065008a31fc13281150d7104267dd84e9203903fe32384ba81af423483e805b20fe42141ed8e72811f132439840678b3a1662032c1c500ca01fc3988065066a059c0b48285002a28bca1f856301ad01960328067011d035e2908242811f070c280806501aa023c287828522fa0d5c21393bd1f4a50ec179877b042e079c0849076811f019428780ff011e158c2b080d502ce05a400a8a2f194a32c46438c7318ba322c6548815050611cc2b98c9b195a285c0f3898e811f0194033c50102ce05a40e181b70ac6158406b808f03b2019a07fc50102ce05a40e181b7034603fc06b8def03b30bcc71882d081ff03fc0328bc5100e143c0fa801503b24c1463d8a8d0b6631b462b8c830b721e14a5682fb0d5107660d180ff00ca15840e18bc50f42143c0b38285002a207443d92c11f4a00643bd930503ce0af20d1c0ff00ca15842b181b7178a1e842878167277e498c7d294c7258207b40ec86d3034507b6b0c808e83b31fbc00a8a2f0dc24c142da8c7b1ab62d1207fc7a11b46019207cc413260902d627492ba80cb1cc40e18015145e03fc0c580b5058a01940ec40b5802a13249544065802a28bc0b38169142e26cc07f81ed0abe0e5403282cd058a0ca419d89f726f60f0405a961b01f231ac62a40f98b4208bc07c8c5483db059c0b48015145e07c42b282c514062d0c37a937b142103fe280816702d2005451781ed0aca0f7c179889101fe1bd428a40ff8aca28bc50180ff0a290f7e2b281b701ae51b41ef8217042a079c0fb94252bb50f7ea3681b7050a0054517898f12ba1dec4fb86070c22184c05a84492a524a4a0f6c2850abe140400a81b728760bcc03280d706761c140f6877b042a0f7a06bc015145e035a1efc1ed27321dec10b83df18a914062568500811f0054517808f107d148650b85148a03) (ReplayFast.packedGroup 6 0xccc00a810515ee0cdc0218bc5179619cc365832f173104161998015066e010c0828233059e0fbc5688adf1a0e104c95a43ef876a300499b827d153e1f5c33942cf980e0ed45724233866e010c8e286ab0465041619b80430666102c167875907de10240918105200604840e9803329ce416cacf849f03b645921f7c333002a31941e5873086070c0c1f742cf8666005419b804308323024adb82cf1892378460242cf859e300421e8ad0859f16b420982ce887b16f44c287db120d106619b80430666102e35595b688132d9c04a83372a62102419b86da87cb375c9248fb287c70054acd43df98022eac6148c1f2de627e4a4b40a3a006028c7d943db887e31aa1e3d11d09d240fa1e2c01507ae052caab43c18b1214e21ddc7af025609321d1c81319fe30121cac09f2bed03de2ab819e803b0cdc02192f7003a03da138c07d04e1046603281bc804f0ccc0134041823201021c0c50f03790d764f4934b0b623004ade8caf13d10d5e27493ae86a31fdcb1a43478b72544c54e4329a0b6404c3828e06864f272487f431986e60d9485243018dd62f12178c70b104509661e894150d0213f20a2cb55028a0ee412c42d19b9640d2162c9fd04d10af6abf815302ae2d6215cc0651a5d0a8e394813504d10a7e51183e4853b09fc1418a8084c746ec60242558f821cc211bc867010507a69bb83808147028c7f241d3895a07a20d4c337145e19d4131418593fa0b72013c29d004e2b640c2804302de0a7c61981a916ae5434494924107a21f3c04183ab16ba0cb412a8ba68353009c0c28ad9021e0a7414f8c3302de1f3c02183d1046e020c4088ad90eb210e436580e91482229c4ad883724ba09543768a4f1efe1a24313864705463c5c0d481d303aa0c04337882b11310a8e66283ab19390956365881f106e0accb8596e104aa116c05e96e1039657442b3429f830a009c0b7829d15b2043c021829f171232840a883d101060eac664855d29060cb468882b3174e01f4785429f830a01e41968ba7053e0614013816f053a2b640218bbf02a2016c20589db071e2f9a14fc29d004e2b640c2810f053e107c5df8c3900ea1574605429f82de01e420180430e92207c14f83c7283247dc2ae8659067a543449488bd17ce07541f1877d0fae068436f8ba701d210f214fcad9053e010c408840303aa466460c429f98e232d40a883ab07a2020a14ec237030a010c5338aab053e30620c2ca7d004e061461980431b161074211881109322b6413c8759065a15745d384390d9603a4a568ee52a1a189c61c8be7185e24a4497878524820b7c36288370e860ae408841859866010c06a9481004e2b6413c832d174e302c074807d2b75009e021943f08060614287802714fa30e45f38c330f0a0a0417d8c18830b01e414e804306ae0cb45d3843918721584b718c33102209dc5eb8a7d185e2f9c074818526f20754278429f948629f214ecc33008650fc1968ba7053a09dc2e086cb287e100c4ed8a7d01d22634971883514261a9c494892b018203145df924110da05360a681ec853b1e84193428f82de049a138c28126761bbc788423d80ca4a2a104c6f1262a10920fbc6c108de03720dac115036a55ea0d6c4570521059628687932591056e3d08730824f105c690410f8db2557c43440ed80ca0a141898a1b011a1eca05dc5031702156a059c74b16d502ae05980bb0a05002e12f9362800f02ac17180ab1116176401e886102b6049c0af853f03ee119c4278007222e43b4151800b1a8a05942578567002a071c07e81b901da1ffc05c8d292079002e44585d9000e21840af853f015600f423390ed0546043c88c81f7222e056c093800b0d2200f488d8165035a443c104849b03b64422104c6870c5211ac46c88e5098a13bc16b812321b649543718f4c835b4bbc457959882cb446c26d8347023e443a003c10f1116176401e886102b6049c00381f708ce531c863854502ca43c487790e90c5253cc24d8645090243ac41388d9127e5a3c5c984db0dc6550c879416581560bb416b816481db071c5de80fc8157043c44585d9007a21840ad8127000e057c29f81f7108a02ac076910d218e3f6c250911881db00f40428fdf1fba3f6c31494f3298e431c2a28fd70c8a120441388d9127e5a3c3368fd90dc6550a055c84510c2057c01e846702b6001c093853f0c7a06b424c80850412072c38e84190e6603b40558ab684133fbc38d94c70aba1cca0d6c84510c2057c01e846703ee056c003810f0c7a0a74093853f035a082438d94c72d2e431c2a7820d010a3fc421585870342218ca98420d841a2dc47f9420d893a12848a542099fde3a3c8a741ad8c7a0a740e5871d08321ccc4df923b16d602ac40b8793156e08f400a88630a29043e44585d9007a21840ad800702be14fc0fb8467108a1c2417282f1035a0eec087864d0c22184c30b8b41221653047ee41ad85e20b9424c80851fba3f6c7e881ad2d1a05fc7ec8ad483ef15040af41cb8c7a32fa02ec05d2cb1013e2b3804f0add06365ea929b185502560e584ad012a005419b81050946550c36089a31c0e11bc3e3828f0ece15a42a287550a9e2beca20878322e23ffc0c6916083970cdc0e587b50f8e1f1446b876d29c1072e19b8b94831b00cc42b417f8abe14da0b9c05520d1015e0328172808730840218c350b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x46140ed8ee30e3654c48bf8343051610c428b84fb0a9e1c2c05d4091816202448c4800900b644141b9819d267a076c77f40918012016c0588541012102c6030800900b613a427280db20ca46240589211220a04fc08f91851fda4032030c0612319024600480cf00b5018600a806101b2024402b405d802a145a02bc00900b608148ed40418946145a004d43b00ba44140f7906500121a9438280570b4201048a283650602010a02bd18909ce015c0eb92b283df0a8402e918d12ce44148c484e52c7e02540ebd6c1023b087477f405d823a0b8c7679065220a18c400a84bf1112217c02e8ea32312044c8c2411d823a087c109839d2955047617191050c62419401c81f5002a002408e84bf22662224426935909ce01748c4413985da03d206fc2ed22b5033e321910480bb12bc02e4095a5664412048c705012a07da02bc87f052a58fc2738499231a1a6c83240418272010402480572ae9018600a8ea880833514ab78009a0ca051c882918d002a0104048913312360ec403080088123051c048400980124194882918d224a57c444091c3028e0104350831123f2516c8bc4041abe222144a58889109a2204472862f006e45fc06d8211013e1a1c067945318b637b4359964504e6075c364820b10de472a004d105008a010400a80df098604748f181ef147a087c10980091dfe4aca0f7c04503dd03ae00a902b231a53ac06e83b50a8214fc8c491852d2e089c3ba871b0782173c2c394a527c603aa1dac87f052a036c1d8c49925c23bfa199c5412c7d090624c89731dfd06ce170915a826701c407a833500c604cc085c3370662352403c81b3021611e45fb93011845042e19b8241150a30145d7881501d2042a120c5bf066e1b8c40692e5125e1b1482f848315264c020d9ca812bd230045d58991189104ce16b890081eb03d40d98089066e28bc0468a03012e0cd4142806500c63a340c58e05151647f49328b9681eb06cc0328089066e28bc0468a03066a1c1412081330876287c20185a1084e03d42e794972c2a25ba120c241026706cc04b83370265090638281b3012e54c40328089066e28bc0468a03066a0a149668a1f0806168407a949709f625ba0d9c4af022105d66008c05281a2fea0a2c281066636c43d583b1125e532c5cf412d85024e448f6412181aa1c4a088c56f00c71c24027c36b009e2074a9881c30ac2018c27d896f0ece12a2031c00f0eb21c143718dcf292e0b8c096911520b2051431f86470c8a123c16b912909d2412a027c33506621b8c038847b076a54c419b82e3066a0cc416b8d731f32280403881112cb206cc031804f04810446ab38337103a280438288bf0ece11dc00795312a9e17ac583811120b2048427b96470a5a12a450783af0fe60f1c0ba8d0082230cdc52b81110d8a24bca058bb6822304440748b98876b003c19b87051f3228041b58329292e591c45f436b866a0cc4371807108f50d3625e805a866730145428c49039e2eba197c255062b4e6425942e781924e3a0b0c78502c10aee2b292ed17ea0aec1d38bd105ce09ec3aa870b0df6068418a8659065d0c5637d87550e160684382827b062a0cbe1fe8791259e4ac218ac19b069a065c3aa91f709ee153427f83152532118479585ab18d640b48388c18862b06840e083f485cf0e9c5e8833704f6037215dc3a71cce2f4213dd483032e0194346425180ca0942104c0652a9105ee80884a1232105e60328dc282970cc4a3641458c56491a091c42102430c54041837506d64392006c17902f60032082c73f05cd033600a8c5b2db2481204dd2a92dc2276201dcb6f153d0076214917d00b50056082801d0242035401d809b002a347c2df8078802b026c01d8015003a048406a816f020a0ccc20482bd08160f8c02d814b0ed21f2421282dd156605146c1409b802a0414092803b003a048406a8105002a026c26583b5256a26642db8ac0813700ec1998015003a048406a81050812048c03c80d5134e0e9c0b788171332100c286816515961f3493f94990eee0aecafa955d1ae900ee082801515aa00ec00e812101aa01e460c81050666005423494a102961da4649840b0136033469c87b90f92109416e8209028b57d43ce412182420cdc021412194560fbc082801515be312413d8c3b002a2b7c2838145003a0ccc2048121065e0f141ef440b89962f121f7c1450cf204120a2c105003a0ccc00a81bd26522c840a28999099655121f1c16f01060af615e8d88820b0ccc0828c0087af578c1eb4105820a00541998ad0820b0ccc0828bb6877f16ec60c437d8f9a059402d410586660cdc0218811020a2f3c1d5817d2586505a082c337008609f400e8333002a0df4a5e89291256490447e886d065e2e7c36595d3020a0f2c06a83be820b2e7c3ac89c7037a01e4395872917f625fc5f08793020a218c5fc8a6b15b64db44e6942686fb0df419b804304fa0ccc00a935b180a16c45fa8507065e09f45fc9355125223f492085b1173e29ac9378d810ce104169ad83ab20862f3a00ec333002a0fbc00e8acb15ca104c1f1401d803a0fbc082803a87df04141998bf6824b2f141da8ade822f4b24982401d86660074964842f002a0414066401d803a04141998c1f252203d200ec125022e0484199840322fa4b342f3814702ee0ccc00a801c84674b240f2917c820b) (ReplayFast.packedGroup 6 0x6e06c805b1fee00247ea81d3004218f400d8bbf06ce46fc4df8feb00261c74acc923b03961ccc0598381061a1f3a00dc0091faa18f40208fb508a2402c01c81d3000e18a4061853f201e4024274871b0856006cb4788e3109e037c803809f28a607d406e40dfa62e2e0200dc4991dfe431c2a6801b0df1037634388d911ba23944a584c71d5615c46a840d9801250ec7ea40c38e0a1504aa1900a8177128c026c0150a21002602081d3000e02ec444885f1f6a002480584e702260fc4959811d2011002602081d3000e02ec4458fb5069e403c274891b0012126406c8efe8083511c7ea8041002a013406e80c3002a0374150900f0082011411681b500ca130c8058ff7200e137c03740c380b60db40478fea809b030c026805c81871b8c0e99447009a0a8480780071faa18ac06780c3055222144a58db725de401a026c01501ba059c24c80df00b60a84026900e81bf016c00a80dd03ea53ac15081d3000e511c7ea862b01be173c07296971fd64024aef836d18cd037e0208730809b402c272804c80830104a238fd48083010424c800f00b90106007875903a6001c00a803f18ea1914020900481b34b8480340cf8062010a066d22d1bad030e0b69004817718ac04384bf1f690256031848c80d714140314005acce001419b8331066a003c03580950a0a1a7c1eb8005066e0cc404a85050d3e06ec035409580d604e400282310e12224419a821b045a00c4a9880af115a13fc9a68e1c80d704e400280190662003c19a822d044e02fc035918f07e501ae19b81bd03450016382800526ae1e440f4922f066a224403581b5074e1c149d382af1c3901ae19b8705000a1c2406e8891066a07a49ab83310f2248bc05f80f505e60254159916714f22e8c2238bf6800b22440028709066e037407a82f31c461c1440c833101ce1ee4861803723ee05a2002c7b910320cdc06e80bb066e388c1988655000a141425b8555092d001632a8219044a54c44a6800509ee01aa05dc705066e0bb47cf8335288e039c1d38709017600c48868fc9041a0db495640bb866e037410c8e2306620bb419a8505096e040c45686fb18ca0e4c16e40b188ee27a496c92f7260604a4050c69726a9026620181bf2b9900de0c580f5047900c64488331013202c422182bb0062100c95040318162028401880bf013202c419b8a77182602ec5d04031813202c422182bb0e121c1437180c300620284003905521ea4574898803703fa0274344888109562cf48ea84eb03b2323a050cbb908861c14aff80a1069500c63828bb90162110c06680312bfe0286202847f17c500c606681f501620cdc0618a7704fe026422182bb182654144659241174203a438486e3000e02843158031097e220c415866d1c5e190418d40a18e0a1b8c86f9107014240da066c705018602c422183370dc60d2c06690df220e40dc34482ed050e547c33e40cd8e1202c4221834b000e1b8c06740c38162110c38486e30d42030c1a5800701be0334067c62b006200dc06c95f1163603aa018c709000e18ac058844301321b8c17682d51f6a412401880ce81d70cdc371832281bf02c4221834b01320aec38283370dc6415487a915d22aa547c73b40c38132030c9cc8308819b1c2438280070dc6037a061c1f50d420264058844305761c2438286e308fe57fc00380c3019a037e88a82ed05aa0a1c7a690d6819b1c2405884432bfe001c17a862b019a00dc48d80d98e121c1400380b10886026437182ed05aa403c89380cf84ba22340cd8fe6819b1c24003862b01621b8c17682d51f6a4124018921905865042061d05521ea457406191548177203c75b40b1866a2fd204cc33517ea0cd404c95ff013202ec9828d111a12170c68e4099866a0354058809901774ad460740998b560264ae28791117d02c606a834a815f03542b74095874e06f408c9294812313249f5408183a60bca03dc7f92bd5018694b88be807b01b432e807a800f0184806803d000e456c815918d0102441427494d1012a222c77f92ef001245fa040c0070365018600380de807b419400a800722b600f4b2b805b2056463403084e5231204fc8c2853f25de090417082952209018600a803d2cae016c030813f230a14fc60c4061a31200f400a965700b601362a08c18807b00f4003915b05c244140578015219647cc02280eb00b500f6003915b05c24414003915b2056463406d806100b6013460c806100b600f4899853f230a076c04090e127b90206003915b20564634a91933d0dc6537477f4061800e06d48ad404da31244cc003915b2056463406d917f1e9e00f42a088e111b22374472894b258e51542bc857723aa02a431686871db63aac64789330d921e9407891cb0836256c4a98905248222f4999831b281e1c3c02640098c5a238c47c894f1bae1264066400781620184316800900b6005404880071122067480682cd034e4494029851709324792003c09101620184352800900b6005460c853f000e46141b381590c7a1c6c39a914501ca01e2003c05720ca024400a81db22f202ec6be80611bae238c42288d90012016c29f9185016200f4257900d034e01540408ad5000e05fc0a7829b228902ee04882e31dfd024605880610c5a002402d803d002a44141b9809120ca015c903933d1d6622044448885093214fc472884d1296)) (q (ReplayFast.packedGroup 6 0xaf497f82c683571e443c987b9004e03540fe81aa804f0cd401341fd8f261ee406a837703fa0b1e0b783c483fb03541bb872b03fa1e443c987b90efa1fb41c482c7074e49d2163c16f00b60f346b6833f058e2d4c58143cd961a05445af42c7867a0b1c1cf43778f221e4c3be80d505ce49ec66a8cf5067e489c8918cb6835733dc6ae8cdb2a1e2e249e1922719920cf4960816f03562ca218dc44301aa0ec43c887930efa0e9c1e6831b008630cc40895bd11a6232c49888bd06ee2d5c5898c9e86ef110c1d88377071310142088b5e86ef2044972881106ee0cfc66385a916b90dde5af8b1319b10cfe23293c3170d0c6e3c983cd28560e9c3db87910f7203542218005063633246508d5d19b6543c5c4833f07120dda18dc79305cf0354221850d26090886032822085770c6c15d4133812e04ca139c27305cd05862078160868f055c1a343a38dc60e8a162c72b05890fe605e899c87c7019450d43b580ca4a521bec3e3277d0dc60328f68869f02cc919410f8336043a18dc7050d7908d60598423103648ca119c8170d0908262828720830b0c6c767407d80fa117a014c065069d002e1ea802924ca0f5400581db0051002ea98800b000a3a0a005c6d300ca3da49cc800a805300a4032823b000a08ca090c70b096100a63848335030a048400288192a621b4c0328285046a078c0f08d2d041247f41708da10aca4e6425384d5009600a2119c709030b0cd40c284030466085a0c2c37100ca0a1419a842703ca061411a437180ca3c9cb5c8da1000e002437184a1019d0c9e93685d485ff0bb40884105886e041216ec27704e605b215dc705117e14ea151d6bd27bd096e2b3943f0ac907a60138bfa82cb4d6c5d98e8c822f07a40cf40b38e0a017425786050e0a52bc0b280b30c660c9a059c6050f8e059438294af0576045c815825b04ae4a14059830884b71c140b28e07058502ce38283f90c761f9405941658e0a1fd44d1413b943606f2059c70500ba52bc16e825b1c16037c0f7813b02024fc42428a6480f74e8416a91f6802f005c02cc5db003b1d9c0d282112b8a037a00bc7670ede128c25680b3002e007439a826b0fed007639482a3026a2ad200bc0b30ac605bc3b3876f095e128c256855d0eb20074394801700b2059403d88bf0422037a0b2c50501a6133c955878280f71ee43c8816506fa01ec98282bc80b31c140f740178932016400b81178e0a268a02cc2a104360af451d822f0bde205449793050cf20ed43628371040214ac49040178eb243047e590d121a6015432286290cde251c49f8ab309d2209c34c902d1b72005a00ec16f0e6a045c38d87f7003a2ddc02c90c11f96434432289470c0a360c55940b38ac605bc3b786390e5602ca08bc21b057a28ec11789bd125e4c1433c86c506e224840d382fe8167158c05982bd022e28ea059c42f0166016a204c7190b991006843947909250e3621c80e90719095671a8775038a0954398816f045236fc91984d487fb174491783e30ba50fd61fa83fd21f60dc488143fd86ea0dcc8ac43f5a112058c04143f3962a13a4829902d06da40fa1c9c7e70725045608a83ef87de0f0476743efa7d63b3a1e2ca3b24f6016a08ac005017e3b3c10980d5022a16842e7969707c648bc06f805d0abe12148da88af03ff010c00a819103e207fc56f8c4917b2055c93341ff8086303414094bd106a24b45cd89a5175d07c65e28835173104560ff902b02861f9c76781151e4e00140f88503090a01720f8cecf000a050c93c82a908b207c42ee41ff800a037a0a1cecf03fe02440c28143078a0b5406f84a32a390f8e06a939883ff050c0ff818502860f142278ecf0462089425180df04d60aa40808503094e07e20c2c05d0287003c0028730802b00540a140b1802a02c2048c0150121030e061818487bf00546bb429d802a0a72151c0c30545023e00a808e858b030c162410f802a043a07ec0c301f906b600a81ac87af005426b40678186019a121c01504850f1600a8a44834700540d14029818600a2132c01504c9099e00a82668277005409d43c1802a1322001c01500050ed600a847c876300546a4439d802a35ea1c9c0c30cbd093e00a824e8703030c2a9434f8186535a135c01504d50a9e06182a68697030c311433b802a55b219bc015236d0c9e0618bcc8647005477940b9802a02e218dc015096d0c6600a8b44861300544e74301802a296a16ec0c30f190b0e00a8ae68577030c5c542af802a3912154c0152c3d0a8600a84768537030c2cf4291802a27fa145c015152909a600a89a884c30054968425d802a1342120c0c3080108b600a8c54844f005496c421d802a21aa10dc01514b9086600a850a802f030c00b41eb818607aa109c01529d5084606189fc8417030c4314205818609a20fec0c313c507de06189e083df005419d41e9802a0a420ecc015151d075e00a8a90837f005453e41b3802a2a1a0cec01514dd05b600a8a8082d3005452a4167802a29d20a7c0151509051600a8a7082530054539411f802a296208ec01514d9044e00a8a7a8207005453b40f1802a299a075c0151535039e00a8a7e81cb005452940df802a144a06ec01514f1036600a8a5e8187005451740b3a59205943e6404182a60982010cd1b06320c9a00dc01500e22a4c0a295e88013006c00482e11fa9) (q (ReplayFast.packedGroup 6 0x390c1b985032a461a840ee409f80f23b3c7db95f1110a307c4a593310d61015e384833500d2126400c814b2c5601b432e849504f61d54b3381210da6027c3b58791084a571c2e98056813f13bc38286e30bb602dc8cf91971bb641d2034c89100d21c24051809f25664102051c7090e0a4acc88f409f866201a414387050e125784371891b08d63f7c46e8e3f1296438c3508db7222501a619a8ecf001e4fe49d3803708f100ae3718069019e224476780f503ea1c2438295e1221a3d642a480db273e00ac02291a91f9222241b98707013e069c231815e813f036c272846302f654bc09f901880d322443848ecf01ea0bcc19883350e0a126403480db013e407a034c5050426001434e86b5246e048430c8069030a0d54003409fabc2036c155919322ea466c02a84d91d86467c4b38360807300e40599002807300e404f80c3014e3ffc01c943b1fa6028cb1f40a78072029c055937529d9029e0e980a703b61522053c6a5270600e46d9809f8c6e0b3404f40398072029c172809e814f0b3401ccfd30106029c7d98039060d029e7e98083014e0ccc7ff40a78156136c7fd813f014e3ff2055cc190147074c04f82cd01463f4a053c0a70156136c94e8ecf12ce3fec00481f501063bbc9cf812f008e3f4c1ba91eb28d102ae60c80a78a7e259c04140a3814e3ffc4b380a30106136c29f82131ff653cc7fe40a78a8214f404180f31ff9028e0e98967010614fc7fe80d1267a0dd40ac8009046201e204fc2f3288e0bcc04f80392876020a04fd0011fc63ecc05182f50d4a4e0c32382970c5a36ac4b588d911b6209c8e188e51056029c7fc8549243e54f45c9942723f21cf436486e715b657dc452809f0d0e591417487870199029e7d9896b003223644728fb3017613bc27b8c5b1ff500e67d980390c5a1a949c1853f0a823ff47ff81d30e36034423588d9104e239405385450a9a3fe490f8fe301560b347e940a78a660d0c2b885e91ff5028e7d9862d0d4a4e0c7f281d301c2028c29f85411ffa3ffc05383e501a312642a4854d0aca1c8c08688be814f14fc7fe871b0a823ffc01c862d11c62374427888b01a21cbc00481592d2a17647e940a381c23ecc7f2868903a6400404e862d0d4a4e0c4b591fb112e028c1ab88d911ba1b9c10081fb040647544a58df5014e03a43c2885281c3020ca1d80c39fa60204055cfb3123657c444088e505b212642a4962b27a63e2c7fd40a58cd62bb4b3f819e81330d94106407387b61242006c6cb01d210e414094bd2d7e52b477282a3125224d403980772482497441b8689013a0034042c0a500d62e12006c3dd07363834006889280d703a4035404d80a60132035c1d503a207b2026c689013a00b40428829107a21048ea893701a20d24647403d8b7e0324ae79198803b038cb5f4017874e005c1d385c513de07d413a83a708160a7a00bd4a102d9004e0e9801700ba004c061806b0ece205c39580ab007a2ab4a1f8775040a0264243801d0466095c1828503154e468c31f88bf01d603543ac84990aba47bc3c183f5080100f600b872b0e52082c09a88170fde02ac00e80b30fce004c03580d501861d9c18680bd064609b40708243099a03ac3e7804d007a1dd422187590aba537c0d781f30c36020c078908706ca3f0c85188c1214103c605983bd1176221c843835f055a575c86a40ab802e037c059801300d60074394872b102e08443ba8aad117e1e4c07881a9072602ac18e935e83532c8c04040f1802601ac00b87750ece0b14069c30907bd030e06a816f002e030c3f6830c8187004c03580d502de0f54040801d016641ac394872b102e1f3405e92c1218604d445f40138e5646fc3b380130186026600b80de802702cc40b801d0e561ca400880130092011c3b3834b0c7e01ac07587590f9a1e4429c849307e2283c6358946802f1ca439580d3117e01ac3ba81a901aa0cd400b801916461e445568767000a1c1400e878302f602648318cde80d703543ba80f1066a01ac00b953081e31cac3b381ab040a2ab40e984af01e2076412d82d70ea1076617180d5273606ac45f87910f262ab43ba801d01d6205c0ec856123de0b5ca5a88b902460c64173950f0699076607881ab0e561d9c1028aad072e074c00e8729102e121c16b839283571ca4395820b01a603c6257804c81d706ac45f80b30356205c07885a10f9a30cc51887290e56034c0218c33102203c42d0802704160354075926b19de255497d84b5255615842ae8a3b15b209c467040f1804e1ca4395813501a6010c5d3820b0d8e03543ac87a103b203c41d88c33256a0cdc4aa8a431492545c9738cef25f61c4431386871c02252435940f183b2009c394872b01a6010c10580d501e22d8c5bf826904fe204c225941f11a6241497d84e3183107665df802701aa07642658b6283d31d0497241d98e521cac0698bbf082207a20d5c1ab1942009c0d58c7b01aa2d5c3c98c71080e1e4464f81d90b523a220d5c793004e03540d5838924f506ae01380d5076206ac45e88cb118621c43c887930f7207f402d816f24c64b0416392ff088a0ea466442c799ee33d42a38b6283fb009c06a83b1035622f446588c312621e440fe804318664c24075926b25c507f60138bfb000a009c06a87b90f2606ac45e88cb03fa051c3db831b25fe2e24448842c83fb) (ReplayFast.packedGroup 6 0x2b6c9b6933314661a3c054806b0869013e0fa804f1756312c12792d71909013e0fa8815266230945d883e70b920a449dc403183ea0a740018331174a1b144688e4b00360cc40018ba510a2490437180051d9e003c44880170e121c146148bab183e093c083926f19663efc25c8a971c5d006e497881525ca16fc1df400f8dc6001425780ce801705b40b49331070606cc009814e800b1304001c331066a1414018800f0036000c6038b9f02ce300400980e9180a13d412e8139000a06f40584003801e000c625804f00f2141400981390ade001600283310e16002c0328285006e0f8c128801906261ef486140038006013c0078679260a015c00281b280af100c0078079036604e402b40039462013c03c8139102a003c282803106620cd402c8bb101d219e41d381cf00064be405f83e280b3001406a80570162002c1f14057874e046409d404f80360cc419a81f50432013c40a85bf13324b94265892f0d8a06740648ea11731013e0b6800f1896004c027880f1891013e0fa840b03ea093c19a821900360cc42258eb711a6046c98c401b983e0cd45fb800f184a0664027833506621414018801b06d62fdc44886fb0032027c989814b0eaa1dac0c9404f866a0cc4282803100360dac5fb8891001600dc00c946d013d006e0368bf6801f14140188331066a003c5fb806d001e0cd45fb8505009e002c00d404f801e0dac19a8bf70a0a00c419888910032027c0a58037003701e49988c1e801f1e8428280310e120cc419a870500c6003c176813905ae013c0998ecf00b2415c0e3801b2d9a13ec05c93c901f9003e28280310e120cd4382800f1d9e01a2007c7a100c6003c02b850502f101a63d08059026e3eda02bc0630f4214140188709066a002c7678059259210bc2ac400f8a0a00c438488910df61c14007856107aa01cc04a85d10bb603ec0328057009607da031c7a10a0a00c438486fb066a1c1417f806301463d643d48069117e05ec2ed80610ba2159c99a8f128147141401883350e0a13dc034800f03b631aa034d35b0161018e282803106620cd41508063173e059c600923f15a1018e4049305089605b45d58adf11a603a442c864a80b301e4127933104b9015e005823c805741141b69022802f015c01583a7002e02fc00283350662003c7c481a2802f018c00b81f500ae141424c802b0e121c1460b82e10662578402c8ba3143202741ca405985da0cc402c406380561c24382806320f251ec06d82ed1f7a00cc034805700561c2438290790a0a1ad4826868909321b8c14a8b3d0f4217442c290730a7e0954817406991224102031c0570a0a1c2438280630d6a373a031c4e90e121c1489b8dcf0e121c14a3d8057002e02740fa85050b42561402b849900560e9c3848705095e128c80f919300c60b5417083350df60484896911f2bc21db439c82eb13d20d8ca938c0080c700b40658d4f1cdd016638487050dc641e47de904129aa1a2434384f32099005e034802b00b20bb400b40598e121c146e740178662015c28286b500f212d424c802b0e121c1437180590886005c03190791f7a413434480330d5a1e8420a842f000d018e03c82dd0192093c08e8113102a16fcabe936c80b3015c28286b500f2016419a825c80b31c2438290791f7a413434480330e121c1483c80570a0a00ac37182e1066a41040b38bf918024f8459e40578e121b8c067805700c60cd402c8ecf0146036c055825d25c23eda055c0591d9e1c2402b80a301b601e419a80630dc6033c015953109ee02ac4cc82611f6d02ae03c84111c39029e00992c881470164034c33500560e9c5fb807900d210445dd406997ee49d460f405986620cd401586e3019e01645fb800b00d90166015800b06620cd41d38059017e003c0d140598e120164382947a80b300ac00580570e12016406d80af2a624a5c104406385da00aa02bc02b05da015c02cc33500560e9c9d340578e121c1437180cf00ae4b847ac40578e0a1c2437180cf1eb21c14384919b0056373c26c919f001e54c427f8ecf1c3e002c2b6402b8e121c14371805700c6006402c80cf00563d64728919b09b2076c8cf402b80d21b8c02c80cf00c6006402b870901b658ac0158fb680d31c24031870500d2015c02c86e3019e02fc6e792ef1eb101a6274805680b3141403180570e121c1400c82b300b20cd4051947b2b3e373c03485a1096a00dc2b183e3031a57a4201812b06624ad45cf40a380ae128c0154069866a018c00c850500ae1c24382947b2b3e373c2d095850df612d415088bf00d1016603180190566141402b87090e0a3b3c6e784b500b20f9c08983e702560cc408e40599d9e141402b87050e12373ca3d958500c6006424c90791f7a18b402c819b112204848208fe902e63a4a02ccecf0a0a015c38287091b9e12d4a3d85a12b3e018c00c805900f20b7419a8069849a4ca457d85ef057e24a497987ae80c712bc07a8ecf00ae1c243828dcf2a6213ec088833500c603d4767807100ae1c24382947b05ae042c954896f01720504153968880af0dac03484992a620cd45fb833100d2015c036cad51746307caa680dc80af13bc19a8bf706622244034849900321c2438286e3013e052cb15806d0cba125402b827b22d2599c8ba8ddb20b9027e36987090e0a1b8c7ac8549221a027c032835f1f92)))) (q (q (ReplayFast.packedGroup 6 0x16eca4987590e6209dc9e8892b10da226c02180a7065a2b42053c80d02d209dc5678ad11592265420f81e8809b0eb40c0403d977e01345cc80f3178a029c021819d25c624d446a804d173200f403c8443135602e45e4801317962f140538043033a0a04054803a81730e9c3ac95371d1a019414295210fd20592053cbc50b6e2eea026c03d178a01342d180a7017201e411a8bc281732f1402685b91795029e5e2804d0b6e16e401e8043176e067407482830d9626f4b5f8ed1295a0a8c494802d0c4e49043cc925c809b031c188803d178a010c40880a7179252ec494892f2482255c03c819d01f60a0492e9421009a0bd4054937b01ee2ed441c8bc2814f00f40ce80430d962f1414092e3106a2924494892f2a2e4b9c4ab862700861b2c920883700a649743448299117a00b4009881f178a204403c8bcb18c60f44a6480850afa0ecc2018292807b010c5e281f50b7600f4188819d04ca07c2045c28d07a6073201ec0fd17922f140218811014e022ca1f8403033a00f45dd408b978a16ec0fa8043016605bc05c85db011631641178c5d0d56434a05cc0fd00262f22045c19d178a09dc02185bb24b224ac47d8bbb1796032435584ed001e09ac25a808a814f2edc07e8bc9178a16ec0fa80a701fa2f2405c801303ad02e65db8bc504ee010c2dd9259133e24d2053c0a71d1101364da819d178a010c92c8929117a490407d80b9173207c424c86630cca1b2c92e94ad149220dc006804c81fb2f1407e8bb729420e9c07e8bb7020e2f143ac8277008616ec92c893511aa07d497f84032a8a0674a028e8d253e027c74c84a500e24e5407a41078eb21cc207ec1f5178a16ec021819d04ca0cb40f840fb80862ee433380b880df13b425a806e81ef0064a9440f59d020bcc3f287f50629021641b8053013a00b404240f3865a2eda078c4af003503ae257803881cf3614b704063864a018a070ce5700a63e0a06dcecf20c5034e635821c8133026488640d189ca0f1a045c10100dd01b625191b4808b06fc61385251865006606980d500ba00646bc8f63001e13ec03493f1008a158c2af806d002a0342036c7c30689011606980d50032003c7b1805d09f64fc4034939f008a06f406d401981aa0174069801901ce097c0f081e3042a079c045897d00da0cac82380e081cf00640738065050a5122073c1bd01aa034c073814701d60acc04f801301bd03ae071805c81cf035402e80d301c2038ea8c800e81c306f416a809f01b7020c00981912a8a033e0ab92f680330354069801901b60dc400a80cf0026017411d91ab028e0cac9f882b301bf0a841c589e881b7004c9cc91b081ab0054059842326ee1f9c11a881b051217741f4823881a7024493c40d180260ed42b440cf874e03b40de40cba36a003a063c31100b9030e0268ae88007000c06940438006010a05fc003181902ee0018af88173000c13340b180060faa057c003059102ae001839c8153000c6e840a38006110204fc00306750256001838480e7000c184406f80060b0a036c003055d01ae001959480d3000c154406380061b8202ec00303dd01660018b0e80af000c562403780062cba018c003162d006e001805c802b000c018801b01be13ec02e80150032069400984af006e0204456845701ee15a201bc0030062006c06f84fb09ee017400a80190f9207bca8e832b2ba24a1c4bb818f115a06b2018c01900260cba00dc0190f821fdc335860900261cca00ac0030f821f2400d834f01be13ec27b805d002600643db85a11bd200c4aea82d507320cb40379407002a0f9c0ff403180060abc19d83910abe2cea00dc7c10026006418a93990cd61f242d083fd09aa174c008801f07820dc40b882d5037a3c0c09196368033000c27c80de802f000c0218c1f174603744e8800d15a9003e00180de801722b408b40058fee0c5400996348007000c198833500162fe45cf816718022fdc140800515a200c449788cd17f5001619a800b0dc600140678c0100060cc45fb800f002e00641d383c907aa2f3c602873f29b62fea00bc16705022fdc5cf8bf90566158c095926f180a229c406893110b24b94270916a8017003c3718005019e000c19883350016005c33c83a700320acc2b1801b050a01940b2401b853a01e401b811d022649bc452801a806f01e414e801b0d8a22948b583e7182e49bc5d1401780160a740018331185205b45d58c1f006e015c4698859120a005a01bc6e3000a033c60f8331175605b40018c29001e0cd41d38019056649bc453885904e601e42b180372bd1002e14e80030662002c614816d1756307c01888d1024a015e14e844d2a0a2024624804f8026312a018c6c51206005e9c784dd26d9002e0058079001e000c1989571114a240c00b811d022649bc1598019074e03749b684b51d4e039ca948de10365005eab886c500060cc48b580bf0062031c33c84dd001e0e9c00c82b3001601e40de86e3000a000c19888910df60cd400b8705185a0eec2de87590bee2514445933f078e018488a40318016003c371800500060cc400b8c1717462b5436683830bee250c4268031025a27ec1d382b3003100c60168ec928a64db2005c005053a000c1988335001600c4027805700361b148b580c900264fe202bc1f51852279c5d58c1f049e2b7c366827300ee214492088fd24de) (q (ReplayFast.packedGroup 6 0x2f640748785100a1b2c24c84391892279c61d8ccb020a000448c88c9120a22944ab8ae924ba318c61982b7056a0be4049932719460bdcb4186650a3a23dc43e40a781d21b2c9719517149224a43138663248222f4061925c814317040f4403182d21b2c07486a7279e17042f98929125620d4524899b248221b406080c50299007602e801d0142107c5d88031012a2b24050801d083a0f6401883d108062eac087801b174e12640cd803d0b72055c54e8347206205bc041892d12564eec1d588b110da1dfc053820f00f1029e6eb891b11b20dec4548352803b2eac053801d01b601746c5803d00f20a3c56440db9756029c00e943f00b9029e02e803100262ec2018c031175502865d580a100262ec45ce8bab007a10345d3403180622eba050cbaf0062017201dc03d02a20ee40434031806200745d84031807a047401883b9007601e40a880870786081a043c049010500ee40682812d860f0c5d3815723ce2e6a018c03b006202bc03c403b80760f3c4d8970108062e9c95b8b9c8077029c5d3401d823a2ebc02e803b010e0074021407180e25afa00ec01d00ca03245ce8b9b048e00f200ec065031626e4038801d1b41021e1408043007a00c49aa83b9192a05ac5a593ad125a028433286630e721f6c39d88b112761a9c5d48b9b135e065c1e189370742220419e808706f2055c5d3403180622e9a01dc07900762e8a05fc049137100ee02185c105021aac01d40a5850209f40b4409987822932047c62723c901be1658e8d13d1015e04c85488093006c00b82b90382019405983f700de01249b48b1d237a182412f8057011e292c635408f80ca070458e825f036e0294897406f802e071403280b300f2158c2af82b9007a023c0bf80570a3e02fc06d85d324ca498c037967481b70ca41e3836f017a036a05fcf89002d015e00b806500f2158c2af81c1038a051c60f8057017e176c67893a92d46504c60e408f802e07140e182b9001e128c25680b300ca01e42b1855f038206dc0cd803d028e3e249cc80570a3e023c2e98aed24ca59d483089b10a19023e194810928f60f1c1b28e332291015e1168c19183e4a14b8080bf0b76100c8d68be4802f015c3ba808f27f20cb400b408f80ae0b8481581d32bc205bc0da83a7003612bc01e814701be4b7c07c8fb920c244546e78e83011e076c9478369001e1e848a3914d06fe414207cc0df00ae40ac12a40df82de015c0da902b003631ac00c873080af006c257849903a600f4a53816f00ae0174059943b045202040399187056602ac04f889501be1574009876f117e08843fb96df0f3e45f40f388b30446087c83180672a8d037e0a380de80cf0ebc0724063960e03e4072405782de5b0c398816f2d86015c6df801b03a600f4059855d103e5254b8392df02161d2ca1d93bf1f4a498c1cf8063117e102492f8067065a12bc269801709de13dc194810928f625ec1e38365263a4522031c32500c613e463580168217006c257943b02de5b0ca538fa50596020203ec043044e4bdc9a595b7049601f4600410780860a849ad835c81fb126400d40fb98920a040a740f383ce173c10b40ef98fa5432020c01300810396ab98ad0808303940778043074601e497b8227036203cc5ec8c33180205f402040f3808654344e1892d17f62f3c432932c81df06c457d40e582de039206fcafb01bd0396ae8809f1d9e01e405984990046004c57d93f901060b440a881532719026e56189c3157501560e5809a80a320a402880550a95032e95f80ca81b300f47d293f31f9215241b3820c819b0b8c044808d12de070c0f595ed015103260268d9a8173128c00d40a9824600f203dc225243901be00a85da80b336948694057836a0ae4077957b292a5b0c398404d809a1074767404d9d9e079402683c3065a11644c382130bd655744bc404d9d9e0cb40f297070fc60ffc7b78d8b07de5292011cad500862b7c02681690502008c57286730fae0bec1968ae515a2104c01e4023804606f402b8ad113de2b6202bc32d009b05a44ca80230502204456486cb0ce62b9402e8423046a2b742d2883903d22b3a011c0230d562b940098ae315b200c401e402382d20f9c007802300f22b242df850904d6040449588fb00dd00de10d82da80631d642b480a70eb200c401b80e500ae5434496892912c623f40268ab90eaa065c45784710ade1c44ad68abe806f00c43ac803700b201ec3ac80a9028e041c01881bd0cf202e439c873f19ca2c0416981152d8502e60de94db15a9016605c835b06b21d3409e8ce4806f02440834031820e03ec048810701f606f428c80a9234200dc01880c900b20c02064c75901e654344968963009a16bc5808739032e0e948fb4031837a00c402cc9ef15a900de11a80cd0502032401b80590b46552c9c985f0819b203408f80d903be168c3c58581123a5b12064c1bd101a0a043ad950d0b621994331892d125224bc4b1891d12ae01342d780c90faa1f6c39d85a30b0215fc376954b04921a1c4cd80cd277103ee08380a9014e039402b89932a1a03cc4968a3b12c6013455c875501f646841e191f681f7206c3c9841f03420e3c135822e81e70edc4e140a9815216dc56a40c9ad8608d41e18b0481531d6440685ed125a244c2a1851912c6013405440b995d622ba054c01b0ad2128c4578acc814f) (ReplayFast.packedGroup 6 0x4c6c6799352804b012401e8403010e00ac0128a2c8057100c2b1855f1c8628b40ac807901ee27c43e48236802b003c3d0800900ba0bcc8c382bf007a00540098bdc802b007c24c8009007243fc86e80870d1200bc00a929d2aa2183200ac01f093243fc86e802b2069003e2018009007a003c16680150ac601545168067004b033c0434015801e017421382cd08060bc47c482a126b6038c181873913d2089c01293ad1801003e00f803d0806002402e842700e60bcc8c383d90dba0afc192804900161e242ae8a2d0ece1dbc45f92232d66019c5a7400b803e017415f843300860b04188800917ba43f487f90dd0c4e1b9414c86892b6e01bc17e83870cc6227a004c01b05da0b8400f803d0092002c22b844f00121dd4741837d0f4202441e083cf065a0f0c06a91c1004606440ab80d68017002400a800b0012158c74193990286003c079922f00da02c2005c2e10016002400ac2d50eea0264741400b83760024024804b05aa066c00784890702040404240099d9e0b8400f8009089e012416a83cf00f21f3c8198cfd1f8200fc846400985c2012416a8499001600243e7400b803e57848d18fc120f642348459021048a375a004c009009200b416a8499033606ec2b180150792094c005831f0161005600f91a3007a014402e804300f201a41d18311206633f40ac80e10089002600f84a30092012caf091a3005a0b5424c87751d064e64526819b037607242af800900660054843846d00a6238c7f088451b29005600a87b70536174a029c01f01a23062019c71b0ff6285458c402d85aa01241708051005a0e9c0194051803e3f0483d908d211600fe05a9020805b00b405e8f8880670af410d80bb138628ea016c2d5005a1dd4526402d874e157c2b183b10792010c03c802d00d6270c131400985c24abc02e850d06220022015c4e92aed00260048033003e001c00480e121ad00868c3801c803f00f40158059054a00ac078866105e60084196803d0cc2015c00f804900a6017c028803f0772016a01fc03f0105014602f8053003e008c71989d300a1008601e802b00420166024801f03a602fa010c02b003e0a9402c80490041015e00f80f1054a12644e9805680430a9401580f10cc20bcc1af933f1112217c01e801f054a02ac15d8021013e017c02980f106be18ac0308759118202e40284061a4ca3a3489e84a109ca11aa02fc053003e03c401c83731f85016e4608cfb00a1016602480a880a70d941b6808280a3007c8508373227500ae01e82ef05aa00ac2278059007a007c152805100925222028d02b054a57842508049007a017c029807b108500fe0ab829480570b54177803d005600fc02d81b500a1016e01e801f054a016c0da948880b712840da803d01fe017a01fc14300570b54177803d005600fc02cc04900a100fe024803d003e4f7402f84a101fd00ae17782d5009240ac01e801f01e200ac02c80fd1236016a015c03f20560a94af0803d003e38d407e91a91112217c03080ff00564accb1d83f280c351ec959405f803e017c1ba833880bf007c053405b9f5a0db47d84059803e03c411f4051803e03c4004837506d23f0a01bc043006e01445e74037808601440ba8c06803f074c01b805b14c250ac02f801f00b222b418f83271d05017e02d801f065a319401bc04900b2007c02d83cb0792017c021803d074e0cb42b784991d060f0403c803707ae1044b0992b315a20f9c056405f80b6007c19683cb079204c41d380b680b70164024805e803f01843ba8e832732016cacc83f9003e0c2a02dc0af00c100de01e805b006e05640ab809b017502be1e1805c80f70a540ab8e9280c3012402c81d300bf03c401e81630072020c1ba800709420a94a7a954702ae14fc2a080b31c66455c1fa95ab0a6a454a02cc049017a3a0c03d801b0932074c01e80bd1a6e0a9478c92b3052a220c41587310eb2157429b84a3001e44fc27c806128f60ca40fc942706e6426c057805900be430203dc1d300f60134109923a80f70a940788081017a10bc039809f00f502de15080b6817f0a943f58fcc816f0d7402140afa0e240a2053c05b06da4482049c32d00390216011805c805b00b4600406b82ce05b450494a1037d014614e89c3005b31246688bd8804701240008023079e5c0404b80bf10360a34057855f0ac65754059802d039a4a640c387c9068a1ee4a63944700d6166c27c80d2805b012494c83450cae0202000c0230ac6010c000802d00fe014403c407f80ca0322028cc49012e0f3c01e80bf17b20eb40438159186500b6000801d02b60f644fa81b301d20a041c78ee5054603bca56841d0c4e1a2483783e71ac9000600e86cb0abe126421c8001102201fc5f98c3f13ea31440d9873d01d20a04a8682a301de5afc49482f7005a0b7c02883e103060e6a03fc01d00022044365855f093210e403f89c117d204a45f8950d01d20a04151873d125219cca5682df0f46029a03fc01d00fe025c2af83cf1b5201e4948878510221b2c042828101f605144c58104810b08f40bb88110d9619cc9a88929126a49041d9809301d20a8c0778a49071a0a6417c808481270a2c0a7407f812e0f3c146818b176608f40a38079016e4f3c13b807e80031b2c04b855f079e00040c5823d00f202dc6258c4917da30ec40291808003157c5f68c4b02da))) (q (ReplayFast.packedGroup 5 0x1e2003c0030036024c011827901d212640008043009e001607794ad2d7e0a8c34480772bcd00060ad80030166001c12c8009000a525403c943f0f4200f40498001002e049a002c003007a00341718093000e02cc12c8009292a01e420b881f08b609bca1f8043100a0124002812723be2b7c4ca80a1006100360018093000e02cc12c8009292a01e4a1f8043007a0124006812715bd001e3d080070e6100360748071061d001e001801b004e00f4024800705ca0b8c22784550f4202cc021809300020b340ab80e7288e18f41a8808700aa13e41d58d7517b226ec006400b800600f417282e3089e11543d0804901164a6401382b10c7a072c1a88fa500220364a698241181e10345f1400580861b2c0024007800600f400d8027095e012422780430f4202cc0498001061e055c928802c800b303c4e58ad3014a0172001c0b3006a074c00a800b016600f4001801b001e001416680f517ba021c00c8079000e011c1f14019807a05640aa8a2c800b012406382f3004202a404f83f90009005604a80028017031c001809705da0b5c0468089038e06e4a988051002a067c1c083ed0199001e166855f0336016404b823d01da00a40c4801d0096015a002c0030abe025c2b1800500ca08f405481872b31001602183a3076201e403580372bd25604952892d125624d448b895111aa00145e78c0517fa301c28d816117fe53fc5f0400580f24c147258bdf1621000e02d800305b20b94ae8801a800700f4001800526b6002c05994470e62010400c94970329001601e8003059a0b8c00b80c70166002c24c800f0026511c3b781cb2c6a039c0028719006600fc1fd80068017000c16682e3007a002cab38032801700e41138cf92695000e01e8017018e00ac01784af00420bcc00180b3013e003c09183f928560f64005402f820e00ae01e802f095e004c040802b013e00ce11580e4805f00f4009807d059e018c04f95668057010c340802f016600ac0758759093256dc25192f7044e1aac019807702b90176339800c808b0bcc989804480b740ac01ac2ef0011001e1718083000e055c01a4007810633748ec8006806b2c2c02d4007807244c43b9800720aa0a640a88149013a00d202dc2e3000d0076065801c80470c4401140018622000202cc3110109007e00f903880af0c5c00e40558622028a029c31106810146a8c801c8097196c00e4045803e443201fc321003900ce00f90f6805f007c87e402d803e4232015c01f21fd009600f907c802b040400e40078072001c8ae91d90ee6023a007c4af0012003c00a82cd0092009401581bd008100ae02e85631c86059474682852552) (q (ReplayFast.packedGroup 2 0x40b68005004609f433980dc800b000c3d0803d0092010c04986cb000205b4081807502d20a342b0943f0016009c2dc840d03a63e949df89070252011436786ab009a01fc0dc8a0b003e01e40298b0902b20092000c003000e006c049802304f203a402180b3006a1264000800500063124625803b2d86) (ReplayFast.packedGroup 1 0xb3006a000c049800102da010c002814f000e06ccb61807905ba00ecb7480590205001e0ad80058002001400981b2800b000c02180930d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36807 : (runProg 6 (evenMask 217) (s36807,get4 s36807 0) p36807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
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
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h102 h104 h106 h108 h112 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36807 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,Z6826,(R u1 Z4 1)⟩,⟨Z688,Z4360,Z688,Z688⟩,⟨Z1499,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2517 49),Z6066,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z163,Z3488,Z7041,Z163⟩,⟨(R u15 Z767 15),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u33 33),(R (R Z5538 u90 90) u112 112),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u84 Z2693 84),Z6200,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3683,Z7242,(R u79 Z346 79)⟩,⟨(R Z1048 u22 22),Z4980,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2013 104),(R Z5749 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),Z6419,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3980,Z7710,(R u15 Z524 15)⟩,⟨Z1344,Z5166,Z1344,Z1344⟩,⟨Z2318,Z5911,Z2318,Z2318⟩,⟨(R u63 Z3126 63),Z6619,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3299 127),Z6884,(R u65 Z29 65)⟩,⟨Z709,(R Z4456 u112 112),Z709,Z709⟩,⟨Z1536,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z6095,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3536,Z7098,(R u1 Z206 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1834 34),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2745 113),Z6236,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3739,Z7321,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 Z1159 88),(R Z5027 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2089,(R Z5790 u102 102),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6460,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z573,(R (R Z4125 u22 22) u86 86),Z573,Z573⟩,⟨Z1390,(R (R Z5317 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨Z3177,Z6694,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z6914,(R u65 Z62 65)⟩,⟨(R u15 Z727 15),(R (R Z4660 u106 106) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z249,Z3593,Z7141,Z249⟩,⟨(R u84 Z949 84),(R Z4914 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1892 u33 33),(R (R Z5621 u102 102) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6279,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,Z7576,(R u65 Z449 65)⟩,⟨Z1239,(R (R Z5080 u22 22) u86 86),Z1239,Z1239⟩,⟨(R u34 Z2154 34),(R (R Z5813 u102 102) u112 112),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3031 63),Z6502,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4265 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1420 u20 20),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2364,Z5999,Z2364,Z2364⟩,⟨(R u122 Z3215 122),Z6731,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3420,Z6984,(R u65 Z117 65)⟩,⟨(R u79 Z749 79),(R Z4747 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6160,Z2647,Z2647⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3639,Z7194,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1933,(R Z5710 u106 106),Z1933,Z1933⟩,⟨Z2855,Z6326,Z2855,Z2855⟩⟩,⟨⟨Z483,Z3858,Z7656,Z483⟩,⟨Z1287,Z5138,Z1287,Z1287⟩,⟨(R u108 Z2278 108),(R (R Z5849 u106 106) u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3096 u44 44),Z6579,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4290 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1467,(R (R Z5352 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6762,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z3268 63),Z6833,(R u1 Z10 1)⟩,⟨Z693,(R Z4378 u90 90),Z693,Z693⟩,⟨Z1504,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6071,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3495,Z7049,(R u84 Z175 84)⟩,⟨(R u79 Z787 79),(R Z4813 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1798,(R (R Z5547 u90 90) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6210,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z364,Z3697,Z7259,Z364⟩,⟨(R Z1071 u86 86),Z4989,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2066 104),(R (R Z5757 u102 102) u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6435,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3996 u90 90),Z7727,(R u79 Z543 79)⟩,⟨Z1364,(R (R Z5174 u106 106) u112 112),Z1364,Z1364⟩,⟨Z2328,Z5943,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6624,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,Z6892,(R u65 Z34 65)⟩,⟨Z713,Z4580,Z713,Z713⟩,⟨(R Z1549 u90 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6104,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3553,Z7109,(R u1 Z213 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4879 u112 112),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u108 Z1853 108),(R Z5576 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2764,Z6246,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z3758,Z7368,(R u1 Z408 1)⟩,⟨Z1167,(R (R Z5038 u106 106) u112 112),Z1167,Z1167⟩,⟨(R Z2105 u33 33),(R (R Z5797 u102 102) u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u122 Z2992 122),Z6470,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4136 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1395,(R (R Z5321 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2352,Z5980,Z2352,Z2352⟩,⟨Z3197,Z6703,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z6921,(R u65 Z69 65)⟩,⟨(R u15 Z732 15),(R Z4680 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2609 49),Z6136,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z262,Z3613,Z7150,Z262⟩,⟨(R u84 Z953 84),(R (R Z4937 u22 22) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1897 u33 33),(R (R Z5634 u106 106) u112 112),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2814 63),Z6284,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z462,Z3811,Z7601,Z462⟩,⟨Z1254,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z5820 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6518,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4272 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u84 Z1428 84),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2368,Z6008,Z2368,Z2368⟩,⟨(R u122 Z3222 122),Z6739,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,Z7006,(R u65 Z128 65)⟩,⟨(R u79 Z753 79),(R Z4764 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5517 u90 90) u112 112),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2668,Z6170,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z308 15),Z3645,Z7218,(R u15 Z308 15)⟩,⟨(R u84 Z1011 84),Z4955,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u34 Z1943 34),(R Z5719 u102 102),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2881 u24 24),Z6340,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z496,Z3864,Z7664,Z496⟩,⟨Z1293,Z5146,Z1293,Z1293⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z5857 u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u122 Z3101 122),Z6588,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R (R Z5357 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6038,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z6790,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3272 63),Z6852,(R u65 Z20 65)⟩,⟨Z697,(R (R Z4396 u90 90) u106 106),Z697,Z697⟩,⟨Z1512,(R (R Z5379 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6080,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3501,Z7056,(R u84 Z184 84)⟩,⟨(R Z810 u112 112),(R Z4825 u90 90),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1813,(R (R Z5554 u90 90) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6219,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3706,Z7268,(R (R Z378 u24 24) u40 40)⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5770 u106 106) u112 112),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2929 49),Z6440,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,Z7791,(R u79 Z551 79)⟩,⟨Z1371,(R Z5183 u112 112),Z1371,Z1371⟩,⟨Z2339,Z5958,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6663,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z6899,(R u1 Z38 1)⟩,⟨Z717,(R Z4604 u102 102),Z717,Z717⟩,⟨Z1553,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1553,Z1553⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6110,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7115,(R u65 Z227 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4894 u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z1863 104),(R (R Z5583 u90 90) u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2777 u22 22),Z6258,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z423 1),Z3762,Z7423,(R u1 Z423 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2122,(R (R Z5803 u102 102) u112 112),Z2122,Z2122⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6482,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4254 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,(R (R Z5326 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2356,Z5984,Z2356,Z2356⟩,⟨Z3201,Z6718,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,Z6962,(R u1 Z90 1)⟩,⟨(R u15 Z741 15),Z4728,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1645,(R (R Z5417 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z6146,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3617,Z7167,(R Z272 u22 22)⟩,⟨(R u84 Z999 84),(R (R Z4941 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u102 102),Z5650,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6300,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z471,Z3823,Z7628,Z471⟩,⟨Z1260,(R Z5088 u90 90),Z1260,Z1260⟩,⟨(R u108 Z2219 108),Z5826,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),Z6522,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u84 Z1438 84),(R (R Z5342 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6018,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z6751,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7023,Z141⟩,⟨(R u15 Z759 15),(R (R Z4786 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R Z5525 u90 90) u106 106),Z1765,Z1765⟩,⟨(R Z2672 u20 20),Z6182,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,Z7224,(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4968 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1990,Z5726,Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6402,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3874,Z7682,(R (R Z509 u90 90) u106 106)⟩,⟨Z1300,Z5152,Z1300,Z1300⟩,⟨Z2295,(R Z5864 u112 112),Z2295,Z2295⟩,⟨(R u122 (R u108 Z3111 108) 122),Z6594,(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4306 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5361 u22 22) u86 86),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6050,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),Z6814,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3292 127),Z6871,(R u65 Z24 65)⟩,⟨Z705,(R (R Z4406 u90 90) u112 112),Z705,Z705⟩,⟨(R Z1522 u22 22),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z189,Z3519,Z7071,Z189⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4842 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R (R Z5562 u90 90) u112 112),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6224,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3722,Z7280,(R u88 Z391 88)⟩,⟨(R Z1153 u24 24),Z5010,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z5779 u112 112),Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6450,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z562,(R (R Z4060 u22 22) u86 86),Z7813,Z562⟩,⟨Z1383,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1383,Z1383⟩,⟨Z2343,Z5963,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6668,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3335,Z6908,(R u34 (R u1 Z42 1) 34)⟩,⟨Z721,Z4640,Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6121,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u65 Z238 65),Z3582,Z7122,(R u65 Z238 65)⟩,⟨(R Z939 u20 20),Z4908,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1874,(R Z5604 u112 112),Z1874,Z1874⟩,⟨Z2790,Z6270,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z440 65),Z3769,Z7567,(R u65 Z440 65)⟩,⟨(R u88 Z1228 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R (R Z5807 u102 102) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6488,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4260 u22 22) u86 86) u90 90),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1410,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1410,Z1410⟩,⟨Z2360,Z5994,Z2360,Z2360⟩,⟨(R u122 Z3210 122),Z6723,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3397,Z6974,(R u1 Z103 1)⟩,⟨(R u79 Z745 79),Z4739,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),(R (R Z5422 u90 90) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),Z6155,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3632,Z7179,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u34 Z1929 34),(R Z5688 u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2847 127),Z6314,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z478,Z3830,Z7639,Z478⟩,⟨(R Z1282 u90 90),(R (R Z5111 u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2235,(R (R Z5839 u106 106) u112 112),Z2235,Z2235⟩,⟨Z3071,Z6528,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4284 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z6023,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z6756,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z154,Z3463,Z7034,Z154⟩,⟨(R u15 Z763 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1785,(R Z5534 u90 90),Z1785,Z1785⟩,⟨Z2684,Z6190,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z340 79),Z3670,Z7232,(R u79 Z340 79)⟩,⟨Z1038,(R Z4976 u90 90),Z1038,Z1038⟩,⟨(R u104 Z2006 104),(R Z5737 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6414,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z513 15),Z3883,Z7702,(R u15 Z513 15)⟩,⟨(R Z1312 u58 58),(R Z5159 u102 102),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2304,Z5886,Z2304,Z2304⟩,⟨(R u108 Z3116 108),Z6608,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z679,(R (R Z4312 u22 22) u86 86),Z679,Z679⟩,⟨Z1494,(R (R Z5365 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6055,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6820,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3265 63),Z6827,(R u1 Z5 1)⟩,⟨Z689,(R Z4372 u90 90),Z689,Z689⟩,⟨Z1500,(R (R Z5370 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3489,Z7042,(R Z164 u20 20)⟩,⟨(R u15 Z768 15),(R (R Z4796 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1791 u33 33),(R Z5539 u90 90),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2694,Z6202,Z2694,Z2694⟩⟩,⟨⟨Z349,Z3684,Z7244,Z349⟩,⟨Z1063,(R Z4984 u106 106),Z1063,Z1063⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u88 Z2900 88),Z6426,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3985 u22 22) u86 86),Z7719,(R u15 Z525 15)⟩,⟨Z1349,(R Z5168 u112 112),Z1349,Z1349⟩,⟨Z2319,Z5918,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6620,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3316 u112 112),Z6885,(R u65 Z30 65)⟩,⟨Z710,Z4460,Z710,Z710⟩,⟨Z1542,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2540 113),Z6096,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3539,Z7104,(R u1 Z207 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5569 u90 90) u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2750,Z6242,Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3745,Z7332,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1161 88),(R Z5029 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R Z5791 u102 102),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6462,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,(R (R Z4126 u22 22) u86 86),Z576,Z576⟩,⟨Z1392,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1392,Z1392⟩,⟨Z2349,Z5970,Z2349,Z2349⟩,⟨Z3185,Z6695,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z6915,(R u65 Z63 65)⟩,⟨(R u15 Z728 15),(R Z4664 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R (R Z5409 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6128,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z251,Z3595,Z7142,Z251⟩,⟨(R u84 Z950 84),(R Z4917 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1893 u33 33),(R Z5628 u112 112),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6280,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z7584,(R u65 Z450 65)⟩,⟨Z1242,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1242,Z1242⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5817 u106 106),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3037 63),Z6503,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4266 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u84 Z1425 84),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2365,Z6000,Z2365,Z2365⟩,⟨(R u122 Z3216 122),Z6735,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,Z6988,(R u65 Z118 65)⟩,⟨(R u79 Z750 79),(R (R Z4752 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1723 34),(R Z5510 u90 90),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2652,Z6162,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3641,Z7199,Z300⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1934,(R Z5713 u112 112),Z1934,Z1934⟩,⟨Z2859,Z6334,Z2859,Z2859⟩⟩,⟨⟨Z484,Z3860,Z7657,Z484⟩,⟨Z1289,(R Z5141 u106 106),Z1289,Z1289⟩,⟨(R u108 Z2288 108),(R Z5853 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6580,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4292 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R (R Z5353 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z6767,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3269 63),Z6835,(R u1 Z12 1)⟩,⟨Z694,(R (R Z4386 u90 90) u102 102),Z694,Z694⟩,⟨Z1506,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2527 113),Z6072,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3496,Z7050,(R u84 Z177 84)⟩,⟨(R u79 Z789 79),(R Z4814 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1808,(R Z5550 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6211,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3699,Z7261,(R Z375 u40 40)⟩,⟨(R Z1072 u86 86),Z4991,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2075 104),(R Z5761 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6436,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4024 u106 106),Z7728,(R u79 Z544 79)⟩,⟨Z1366,(R Z5175 u106 106),Z1366,Z1366⟩,⟨Z2329,Z5954,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6658,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z6893,Z35⟩,⟨Z714,(R (R Z4593 u102 102) u106 106),Z714,Z714⟩,⟨(R Z1550 u86 86),(R (R Z5395 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z6106,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3555,Z7110,(R u65 Z221 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4885 u106 106) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1854,(R (R Z5577 u90 90) u112 112),Z1854,Z1854⟩,⟨Z2767,Z6248,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z411 1),Z3759,Z7374,(R u1 Z411 1)⟩,⟨Z1181,(R Z5039 u106 106),Z1181,Z1181⟩,⟨(R Z2107 u33 33),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u122 Z3002 122),Z6472,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4156 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1397,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2353,Z5981,Z2353,Z2353⟩,⟨(R Z3198 u58 58),Z6704,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3375,Z6923,(R Z87 u98 98)⟩,⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5414 u22 22) u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6138,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3614,Z7159,(R Z268 u22 22)⟩,⟨Z969,(R (R (R Z4938 u22 22) u86 86) u90 90),Z969,Z969⟩,⟨Z1911,(R Z5639 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6287,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z463,Z3813,Z7602,Z463⟩,⟨Z1256,(R (R Z5085 u22 22) u86 86),Z1256,Z1256⟩,⟨(R Z2214 u44 44),Z5823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6519,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4273 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u84 Z1429 84),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2369,Z6014,Z2369,Z2369⟩,⟨Z3223,Z6744,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7012,(R u65 Z129 65)⟩,⟨(R u79 Z754 79),Z4767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5519 u90 90),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2669 u20 20),Z6172,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3647,Z7219,(R u15 Z309 15)⟩,⟨(R u84 Z1012 84),Z4964,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1944,(R (R Z5721 u102 102) u112 112),Z1944,Z1944⟩,⟨(R (R Z2882 u24 24) u40 40),Z6342,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z506 u90 90),Z3866,Z7665,(R Z506 u90 90)⟩,⟨Z1294,Z5147,Z1294,Z1294⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5859 u112 112),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u108 Z3105 108),Z6590,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R (R Z5358 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6039,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z6807,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3273 63),Z6854,(R u65 Z21 65)⟩,⟨Z702,(R Z4400 u90 90),Z702,Z702⟩,⟨Z1513,(R (R Z5380 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6086,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z185,Z3505,Z7057,Z185⟩,⟨Z811,Z4827,Z811,Z811⟩,⟨Z1814,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6220,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3710,Z7269,(R (R Z379 u24 24) u40 40)⟩,⟨Z1141,(R Z5005 u106 106),Z1141,Z1141⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5773 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u49 Z2930 49),Z6442,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4049,Z7794,(R u79 Z555 79)⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2340,Z5959,Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z6664,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3325,Z6901,(R u34 (R u1 Z39 1) 34)⟩,⟨Z718,(R (R Z4608 u102 102) u112 112),Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6112,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z7116,(R u65 Z232 65)⟩,⟨Z917,(R (R Z4905 u22 22) u86 86),Z917,Z917⟩,⟨(R u108 Z1864 108),(R Z5589 u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2778 u22 22),Z6260,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3763,Z7441,(R u1 Z426 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5073 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5804 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6483,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨Z593,(R (R Z4256 u22 22) u86 86),Z593,Z593⟩,⟨Z1404,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1404,Z1404⟩,⟨Z2357,Z5986,Z2357,Z2357⟩,⟨(R Z3203 u58 58),Z6719,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z6967,(R u1 Z91 1)⟩,⟨(R u79 Z742 79),Z4733,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1646 88),(R Z5418 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2624 113),Z6147,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3618,Z7168,Z275⟩,⟨(R u84 Z1000 84),(R (R Z4942 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1920 u102 102),Z5653,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6302,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z472,Z3826,Z7634,Z472⟩,⟨Z1261,(R Z5102 u90 90),Z1261,Z1261⟩,⟨(R u108 Z2223 108),(R Z5828 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),Z6524,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1439,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6019,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),Z6752,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z146,Z3458,Z7024,Z146⟩,⟨(R u15 Z760 15),(R (R Z4787 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z5531 u90 90),Z1770,Z1770⟩,⟨(R Z2673 u20 20),Z6184,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u79 Z328 79),Z3663,Z7225,(R u79 Z328 79)⟩,⟨(R u84 Z1020 84),(R (R Z4970 u90 90) u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2001 u40 40),(R Z5732 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6404,Z2886,Z2886⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3875,Z7683,(R (R Z510 u90 90) u106 106)⟩,⟨Z1302,(R Z5153 u112 112),Z1302,Z1302⟩,⟨Z2300,(R Z5865 u112 112),Z2300,Z2300⟩,⟨(R u122 Z3112 122),Z6595,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z669,(R (R Z4308 u22 22) u86 86),Z669,Z669⟩,⟨Z1491,(R (R Z5362 u22 22) u86 86),Z1491,Z1491⟩,⟨(R Z2478 u40 40),Z6051,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z6815,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),Z6878,(R u65 Z25 65)⟩,⟨Z706,(R (R Z4408 u90 90) u112 112),Z706,Z706⟩,⟨(R Z1525 u22 22),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z194,Z3521,Z7073,Z194⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1821 34),(R Z5565 u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2739 113),Z6226,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3724,Z7281,(R u104 Z392 104)⟩,⟨(R Z1154 u24 24),Z5011,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5783 u112 112),Z2084,Z2084⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6452,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z565,Z4073,Z7815,Z565⟩,⟨Z1387,(R (R Z5314 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z6690,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z6909,(R u1 Z43 1)⟩,⟨Z722,(R Z4653 u106 106),Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z6122,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7124,(R u65 Z239 65)⟩,⟨(R Z940 u20 20),Z4910,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1875,Z5606,Z1875,Z1875⟩,⟨(R Z2800 u102 102),Z6271,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,Z7569,(R u65 Z441 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,(R Z5810 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z6498,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4261 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1413,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1413,Z1413⟩,⟨Z2361,Z5995,Z2361,Z2361⟩,⟨Z3212,Z6727,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,Z6978,(R u1 Z104 1)⟩,⟨(R u79 Z746 79),Z4740,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,(R (R Z5424 u90 90) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3633,Z7182,(R (R Z296 u86 86) u102 102)⟩,⟨(R u84 Z1004 84),(R (R Z4946 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u34 Z1930 34),(R (R Z5689 u106 106) u112 112),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2849 127),Z6316,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z480,Z3831,Z7640,Z480⟩,⟨(R Z1283 u90 90),(R Z5112 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R Z5842 u106 106),Z2241,Z2241⟩,⟨(R (R Z3092 u44 44) u58 58),Z6570,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1452,(R (R Z5349 u22 22) u86 86),Z1452,Z1452⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6024,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),Z6758,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z156,Z3464,Z7037,Z156⟩,⟨(R u15 Z764 15),(R (R Z4791 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u33 33),(R (R Z5535 u90 90) u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u84 Z2688 84),Z6192,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3672,Z7234,(R u79 Z341 79)⟩,⟨(R Z1044 u22 22),(R Z4977 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2007 104),Z5738,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6415,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3884,Z7703,(R u15 Z517 15)⟩,⟨(R Z1313 u58 58),(R Z5160 u102 102),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2313,Z5887,Z2313,Z2313⟩,⟨(R u108 Z3117 108),Z6615,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z682,(R Z4316 u90 90),Z682,Z682⟩,⟨Z1495,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6056,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6821,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3266 63),Z6830,(R u1 Z8 1)⟩,⟨Z690,(R Z4376 u90 90),Z690,Z690⟩,⟨Z1501,(R (R Z5371 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6068,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3491,Z7045,(R Z165 u20 20)⟩,⟨(R u79 Z785 79),(R (R Z4797 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1796,(R Z5540 u90 90),Z1796,Z1796⟩,⟨Z2700,Z6203,Z2700,Z2700⟩⟩,⟨⟨Z353,Z3686,Z7245,Z353⟩,⟨Z1065,Z4986,Z1065,Z1065⟩,⟨(R u104 Z2062 104),(R (R Z5754 u102 102) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6428,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3986 u22 22) u86 86),Z7720,(R u15 Z531 15)⟩,⟨Z1355,(R Z5172 u106 106),Z1355,Z1355⟩,⟨Z2326,Z5938,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6622,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z6889,(R u65 Z31 65)⟩,⟨Z711,Z4504,Z711,Z711⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,Z6102,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z211 1),Z3540,Z7105,(R u1 Z211 1)⟩,⟨Z864,(R (R Z4872 u102 102) u112 112),Z864,Z864⟩,⟨(R u104 Z1851 104),(R (R Z5571 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2753,Z6243,Z2753,Z2753⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3746,Z7350,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 Z1162 88),(R Z5032 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R (R Z5792 u102 102) u112 112),Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6463,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z577,(R (R Z4128 u22 22) u86 86),Z577,Z577⟩,⟨Z1393,(R (R Z5319 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2350,Z5978,Z2350,Z2350⟩,⟨Z3191,Z6696,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z6919,(R u65 Z66 65)⟩,⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R (R Z5411 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z6134,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z258,Z3601,Z7148,Z258⟩,⟨(R u84 Z951 84),Z4918,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1894 u33 33),(R Z5632 u106 106),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6282,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,Z7585,(R u65 Z452 65)⟩,⟨Z1247,(R (R Z5082 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2189,(R Z5818 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6510,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4268 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1426,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1426,Z1426⟩,⟨Z2366,Z6006,Z2366,Z2366⟩,⟨(R u122 Z3220 122),Z6736,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z6989,(R u65 Z126 65)⟩,⟨(R u79 Z751 79),(R Z4754 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1729 34),(R Z5511 u90 90),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2658,Z6163,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z302 15),Z3642,Z7215,(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4951 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u34 Z1941 34),Z5716,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2860,Z6336,Z2860,Z2860⟩⟩,⟨⟨Z485,Z3861,Z7658,Z485⟩,⟨Z1290,Z5143,Z1290,Z1290⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z5854,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u122 Z3099 122),Z6586,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4294 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6035,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z6781,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u63 Z3270 63),Z6836,(R (R u1 Z18 1) u33 33)⟩,⟨Z695,(R (R Z4388 u90 90) u102 102),Z695,Z695⟩,⟨Z1507,(R (R Z5377 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3498,Z7051,(R u84 Z181 84)⟩,⟨(R u79 Z790 79),(R Z4815 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1809,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2718 49),Z6212,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3703,Z7262,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1074 u86 86),(R Z4995 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5768 u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2912,Z6438,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z4032,Z7730,(R u79 Z545 79)⟩,⟨Z1369,(R Z5177 u106 106),Z1369,Z1369⟩,⟨Z2330,Z5955,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6659,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,Z6897,(R u1 Z36 1)⟩,⟨Z715,(R (R Z4596 u102 102) u106 106),Z715,Z715⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5396 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6107,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3557,Z7112,(R u65 Z225 65)⟩,⟨(R Z888 u20 20),Z4889,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5580 u90 90),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z2775 u22 22),Z6250,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,Z7395,(R u1 Z414 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5047 u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2108 u33 33),(R (R Z5801 u102 102) u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6478,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4173 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1398,(R (R Z5324 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2354,Z5982,Z2354,Z2354⟩,⟨(R Z3199 u58 58),Z6713,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z6943,Z88⟩,⟨(R u15 Z737 15),Z4700,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z269,Z3615,Z7160,Z269⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4939 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1912,Z5640,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z465,Z3816,Z7603,Z465⟩,⟨Z1257,(R (R Z5086 u22 22) u86 86),Z1257,Z1257⟩,⟨(R u108 Z2217 108),(R Z5824 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z6520,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z612,(R (R Z4274 u22 22) u86 86),Z612,Z612⟩,⟨Z1430,(R (R Z5340 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2373,Z6015,Z2373,Z2373⟩,⟨Z3227,Z6745,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7013,(R u65 Z130 65)⟩,⟨(R u79 Z757 79),(R (R Z4784 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5521 u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2670 u20 20),Z6174,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3649,Z7221,(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4966 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1948 u40 40),(R Z5724 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6343,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z507 u106 106),Z3868,Z7674,(R Z507 u106 106)⟩,⟨Z1296,(R Z5148 u102 102),Z1296,Z1296⟩,⟨(R (R u108 Z2293 108) u112 112),Z5860,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u108 Z3107 108),Z6591,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4302 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u44 44),Z6040,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6809,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3274 63),Z6860,(R u65 Z22 65)⟩,⟨Z703,(R Z4401 u90 90),Z703,Z703⟩,⟨Z1516,(R (R Z5381 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3506,Z7064,(R u84 Z186 84)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4832,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5558 u90 90) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6222,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3718,Z7270,(R u88 Z382 88)⟩,⟨Z1142,(R Z5008 u112 112),Z1142,Z1142⟩,⟨(R (R u104 Z2081 104) u112 112),Z5774,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6443,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4057 u22 22) u86 86),Z7805,(R u79 Z556 79)⟩,⟨Z1381,(R Z5189 u112 112),Z1381,Z1381⟩,⟨Z2341,Z5960,Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z6666,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z6905,(R u1 Z40 1)⟩,⟨Z719,(R Z4621 u106 106),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6118,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,Z7119,(R u65 Z233 65)⟩,⟨Z934,Z4906,Z934,Z934⟩,⟨Z1871,(R Z5591 u106 106),Z1871,Z1871⟩,⟨(R Z2779 u22 22),Z6263,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,Z7458,(R u65 Z434 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5805 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6484,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨Z594,(R (R (R Z4257 u22 22) u86 86) u90 90),Z594,Z594⟩,⟨Z1406,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1406,Z1406⟩,⟨Z2358,Z5987,Z2358,Z2358⟩,⟨(R u122 Z3208 122),Z6720,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3394,Z6971,(R u1 Z92 1)⟩,⟨(R u79 Z743 79),(R (R Z4735 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1647 88),(R Z5419 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3619,Z7170,Z284⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5656 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6306,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z474,Z3827,Z7635,Z474⟩,⟨Z1273,(R Z5104 u90 90),Z1273,Z1273⟩,⟨(R u108 Z2224 108),(R Z5833 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z6526,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1440 84),(R (R Z5344 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6020,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z6753,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z150,Z3460,Z7031,Z150⟩,⟨(R u15 Z761 15),(R (R Z4788 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,(R Z5532 u90 90),Z1782,Z1782⟩,⟨Z2678,Z6186,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z331 79),Z3665,Z7227,(R u79 Z331 79)⟩,⟨Z1023,(R (R Z4972 u90 90) u106 106),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R Z5733 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z6406,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3880,Z7685,(R (R Z511 u90 90) u106 106)⟩,⟨Z1305,Z5156,Z1305,Z1305⟩,⟨Z2302,(R Z5869 u112 112),Z2302,Z2302⟩,⟨(R u122 (R u108 Z3113 108) 122),Z6596,(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨Z671,(R (R Z4309 u22 22) u86 86),Z671,Z671⟩,⟨Z1492,(R (R Z5363 u22 22) u86 86),Z1492,Z1492⟩,⟨(R (R Z2479 u40 40) u44 44),Z6052,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z6816,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3295 127),Z6879,(R u65 Z27 65)⟩,⟨Z707,(R Z4412 u90 90),Z707,Z707⟩,⟨Z1529,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z6092,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,Z7095,(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4855 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1822 34),(R (R Z5566 u90 90) u106 106),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2743 113),Z6227,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3733,Z7288,(R u88 Z393 88)⟩,⟨(R u88 Z1156 88),(R (R Z5022 u102 102) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2086,(R Z5785 u112 112),Z2086,Z2086⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6458,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z567,(R Z4108 u112 112),Z7837,Z567⟩,⟨Z1388,(R (R Z5315 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z6691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3351,Z6911,(R u34 (R u1 Z44 1) 34)⟩,⟨Z723,(R (R Z4657 u106 106) u112 112),Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5405 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6123,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z244,Z3589,Z7125,Z244⟩,⟨(R Z941 u20 20),(R Z4912 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,(R Z5613 u112 112),Z1885,Z1885⟩,⟨(R Z2801 u86 86),Z6272,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7574,(R u65 Z446 65)⟩,⟨Z1235,(R (R Z5078 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u34 Z2141 34),(R (R Z5811 u102 102) u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3024 63),Z6499,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z602,(R (R Z4262 u22 22) u86 86),Z602,Z602⟩,⟨(R Z1416 u20 20),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2362,Z5996,Z2362,Z2362⟩,⟨Z3213,Z6728,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z6979,(R u65 Z115 65)⟩,⟨(R u79 Z747 79),(R Z4744 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5430 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6158,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3635,Z7190,(R (R Z297 u86 86) u102 102)⟩,⟨(R u84 Z1005 84),(R (R Z4947 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u34 Z1931 34),(R Z5692 u106 106),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2850 127),Z6318,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z481,Z3832,Z7641,Z481⟩,⟨(R Z1285 u90 90),(R Z5120 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2276 108),(R (R Z5843 u106 106) u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6571,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1464,(R (R Z5350 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z6760,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z159,Z3465,Z7038,Z159⟩,⟨(R u15 Z765 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1787 u33 33),(R Z5536 u90 90),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u84 Z2691 84),Z6198,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3680,Z7235,(R u79 Z343 79)⟩,⟨(R Z1045 u22 22),(R Z4978 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2009 104),(R Z5743 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6416,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3885,Z7708,(R u15 Z518 15)⟩,⟨Z1341,(R (R Z5161 u102 102) u112 112),Z1341,Z1341⟩,⟨Z2314,Z5890,Z2314,Z2314⟩,⟨Z3124,Z6616,Z3124,Z3124⟩⟩,⟨⟨Z683,Z4340,Z683,Z683⟩,⟨Z1496,(R (R Z5367 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6058,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6823,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3267 63),Z6831,(R u1 Z9 1)⟩,⟨Z691,(R Z4377 u90 90),Z691,Z691⟩,⟨Z1503,(R (R Z5372 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6070,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3493,Z7047,(R Z167 u20 20)⟩,⟨(R u79 Z786 79),(R (R Z4798 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1797,(R Z5541 u90 90),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z6204,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z354,Z3688,Z7246,Z354⟩,⟨(R Z1070 u86 86),(R Z4987 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2063 104),(R Z5756 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2903 88),Z6434,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3988 u22 22) u86 86),Z7721,(R u79 Z539 79)⟩,⟨Z1356,(R Z5173 u106 106),Z1356,Z1356⟩,⟨Z2327,Z5942,Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z6623,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z6890,(R u65 Z32 65)⟩,⟨Z712,(R Z4562 u106 106),Z712,Z712⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6103,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3542,Z7107,(R u1 Z212 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4877,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u108 Z1852 108),(R Z5572 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2755,Z6244,Z2755,Z2755⟩⟩,⟨⟨Z406,Z3756,Z7351,Z406⟩,⟨(R u88 Z1165 88),(R Z5037 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2104 u33 33),(R (R Z5796 u102 102) u106 106),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2958 113),Z6464,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,(R Z4134 u90 90),Z579,Z579⟩,⟨Z1394,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1394,Z1394⟩,⟨Z2351,Z5979,Z2351,Z2351⟩,⟨Z3192,Z6702,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z6920,(R u65 Z67 65)⟩,⟨(R u15 Z731 15),(R Z4678 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z260,Z3602,Z7149,Z260⟩,⟨(R u84 Z952 84),Z4919,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1896 u33 33),(R Z5633 u106 106),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2806,Z6283,Z2806,Z2806⟩⟩,⟨⟨Z459,Z3810,Z7597,Z459⟩,⟨Z1248,(R (R Z5083 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2203,(R (R Z5819 u106 106) u112 112),Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6512,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4270 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1427,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1427,Z1427⟩,⟨Z2367,Z6007,Z2367,Z2367⟩,⟨(R u122 Z3221 122),Z6737,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,Z6990,(R u65 Z127 65)⟩,⟨(R u79 Z752 79),(R Z4761 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5514 u90 90) u106 106),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2664,Z6164,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z305 15),Z3644,Z7216,(R u15 Z305 15)⟩,⟨(R u84 Z1010 84),(R Z4952 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u34 Z1942 34),(R (R Z5718 u102 102) u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2870,Z6338,Z2870,Z2870⟩⟩,⟨⟨Z486,Z3863,Z7663,Z486⟩,⟨Z1291,(R Z5144 u112 112),Z1291,Z1291⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),Z5855,(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨(R u122 (R u108 Z3100 108) 122),Z6587,(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4297 u22 22) u86 86) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6036,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z6784,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3271 63),Z6837,(R u65 Z19 65)⟩,⟨Z696,(R Z4392 u90 90),Z696,Z696⟩,⟨Z1510,(R (R (R Z5378 u22 22) u86 86) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3500,Z7055,(R u84 Z183 84)⟩,⟨(R u79 Z792 79),(R (R Z4819 u90 90) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1812,(R (R Z5553 u90 90) u102 102),Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6218,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3704,Z7266,(R (R Z377 u24 24) u40 40)⟩,⟨Z1075,Z4999,Z1075,Z1075⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5769 u106 106),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u49 Z2927 49),Z6439,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4036 u112 112),Z7773,(R u79 Z550 79)⟩,⟨Z1370,(R Z5179 u112 112),Z1370,Z1370⟩,⟨Z2338,Z5956,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6660,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,Z6898,(R u1 Z37 1)⟩,⟨Z716,(R Z4600 u102 102),Z716,Z716⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5397 u22 22) u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6108,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3559,Z7114,(R u65 Z226 65)⟩,⟨(R Z889 u22 22),(R Z4890 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5581 u90 90) u112 112),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2776 u22 22),Z6252,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,Z7412,(R u1 Z415 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5048,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2109 u33 33),(R Z5802 u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6480,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4253 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,(R (R Z5325 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2355,Z5983,Z2355,Z2355⟩,⟨(R Z3200 u58 58),Z6714,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,Z6960,(R u1 Z89 1)⟩,⟨(R u15 Z739 15),(R Z4712 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1643 88),(R (R Z5416 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3616,Z7161,(R Z270 u22 22)⟩,⟨(R u84 Z998 84),(R (R Z4940 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1918 u102 102),(R Z5643 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6298,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z466,Z3817,Z7620,Z466⟩,⟨Z1259,(R (R Z5087 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u108 Z2218 108),Z5825,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),Z6521,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R (R Z4276 u22 22) u86 86),Z618,Z618⟩,⟨(R u84 Z1437 84),(R (R Z5341 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2384,Z6016,Z2384,Z2384⟩,⟨(R u63 Z3233 63),Z6746,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z139,Z3455,Z7014,Z139⟩,⟨Z758,(R (R (R Z4785 u22 22) u86 86) u90 90),Z758,Z758⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5522 u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2671 u20 20),Z6176,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z318 15),Z3651,Z7223,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4967 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1977,(R Z5725 u106 106),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6344,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3873,Z7675,(R (R Z508 u90 90) u106 106)⟩,⟨Z1299,(R Z5150 u106 106),Z1299,Z1299⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),(R Z5863 u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨(R u122 (R u108 Z3109 108) 122),Z6592,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4304 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R (R Z5360 u22 22) u86 86),Z1482,Z1482⟩,⟨(R (R Z2476 u40 40) u44 44),Z6042,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z6812,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3291 127),Z6861,(R u65 Z23 65)⟩,⟨Z704,(R Z4404 u90 90),Z704,Z704⟩,⟨Z1519,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6088,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3517,Z7070,(R u84 Z187 84)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5559 u90 90) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6223,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3719,Z7279,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1150 u24 24),Z5009,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5775 u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6444,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4058 u22 22) u86 86),Z7812,(R u79 Z557 79)⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨Z2342,Z5962,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6667,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z6906,(R u1 Z41 1)⟩,⟨Z720,(R Z4633 u112 112),Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6119,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3578,Z7120,(R u65 Z237 65)⟩,⟨Z935,(R Z4907 u90 90),Z935,Z935⟩,⟨Z1873,(R Z5601 u106 106),Z1873,Z1873⟩,⟨Z2781,Z6264,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),Z3765,Z7486,(R u65 Z437 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5075 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5806 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6486,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1407,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1407,Z1407⟩,⟨Z2359,Z5988,Z2359,Z2359⟩,⟨(R u122 Z3209 122),Z6722,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3395,Z6973,(R u1 Z101 1)⟩,⟨(R u79 Z744 79),(R Z4737 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),(R Z5420 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),Z6154,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z7177,(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,(R Z5683 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6308,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z475,Z3829,Z7637,Z475⟩,⟨Z1274,(R (R Z5108 u90 90) u106 106),Z1274,Z1274⟩,⟨(R u108 Z2225 108),(R Z5838 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,Z6527,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4282 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1443 u90 90),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6022,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),Z6755,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z152,Z3462,Z7032,Z152⟩,⟨(R u15 Z762 15),(R (R Z4789 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R (R Z5533 u90 90) u102 102),Z1783,Z1783⟩,⟨(R u84 Z2682 84),Z6188,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3668,Z7229,(R u79 Z335 79)⟩,⟨Z1037,(R (R Z4975 u90 90) u112 112),Z1037,Z1037⟩,⟨(R u104 Z2004 104),(R (R Z5734 u106 106) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),Z6408,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z512,Z3881,Z7701,Z512⟩,⟨(R Z1311 u58 58),(R (R Z5158 u102 102) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2303,Z5875,Z2303,Z2303⟩,⟨(R u108 Z3114 108),Z6607,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z678,(R (R Z4310 u22 22) u86 86),Z678,Z678⟩,⟨Z1493,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z6054,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6818,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3297 127),Z6881,(R u65 Z28 65)⟩,⟨Z708,(R Z4420 u90 90),Z708,Z708⟩,⟨Z1530,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,Z7096,(R u1 Z201 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4857,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R (R Z5567 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3735,Z7290,(R u104 Z394 104)⟩,⟨(R u88 Z1158 88),(R (R Z5025 u102 102) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2087,(R (R Z5789 u102 102) u106 106),Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z6459,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z568,Z4112,Z7849,Z568⟩,⟨Z1389,(R (R Z5316 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2347,Z5967,Z2347,Z2347⟩,⟨Z3175,Z6692,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3352,Z6913,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z726 15),(R (R Z4658 u106 106) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5407 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6124,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3591,Z7126,Z247⟩,⟨(R u84 Z948 84),Z4913,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1886,(R Z5619 u102 102),Z1886,Z1886⟩,⟨(R (R Z2802 u86 86) u102 102),Z6278,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,Z7575,(R u65 Z447 65)⟩,⟨Z1236,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1236,Z1236⟩,⟨(R u34 Z2145 34),(R (R Z5812 u102 102) u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3025 63),Z6500,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z603,(R (R Z4264 u22 22) u86 86),Z603,Z603⟩,⟨(R Z1418 u20 20),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2363,Z5998,Z2363,Z2363⟩,⟨(R u122 Z3214 122),Z6729,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,Z6980,(R u65 Z116 65)⟩,⟨(R u79 Z748 79),Z4746,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6159,Z2645,Z2645⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3637,Z7191,(R (R Z298 u86 86) u102 102)⟩,⟨(R u84 Z1006 84),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1932,(R Z5708 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2852 127),Z6319,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z482,Z3854,Z7654,Z482⟩,⟨(R Z1286 u90 90),(R Z5131 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2277 108),(R (R Z5847 u106 106) u112 112),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6572,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1465,(R (R Z5351 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z6761,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3467,Z7040,(R Z162 u20 20)⟩,⟨(R u15 Z766 15),(R (R Z4794 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u33 33),(R Z5537 u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u84 Z2692 84),Z6199,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u79 Z344 79),Z3682,Z7236,(R u79 Z344 79)⟩,⟨(R Z1046 u22 22),Z4979,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2010 104),(R Z5747 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6418,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3918 u90 90),Z7709,(R u15 Z519 15)⟩,⟨Z1343,(R Z5165 u106 106),Z1343,Z1343⟩,⟨Z2316,Z5891,Z2316,Z2316⟩,⟨(R u63 Z3125 63),Z6618,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z686,(R Z4356 u112 112),Z686,Z686⟩,⟨Z1497,(R (R Z5368 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6060,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6825,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36807 ok36807)
