import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 1062958370958917692) (lf 57349)) (node (lf 990878240020267148) (lf 981870486713860124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314800843) (lf 122604673794056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1044909887320522760) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 3277173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 1080959575597105192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14765670548) (lf 1099000914557960212) (lf 14765670548) (lf 14765670548)) (node (lf 136905641205941) (lf 76970377838604) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715085) (lf 963849490866176016) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1080966172666970156) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766813) (lf 115455096930372) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054703836) (lf 990873288056537108) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 48929945346069) (lf 963853888912687128) (lf 48929945346069) (lf 48929945346069)) (node (lf 11658900734477227950124) (lf 1135043457619820596) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15503777959) (lf 630578718649188360) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 8560181056392919564330) (lf 3326229) (lf 3326229)))) (node (node (node (lf 873778601320824964) (lf 3227987) (lf 990902974870536260) (lf 873778601320824964)) (node (lf 1826977) (lf 1134992876326191132) (lf 1826977) (lf 1826977)) (node (lf 6241689613) (lf 666609717040283660) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 1098953083654438920) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 684626312694005776) (lf 13624270987) (lf 13624270987)) (node (lf 128654538793098) (lf 1135009369000722472) (lf 128654538793098) (lf 128654538793098)) (node (lf 1108007568553951430) (lf 122606955561002) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 8560181039900245147660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 136349105881104) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 136354072313900) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695256) (lf 990900776048754758) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105567) (lf 8707908119275567382548) (lf 2105567) (lf 2105567))) (node (node (lf 88520954912905) (lf 1134990677302935576) (lf 88520954912905) (lf 88520954912905)) (node (lf 1728707) (lf 1117005970707955784) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 7305577260705321746440) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 1044932977064640562) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 8707854103567829532742) (lf 2617319431)) (node (lf 10805813393) (lf 1117002669220233244) (lf 10805813393) (lf 10805813393)) (node (lf 16174932169) (lf 1004413776973873164) (lf 16174932169) (lf 16174932169)) (node (lf 7986896979) (lf 9002677717688710758412) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 136351521988660) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 1004418177570586674) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 6272640663966070390804) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931263069331460) (lf 8265042144118633463824) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 1117015864567922734) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 1098989367538212938) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 1062940778772791334) (lf 2105593) (lf 2105593))) (node (node (lf 10537361555) (lf 9297996766251510611992) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 1117012568180473934) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 8560054936911655288840) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 1062947375842787378) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40133852209159) (lf 3211625) (lf 1099005860212703320) (lf 40133852209159)) (node (lf 15302295684) (lf 95660598984744) (lf 15302295684) (lf 15302295684)) (node (lf 63227757748243) (lf 122605479100436) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329300533) (lf 6789203536828359393292) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706443) (lf 8855121781696298680336) (lf 13892706443) (lf 13892706443)) (node (lf 133602945179827) (lf 136351119163436) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810525) (lf 1099000916973879352) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 7453286327881157722132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 6641530511643681980440) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 8855364995867386429492) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908965) (lf 134155384815704) (lf 1908965) (lf 1908965)) (node (lf 3293449) (lf 828755793951522858) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 9298122867041077215256) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745161) (lf 1117024663613866074) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135039063399416036) (lf 8707691939896383438856) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309885) (lf 8707755016679445807160) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 127550328864828) (lf 548869)) (node (lf 270351) (lf 1134992876326158364) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 1004411577682149384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 8560181037701221892104) (lf 16040714415) (lf 16040714415))) (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57728185999369) (lf 963869282075574312) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 91265841004582) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 990868890009960460) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 136349105848336) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 981894675969933356) (lf 12416622741) (lf 12416622741)) (node (lf 16980353181) (lf 120952655151172) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 8560181044298291658772) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846101) (lf 136349642719256) (lf 48932092846101) (lf 48932092846101)) (node (lf 516151) (lf 1117015865104793654) (lf 516151) (lf 516151)) (node (lf 62129454227497) (lf 7748263089678137262088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473689) (lf 1062942977796276266) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 120952453791812) (lf 4630585349)) (node (lf 1237135) (lf 8264952078723155656732) (lf 1237135) (lf 1237135)) (node (lf 1495254456089526284) (lf 765688908842614796) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175177961) (lf 9003056017858387312648) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 900803493189935128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1008916274136809512) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 1062972119015325738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 8560199054298754662412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 6862999522521609830416) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 136355548889132) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450662432) (lf 1062958370959122502) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 765703200144965670) (lf 2023663) (lf 2023663))) (node (node (lf 6789122479188201341064) (lf 9297942723055982067736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687899719) (lf 8265123239698251857992) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465800) (lf 8559955857719852957704) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424553) (lf 909824986230325298) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 8560235117180634153034) (lf 10134560903)) (node (lf 1319065) (lf 1117005967755165724) (lf 1319065) (lf 1319065)) (node (lf 16175079625) (lf 122604942458892) (lf 16175079625) (lf 16175079625)) (node (lf 111830139851395719213236274) (lf 747674507984289804) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 85771370446980) (lf 5756068777307456864272) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433745) (lf 1080987063388209192) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 1062972119552196658) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 8707610881700160389140) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 7896134284241535614992) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297241) (lf 8855256909476329340980) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1004423677276291154) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1098969576328691750) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 8265042148516679974936) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1135043459364651086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 801715504489578504) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 8707908135768241799218) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666164741) (lf 3309933) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239321546759) (lf 109955994976296) (lf 30239321546759) (lf 30239321546759)) (node (lf 12470512451469747699730) (lf 1004411578487455764) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675403390463279156) (lf 7748434228663000907788) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7600842263877932630150) (lf 702640709660016656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 927840484519739436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389369947) (lf 111057050353724) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 9002812830075578630164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 7895909108658213191704) (lf 5838921751) (lf 5838921751)) (node (lf 137451504222362) (lf 8265105214304626065460) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892455) (lf 1062972122370768988) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 9002839863767970807850) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 9298140881439586730008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 1135043460572610656) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817700) (lf 909801896486076424) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178821) (lf 1044936275599753272) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1062977062656868412) (lf 77978150488493595035746308)) (node (lf 221199) (lf 837755296490553372) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1004418174752014344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 8560199052099731406856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1135006070465789992) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 1004418176765280294) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 891789696731480076) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 819734300642869264) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1135017065582231596) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 129749620613188) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 8707773011286746021908) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 819738698689380376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 2105505) (lf 9298059835337991585850) (lf 2105505) (lf 2105505)) (node (lf 13282128667113555558440) (lf 8707493781512778776584) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473693) (lf 9003074050948594499626) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 1044956066809086020) (lf 9463472261)) (node (lf 1318945) (lf 1116992773615435804) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 1004403881369075724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 6567707499954620760076) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957888523) (lf 85766403620892) (lf 24740957888523) (lf 24740957888523)) (node (lf 1351139265865949196) (lf 981897974504865832) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 53332287234073) (lf 97862910705714) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315284664) (lf 990868890010189836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465171) (lf 8264952072126085890064) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675685179542) (lf 7896017207143898185774) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 843877) (lf 111057050468426) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 801731997163995174) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278472) (lf 8264952076524132401176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98530627489893313900199942) (lf 1117024662405906504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 747672310840082440) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 1044932977064706098) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 8560280153176907939914) (lf 13355835527)) (node (lf 1843361) (lf 9298122869240100470812) (lf 1843361) (lf 1843361)) (node (lf 123159128375440) (lf 1044957718492545036) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662515) (lf 8560036924712169029644) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 6641512492847125954576) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 1135039055815114792) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 122607895085112) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 765693305077186580) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339658901) (lf 1117010364996435984) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 7600959377255090946100) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 1062972121699680338) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 1062940778773020710) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 7896134288639582126104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 9298140915524447191126) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 8117369107938839773192) (lf 7315742765) (lf 7315742765)) (node (lf 3359031) (lf 1044936275599523896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 123151745122344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309248211) (lf 1004418175557320724) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 9002812825677532119052) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035172900632860393480) (lf 8264843985735028801552) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 136351521865772) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321693) (lf 122610311200828) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180253) (lf 81368424349716) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 1116978479695626264) (lf 14429659287) (lf 14429659287)) (node (lf 33539064438813) (lf 8265123228703135580212) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 1099005867393450088) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1062942977796046890) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 1117024659184680984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 14965997631) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1044909887320457224) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 108856349327420) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1044943972181000260) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 981870486713892892) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628107) (lf 1044909887320743944) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723048) (lf 9002956938666584981512) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 981886979388424232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116164807) (lf 1062972118746890278) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1044912086343778316) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 963849490866208784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 1008923970718318636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 909835982755938374) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1062930883168370708) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107194376) (lf 981868287690637336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 9298239979323086733370) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 6567707497755597504520) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 9002839868166017318962) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3359067) (lf 1099008059235991620) (lf 1155205)) (node (lf 2214797329) (lf 7896107269240841109532) (lf 2214797329) (lf 2214797329)) (node (lf 16040714439) (lf 122604942295052) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 7453151215494289850380) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 131948911886371) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594852366) (lf 1008923970718318632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549287205854838808) (lf 122607492431922) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 1116992772810129424) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772813337) (lf 8043681231726390607918) (lf 31339772813337) (lf 31339772813337)) (node (lf 942187) (lf 1044946171204460618) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 828753596807315494) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 7379517368183718068248) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 8265105228598277226574) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 765686708007419912) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 8560199075189475590194) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 9003074068540780544074) (lf 7305658333200028598407)) (node (lf 15369412741) (lf 1117015863359963164) (lf 15369412741) (lf 15369412741)) (node (lf 131956429357200) (lf 1099000914021089292) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315699) (lf 765688907030675468) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 7600743184681767469072) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 900815587817930796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 8560054943508725055508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147957909) (lf 1135043455203901456) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 1117002670830846004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 127550328922200) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 801734196187250730) (lf 3326211) (lf 3326211))) (node (node (lf 33537319477269) (lf 1117005967486730264) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259986953) (lf 1117024663345430614) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 828737102253850632) (lf 8389500973) (lf 8389500973)) (node (lf 3359035) (lf 101160975892536) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370119) (lf 3539313) (lf 110511187370119) (lf 110511187370119)) (node (lf 100067236438150) (lf 837765192095219752) (lf 100067236438150) (lf 100067236438150)) (node (lf 14832787605) (lf 1004423673115541524) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028069) (lf 828739303156154380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 810727101253877776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 1008906378532012076) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 108858027065412) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 1062930883168141332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 810731499300388888) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 1117015864970575924) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 6124949611188743929864) (lf 16040911047) (lf 16040911047)) (node (lf 3522835) (lf 93464394498090) (lf 3522835) (lf 3522835))) (node (node (lf 720662262378037388) (lf 783712100156768284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 1004384089891045384) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 909801896486141960) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 129749620391996) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1098987168514752572) (lf 90117)) (node (lf 990879889489035404) (lf 1008892084880736284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410416439435) (lf 74773166587912) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1062924286098440200) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 3309941) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31338833174537) (lf 136351119163432) (lf 31338833174537) (lf 31338833174537)) (node (lf 16376283284) (lf 1004400584578973734) (lf 16376283284) (lf 16376283284)) (node (lf 16712114357) (lf 891789696731414540) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187981) (lf 981863889644093456) (lf 1187981) (lf 1187981)) (node (lf 134702591025331) (lf 136351924568108) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980386013) (lf 122609640030276) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204256988) (lf 1044916484390289428) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 48932092846103) (lf 981868287690604568) (lf 48932092846103) (lf 48932092846103)) (node (lf 95509714816837451367415836) (lf 8043681236124437119030) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870068535266164902) (lf 630578719186059272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 8707755008982864412714) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3277139) (lf 1044946171204288580) (lf 1089541)) (node (lf 1269911) (lf 1116988375568859164) (lf 1269911) (lf 1269911)) (node (lf 7315431437) (lf 1004384090159480844) (lf 7315431437) (lf 7315431437)) (node (lf 16175194345) (lf 8707854069482969071624) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 702645107102547992) (lf 11476885643) (lf 11476885643)) (node (lf 128655344099466) (lf 927851479636181032) (lf 128655344099466) (lf 128655344099466)) (node (lf 999917328870719638) (lf 909820589593149482) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 8707754992490189996044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 6641611572038928285712) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1080987063388209196) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517664) (lf 1004423676470984774) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056439) (lf 9003056024455457079316) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349909) (lf 7379481339386699038744) (lf 101715631349909) (lf 101715631349909)) (node (lf 11953940559313576148996) (lf 8043744296414825070664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465828) (lf 7453151213295266594824) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260711) (lf 1062947375842558002) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 8707908146763358076998) (lf 4764803079)) (node (lf 1319069) (lf 9298059818845317169180) (lf 1319069) (lf 1319069)) (node (lf 13893181585) (lf 945832893937762316) (lf 13893181585) (lf 13893181585)) (node (lf 7986896947) (lf 6272640659568023879692) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 136353803845667) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745419407) (lf 1080983764853276712) (lf 11745419407) (lf 11745419407)) (node (lf 104575551798932480008470554) (lf 122607492595762) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 6567788569145960087572) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657363) (lf 8855337954478412857360) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297269) (lf 1117024660661076014) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 1098969576328626214) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361547) (lf 7600959361861928157208) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 9298140911126400680014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 1098976173398622258) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271621) (lf 3260777) (lf 1099008059235991640) (lf 13745036271621)) (node (lf 15302295684) (lf 98959536521256) (lf 15302295684) (lf 15302295684)) (node (lf 63228026183699) (lf 81370236354580) (lf 63228026183699) (lf 63228026183699)) (node (lf 1675407238955417700) (lf 801717703512834060) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11745222791) (lf 1116976280135467024) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620331187) (lf 1135002771930857516) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6510321755) (lf 6375899196) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 801722103438393364) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 6862891440528599253016) (lf 3691192343) (lf 3691192343)) (node (lf 102816283967642) (lf 1117005969365778484) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443613413) (lf 1044956066809110620) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 828755794488393770) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 8265123213309972791320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12101532535098123534404) (lf 1135043460169957466) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1135039063399416036) (lf 9002839845076273135624) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326269) (lf 909828285704781880) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 129749620555836) (lf 155655)) (node (lf 516129) (lf 783712100156801052) (lf 516129) (lf 516129)) (node (lf 981897982089117834) (lf 909801897895477256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 8707754990291166740488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1333096278779019272) (lf 1008905279020367912) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 48934106587207) (lf 122606687125542) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513076) (lf 1044912086343712780) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 1134986279256391696) (lf 1543675923) (lf 1543675923)) (node (lf 16443187381) (lf 1008916274136809516) (lf 16443187381) (lf 16443187381)) (node (lf 1135030266232520860) (lf 122610311200836) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 8707754996888236507156) (lf 1056863) (lf 1056863))) (node (node (lf 48930482233353) (lf 1134990677302902808) (lf 48930482233353) (lf 48930482233353)) (node (lf 516143) (lf 1117024661197946934) (lf 516143) (lf 516143)) (node (lf 62129453998121) (lf 630578720528236552) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 1098971775352111146) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 127550328864836) (lf 1409392645)) (node (lf 1826967) (lf 8855247889082935050268) (lf 1826967) (lf 1826967)) (node (lf 1495254456089477132) (lf 1004396184787566604) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 17248952557) (lf 9003074032256896827400) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 963853888912646168) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 1080973869248479272) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332287348809) (lf 1099000916034355242) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185273) (lf 8707773006888699510796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 7379508356586416799760) (lf 14161436819) (lf 14161436819)) (node (lf 828762948696850582) (lf 1135039055815114796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 17248821469) (lf 1062972120894373958) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 765703200681836582) (lf 2023647) (lf 2023647))) (node (node (lf 720660063086346376) (lf 7379508360984463310872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630687948871) (lf 1117012567777820744) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621449416) (lf 8707529810309797806088) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162411) (lf 945853783786160178) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1044946171204403274) (lf 11208302727)) (node (lf 15100813465) (lf 8043744272225569259548) (lf 15100813465) (lf 15100813465)) (node (lf 15101141137) (lf 990868890211549196) (lf 15101141137) (lf 15101141137)) (node (lf 16577896691) (lf 747674508521160716) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571798148) (lf 684626310882066448) (lf 85771571798148) (lf 85771571798148)) (node (lf 1974447) (lf 136354475016232) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 1099000916571226162) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 6567806583544469602324) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 8265069165716397735952) (lf 10537312403) (lf 10537312403)) (node (lf 12416622745) (lf 1116992775226048564) (lf 12416622745) (lf 12416622745)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 8855337958876459368472) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 8265123247394833252438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 801715505026449416) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 9003074055346641010738) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540153895) (lf 113254932512808) (lf 56628540153895) (lf 56628540153895)) (node (lf 12470512453668770955282) (lf 909808494965243924) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 8117369110137863028748) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 6641530507245635469328) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 963869282075574316) (lf 1482805) (lf 1482805)) (node (lf 6241869853) (lf 122609103093820) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 828743699323617300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 8043483061248158040088) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504365) (lf 8855401024664405458996) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 1099000919389798492) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 93463052255274) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 8855446045267516456984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147913) (lf 1135043461646352496) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554573168868) (lf 945830694041911304) (lf 138554573168868) (lf 138554573168868)) (node (lf 3195205) (lf 1062950674377670712) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1099005860212703292) (lf 1106053)) (node (lf 188431) (lf 900805692213264412) (lf 188431) (lf 188431)) (node (lf 6241738821) (lf 74773166751752) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242088) (lf 8707773004689676255240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 32438747504683) (lf 1008906378532012072) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151126) (lf 91265841168422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 909804095509397516) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 837748699420786704) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 981897974504865836) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 129757338239044) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 9002920916466635718676) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210772) (lf 900803493190008856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17181376672) (lf 8265105217603160948794) (lf 17181376672) (lf 17181376672)) (node (lf 136905372803303) (lf 9002641686692668473352) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 828760191998033970) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 1062970465587003460) (lf 10000343173)) (node (lf 2214830105) (lf 7379535384781250838556) (lf 2214830105) (lf 2214830105)) (node (lf 13893198023) (lf 76972189777932) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 6789068428839538032652) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957189) (lf 2953117731) (lf 1140957189) (lf 1140957189)) (node (lf 1433647) (lf 1008919572671741992) (lf 1433647) (lf 1433647)) (node (lf 1549291054346977352) (lf 122607492366386) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1121531563521933496) (lf 1044912086343942156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944596496389) (lf 8855247882485865283600) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986125593821334) (lf 1116991675311751214) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 122609103208522) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 801731997700866086) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635262088) (lf 8855247886883911794712) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 98531217785703672605851654) (lf 9298239987019668127816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 8707610875103090622472) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1062947375842623538) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 8707854105766852788298) (lf 11208417415)) (node (lf 319523) (lf 8265123215508996046876) (lf 319523) (lf 319523)) (node (lf 131955221397648) (lf 1062926485121916940) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 8707610877302113878028) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 6715299469142098378768) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 138555109113896) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 1004411580903374904) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 7453250299084138692628) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 8265123208911926280208) (lf 10537345173) (lf 10537345173)) (node (lf 1116994424628740248) (lf 7896107282434980642868) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852597349) (lf 1099000918718709842) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 8707908129171172032550) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 8043708241229526974488) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 8560090965708674318344) (lf 8389533805) (lf 8389533805)) (node (lf 3424567) (lf 1062950674377441336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 131948911886376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569875) (lf 81370236518420) (lf 14698569875) (lf 14698569875)) (node (lf 136905641320629) (lf 828739301277106188) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 1116978479158755344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 1135006070465789996) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 127558314950716) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 909808493555843092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 9297861658262689251352) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 1117012566435643444) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 1099008059235991647) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 1098971775351881770) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 9298239960631389061144) (lf 121506840682645) (lf 121506840682645)) (node (lf 6107553867) (lf 630578720997998600) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1062924286098374664) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 111055641018428) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1062958370958917700) (lf 1138823)) (node (lf 1319067) (lf 1008892084880769052) (lf 1319067) (lf 1319067)) (node (lf 6241738765) (lf 1044957718224109576) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200706664) (lf 990866690986934280) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 1008908577555300392) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 1099000915765919782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1062926485121695756) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 981863889644126224) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1080981565829988396) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1004418178912763974) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1098959680724205588) (lf 2105595) (lf 2105595))) (node (node (lf 84122774184073) (lf 1008889885857513496) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 7896134315027861192776) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 6789068426640514777096) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473695) (lf 97861098766386) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3391835) (lf 1044943972181147718) (lf 1220741)) (node (lf 6509830169) (lf 8043681221830785957916) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 891789698409218060) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 666609716570521612) (lf 7986913395) (lf 7986913395))) (node (node (lf 3020005381) (lf 131948912074796) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594819598) (lf 1080981565829988392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549291054346862616) (lf 1004411580500721714) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 8389615707) (lf 8707908114877520871436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331474) (lf 7379535378184181071888) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772715033) (lf 1117002670428192814) (lf 31339772715033) (lf 31339772715033)) (node (lf 942115) (lf 1044957722653294666) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 8707691956389057855526) (lf 2105597) (lf 2105597))) (node (node (lf 6107144219) (lf 1116992773347000344) (lf 6107144219) (lf 6107144219)) (node (lf 127007486189767) (lf 1117010369157185614) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726059) (lf 7305676339897124077576) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 8707773027779420438578) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1062964968028831826) (lf 1122313)) (node (lf 1474692) (lf 1117024659453116444) (lf 1474692) (lf 1474692)) (node (lf 1728595) (lf 1004393986301149204) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 765688908372852748) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 7895891089861657165840) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 927837185984806956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 122607895248952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 8707628896098669903892) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 702645107438092312) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 9298059832039456702516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 127558314950744) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 801734196724121642) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 8043744270026546003992) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745221) (lf 8855446081551400173658) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630956) (lf 828737102790721544) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1044936275599589432) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370117) (lf 3424627) (lf 110511187370117) (lf 110511187370117)) (node (lf 126456052433063) (lf 900815587817930792) (lf 126456052433063) (lf 126456052433063)) (node (lf 16443400341) (lf 1044957719029415956) (lf 16443400341) (lf 16443400341)) (node (lf 16980582645) (lf 8560117989505461846028) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187983) (lf 837748699420753936) (lf 1187983) (lf 1187983)) (node (lf 64325524299797) (lf 1080963973643681836) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890977949) (lf 122608834625604) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975724) (lf 891794094777991188) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 837753097467265048) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 9298167918430513791028) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 6272523563778688778248) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 1044928579018194986) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 837755296490520604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 945830694041976840) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 134148203774012) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 1044946171204288572) (lf 155653)) (node (lf 270363) (lf 1080949679992406044) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 122604673859592) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 1098953083654275080) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803497552822404) (lf 3342709) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57728185999399) (lf 1135002771930857512) (lf 57728185999399) (lf 57728185999399)) (node (lf 134155184259220) (lf 1004403883113906214) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549861) (lf 909804095509331980) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187977) (lf 1008885487810969616) (lf 1187977) (lf 1187977)) (node (lf 12148170901) (lf 927851479636181036) (lf 12148170901) (lf 12148170901)) (node (lf 15101304989) (lf 6376063044) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 1062930883168206868) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 1008889885857480728) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900734476825231388) (lf 1117002670965063734) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1908841) (lf 7305541231908302716936) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 8560199070791429079082) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3293523) (lf 1062960569982206020) (lf 872488965)) (node (lf 1269903) (lf 9297942725255005323292) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 747674510333100044) (lf 7315628045) (lf 7315628045)) (node (lf 1974511) (lf 9003001974662858768392) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 83565836787736) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 963880277192015912) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568553951382) (lf 1004423674591936554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 909804096448970764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 1116988374763552784) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 136354475016236) (lf 135802102669463) (lf 135802102669463)) (node (lf 106390194929471084095537184) (lf 1044943972181205062) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 9003074038853966594068) (lf 2056431) (lf 2056431))) (node (node (lf 101715094446217) (lf 8855220865286147522584) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 666607517547266056) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309863) (lf 1098976173398392882) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 9003056051943247773766) (lf 4765048839)) (node (lf 15100813469) (lf 7896134290838605381660) (lf 15100813469) (lf 15100813469)) (node (lf 16175079631) (lf 1004418175020449804) (lf 16175079631) (lf 16175079631)) (node (lf 8255332435) (lf 6567788564747913576460) (lf 8255332435) (lf 8255332435))) (node (node (lf 79174300680324) (lf 1008926169741606947) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040452263) (lf 136354072313896) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 747678906030800916) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516071190675) (lf 1117002668414926864) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 7379517383576880857140) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 115455096979538) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 909818389160558630) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 7896107267041817853976) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 1117015866715406414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 9002776794681489833992) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 8560280139982768406578) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 9003074085033454960744) (lf 22541129293829)) (node (lf 1368103) (lf 100059182366760) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 122605479165972) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936101522781798452) (lf 801717704049704972) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 9297843639466133225488) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177462849682) (lf 819754091852234796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 68725987057755) (lf 14965833788) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8560090972305744085012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 7379400274593406222360) (lf 5838675991) (lf 5838675991)) (node (lf 137451504287914) (lf 9298086853637220974644) (lf 137451504287914) (lf 137451504287914)) (node (lf 1941733) (lf 1044957723861254236) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 828755795830571050) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 8855419023669752184856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532535098123534344) (lf 1117024664016519264) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131957302051044) (lf 74771354583048) (lf 131957302051044) (lf 131957302051044)) (node (lf 3350935) (lf 8560199078488010473528) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 134148203937852) (lf 155659)) (node (lf 778273) (lf 810733698323677212) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 1004413776705437704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 9002902895471056437256) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 1333122668064743462) (lf 1080962874132037672) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 65426915254355) (lf 1004411579695415334) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 1062926485121630220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 783705503087034384) (lf 1812111379) (lf 1812111379)) (node (lf 16443154581) (lf 1080973869248479276) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 127550328922180) (lf 1826911) (lf 1826911)) (node (lf 1056831) (lf 8117477200926966628372) (lf 1056831) (lf 1056831))) (node (node (lf 48932092846089) (lf 783709901133545496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515681) (lf 9298239977124063477814) (lf 1515681) (lf 1515681)) (node (lf 13282160193960349040712) (lf 8117197971152999383048) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 8707854088174666743850) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 129749620555844) (lf 4630618117)) (node (lf 1826959) (lf 1116991674103791644) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1004400582834143244) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 6124985642184786214924) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559947) (lf 136352529317912) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351139264859291660) (lf 136352864206888) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287348761) (lf 1004403883919212594) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284712) (lf 9002920912068589207564) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 7600869285471334072336) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 138555109113900) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101304993) (lf 1099000917913403462) (lf 15101304993) (lf 15101304993)) (node (lf 1153058960071049438) (lf 8560054953404329705510) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 828750302635278484) (lf 7600869289869380583448) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 47834057990151) (lf 1117015866312753224) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 747672308961034248) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 97862441009202) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1062960569982320714) (lf 13355786375)) (node (lf 1319057) (lf 8265105201110486532124) (lf 1319057) (lf 1319057)) (node (lf 16174882961) (lf 1004423672578670604) (lf 16174882961) (lf 16174882961)) (node (lf 16846332147) (lf 7453232280287582666764) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 684626311150501904) (lf 1171471) (lf 1171471)) (node (lf 1974417) (lf 1135030259721961512) (lf 1974417) (lf 1974417)) (node (lf 121510733439131) (lf 122607895019576) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 6789167512429386874900) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925139) (lf 8043744265628499492880) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 7379535397975390371892) (lf 16711622837) (lf 16711622837)) (node (lf 1089999768121016514) (lf 1044957723190165586) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195139) (lf 8707773021182350671910) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 1117002668951797784) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 8855419057754612645974) (lf 1646665) (lf 1646665)) (node (lf 7584194667) (lf 7453286321284087955464) (lf 7584194667) (lf 7584194667)) (node (lf 3326259) (lf 101159633649720) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540137479) (lf 117653515894824) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698602707) (lf 1004413777510744084) (lf 14698602707) (lf 14698602707)) (node (lf 1675407238955302964) (lf 8560090967907697573900) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 18143082815497) (lf 7379400270195359711248) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579221) (lf 1008905279020367916) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 122609640030268) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 828743699860488212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 8264843990133075312664) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 1117010367412355124) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 93464394432554) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 1117015863091527704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012041) (lf 122604673818632) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 74772696760328) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 8707908139066776682552) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1099008059235991612) (lf 1138821)) (node (lf 516119) (lf 927827290380140572) (lf 516119) (lf 516119)) (node (lf 7315480645) (lf 122604674023432) (lf 7315480645) (lf 7315480645)) (node (lf 1657386792662171752) (lf 9002920909869565952008) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 136351656099880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215052822) (lf 122606687289382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 76971720081420) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 900799095143497744) (lf 5570256915) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 1008919572671741996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 134148203995204) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8560235087493820203028) (lf 974959) (lf 974959))) (node (node (lf 84628054252196339615170568) (lf 927825091356885016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 1117012566838296634) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 6124985639985762959368) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522845) (lf 828760192534904882) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3293529) (lf 1062977062656868420) (lf 1122437)) (node (lf 2214830097) (lf 1116994972638724124) (lf 2214830097) (lf 2214830097)) (node (lf 16040714443) (lf 122604942229516) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 666609714691473420) (lf 1974505) (lf 1974505))) (node (node (lf 24740957921293) (lf 4496654376) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 136353266909224) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691792317210438467608) (lf 97861098790962) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153058410315186360) (lf 1062926485121859596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004497941) (lf 1116991673298485264) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 8707664934791293583398) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 1116991673835356184) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 1135043458961997896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 6789167505832317108232) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 1098976173398458418) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 8707908148962381332554) (lf 13355901063)) (node (lf 352291) (lf 1117012564825030684) (lf 352291) (lf 352291)) (node (lf 131956429406352) (lf 1062972117002059788) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 6567806579146423091212) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 6862873421732043227152) (lf 5301739535) (lf 5301739535)) (node (lf 30240126951443) (lf 810743593928343596) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410684874907) (lf 909828286174543928) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 765693306419363860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516071190661) (lf 8855419019271705673744) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 8265042163909842763828) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 120952655151192) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 9003074048749571244070) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 8265069170114444247064) (lf 33537051025429) (lf 33537051025429)) (node (lf 57730333745223) (lf 1117015867252277334) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 8707664918298619166728) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 1098979471933276216) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 16643358760) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 122605479329812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 828739301813977100) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784716) (lf 79167790317584) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286613) (lf 900819985864507436) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369885) (lf 129757338239036) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 81369766526996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 83565836828696) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 9298140896832749518900) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1099008066416705644) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 891806189405896746) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682637) (lf 1135043455740772376) (lf 121506840682637) (lf 121506840682637)) (node (lf 7181393995) (lf 1004379691844468744) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 1098953083654209544) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 5906137148) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1098987168514752580) (lf 1204359)) (node (lf 1319063) (lf 1080949679992438812) (lf 1319063) (lf 1319063)) (node (lf 7315480589) (lf 1062924286098661384) (lf 7315480589) (lf 7315480589)) (node (lf 132507192107241) (lf 1044909887320686600) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 102266259726474) (lf 1080966172666970152) (lf 102266259726474) (lf 102266259726474)) (node (lf 135804116164759) (lf 122606955495466) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 1098955282677530636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1008885487811002384) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 136353803845676) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 108858027212870) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8560280123490093989908) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462613) (lf 1080947480969183256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 8043708267617806041160) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 666607515668217864) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 97862440943666) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1062958370959065158) (lf 1105927)) (node (lf 6509830161) (lf 8265042150715703230492) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 1004411577950584844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 8559955859918876213260) (lf 7852679251) (lf 7852679251))) (node (node (lf 3020136461) (lf 138546787147820) (lf 3020136461) (lf 3020136461)) (node (lf 11745452199) (lf 136353803845672) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 909824987639660594) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836929063844724740) (lf 7896107262643771342864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638497305) (lf 1117005968963125294) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 91264028999718) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959644179) (lf 7379535382582227583000) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 8265123242996786741326) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 7453250292487068925960) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 9002920932959310135346) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541129293831) (lf 3342691) (lf 1062970465587003480) (lf 22541129293831)) (node (lf 1867956) (lf 9298239962830412316700) (lf 1867956) (lf 1867956)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 8560054939110678544396) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 8043465042451602014224) (lf 13892722831) (lf 13892722831)) (node (lf 102816619602099) (lf 1008901980485435436) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029609626) (lf 1004423675531460664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 801722101559345172) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12147925125) (lf 702645107706527768) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 7896134304032744914996) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 129749620613208) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8707664936990316838954) (lf 3211529) (lf 3211529))) (node (node (lf 51129237020685) (lf 8265105198911463276568) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 1117015867520712794) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091627) (lf 828737104132898824) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506491) (lf 1062950674377506872) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187435657) (lf 3178869) (lf 110511187435657) (lf 110511187435657)) (node (lf 126455515504774) (lf 927837185984806952) (lf 126455515504774) (lf 126455515504774)) (node (lf 16443482261) (lf 1062930883168428052) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028021) (lf 8707691942095406694412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731940489) (lf 900799095143464976) (lf 9731940489) (lf 9731940489)) (node (lf 11363464596172608782356) (lf 136351656099884) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16980353243) (lf 111057050353732) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 909808493555908628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7896026202252887867526) (lf 900803493189976088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570745373) (lf 1117024661063729204) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 6567671468958578475016) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 1062942977796112426) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 900805692213231644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829174300683) (lf 1004400582565707784) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 74772696825864) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 108857557303356) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1062960569982206012) (lf 286725)) (node (lf 270359) (lf 136349911154716) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 891787499385962504) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 891787498916200456) (lf 16040911023) (lf 16040911023))) (node (node (lf 900803498022609030) (lf 3252619) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241161) (lf 900818886352863272) (lf 57727112241161) (lf 57727112241161)) (node (lf 16376365204) (lf 122606687060006) (lf 16376365204) (lf 16376365204)) (node (lf 139104664461493) (lf 76971720015884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319057) (lf 1080943082922639376) (lf 1319057) (lf 1319057)) (node (lf 16443154611) (lf 963880277192015916) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218653) (lf 14965997636) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 1098959680724041748) (lf 1056887) (lf 1056887))) (node (node (lf 48929945329673) (lf 1080947480969150488) (lf 48929945329673) (lf 48929945329673)) (node (lf 516155) (lf 9298059833138968330294) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 7453115184498247565320) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424537) (lf 1044928579018358826) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 1098989367538040900) (lf 1409359877)) (node (lf 1826971) (lf 7379508363183486566428) (lf 1826971) (lf 1826971)) (node (lf 1495254454881517580) (lf 1004393985764278284) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175177961) (lf 8707908112678497615880) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 83567380365336) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 981894675969933352) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553853078) (lf 1044957720505810986) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 8117477196528920117260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013756563) (lf 6715425569931664982032) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1135030259721961516) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1044957722384859206) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 6789167522324991524902) (lf 2056415) (lf 2056415))) (node (node (lf 101715631349897) (lf 1116988375300423704) (lf 101715631349897) (lf 101715631349897)) (node (lf 47834058006599) (lf 1117010368754532424) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 8117233999950018412552) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375401) (lf 891810587452407858) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9003074066341757288518) (lf 9597689991)) (node (lf 10805780625) (lf 8265069172313467502620) (lf 10805780625) (lf 10805780625)) (node (lf 15101190289) (lf 76972190007308) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 6789149493632830849036) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771571798154) (lf 136354475016227) (lf 85771571798154) (lf 85771571798154)) (node (lf 1071952929991475342) (lf 1135026961187029032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 104576584825608357357895706) (lf 1044957721042681906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 747678906567671828) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 9298059812248247402512) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 7896026217641687826484) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 122609640079442) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 1062940778772856870) (lf 2105569) (lf 2105569))) (node (node (lf 14698127515) (lf 8043681219631762702360) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 1117024662808559694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 6789203534629336137736) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227955) (lf 8707854092572713254962) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133315338245) (lf 3178861) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 102258474057768) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470404365078690807826) (lf 891794096455729172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675407238955417652) (lf 7305712370893166362636) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 13892968591) (lf 702640709391581200) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376486105234) (lf 900818886352863276) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332555816989) (lf 122608834625596) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 8707664924895688933396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 7600761203478323494936) (lf 3691175955) (lf 3691175955)) (node (lf 137451504287898) (lf 8043744285419708792884) (lf 137451504287898) (lf 137451504287898)) (node (lf 2007269) (lf 1062970465587028060) (lf 2007269) (lf 2007269)) (node (lf 3244301) (lf 8707691958588081111082) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 1117012564556595224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 138554573168874) (lf 891787497708158984) (lf 138554573168874) (lf 138554573168874)) (node (lf 3547567) (lf 8707773031077955321912) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 1062970465587003452) (lf 286739)) (node (lf 221207) (lf 819740897712635932) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 945830694914506760) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 909801897425715208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 10920940896786378440712) (lf 136351521865768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106488855) (lf 1004413778718703654) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1098955282677465100) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 810727101253910544) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 136352864206892) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794719) (lf 127558314950724) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 8560199058696801173524) (lf 1007735) (lf 1007735))) (node (node (lf 84626873552489231146975240) (lf 810731499300421656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2105529) (lf 1135043457754038326) (lf 2105529) (lf 2105529)) (node (lf 108807456308923179341512744) (lf 8559919828922833928200) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440925) (lf 8707908131370195288106) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 134148203937860) (lf 4630683653)) (node (lf 999887088542466190) (lf 9297969746852769595420) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12322920488879339945998) (lf 828739303625916428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974509) (lf 6272559594774731063308) (lf 1974509) (lf 1974509))) (node (node (lf 1140957195) (lf 85764860043292) (lf 1140957195) (lf 1140957195)) (node (lf 11068532865973856059404) (lf 1135017065582231592) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48934106505241) (lf 97860763222066) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854497302812360888) (lf 8707809035685718540300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944596496403) (lf 7896017190651223769104) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 7379508373079091216430) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1153045214564941984) (lf 945866978798223434) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 8707628905994274553894) (lf 8658067569) (lf 8658067569))) (node (node (lf 828746454143238280) (lf 7896017195049270280216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217821735768226848834) (lf 9298167929425630068808) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742795) (lf 747672309497905160) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 990889780730953778) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1098989367538155594) (lf 11208351879)) (node (lf 15100813457) (lf 1117010365801742364) (lf 15100813457) (lf 15100813457)) (node (lf 131956429406408) (lf 1044912086343999500) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662547) (lf 747674509863337996) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 6420151563962208682000) (lf 1140973579) (lf 1140973579)) (node (lf 16107552912) (lf 136355548889128) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139083) (lf 101161445654584) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 765693304540315668) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657349) (lf 8265105194513416765456) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614280857) (lf 1116994974249336884) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 1062964968028889170) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1044926379995103270) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 9298059816646293913624) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 1117012568717344854) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389501035) (lf 7748434226463977652232) (lf 8389501035) (lf 8389501035)) (node (lf 3424565) (lf 101160975827000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 119852807585832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16309215443) (lf 945837291984273428) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 8707664920497642422284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 7600761199080276983824) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 1080962874132037676) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389402717) (lf 14965997628) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 8707691946493453205524) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 8855139800492854706200) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 9298122882434240004148) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 1062977070374420584) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 1044928579018129450) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 9298167903037351002136) (lf 121506572230805) (lf 121506572230805)) (node (lf 127556839325832) (lf 122609640030271) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211051) (lf 990866690986704904) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 9003074058645175894072) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 108857557303364) (lf 1204357)) (node (lf 778255) (lf 963856087935975452) (lf 778255) (lf 778255)) (node (lf 5033730061) (lf 1004423672310235144) (lf 5033730061) (lf 5033730061)) (node (lf 1657395039200723052) (lf 8707809033486695284744) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 900822184887795752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038389123694614) (lf 1004423674323501094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 990868890010025996) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 927820693310373904) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 136353266909228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 134155384815684) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 8707809040083765051412) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107210760) (lf 963853888912719896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 1117015865373229114) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 6272559592575707807752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 8707691962986127622194) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 1099005860212703300) (lf 10000375941)) (node (lf 6509830173) (lf 7600959364060951412764) (lf 6509830173) (lf 6509830173)) (node (lf 13893197967) (lf 76972189843468) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 666609715228344332) (lf 2105585) (lf 2105585))) (node (node (lf 1946296333) (lf 16643325987) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810471) (lf 1135020364117164072) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549291054346977304) (lf 97862910771250) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153058410180968632) (lf 1098955282677694476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 83417800140907063963435012) (lf 9297969740255699828752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 7600959373956556062766) (lf 31339772813353) (lf 31339772813353)) (node (lf 942183) (lf 1004423676739420234) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 828753594928267302) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946378259) (lf 9297969744653746339864) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 8043744299713359953998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 765686707470549000) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 891810588660383794) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 9003056054142271029322) (lf 13356032135)) (node (lf 417827) (lf 8855446047466539712540) (lf 417827) (lf 417827)) (node (lf 1080987069697294480) (lf 1098955282677751820) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315731) (lf 6789167508031340363788) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 7379382255796850196496) (lf 5301723147) (lf 5301723147)) (node (lf 63225878437907) (lf 819750793317302316) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407790235) (lf 1004413779926663224) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8117333085738890510356) (lf 2072701) (lf 2072701))) (node (node (lf 10268876933) (lf 1117015862554656784) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 8855337974269622157364) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 122610311200856) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 6789203553321033809962) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 8855364980474223640600) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 9298167937122211463254) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194605) (lf 9002812823478508863496) (lf 7584194605) (lf 7584194605)) (node (lf 3178809) (lf 909828284765208632) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 138546786959400) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443482323) (lf 990873288258060308) (lf 16443482323) (lf 16443482323)) (node (lf 139104664576181) (lf 7453313345080875483148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224996691971784712) (lf 783705503087001616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524332597) (lf 963870381587218476) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101305051) (lf 134155384815676) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 1044916484390223892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 783709901133512728) (lf 12282159239) (lf 12282159239)) (node (lf 33538661785629) (lf 8855446060660679245876) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 5460866824533992112136) (lf 15638257831) (lf 15638257831)) (node (lf 3424531) (lf 909820588183814186) (lf 3424531) (lf 3424531))) (node (node (lf 121506572181645) (lf 85764860084252) (lf 121506572181645) (lf 121506572181645)) (node (lf 6107521035) (lf 666607518017028104) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 891787497708224520) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 127550328700988) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 111056580591684) (lf 1204363)) (node (lf 1319055) (lf 136349911187484) (lf 1319055) (lf 1319055)) (node (lf 7315628101) (lf 1099000913752653832) (lf 7315628101) (lf 7315628101)) (node (lf 16175194349) (lf 1062924286098604040) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 684626310546522128) (lf 11476787339) (lf 11476787339)) (node (lf 128655344124075) (lf 136351924568104) (lf 128655344124075) (lf 128655344124075)) (node (lf 135804116066455) (lf 93464864260138) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 891789697939456012) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1080943082922672144) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 1008926169741606956) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 122608834773062) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8707854076080038838292) (lf 2105583) (lf 2105583))) (node (node (lf 101715094462601) (lf 136349642752024) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 8265069196502723313736) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 666607516205088776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 990889780730888242) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1098987168514900038) (lf 1006706695)) (node (lf 10805813401) (lf 8855337961075482624028) (lf 10805813401) (lf 10805813401)) (node (lf 15101190345) (lf 909804096918732812) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 8707529812508821061644) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 136351521865763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452175) (lf 1135024762163740712) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 1004413779524010034) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 9003074034455920082956) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931262867980292) (lf 8043681215233716191248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511025036863824265240) (lf 1117010367009701934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 91265371176998) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1116994972370288664) (lf 6107389979) (lf 6107389979)) (node (lf 118210990497927) (lf 8855419053356566134862) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 765686709349597192) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 1044932977064869938) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666164743) (lf 3178857) (lf 1062977062656868440) (lf 22541666164743)) (node (lf 1867908) (lf 1135043456009207836) (lf 1867908) (lf 1867908)) (node (lf 50033618214931) (lf 1004403881905946644) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415221) (lf 9002776796880513089548) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 8264825971336519286800) (lf 11745222795) (lf 11745222795)) (node (lf 100617462112403) (lf 1080959575597105196) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956382669815962) (lf 1044957721445335096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 801722102096216084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6641530511650192507012) (lf 6420169582758764707864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260109995) (lf 8265069185507607035956) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 129757338239064) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 9002812842170206535722) (lf 3227913) (lf 3227913))) (node (node (lf 51131384569877) (lf 1117010365533306904) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 9298167939321234718810) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178813) (lf 891813887195267128) (lf 3178813) (lf 3178813)))) (node (node (node (lf 684626317392527492) (lf 3195253) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 126456052375686) (lf 1008901980485435432) (lf 126456052375686) (lf 126456052375686)) (node (lf 16376365266) (lf 1062972117538930708) (lf 16376365266) (lf 16376365266)) (node (lf 16712114405) (lf 9002839847275296391180) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 927820693310341136) (lf 9731940489) (lf 9731940489)) (node (lf 12416622771) (lf 900822184887795756) (lf 12416622771) (lf 12416622771)) (node (lf 14832853149) (lf 122609103093828) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606910172) (lf 81369766592532) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1253401) (lf 927825091356852248) (lf 1253401) (lf 1253401)) (node (lf 11658617006051033448476) (lf 9298239976024551850036) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16577781927) (lf 6789032397843495747592) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 1098971775351947306) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084556) (lf 963856087935942684) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 1004403881100640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 990866690986770440) (lf 16175194287) (lf 16175194287)) (node (lf 3375433) (lf 1044943972181000252) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p31522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159c1838262a27b15542c8513b84aa023414b503b87de10e41e55017a07640ac1ec9016a0770f7c1e9903aa27312b42578bac9d2f25c447180b5133d38ce74b818d030e38ca74bce79030a38ea749ce931d4e3a5c20a8eb89d4f3a4c75384131d353aae1ef855507453a9e20c8e939d563a9c20f8e929d9b36d476681871ec944de01d815ea26b1c8c38d86b4a26705c425251318836105c819512f8436088c0d5512d84aa025414b47ef90861fba895c5670d151dfe421877e8c6718cc311872ca25300e412d51278072098a892c7f10f031f943c051238a82150c36a50738b0241ca890c74704a20e4a88fc73b0dfd44762fa838b01a60ae288dc72f0d76174c27486ed0c2e21be448889310dd44662fa85d50c2d445e28787330a4d44561868260a2271f143bd511181961cd4396510f873a147428d83ca8d4b1a94355872ca21b061c09e50998c7e043c335909905b51f1644587c4a217175c2e98b26a2130c24130c03b04c106ce2a6866f0bc106be0d7821d0365441e0958474862f0e2418b51058eba1faa881c39d00a2039c1e55101813a102a87fc1c70386102a87ec89d0f7d43ee287852703ca43e6423878d91261e3287bc1710361032e36286c30a99031e0638015019543d604e840ca1e7157c35485a2a1e3084407a50ef8d8e140437f50ed8376131a875c5f50c3143a62fa82670575439e04e840ea1cb15742dc85e4909b213c42650e38ac2438601c825ea1bf0e2413385f50576084c18c50dd82de09241a281b0a1b71b040df8358a1b31b4486bc5f90e59435628b85050a5d434e28c86d30e59433e01d8486a17f165c35650bd8cf61bf2101c65b02560b92100c2010436080a85bc2f3021e04fa7f1c56f008a0ed23aec88d0eb905260a490b69fbf040c062474b81d60b3a0a4c1491bba3f647ef874b219e3f8a35bc6c90e591ace35b871d0d6542e684787ea9fbf00a47ec474ba17215142a0874b072e3f7c219840c8fe71cdc37c474b9fb242e40a48ddd07be42fc3f4874b0fe615142a090bd081942fe2a783a2a17342fc85c50d1a13e1fa2867c4152171052685c8149217f42fc7ec50c38062430a0a4c5651fd63f640a490cd884639e2862c17f027905268628545006a008407f80c104b601fc0a49079047e06b2865c0fd011143261558fcea18b3f642b28feb0026108c86250c7856603ac30682cea18b39e4861c0fd018943062a082a0a1671b8433547aba1661eaa85fc41508463f8c04e8e78a17b10b42198fdf0ad6010c1d947538ea6220433550bb8d3e05ec19750b98aca3faa85bc5611fd142d608280829007200c859c88b0fd106860d0819b045d42c6088813ea15f1a7c0bd84a4a15b08dc10c85250f2e227442250ab873618f4088846a8efb21ac3be50a9843220ec4498798a14f1a8c353872ca14b1b1c26d509d8ac20972044c09b0181021e0448013010d04761cf811c8e9f15dc137c32102a3014c13f411d8b8a029c206411b8da20d92003c007000a1d3a032c09b057a0a82031c11d023608ba001c0eb00c60194001826f004600a4013815100ce3c120a8c023019607dc0a850998f8a222c43e41518046097c01185670aca40e481987011ff21b8c12d815113151e7e84c879e84df00a401280231d36019e2b2825e8007034c033806500c6035407580cd000609ba381c51d0c1210f2380c7010e361c0a842c0550041000e0019084a12f217c2c84003a12e000a3a7c63f05b1000e01480270046032c062801b0386026c04e8ed11dfa000c763874f04be1e8629f827e8e9f1d3c20c8f008e9f31940fa8ef1045e0a9c0b78974800715442b6909d0f3e1e843a5874f10be1eb42c785d70005425e01180cb04b605444be825b02a2425a3d2c7a50ff7210c3fd50858046009c014908521123c0a842c0290046032c06281f7013a097c2b09085083240c2137c0d304dd420644e886c8eaf222c401426f80ce01940318029004a009c0118007000a42942ab875704de392c12f825b0a7e0bac840863f1d021b84332887d0e961f1484682d91cb20c4415e827aa14b00a40128027004638dc74e90a3861a42862b38262a13f1d2c3f9509d800e00042b68270a11b001c00282f12119426e3f990999116217a84bc97f12ea175c2208986a12b222c3d54003800e000c2d882949eef16c42d78f7690471d4c411509380120004848c56b0765423e2c888618e9e2182846c3570c7e0b6a3e4c7530f911fd63a787f484df0004003856d04e21e7c3a5885f0052009401380231c6e422c73a908d04c60bac1379080a11b153c2c8508b8612096a844c56104bd1d5e012802900461d5a840ce37060a3992405c88d0f411f5e31a85a48eaf420412f433f8eae202a137c00700020c4c19f87d704dd421e445879e8faf1e7c44587d6a10b158481147c78f8e1ebe44387aea10715b42c850818ac23a6283fc23b0a1e01ac293907d81f241ee425877190ea1dc22f5c17502f200822f3c5eb0a82179a0b9c17702e6008283cc16d02d6008283bc6c7038e136a83ac0d301ed41ce02b827ea0e31f6444e888ea0df0c0408f82e481df02d40774fe7843a088c0ff4fd7a0de3f9c2118fd6a0df107420b8fdc9fe7108c7f9506d8aa6198a703c3d107be0f6c703506b8e3607141b350698e42013c029822ea0cf419c75a842120b9419e211841f1d61) (ReplayFast.packedGroup 6 0x16041e452038d76131a8fac23723e947fe3c08836a3af1cbc8ff91b2910f1af444385f5052621b487e87d923ae0ae230dc1cf0da6137230ac61b0e121852900c2370a4d47fe423884b10b2216c8fd51fd84a222028fdc6ed0e22185a8fcc5f505260ae2283c50723b147de01a8262a3eb46cc87c81e8a3e7149c42687c2a3e3035421751ef8ee203da8f6c1b903d147ae04e80c8a3d307a487c8526a3cf17cc1d38430a3cb08d427c8b73016e06ec0f487910ee2460c5ac806f01f1460e21f918301e9478e3a487e8a3c3093c29751df817a175c1585159806a45628eec24f1101476e8e78528a3b3091429743e5874e0f928ebc21106b5475688c8082a3a702dc07c51d18a4e473e4268876a39b20443b551cb820a021a8e4c58b21d5471e2fb82baa38b1dd430c51c381f247063b88790a37f208c3f651bd8d7613128ddc6ed2373216442351b7a36641ec07b518381aa2d8a8b0c03b22b31584131514d838e2dca8a3c06b016a03e2898c06b016a35da83ec23d017241f42935119808e0124117510d8eaa1e5a878d0f103d143ee83e91b290f303d430b87758eea21e2060c031018243b600d807ea1af156c8ca50bf8772129a85ec6bb10b942de06a80f6a15b00d412d50998e6213cc29250918256196c1734eab8dd6155c3764ea7873e458244ec25522b106ce2b181b29137143c856489387b24532448c2572131223611b90fa911713847534889804e4432443c72f2231220628b918290f71074898487580523aaa439c6c521ad21ae1c5914690bb1444876484f872e4242421c02f216d20fe34990be8fcf1cd485e42b987160ae214bc255052d0a6612a8298852b095414a43ff87320ffa293c50f0a4d0ebe1cb83ae876b0e5c1da431987120c62139c25304e509c6129827085770e2c15d431587120c5216dc25705b511a61cd846887630e5c1d843b3872e0eca1dbc397076d11961cd846488cf0e6c23344c38a22130a263c511098d10be28a842e8983144426047798fce1de23acc7e70eb11dd63f387748f27213c3c94819909e20623f2c84f107d1dce427877280231f9400847e38fca1f8a3b4c7e50ed11d8e3f287628f9b1f943e6475590861d5241ac84310692096421882490b721d4439481790ea205a3ddc8750f75192644486488233222408c47cf91121f3a415c88910552006444880090b3224c448483b912620ea407c893101d1f6e44987da8f6f224c3db4719913a1c623bbc89d0eed20e644e8838905322744144811913a20423ecc89d0fb11f4644e87d090af21ac440483390d620ca403c887100d1d9e443876690632234418479d91161e723a4c88b0e912076445881c8e33226c38c464990f6192229ec8590a79215642b853c90a7215429e479d90a614f23cdc85d0a791e5e42d853c84331e6c10c47798f3a08623bbc797043104663bb81188eb31de408c40118eb200423aac75500211d463a880108e9b1d3400847498e9200421acc38706b10d6e1c3835a898b144426244938a26124a24bc513092d1256289849488631454218446b873611aa292c50f0a49148628785208a47143c29150a58a3242928adc51722b544ce28d9132a36b0d2c84051b3847a445a896c5b3225943fe1cf90fea2030e7c88051078cb6441a873c39f21cd435612290d4a1b70e1c86d50f5873e43d27f1c3971fc541de2809076a11700ec845443d8a3a10f2208c39f0821102e1cf840a88130e7c2044475874211d21e4c39d079112a628d84a8894f146c25344a58a3612921e5c39d07950f1e1ce83c687870e741e143c5873a0f12206c39f0819103e1cf840e8943146c25044a38a36128a297c5170a5d137e28c84de89b7146426d44d98a32136226ec51909b9038e1ce80e2a363159487051158ace4452857c51b215d46be019915702bd46b608782d9222604fa8d5c193235321243c3c8890f0d03be11a80b501de08440f151a7a0e609fc2bb83ee9e4f3cec1548f268f331e6410c51a58a7e15842a2827ca34700bc1d151a1827e467e89283a2a33b04448b5519b8abe168c2a4868a8f5322243d447d391121f4a8ccc1c503f1465e01791958cd2464e1d191918fde220a8c7c10f22d5463615f809f0541462e87e87a6a31302e483f51878efe220a8c2c5dd0bbe15322a2c04b00ae0fba071c0570b020f2a06fc0e301be00821d1c3950745006600c854504bd460e281852ea3031b1c28086fca2ff00d48aa917d8a7e097a8bdc577211245e6009827e8f2b1f9c3ca51778d920d92294c50f0a5145d615e827d00360a728b8c5fb0bf215326d3cdf11b1e076c6d44d8da2e236340ef81e11aed36366d381db1b1945ce2bb85a2a2e336746c081dd1bdd45be4b889bf06e2267a756c41508463ab28b6c71d0e461be28b5c395005e04f489283a2a2d30e842415167946a295452c8a5b0a221b040df9117108a227441c84c6a2cb146c83991550d3a129a8b1c9cd00d625128b0c3ef08660f2a8afc39f0b8a15328aec035009601fa8adc24b0a5d45662d8808d0a7a0a5442e87b38fca1eca8abc01d00fd4556025827ea2a715fc2bd872c85b3095c16c51518d920d9a86bc73721ad453e39d8392a29b15ac021859100ee452e432876190861d828a4c57704f5420612483928f7f42043df514781a60aea8a2c6c906d1450e0e281fea283171405382a2a27f)) (q (ReplayFast.packedGroup 6 0x14a2959c68f02d20c62958c98b0baa261a90bc375242d4abe2f98616a21737840c38eee97cf2f9c8858b2297cf442c2ec8be6a55b11dc26f52a793da44e45ea52a3a54e12c495144a982f612a2917c23b245d25ce2728972a5571aec90752a98476065a953cba7254b12b44e652a38956277a829c1c103f14086749887b2042108c829412582520494117504da09a3ad420b902ca543175c2e98b2ca53f26842e9899ca53b175c4f9529b88da128294cc4ef09e225ca833c15b03f140a68339028a52f0fb42d45295838a08ba949c1c506d149be0b4926ea5230c141304b81838a45422d5c719170116a62d4853f0b5543c611a87730f2643c2947c0b7046a4a3691f928ba0f603d2516c733047a28b20a3c14702ae008210cc21901e9060611e850f01ee1dac3b8877710960604294528988da12928e1d1c303c509ce0208272a50f01b40cb5285846e48fa941c6bb0dd94a0627784f514b149fe2178817902e212a93ec2d321b549ee43b8616a4f305ec253527782e2129a8dcc5250dd746e4375527581aa034c59e5273847228b2907c731241d49c68dc8526a4df1a3c18b526d908a149a935c01d02bd48de91b8814a4d31de440d522da45a063a8e6d1cd01ed226644c81e8a4cf1e4c3ee521783721af490b81e8a3af17548eb526590c2214a931c77f0f61498623690aea4bf1ea414741b7837a0d62098c131036d479e38886eca29b00cc88c8020a287446403f50efa37214925bec57d07912de622d848296e714148a14b638ace09725acc25b04ba00548604b4f806a15941314b4b9056212241dc83b108d2cce11c8af180d603da547c0d501e928b62f980d510f126d62e99244917f22fc16688bf136a111c5b1844b16b2093c28b8b7d059203ec5998a8f15e20e2c06d858b0bae185443b886d103243f48f3924d21d248645b68b7316960a4c0bd8b4f039e08ba1adc1b906b526d65be8b790e6622fc5168209041608ec4da810505922ccc5478af10bae1efc86e8b4a8f7f17d487487bf0c2d28b65be8a2d16f13a260e081c3004128b639988bf049a3a24516810305922ccc57885f50bae185c43b884d0a4e1384271914c9d131ccc27885271096216c1648b3315e217d42eb861686b70dd41ad48bf9d1222fc122874721de14ba92ec58b00de18543ba80f8a4b708bc19382c684331dc410c51e59076204a877c8bf0a0a3a225c0c86d0c2d24d691680f6917f3a2449a8b79117e18dc3178af1017243bc8f2823d01a603d43b5877121fa212c29387090e620ae45c0829105262d3c92bc1c5228943be27784e3170243bc5b948c182a606b245fc93516f208f47448b7d0e662bc4167845508b2175c28e860901ce495c45f84e109de138c5c08b73038e41dc363845b08da13745b6809d018a00dc0fe823f136a12b40b285291092212c415885b09261c5430b48bf879a10b42eb80b90e6608f446088bf236641f44248847109620ac407877110b610a421580f50c2e18541f880290aaa084c06787150bde17c421e83a507722db424b83a30fd21d5c3ce845d07fd495e16780e70c122bc45be8e8924ae13842718b7324b3071c12181fea4af175c49a80b90e6608f474491b320fa2124423884b00b620ac407877110b610a407a861707e2084c38a843d074a0ee45b68495095a26d492ac23f02a644bc0fc414b8382052c0fe52538a5246a40cc480390060e8a8e9c5f501a6211442590fd0ee2216c88e91d301e9494638e87230dfd46068c0847b03f9493e34c872ca49b0fcc924c5f7085d490e36683670cab195439652198bee0ae28fec2432285474e1548616a29b45340ff4e89926a28b49218e890c6e1894224844516b22d8c8e991e585962cca8e9c235016e035407a876b102243f42fb886b057210c421783a707e62db45b98a8f15e2099c1498b4b169e1a7c8694e89a48628b474484f51702460e39c91fc9d132df49248b81248624d451680b7046a2a3c57880c70bae3a245a791d316b210fc8c18b630ed617cc06a88112431474e11a858b00de18543ba91d29d130dc48f28e88a4971ce4440524996fa174c36b8935145a02dc57880c70bce491e1be8e8ca48b034c2fa8878a48724d451680b716f213c49218b7d0c6e189411a82cb16662a3c57880d301ea1dac3b890fd109648fc2938b810e120ae443582910526099c5a78b4b0d9245141b2821b044e453c18f872ca48708d405b84f12366212c3b880f50426211c3c690f110b621243e990fb0e662a3c578907f0bae0df44da86170c2a2e041248715050e0a248a78319068a2d2a920c0d301e948fe27987310a4d48f6425885b0ee2211487e80d30bea43ac435828701ed0d6e35e835aa477053c0a18020a4730a4c1ad5237905612528f3c44b088e2d648f38b62a46b01b407b5233a3b6185a918c23d00da12c4917c5292352065a90cc6c9085e0fc41f98b7309f24862916c7870edd48ae03684b101f241ec29452298d820fcc263522782e60cc2912c0db0861488e2ea8878a44313cc8fa521f8da6137a0dbc1b703cd47d611b80b5236647d442582110ee203d28f8c5f323e148762a182e4a43700dc0615219839e137290bc6ed11331e5444c51c183d2470407a5215843e08a40d5521382de0cc2908c04b04f9483e8dd8526a41b05940cb520b8aca0972904c1c709b9481e2f9842ea40b) (ReplayFast.packedGroup 6 0x4e7469d93af118208ac11093bd03564c4c23b84131ac94c4e2b18d4d0902122c37b8d27009a4c4c88753bda77a31446b793bf275d4f0e9de8c511ade4ebc9df93c2a78b1d4c3f653c39ae2343c2ad93bd18a235bc28d851918f64f0424183a1220e331c6ad810f22d64ece9d983cf1a4d4f0617592daa77f056496d53bda73a34ec20b8d0e84c3150c13053bb8a9611d29dcc47d0df54ede28c851d014e171420853b58ca20b9a9d9c51b0a3a0f341ee83c5009a306a9d7d3b3270634ec9d78d0f082e31449da868325b54ed628c93b507e6279a9dac51d13b14ece6b793b19a1e4e6420a8d3a81b310c4384852681af035c06c8748a75f1c84395851d0d5a4ebc1f989d8a75f1464390872b0d5a279a4b3c5190a3a25ac1f98966a75b159c89353ab8a3614649c64cf38a36146428e83c3078a151c00d841099bf445437c4ca78d121bf25b6c13d14a3461c335497392e629444f184f313d1294627384ed13dd27461e6916a9183343c28e851b1182274428c89db07e64e6469d48c1994e08ac11088c1194e29446878cdf0e42145c39585190a164ea437b8d710d5e33cc17b8b6ca7534e6469d84151add2db6115851b044206b40ac8b6ca433036c90c4a51845608846538a5103594e9628b851d08a14e1601a913e94a3359428d851902a605649d48a51270a35c433d8a4f09ce2f3a9c2c7270e4219749c24a51a74a146c28c8a50a70b4e1437c53a98e42145c28d872b0d6a2f529d3c2372616149a528cbd109ce29429d2c51b0a3213942798a4aa747449409c53a1896a20c43f5539f9a764e769cc8d0e994f329c68793991a7610543178d6ea73707dc06353998a321474880938318a2108c6b74ca78a2e147422a8ca70456145c110851d089e01f484581aaa7271ccc8d9930ba39e1862653c51b132e147428d89d10a32276c9c9930b07e631446b78d3b05520474653530b8a3a146c4e8851913b64e0c98553938a3a146c4e8851913b64404985c3f31a7549ce3f8876324e64c2a5fad393222a2fd29cbc10500fd2fd69c98c5118b24e145fa8c34a72b146c28c86390c7a31149c7c12108e92fd6175937f0aaa4e3c1828c31185a2fd431f92d30cd2215c431539398a24dfc2aa87210e56308c01783a30fda1fac42b88612726316435692d317ea30c49ca88bf05f630d29cad30105fe30b29c9cc5127261a0c2b1825ca727308c017937f0aaa0e8c3f5886125a62fd4618830b117e30d4611851b0a320bbc616865122561bdc240812b08e94e4608f9136a71f0bac184830b05fe308c62c8c2d005e4d0631f810f07461fa43f887ed0f8a1e049a0538d8742441a9c5c31105b12fd61448bf5271300d403352738fd621843f887630fd2427c2b5935b0086163c9398074a70f30f40718c26a70b159413053838a3214749c0c5b908114dfe28d851d079a0f7c1e88bf5187a4df602683c4a5a7155428d851d25a630f40718c270ada16441e683df078a01345fa45078e72141a9bdc6d3039e0da29bcc5310745001e2ad887d11061f143f780070745481602b920492e725ac4b9896ca6ef1cf435a46b78e6e1ada9bac10f0c7e0bcc09e9113a2260b6a9b9c3db26e315549b7c2850b214db62a98668a6d718bc2f353698aea0f1a9b3c46926cb002c1da52ffa5fe11929b1c5bb0bc94d8631785e4a6bf198c2e9858ca6bb1714207535b8ad60f6402183b2a6b30bec99381db11061dfc85853578b620aa489d5355863609fa9a9c6c90df54d462b68272a69f15ac1ec8590a69b111c1e3480b90161d329a5d2ff08cd4d2618d82e4a68f1c8c38e86878d0e1bea254c69f09514d162a0853f08660f1c9a1c01b08194d0642b826b85b6210c1ba866a84d3094c134826b22194cfe08180c6a67b045c323846aa677061c03b47cd801a0b6a3cdc2db0f9a1e6a99cc7c50fbd1f863fd87e0a66f10cc04e93358992102a999c017003e3f7a998c1d301914cbe3a4877aa65b005c00f80c4a657006c06252f780624bda994c017003e030a993c63d21654c962a1854b0bd14c8e2e98878a64318d42d0531f802e007c08180c2a63b01d48a5858ea20b44141d1531b80520e8c8828074a633427c98bc7e907454c5614487eb10c244f2989c5470bd14c46009825ea61f151c2f0530d8a7e151c2f2530b808601da984c5b10f394c1e2a3840ca60b043c1799303a602461c44453018aa60bcc96652ff90461fe297ec95111c612b44ab52fb8b3e1ab297cc5b921cd4bde04092f58036030a979c18d00ed4bc631a844ea5df10cc08e52ed8ad60eba975c4c921cd4ba602683c8a5cf18a42f352e58256196c17452e38b721782970c56704bd4b7e14f829d25bb150400a825ea5b7159489352d986ae16c489d52d787ba0e8a96ac3d90ad6010c1da52d387a215ac89e52d18c8e045c23452cf8f8a21f433452cd8c7e19a2965c03521414b2600b8262a58f0d3c5a6c159035919665138b5b06ea2d3232ac6590ca94b1635e86eca58702dc11a81e8a493036c9244eff88463bfa960c171035549c693886e6a47f21343f28527040a131a375c4e50d761cc411b923f06f61baa93fc23d01aa49fc2945085845e049484252bf8476064c3c388490a514af639a867b0d6146e639891b8a5771cfc3585253847601b492952b98a0a1cfc8ec52b783720d6635e8358951f08f454752b5847a))) (q (q (ReplayFast.packedGroup 6 0x443c00e82e498ff33cc02d822b0e420884395858518b604b40c381ab18fe1ab44c44c7f99e6016c110822b18b604b40d5856d0ad6061c45682eb0ca231fc9d6812d0442089c63681f91aa3076c4ad4c7f8ada15ac45682eb0ad2146c28e8c7f1a57323418d82e5003a4d5268dd10f26aa323266ec51b0a3a3372678c8ad0b0a0be403248ad8ad615b44568d6e98130c4418d8cbb021e0b62456c56b0ada16144568d65262630240324cdf991a012c9aa4c5b8b0a0192604c5310a6e0f6c8cb48ad8ad615b429885370ad2146c28c88ad190a0e84883847b0c9e316c9898475005e0f6c084801d074645ac88787e9030e32346048cbb0f8a4e2c8aa48ad915a14c498983db19be11f462d8111005e0e8c3f88781027e074c18585170a3222fc33d850a99bf116c2c28481190f04b403248ad8b0a01942b6856b18f235bc39585850e421ad4115851b0442146428e812d031206b44568c870222043c642910719bb32ec0718c82990f08ac110812d035a15ac2b68d6f18f2062439585850e421ad428b89ed0a36277c255853122d64c4a642c51b0a3a32440718d1a97f7146c28e8c0901c62fea63fc0e3190d31e628d851d19a6038c6424c6d8a3614749c34c31a10e1d6a615c09b054125469d488c3a13e4d9229ac51b0a3a4df2186c5170a3a18bc4614065861a32a4032830d0a6a46c463f45358b92019428e830d0a32440463687210e561ab429a48c382061152372cc71271a317229acc7f19021c9c39085190a3a318437d86e117920fcc5f14065861a1c84110806525b60c241c9406580ca0c340fb87270e42145c28c93b90a1512fe1ea83d11a0d0c360328ca11846422c4608bf518aa154423c8c45073630c41868c2704a615b4142847d18b24e5461c92d310be1e7413085af18564edc620430d986211e462284e111821c8428b851b0e5614740718c3d222a1abc1868c3918924dfc2458ba717aa2af41f78289020a2544189c23d21f50c3688a8c59272a230428e851b01c630f45fa8c550aa215ac23c8c450736146c61c8c4926fe122c2c688c310be427c40e85350f39098612a8551261101963938721061a31e466f8c79061a019401d90a304c235d46b586e519ed098613086df0dc633d2130cd690dc233c2032cc7900760c3465087210e56428c84586af04c231346b48b2d062643842a08065194a0a9c678431399ba08ac3958331192e2e3c1898cc5023e0c1490e929084c31c84395803b2146422c3578d2b1aa24d9c1308d5b097e33b49e48d52897f12fc9e88c1b19d54f469e48c1b1a854f2617b815b117d356e66c8c1b097e335a130cd5b02b609829b3c51917c5354628c8be30a2e297c2738be89a57145c11082270a3207fc5f48be309ce297a63cc30d1942146428e8c2318fe31e4880841918d933260818088995300e4970430d99420c348d88c22861b32a418692db17eb2fd461c4ca98e421c9c37e936a99434d9c9c18ca11952108c6324ca1918232a42a89367276e146428e8cc908f234ac6a893c919424c4c6818255055216c41cd8853113a1fd4159840b0812006c2a3910f19f60f542458fe304fa322a2e5c5cb0b194f262118ca89aa3108c23c8d030c7a11f468b4d2b8846341a679c56d0ad635ba664c423084a342a654c8c1195215546894ca991824d9c63f93c91aa24edc6548cf31a56146428e84090b5a1504689802d262e0e6c12a879d0c8e4a4466453c9807633cc6ad8d1308f618e42a18555005a35d48ca82eb04c534ae28d851d0ada15ac9e44cf3879a33cc69583d51abd045e08b82da998f331c3f553cf820a11529e6c5870f394f2e2b68041050e09c29e4cd2b01c632629b3d3670e4208849e0d08b07254c561ef9314a76716ec15153b18076019a9cfc10508a14d9e9b38c64a7331d24231879ca6cf105c6364c6983f2142a62dc51b0a3a15b42b58c5b01c631a25d6ca4109ce2eb2934d269085d14d629c853526cd4e3e2b29108a627146c28e856d0ad6455e64580e319f535be28d851d192a038c68f4d658a36147464d80e31a59356e28d8519271d353601d825a9a7700f428d851d01c60f1464b83e90082305a693c5bb0bc5343e8e7861681db03b43bc4cc790c2163263dc3db1aad314600b91569183343c4608c51082e4e7a460c8c11ab5306e28c851d220123066878cc71182145c28c851d27664e646b2847d08ee31ec6a6802f030e044460d93c903a6440469d9313276235bc07f845107d2349c9d4877b278204fa9d4d09f103a11a4233853707e60eba989d3991aca2304663847d18f6061c60d8d0f08ee4c4c9d453c9a73235946878cc72752145c28c93c78dee142a9ccd399222a331a9ccc51909c2120428d8cc70c9e11d400e88c118f6061c60d803102fe45a607f807ea16301142b783b29ae318f452890b0998f23046638c1b278e343c6638c1b00524e6469d841718a2104c6b28d710ab6145c28c847903ee356c6a6850b276618f436b83a30fda215c3314cc79a1e4e6469d841718a2104c6b280ff2736343c9cc8d3b0a3a145c20b8c5101fe11441e68d710ab6146c28c8c7b090645a401791070746331c3f68857277d4f1e6ad818718f54f0e0968482a77f18fc2ad82f30cd14e760b2823b095a1cc48d5852491834e7469d88c1082a343a9dec54105454ebe026910e9183343c6ad93c31ade) (ReplayFast.packedGroup 6 0x7b470f82079c160f3c70141ed83da406c1eb902c83db0f4c1ee903c83d707ac10281ec83331c9438f8686832b06641038194a70f083c0f34bd997ca27c42568bd8a70b0d44043537fa1220cca9b9c05704f94d9e2b693cb26cb1e7c2c74e079c3a381c6fe4e0d9c1a38a41e88e04a6b312c45d84085802a006c04252f580264bd258ec99f164a12b458e47ff874e0f9424a88290ffd4d562e98af2a6a31424063534987b20f7c80d532f8a0a1152993c12508e94c4e5388975095a29b2984c3eb009a4da296cc3ed010d4b4e425885b0c213a1674284151d014b3e20b8e8ca56f026c06252aba65e04fa82cd03920b2105c75f41cb86d24a4c0e580c8986300a41ef8041279630c403a52a5848207e293cca730bb22b42936cf4724a700bc926c63f21ad48ae02683c6a4531f1416d52218c7e043c16d521d821e0b628dac01b0541465e2a1853f06364d5400e82e8a32b08e49155147846a451a44ec2a9113932562588c94a2d30bec99351578aae4d62893c4e52555443e2589252910f0dcc443489185e62242375c4e70dd5130e2aa84c2a20f15b49b950fb854e4b6287bc0db249943a60df9228a1970df491050c5871643a26adc2a91ab542a61439350a1470dd495b50a1849643da43ac39510e941de01a90889adf1cec8da4d658a3241da6adc08d0b620a526abc55b25ad34ae264840e9a371a7c93c4cf38ae215cc3964c9989fe326266ec527102e10c264cc46d192f071c26d4c9580e20cec9544c8f80aa0f12646c223043a07ea62dc579078d0146028822e982f18042a64c1581aa17cc2184c1184a21d1c2974bff814a13442074bf181360a8a5f7c7350d592fb627191b292a3090c1c948a98d061aca375c1bb0c81191611b81e68c8308dc0f4450d9a864edc65542d98c7e0b62261c3d12345035e2c280d700c90fee3278474875b22b42c640d781ae316c5fd84bf0aaa00bc1d187eb10c2326206bc12d01ae0eb427084810a3614643278475002e0fec60a81851906336a1fdc5190c9e146c23a80170312061c6418bfe875b035c1d684771aae061c60b43ad81ae2fec1d2858507de316c25f8555005e0e8c3f588610fd2207484f85170a360fec0c38c11091604441d68ba487f730540c28c8b19b50eb611d88ad0a1a061c256858d18222fb41d784690be61ccc32086450e3249b206bc12d044208ac0d58bfb074a16141f78c5b097e155401783a30fe21d8c3c087e912a21c8428b851b0e56146428e89c5138e270c4e488a9191a1bac06b81090222043c6a38cc1254a194435a86832691035e1d683970a1a04e406b8749046e06ec1fd84c317e230546a38073092202b410c44c38a1a123c2458bef2152130a375c12d044208ac0d58517139214644e3851b138a00bc1d187f10f02197423b864f08ea355c08486ea991b04b428d851909c2139c24081390c9e042423a4c5b97f612fc1d2822b0a2e146c11085190b0a341c62d812d181230141f781ab030e27144e389c909164a94681867b08ee273c2728d0a9917159c185825c984f00c46134c838ace0c2c1314c27809645a24a8cc9517f60f5428d85190b0a309c6478c8b0aaa25441d09107190632341d187ed10ae01949808c9b08ee104c64b4c9180020e8a4a8c9511921326628b851d279e22b4636495197f6122c64585550b0a309c64783d5115a25443f483a3191b00bc0324c8588aa31b6306858c984f4e0c64c8c1b184e108c6454c098ace31e25fdcbfb0aaa33ca5fdcc0917f6161403280270a361474679839507be21d43f887811a36038c6468c8519ba159c23b8d6f192e061c6364cdd991a3214679839518122fec43a87ed10ae34ac6b24c8d99e60e546048bfb10ea1fb442b858500ca356c66e8c8d26023592646ccf318122fec1ef858500ca32346b7818722d60bac5b14d5b9ab60c1c5b14d5b88b616149e180649a3733cc1ca8c0917f621d43f688570b0a01940968d1b1aca120c695c58500ca146c28c83a1220e4c0466e4c6d991a45ac09c82eb03ba449c6364d1b8cba33cc1ca8c0917f621d43f8878107be16140328c8d004e04b411585170a36088428c8d6f03560fbc0c389c51392271c375d16b02724a9433d86eb139d33ce28d851d22ad3236088810f191a321432d8cdc99bf04149d24c8d8a361464084811108ea321229ac3e90a693026604853f18f300d412f4c098b0a4ebc646804b181233749d58cdf190a31e40328035270a359417c8cfb0c7a04442aa802f232a19a41e68883010a1dfc8624ce78062432a604d3af191a012c115872b05a23024197827e98134ebc646915518b631fc6b282f318fe35942a98c0898ff0c2c9654c09991a18fc9678c08915b16142b4856d0ad631fc5fd93af115a019266fd3af19bd22b62b6856b18fe2fec45682eb0ad247dc96585431aca0be41798c791a56337263fc8ad05d615ac2b685690b0a31fc1448c7900ca33cc8878d1b19760bbc6734cf380ca04b428d85190026007413185430ace33c623a848298ff22b4175856b0ada15a463f8cdd19e23234887801318b60bcc8508d6499e333cc1f085850a3a146c071805b04560884032812d030e06ac1f7897c98ff33cc1f0805b115a0bac2b5856d0ad208ac390851b04421cac28e858518fe31e40d886b5031a33c44e68d650ca2356c07183ee9ab708ac3958c8d0662)) (q (ReplayFast.packedGroup 6 0x3c142098f10a96f195c329872ca96b15dc13f54b38c9a192c39654b1846a0df405a81e88da3439c36885c506d1471e06d91c699b7336c11754af8d261a442a654ad84ba42742b394a4a9571d041a68950a9531cf48c286910cde1abaa53c34f0b510d261a49212a94b1a5435654a38b3e4dda16ac2d5062d476e8ed90eaa50f08e494354a18b2e528295ac733256952862ce80caa4ef1cd437c50a18d2a09441a8817124ee42840d6803307d2525aa4fc66f17dd527634a84a6a937156c421863f14a152662be872ca47733cc2d0503fa05e40fc710414f8e7e14ba0a1c14f0286037c11781c324750fee8a082c68577121c1fd8480828317dc9248141057506a60b781a8a61f14fc9875497809a020aa4ac23506fa02d444c54938b821022a48c67b0b37142438045958b2a166c065537f82f6346c857937326fd523e3448700a91b19ec5f7548b8b32164c0655489a43249240a0c8190f85035e06b88c082770504002813aa90f15d41f585a4a90b15742a385b70d4a168a9d3c733274d520e1f985f30e5e174c27486bb0c2221dc3f28819098e5206108842ea8ff04440878faaa867162c30a52d7804e4b5a8b4c55722d1455e0159156a7230c149c852cf8c3a4b3a440c24b110148962fb92249aaf00a46ab44718d9611c29f2c6c727c911be34c846ea74b1a7c9d253738b024dca939c3d924e54e661cd9398a10b0e7484252698a2a49a23cdc2570f351efe1c587bea07750cc81d530ba6164f22a3ec159090d316e21c8c5a8ae318742b8419184760642a3dc49b08e951e626681d0a8ef0d5c9ba5475833e08baa39c37114b151c61dc8d1a89b7088c26d546f814a13540e8546d8ff6220a8c9c55b005e464c33641998c4a0662a26d44d15592a660dd81b91531343e3998d0f277115ee2bd827aa3a31ccc8e88616a7a34f444c452d38e664b4c29354618ac216926bccd8f050a35e26d9d3871c4e0a146d9538785120a0c7a94fd18ac24fca0ccd46103324e1a79bcdd91e6e0a1c7e8460b8af210e430551ab847646aaa35c5650bc95056a0b9414a8d34a8c8d4546780e2065aa32c2370476256a9c3c689270d36166c283d11b1d41161ef83d32089518e2c589f0a8c315948d4545f849a453aa2ec0452219516e014924ca8b300a486b4c31850e30c2a2bc63d0c7e373aa2ac00b22d5514e31e866aa3cb08dc8f245718ae251462ae85a48cef1c9438f86fb033219dc8b8544f9e723fa41438ddca89b2b2c2588988a89715442ac902aa89300bc86b54478e4a1c7c37f530b8e664c2aa22c733288948ce399823b246551162eb9232a8870a4c90c5441894e44caa1fd3b9287b473c30a4ea187a63a82a1dc73324653bae0c38eeaa87319f435754378cfa1ac2a1ac99f09622c3aa19c39d07dd04ae0958482a8634a24285542f89de149a8f4c5bd086a1022810c4fd0df13a4e11e91e890f73a4c810887b084a108481251e9816e13c48f4542d82b60802a15c4f7182150a628186fca84f13ec904540b85ba502c1b353a9808a4ea2040c031010150963988cdca07f0f4c81f542389065086243846d0a152cfe2568b3ea83f0dbc51941178c7e045a877c4f321dd50767f68e7b08463f6a18ac1630629506e2bc83caa833105c7825417a82e0f6c1f08de4a82f3fdc1ee8df0a82b40247fa83df1bd9504e68d9132a54f15e41e152a38a7e504a899d2a3254d0e861d091328cb7194432d503ba07615e41f752cf8aba4b3aa09c5410c152e560dd81b9172950462de840c812f026404b822ea81f004c00a80e8a4df16fc15042d385a649baa06c0a3045d502e111832e8cb7196c241540987be362aa03c015054150162df829e811300e4044540389e22232238c4ff08e1500613392b2a7ff1c7c39492fa902f0e9c40b8528a7fb15c42d24817902e48929fdc0d315b5079e2a4854b0c15078e0f381e30836492299cd339070505de197832d02ee09f20c9c731026a13cc0c950a5844642929fcc3b90941057e01b815ea7ef16d42f153f5838a0b741b353878e4a1c7c8d486fa832708cc2928849108e1e1c3c6938703254fce2b885a2a59f15c42d051a98b6a179260bc605182d06468d48190a00f401c9678ff888e311c464b50cd9fd643347ec53f182b222fa9f7c4a5094205e41e343a187420e74250465b8742196c2a646c183e203220dfc6c1037e1312899c5eb094d11be23791329dff3c6477f8e3aa7db11bc85753d38e624f4a9f5c0e9045d4f4e2778520a3cb4f4c29150e9a1d2479487b4c9582c63252218c23b02c646aa0b4c0db02d210c2877d0ef25894ebe05e93ae88630e9c3478430a7d3058c25893e78e6248ba9f2c50124114f8e05b8a12a7c3007c00e80e8a35746ac29153df82f60cca322c13506f64a142798849108e1e1c3c68191041e19129eed0f923d94f6e0b48492a7b31c7c39486aca7af0d1c35753d5847608e448253d3a1f219029e8c4ad157948de10d84da886348dc2185359a6b22f929e7c163245d1d763ae874ca3db08dc1b891eca7931ccc29453b98e66148280bc7d30631381e80b8e06a75f04d40f54fd787be36da73bcfd71cfa39d420a8e768db31b6438c53ad9c4e384420e8d8ea75315bc1db53a582f60cc29cac4b12569410e713903507a6410a9c5d0551d76105c81a503da0be3acc211902a913306ec44c92828d0f) (ReplayFast.packedGroup 6 0x118c5d152f18c720e7c26484011f56153431e85671f69436e20584c91f5612a42308b9a961310742118fa9085a050408e8b08a143108c15982bd1613356c7ad410b88463ec40858f330aee1f6e31a94608f3310742118fa90036029c13e8f5b0566356a2e5c5c1099e103a2ccc4330b31042e211841d1f52042c21b932101f6114a085c4230b963b7c2128faf083a3ea49788fa70ade01149af842d02163d6c2e280a71eea34ac25e947f1f563eb4245934b076d043605385c50541042e2118fb10c6a108c20e8fa926be10d41328291058e10b49788fa7008a15bc08587b10ff60432085c423084a3ebc7d885cb1dbe00ac9788fa726be10b4046841d1f5210d41328291058e1e6415493571ab60ad40854799808a15bc1cb82530e9a1fd4086c3b32a1e04346e5410b886a32e4084947f0992042c082808708b216a429590a1296e11d2085d47f021210b4022856f1972372c08584590a3e14ac7d694b7030e0f5c23a83b309121d96a6387f88217372c21680450ade00ac075810b017e1d9484f83b3021b0f5c7d6410b8216043465a8cb703ae076c3cc87db1f5a436c1eb8b08a6bf108c9788fa7008a15bc1cb82530b963b7c0158cb5083a3ea408e8f5b055202342d88fad2642114c07581051b96061c1eb80730eb61d7c84a909f01261d243b38d5b0766042c05f82b5056e075c9345321884618d47d852f188463ec465c84251f5e10747d4843326d2006c02a840b09a208bc29692f0a60f028421b840a8b97108c2e58fb0938b133ca4946638c6a16a22e5c423197210947d7841d1f52172c6e58033138a1f5c2a08662938b108c20e8fa9197210947d785470cc72ffc082863508b214b48ea45cb884610947d78479083a3ea42b085cb1f4e10cc2ba83c327de1a5499045cb884a108c7d784790ac23eac7d683a509160f5c01d8fad04c644240ac8f95031a2714a8389cc8273122c2b583970c7a04e4007800b076a1fe484f87f510ae217c42985cb0cc514ee0098015260e0f1a09cc63d0ad6155c2458469103e2074430887d26bd02b60c38111073600ac02183d70916549c29d8537076a1ff43c08763002204e40568072aa4f061c088802b0086122c2349527104d54ae21983c6aa5318d422c55278f021d8c09c80b700e542062af8fb486931a5c1a441e983720dd40f4489989da226241dc74121010b6611b84e7222e20ec262426d8f8a094c31f810f0f3a1d2413682d8a6634cc442155258a92150c2d3524f8a36493aa91c65505d14c8e3979322aa43150c2f04863890e34ac24148318aa620cc418886310fe164429b94e4aa3f27d427a897081f30b0c13e40f381e6082407c51cd84460d9a60ac0d5239a3052263c5271076131a88fc6c9223d547605e85d9056146d613d82790a8e46d2a8dc37923ad5466a1e91b29ee740541548f72a9ef1d04a7b5517838e4f9428081fd29b607faa06c29d013e5032a8ac34d0cfa1acaa89c347245b1a5c35a5147867a01ac11c8135245a451aa86c4b10a514a8639991d3256935ae2ac85550ab641926b4c55d1a7617826a4d2a1165217645f54d3b8a8e15042d14d378a8e15042d04d23a15e41ca685cd1b26e64e92662c697065d202e74481f884e3202c1384ca588664c2263dc56d0b1d05a62fb8168989b00ec8444c1b9a16306c4608c7b1a16306c032802f118222b42aa839507461fa462680d71ad635246628d37276e4e0c65282611ad1313668585190a3a3134045840b1a6e331620b84152a1931366858c1b00ca00bc662839504a61d2469d80451a45306e68595131a6e306c6269383084635a2a89cd0b21c6105c626545d84a65172a88c5170a3a03fc22a44578a2e147407f83ed08ad543e08282ce88af18d422b550d989a0c346b4550b8aba18a42f14cc58222043c6624d498c7e18f4662ccc5275635228dcc4f3046e46e2a84c0d30431541e34a84a0aa0b0d341c946718cfe19c42a655038c0e1cb2a66c03129995406050840ca9ff05c411f81aaa9fb0c1c1b354fb947a272409a8b54a9f3158c2f054f7868e2542a7ac6cb0a9a100426e464f8c9a193c64b54f3839e1b4c1b3508186a24202a75c39f0ac653aa90fc1cf243d1b3e23c8d2e8d971b2c367854ca9a7156ca6954f18ba63442a77c5730d321532a76c2bd26e553ae2dc854ca5234a4463546218c421cb2a74c5150a2202542d983fea9cf145428885130a1e2f2c1dc8bbc9727144c2878b9316320dcc5eb54e585f24db2a71c73d2949538639f94a4a9bf027486154dd9a9e11e463e54db813a00dc06254d9813a0312a6bc4791a8953566ad82b3059d46fe8df83a2a9a70e8c8df94cea9a318f423254cf8c7a14442898464a99b027401054cb8a26143c0c384b5298a207441754c990661fe2976c5150a264bb2a63c8330969531628885130222119aa61c21d094506f602183b0812742540498297037a1d2298ac02500e92d2e2b69314892b4f245a58494a9831b842ab85da8283036c0a054bd806a012c041535d8d2e1cb27bac0a726b9166602b94bc8b2716642c9854c8f1f3dd47bd83d91b7103c611c8135016e07ac3c787910f0e1dc40c7821301e14f8e05c93e292f323e40368978a97f26ac035892aa97b16041e354bb80e201bc46852678d3a129a54bc1b906b6499c961496593fa01ac4b249bd952e01ac4de54b99e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x14b423080591e66015c7d3804b1b96042c22a84350036172c04283ef03161d341db86e11f351d36230842300b23ccc0258057010a0fbc08384251f5e14b47d38dcb02161154216801d007a08741e6841d1f52425484f90a107624524244848b071a0cbc7d586530b1f132423a43b7884610747d484251f5e118400d85cb00b23ccc02b8fa70096372c08581070a5a115421a818b0aae19740098cb910fa15848b982630d4a0bac18786650c7a11e47d5418b99723ed484090a722e501662118107084a3ebc2968085079a10747d480591f4e0fa41f384331b963eb47d88455004a154430683b680b30994230801b084610947d7821f043a02141e6841d1f520e942b7805907da3eb47d885510b1e427c42f936f031504e622a840b0c1a132409c8faa8b1f3f8c858848b085a4cd47d54461884602142308dcb07d23e9c2c78f33008a0fb47d8856b0aa2041c1e6874d085a0ecc84f885f26de3e540d3803500fd1d36211858f1e6602142308dcb07da3ec41f48fa71f5a041c2128faf0a5a0f3465c841d1f52115430686250c6e04e47d584c9296e102c23c8015003e3b7c03f847708ea05fc0d38fb509123e541428831097104e62b58551091604e47f1458f8e9a108c2308dcb010a0fa47d383ed1f6215ac2a883971f5a041c2128faf0a5a0f3420e8fa905660af48508f5b0f621eb444e877f0ff6218431c858f085a32122c7c56b0766424c1d7800b0912122c7d584c908f211d476f801708ee01fc7da817f034e04f417c8f9488c3108c08384251f5e14b404283cd083a3ea42308455085a10cc7d380430b1e005400b87611e661d3485087b10ff60ec42448fad09163eac26493bb1a551d363a682788ec3108c20e8fa9020e10947d7852d08aa10cc7d38043085a009404283cd21621ff43b187608b1f108c20e8fa9020e10947d7852d08c211542198fa7008610b40128085079a163c85887fd0ec60f343b0cfad0316166614192f28b1f108c20e8fa9020e10947d7852d08c211542198fa7008610b404283cd1e66163c13c827f214215a43d887fb0765163e2118107084a3ebc296846108aa3ccc10e858f0b321d3610e827d0afe0e341974599884610747d484331f4e010c1cb8435085a009404283cd073e32e415e90a11eb61ec412a808d0ff61d549ad83b102123ec401084031f5a122c7d584750a8652dc32991730d560cba2c7c38d21751186012805b010a0f342118cb9084a3ebc20e8fa90c1a18d431284410c6e3ec42a8810b1f4e3eb41db8f3301c6469c34f90af0e5a1324a4943b78ada0104143858f10ca1d8403b818d03170e347ca410b8c6a021402d83a507dd021621184251f5e10747d4810b0aa20edc7d6818b0a5a11847d383d5020e114422c842d0c1a02146e5935b0273427c42f858c810b108c2128faf0316041c0858fad083a3ea409c84611f4e0f540538f5b0552021411f8463a7c62452230c52d0866041c228418b884610747d481390142029400d8cb9084a3ebc117818b1f4e10cc62d8461078e127c2a38409099e1cb42958637089d062e21185991e66118c6e5841d1f5204e405280a1197208bc0b08fad014e3d6c0858cb5072e0a1c02080250b620aa412a855111264d3c0c5885f212a427c0498d5b26b60ad415b92688b33108c08584631b9610747d48139014a028465c822f002a16641448f9522fa09ba2ccc42308c6372c20e8fa91f5a042c1f083b70aa2166484787ac8b33108c085841d1f5204e40538f5b1f5a118c6e585991f4e010c1cb826507c2009405280a1197208bc1db85b104aa007c00d808b0aa22c24850879926b62a8c13c85490ffa1fd4201817b08ea0044990885288c7108c20e8fa90272029465c8015020a4752230c433191d02160428138876f15b42b58f330b323e9a09cc423076e372c0858fad07c211847998287083a3ea42128faf02723d6c1548a68876f108c2128faf083a3ea408283b7081613dc22843b78846041420e8fa9084a3ebc08584611e6604e47ad808d0ada094c21684331f4e01141db884f0f4a10742118fa9084a3ebc26882231f5611847998fa7008a0e5c08581391eb616c4046856d04a615443fa88531f5a128c1ea848b174624f423180b30e990ede1cb84c91a56152c23c8edf00560edc41787a50ffa0044084847509123eb41ea84b902fe021a1dbc397213e1d241db810920d3122423a484f88461184799841d1f5210cc7d38045086e10b408284251f5e042c09c8f5b011a094c04383971972068476f802b28fe1d343fa87a5909e0f547d641398aa2171408e92ef1a5610b47d3810d1f560acc3d28dcb1f5a0f5409c8c091f691e969ad87a527951186211841d1f5216647d38265084a3ebc2e5810b1972436c2a3915317fe10342958637085a10dc22c80eb020e041411790691b960f64021935b08c21ff43d8876321424c5413c828906423e5286dc10b084610747d485991f4e099486d87b108c2372c08294bc88c31fec2b583970aa210942118faf083a3ea4012804326b64b542168141023a102c7ad84c904aa023444e8fab08c21d5286dc265083a108c7d490a104fa09ec908803d003a372c58490db021a3d6a86dc423083a3ea42cc8fa702164d6c3fa802507b215ac1cb8551084a3ebc12a808d0b621d34429863921b64bc49908d1b08e94c867d584a908c2) (ReplayFast.packedGroup 6 0x4fb42a641a98c7e0b6a0c5c3570f9a0a5a09cc6f729f1046634a84a4822b06ec16c41078bae13c48e840d981aa0362076c671294902fe2c587330962476a056c16f02a1029e8cf813a810b021405388f500e22332053c06f00da25d2042ca69122a01ac4c940758d3e4f7a02cc2490351011618583072175003e04283cd084610747d480a71f62003c6e583e91f5a3e9c2b580451f56122c03a8059076a0ebc005842d081212f4056882708cd02b604283cd0846003c6e583e91f4e029c7d8856b1f5a01147d5848b00b20ebc07687b31611016621180ed1e6602b402c8cb9083a3ea405f80a1045e00540078dcb22321ff43d98105214201fc0b7827881db02b402c8423197210747d480bf014208bc00a8085001e372c1f48fa71f5a01147d5848b079a041a05fc075015a108c042800f1b960fa47d38fad008a3eac24580a71f6215ac02c83cd197210747d4840d085a10dc1d7822f213e217c0768f33006a02fa076c085079a108c0078dcb07d23e9c0538fb10ad63eb40228fab091610747d48075081a10b41d787fd0f66110c220811880eb108c04283cd001e372c7d680a71f620fa47d380451f56122c2b5841d1f52151c2e28f5b00ea12f40768f3324220acc6ad87b10ff620941da800b08cd03b620e84231f5201d42038401010a0f340078dcb1f5a029c7d883e91f4e10947d7810509ee04e203ac41d08463ea42a38059001e372c65c80ad223202141f48fa71f5a01147d5848b079a4c1c1178075081600540768f33020f3f8c84d80be81db45540b79396817f108c02c800f1b9632e40569119014e3ec404283e91f4e15ac2a883cd26de3e54082819f00fd01d6211841d1f5217147ad800f1b9602141f48fa71f5a01147d5848b014e3ec42b583cd00e902b62118085079a003c6e58fad014e3ec41f48fa7008a3eac245856b084a3ebc20e8fa909a202947ba840b1eb601d621684410886075c1d740458846029c7d88085001e372c1f48fa70ad60e5c7d6855100b20f3465a8cb9084a3ebc20e8fa909923dd49838f5b024a0954154808d00ea06d411180a517fe102c2a5842d08f211d476f84891a3600ac1d791650ffa1fe484f8f330f661da4419885f008a356c25984b90b1a004415a8733025e060405f4075884610747d484251f5e32e402c84c9260e049423b8fb51eea3d6c0538fb1010a003c6e583e91f4e15ac1cb822f223201d42078409002a110c03f81710342067c23a8edf1f2a18e4130887d29c901d62118059001e372c65c841d1f5210947d784c9260e08bc09291e91eea02141f485470a96170423a8d1b093a455439682c7020a18dc167400f814e01640428423197210947d7841d1f52016c0078fab09924c1c09283ef0866102c20480a50a9651ec117400f814e016c04283ef0846003c7da839b08b600940538fb1010a0f342128faf083a3ea497784331f5a3d6c03a8255011a3ccc1438041015a1d24a3f847d1dbd02b63ad8077030e445476f400f8736116c21180a71f62154404283cd083a3ea431e800f1f4e4bbc2198f5b00ea3ccc2b6828704c2425a03acd2301c5003e31e8423014e3ec400780430ad60e6c0128551083a108c7d484bd1eea3d6c12a808d0b62214c3cb87f50eaa117c96a400f8846029c7d880430ad618f41cd80250aa202141e68cb5196e10747d480ad0922003c9ad842d023a3d6c12a808d0b62098444e87970eb6050415a92490eaa0a1c40d811501da01d2007c63d073615443fc87fb10ae208c235800f0f2e173c83640ada5fe4b52053c085079a108c2128faf083a3ea41f683e71b963eb47d38043020e1714053811d1eea34ac21684bd1f56122c1d887f910465344211808507da372c7d683e71f4e10747d484251f5e041c2e280a71a563eac0568edf222a3ed2083c423010a0f9c7d3839707da372c02180251f5a01641e68cb9084a3ebc20e8fa91eb6095415485b1020e02dc0c58f330ade0adc26491e9260e049423b8fb50aae0e7c7ca85990eb6427c3ce8fe30c7241a21cfccb9071e52dc7cd847908ea1b8476f848905f60ed43f08384856f108c04283e71f4e3d6c0c58f330ade041c075863507da372c0218fad079a3eac24583b503af1ff43d994d48317108c31a808d04aa02141f38fa7072e0fb46e58043004a3eb402c8cb9084a3ebc20e8fa903ae1ec43fd88250eaa042415b82c5073e12f426484cf1f56062c24594d0873f15dc31a83e71f4e0fb46e580431f5a0f341cf91a702a2006c205840f085a152c69d83b1293a122c23a8faa873f32e431a82b7058a15dc1f382751a3615842d1839f002a42221cfc39f0b96103c01090a70a9600ec67842b78aee452413e801b00a6013c2e5822f09a22ffc8f48d3b26ba1aac66241d7820e03ac31a8119a1420b3a083c5b1011a0aa412a8423010a0f9c7d3839707da372c02180251f5a0f3465a84251f5e10747d483b70eb61d7c84a909f01261d243b38d5b26ae042405f82b306aa074c08c8f33161215dc8a481070762346c0bb848b0d36163c7d54119a1623f8c15a82b72492123c2459269102a075c08c410780b2108c65c84251f5e10747d485770e9e1e64083827c876f108c04283e71f4e0fb46e58043004a3eb41e68073031a061c7ca8edf021715848844107809e08bc26881d080b3108c7d68423083a3ea408384251f5e)) (q (ReplayFast.packedGroup 6 0x3004013909d1182035c143804119de488c1f080770ec61fc443a8ce4a4d7004c9354c61a9f23334630810b00c95436175909caa0b004c13e54f9866a53d6390822107252d2e5a58874a31f151413f513f85ca005c89f4c6585e6463a5fccc65005e00a45fc4c6598ca009c60254ef820a4b62a72c5770b4953460858c86897f12fc28d851d1a0e33ec1f0937d18092eb65d68baaa93700bc053538385e6526a911cc01030e33ba69fc58b140d344e67b92cd1965315606a85f32445310611582210d5206b2041c01b010530e62a585430bc90c361868c5518810c3620984190836344c1868c3898ab4e0c62a4c41a9a233fc69f8421061a3102a71c04100862fea226c51b0a3a0f0c1e5844d2657004c99554d58c7a18fc68193ab1971534620f841919fd315628c851d2202315468984251871315620f842118a9134e009853f078d133e26784d2a817138c88b53db8e521c7c30286010ce61ac2918c73124611bb6397837d0baa1bb2316c68f27b50cbe1a087e128160cbc38d934a8c4318b431054cd869a517aa3ac0150036028c03f81a728e91a0601891428ce71a04339854ca98f1d14a5b54b1a6e6346aa57c9d9095a2eea34cc63f0aae1b842d880e58cd621f484a87c50315038607080e5028d05d634c81750945487e0e786d326f60d9c0868203243d2dc627784e916e148e615c871124714a3605a928ca95317d43ad54a18d2a1ac20f4c23509ea07a2a4fc78d2961526683c81aa80a3015402854958b3a165c2a653f589da5252900c733240143c605b90f0a75f13bc88b4ca78e76329a8a6d14d03f505ce9fa82dd02e64eba8c0d2f9081e170437f4d6584861cec0e38d650a024602a45c4c529134e6498b47e7a5e21f9a852c46d251213f48525481837608dc26351b7847a46da34cc4a11a361a64172547f8002002c09e510989d217cc884547b8e5e174c9414107846e041a8cbc7290e3e1aba131c2ff232e098a99dc4f70a5e0874944475b89de1d6a2bcc0272675050e2bc9498803300640a1446180321182076c01901d919c600c8670a8c30064a66545d803253d2365c0190d95515e00c94ee901700644054e8980323a22a22c019291550e600c94a8a86f0064a5752278032489a2cac0190b29164e00c85928cef006433b4c178032305a0a3c019028d453600c914ca30b00648c25171803245c2888c019222106ce00c81b2819700640654173803205ca83cc01920f117ae00c85ea80430064010454d80321532a00c4e90be6174c39786bb2212225c37353ed86de49f29f5c4fb18214dde32b84cb08e93d1620e84231e89167e2cf869526ed43be11b90ee8cb7150c32d49b58e5e26d23fcc3730ff13eae2748faaa7c708eca8640bf847602fa810c6c720410b560b382d480b30d1402c53df8e8254129e8c691293d037e00c80dea1df1cc4877465b8a92196a322c2370c8917de25585f683270dec0c953af8e460cca9d1c00f1cc94dbe1f99488a48b1ccc922518b84ce43148c5828ea6d305c4a4e535f8cf61aca8e2c7330be64714547535389c250b20cac13500d606529a7c74721a94d2e10e83928dd31cbc2ea86e8a66b1d141c95321847201ac0c7531b8d8e1f9a3fcc72f0ff14c5630182c6a5ff0d044a847e18e461c743f08366a5f71424979c701236250b2003c63f000e19a2978c0190cf61c8ca508beea5d307dc04e921aa5a700bc08893a307454afe28582ba8c8f515c6eb86471c3115be2b7945c8ddb13cc37652a18aba1782945d28b1bca0f647fb528b87a60f446f852698ab60e8a922c23d248948be39992be8e7b1cf497d4935a50e01b449a51dd8e6a4772907c741240f09341c952038e6a50e28edc74112a1473639286fc9f030f7c7c045258e62149282cc7230df93ab682c8ead204e107474e475d8eba01da8cfce93016e0bd4446517d86ee4eba8b2c23d2541205e19e88be8bef17dc40b51498e8a2542884c8190fca0fcca409202a1b70d8c1b2821b217b1c6c1c950b1838a1d7a850c3372801426e11f81f9212f088c0d6509381ba10f2840c5090bd141a61d39224a09b17cc969501f87e6481a7fec0d523dd3eae1f990bc9f531a5c3584f95844e1cb23e3c35705b61f1c8964ea5838a0d8a707cffd07a24022695c011101a0ffa662d04d198a407c20e8e94998b10546624d23882e3aca678ce0f082e362a662c4231d4932d616e832d06561c8c8e64c8f9c9e0aac79f4c858ab64c6a584c7230e361ac2551c735286d245688a8200913b1c8c37d48938bea5112440c4e321d1219611e80f4902743dc1f98813101e10a2427c23d10634a2c29348258ee2212c293481b8be6474240ac23d23a11ff61248345229d1fee0b284ad245d1fe62ea92c48fc3086c1c947cd8486453a3d8c5f3287507a605b81e88f5b05c425147a590ee1dcc07947998e7222023b4c223043a07f23b3c21f058d1c0e07387028ec3167ca71475f848607f23adc5d323a11d3e2b185e48e9b1bd4378872c8d371a04359466f8a1621ea2e7c4f3046e483a2ccc57d0d2a4ba22c7c4cb0da9134e26984848b1b16d42db872c8923025c9f5448f8de61bd4243446b8d2e4af2230c66f0cf21532203c7412a25050e11f814303590ede9e88aca873f1a5434f8352873b1cec9a942d98afa1a541e542b78992142a15ac50b0992120a0ebc39d077a) (ReplayFast.packedGroup 6 0x18fc180883488af01dc28b851b27e244ca1fcc0a707da04b49e183f90c6a4a5a1fcc683188220d21d6c457014d019646083ab00fa122c13183cf014e0c3460d806509861fc43f687eb0f02215c43083ad07f2147423b80d718fe441c66c451d84c601940178c871182155403b85351aa64eac665810f0a3914d6131855500ee512431c848304c600bc03b851b0a324eac23a81090a3b04fc0ed8d1287f30c3460d8c4508ee4eac62c930118590eb6131806511820eac26187eb10c20f3c1318555115a029c63695108757098c05383ab11820f6c2aa83f90a3a30f4a8880650c1a00bc1d187eb10c20eb228ec535014d0fe61d580a70a6a23045fd826307b6155401683a30fd621848838cd30fda215c65080a700ee1c843958c7f0d5a34b498088bf05fe32ea1d5c51d014e0fb428b939e80fb098c05385170a360f3c03e8ba507da230413183cf0756035c7f1909f0fd2130c03243ab8e42145c28d872b0d5a2f5203ec3f9075601f4461887f1182098c053807700ca130c39e87ed0312215c45f8cd718fe0bfc6a193bf197d21fe28e851910fe102c00d8015272e029a461c51b0a2e01f443f8b69226521fe053887f07da098c1e7887f044208ac46181ad00ee146c1a58b529187098c1e780770a362da40ac8b5290ff05fc46080650e7b098c2aa88ad079e01dc261916b11861fa203ec263079e0fe405380770a361cac43f873d16a601f44978bf916d60d44a51487f84c60f3c05380770e42146c395887f0d621ad41f6868316a521fe1fc83ab00ee146c43f834715122d1c4638b3105960b245b58bf9125d231e133814087f301dc390851b0e5614745ae88c70d060fe2463c51b0a3a2eea1d5c263079e0eaa43fc0a70e421cac34194ef0d591cf61158221258d0eae13180770456146c1108519082a0fcc5d18b67179e0eac96389da8757146c28c8517179601dc5b3830d0e421cac11d86830d5a1cf42c2904d1799098e1318d0685c7337c053426392ce029c03b87210a361cac28e83ab079a4df467d826305c612ac25888bf135e19a61a886b084c70eac05383cd12ce19a4131834f2395098e1d5826311820f34331466984561c8428b851b04421cac3588b4d22650eae4b387210a2e146c39583ab0cd244cc358834d106b01dc5a7466992ce01dc115872104421cac33486b127e206b2334c967014e01dc390872b069622fc8ac86ac875721fc4b380770e42145c395851d07562d7c5e283f9869a1ac21d5c87f12ce345ca6a80a700ee1c8428b872b0a3214741f683e911821ab467d8553118e0eac5ee85ad07f2102467f43ab872e19a443e88830f3a20d41d584b290ff259c05387210e5621fc1f686ac90ff029c1f689671a2e535403b851b0a3a23042a9866910fe21841d68bfd295e029c28b851b17f2041497e4bf9814e016c1868bf897fb259c68b855329aa01dc334887f10c20eb430680a70a2e147403e845497f303548db496797f2259c1868c1b0456088423e81ac97f331fc0534967814e31fc6838cd10a2e146c4b3913316d2230406b8285076d2da61f680a692cf1a0c1868c1b08ee340c05380770e42145c28d872b0a3a22fc35a930919f6122c4d78b6909620fb44b34bf58a86168a372c51b0a321b92180c30d183611e41808cc0969f26ac4b3c0770a2e146c5a984ad16a912fe2ad8c64814f029ca7a444d85fe44a2053c4bf00ca53441158221044e146428e81ab089a4e048d88bf503f2029c6728d07180a33fc0ed818712cd029e22691b1097e2fd428e8519270253445fc8065118201dc2aa8b4f04c6105c6758c0d03b6061c0534b4f897e11348d88bf50a3a14649c084171a651c9e64586ac889b322c226822129a2089c0fc830d18361c9c39085170a322d3a226c4bf0e421cac01c8c830d5a00e464187270e421bec1868c1b0a2e146428585190a3a4404115822129a206ac28b851b17fa11348994bfd9a0e357c20a8d32889b12fc1868c1b0a3a0fbc87081030a7e113499744bfa1c612fc84e830b29a20c3460d87270e42145c11082270a3207e42868b4f8df6142a286c5610c5234ec2f244bf869a42721d3c18722d50b8e03b85170a3614745af83a716d1098e1e683db097d0986017931880ef01dc1868c1b169e098423b93ab199509865a78c5f00ee09846658c7f17fa543446080d719720a1c456855507be42e443a426185d6427439382270a1a0da45a7826100ca00ac13188c11802354c6558c1f1a2e0e6c0888255011a538c8f1887484c70bac856426185d642b439382270a1a0da45a788c1115a317c1758c011aa631646558c1f1a2e0e6c01c92db10ea098c6ba87e91936421c130828704e618e418882e298030bac2b38c608a1b2d3c1758b6318020a442868c59082e345a5a7d50d00ca0bec5a78c3518030bac8944b4f8a32146c62f94d118ba4e34a86806505f633b4088863d073623042a988ad05d600ac6568c9d04aa023465987970eaa538c6008b4f19ca108c67a4cb38a3214742d885b319ea4e046754cadaa1a019417d8ce52a1a019417d93b7082e33aa62ec07719660bec62e4c5fa9f20bac6568ce1199a0bec62f916100c91eae3d583a299df007c1514cada9f201dc656865105d61cac115950d01ae0994198913e98c34b249da407785d601dc177909d00c901dea7c82eb18c20bcc6668cf718fe))) (q (q (ReplayFast.packedGroup 6 0x44fe052840aa2732b8c3989152963344e489f8b191335454e56e8ad7131a2b6403893cea29b4f4433d948d0e461a4c8c28d848d931b246c251438d8e08aa58cd13f095e2c6263ac4ef13411b963728c74a27f44e425584b1132d44e64c98b0b095a2c1a7ffd43516491b96a1c869324051b5656e8a7115f22c547ff8b1e899f08ac37284cf0da94446a5880748ce317ec3384fcf9fee3cf66f282871e79280627184f114010d96277911083930da40e48bcd06c93d967e78e79054a3d92895c5090401449655f898b095a2b32616c3ad1859446656084eb1405444627a8a028b071a742c151079fee404c7d092531ded43666fa8de51b3a494c6e450c18cf649da854c56d26ca42a285cc0130036430412f50a78a7e151ca03825ea10b018c09284829e530a1c794508385523dba600c2871801413612e825b0a7e541272bce57054e39ca36ac5c10da9410e2e1829e9cb30a9c72c456f872e15ba7ffc3f3118d3fce7848e859fc63a12552caa912fa12b455244bf897e405229dd3450a76097a7b3cebb1b220a1c7294e4385560a9c7b38d7b050e390a7f1c41d1fe512fe7fc8ef9097e3e8a7c0cff91be60f7c8084f6785560a9c72e4f618a7e4c42784cf411be60a1c8084efb9df60aac1528f669df73f4c1548f609dd733cc3c782a919393a860d7803b02b2096a748c40925ba102a71cc8631ced382e7b28feb055239e26ddccf3193a0aac6114dad893a120a6d0d3770905361639b86fa9aeb1a540be45998b3210f266dc229043e06b2669ccdb19a53586484806d1559357e09a88be9aa7171c2a640a381460a8a6a3c55d0bc91ade35b86e509051b36394871f0d6108b6115822d0d99350e2c685e29a67049423a46718bf219c49ff4d2d80a20f2a68fc6b72255345e3a089669a2701441e44d0780a609e2681c24103f533ce6798d8507be3a8267fce1f205a0f7c82f43438d2e0d0c9014cfb8e6a19523d0c25b04ba004c3d0415fa63e057a67bc4f3273933d6186827e99e73a4474c83d91b0533b6191822a82eb080c0ba46cd8d9a1532675d24f0d3a15322c1c3bd0b05339601c92b699c311848cb4cdf98ca36ac0c48e1e99b738cc6bb81891b1533667908f0507be36aa66bc5d719a23332669ce331afd3346a0c8f10999b38dc71f84151c71332e2ec929c9987050c1e346078c0e3c0c6d483d31e11181e30383df07a23682303cd9f07b23bea301c6070c06330633893d8997f03140be809699771704115419183224f8a65cc54117e132ce2dd854c985730ac2a090e0983f3a2c60f8e80995b032c6224c5f831a317a24fc055093d32ae11f81f8994332847fb83d51fe132861e783db1ffd2946528813e993b410c9a48e0307a2382a3c7c78f193a3e046dd4c9d87a20f4c6e04c9b817a02e44764c23a516308c7f84c879d66502474a4c499b5a3cf47988ec518923d0a640c58d0e9a17a263acc450e46480a638c6a10b1931b613185e298cb06340c28f1898c337b462fc1851de931766ec8eeb1f9d316628d83290b1a1532360c0990d8131260148a88988b19f4620c7350df530f6112821f03f91abe391871b0d5d30d60fa81f1044d30b60be822698473ffc1ef8de6983f0f7c6c04263a86e098a60dc6f30d6d30360d3819f012d30160d3819f044d3006020856d26392ff604b80c497f7007423a4bf9824605f25ead4c90965068641984b28143029405081a0979f12ac256897c979b146c1724349a4260d242b985a6977705641874b7d8d9613725bcc6c703a12dae3a086b0893f127c5be415582de089a0a2c14502aa037a197c2dd065d2da6313855d290d2d9e39c84f90a5d2d7e0b881ac96bb037c1634b53857a04325a7c43301c5014e029804f044d2d362a99082968f156c8d14b3185e64872544c843224a49a24d7c6c90df9259e34b93d691871af41ba91b89183090c8cc48ad915a2c342e98b10915b175c2ec8bb290ff0fa4253406580ca531a028c06500a121ce03291428d030194340414380ca050a430c06528e920d6032914c8c430194310449180ca12422c6c0650b191d36032874c8033019400c473d80ca5032396c0652a451cae03295028e43019491d409780ca025a372c065296d1ade03294b28d4b01948ea466980ca521232ac06526b9068603281a08c670194679453580ca18ca28ec0650d6d146e03286548a330194842451780ca4a52092c0650249115e032925a87f3019492143ad80ca44621d5c06510e50c36032915285c70194352426380ca4442117c065214d08b603290d880c70194031422b80ca1cb2113c065045d088603294b7264d035e284868925e5029e0328051078d01de2aa83a280cb01941e682e280cb019413180a7045a08ac110822705c60fa41f68d1f118222b403b8d47061a130c3f5886100fa035c63f937119b50c36053830d183631d46508c49060303fc9cd407780ca098c03b830d183611dc23c93ab1ac231d49298cc280fb04b45bc4065814e0194a7780650e561c841868c1b04c60eac1e7807d09160c0423b83ad0cd2098c1868c1b08ee029c1f680770a2e146c28c9139252e54943138475021245ac2ac855b1ae90eb6131830d18360c0423b8479075a01dc6118c810dca00b49264301875a029c1f68263188a00b41fc8c7104c6029c03b830d18361c84395847d1aa6115c35890d7034a) (ReplayFast.packedGroup 6 0x205c1db88bf22860b2c685405fa7ae0aec02f93b704b644a45b1825d213a35349dd83ef002a15042b28b1d0772120c23680b080bf4f5c45f898327ae017c17e881713e10bf602f93d705764eec5ec825b22522d8c12e909d1a9a120c1f780150a82159423683b90163104473b405f93064f5c15d805f102e0cdc4f689bb04b6097484e8d4d002614fc1f787cf11c602c44fa873b05f91f3e16484431a160f2a058c37916c6293c8eb405fa7ae0aec9dd805f04b644a412e80150a8215943e780b10f9a25c474b83771ce51f3e12e856527ae4c744fa405f80be35343e74a4f89c2433a3e7d45f0e760aec84e83ef05fb09742b2854304b6005c5b18483204211d41dc8454826334ec6a3405f96c6017a058c4432691017e02f8d4d04b644a412e801519a623042a0856505463b34154910a80bf33744c193d705760f346a6825d0a9e44a4669825b004612b411d8733219e120c27085271092211c3e7878d00be293c52f846d06f217548938a5480bf0ddc09a80b10262366c77682fd00be0e541d1825723c533769eb8be90baa09746a685652215260e9eb8acf117e4f5c4c4898327ae2b2c66e87cd140e0ddc39d9207121213c48fa4cdd95a6179c90e4983a7764f5c15d83b7117e43e48a18acb28e2342c68d9261159e0e94164873327a225fc4c188cb0be608f406a8cdd09ca139c4c587cd12b54f46399823b156a2b1448485f301aa337427284e7279f2b4c3e68a06a1f34f5c45f8acb159e4f3c3e68989140e08ec278911721f245f29e7cacf0bce4f3a8a1d14313114f3e98e8ad2a787254406353b585262a6a937c2c124dd4c761bc85d51fa546e616494a914c13c9e4c7806b121d3c8ea1e91169bc717645bf4ddb818e35fa6d2d07302a2527215dc2bb27a20aec6d28a6314e2376c19c909d080d376e534897509624eea6d2c2bb1b4a263c5768ae723722d8c19d8b090d9a1d0432a8ae49b4b369415d93bb16c60ce46e3c7411f51369615d8b190d2a2d8c5b542bba7ae22fc9eb82bb289a2d8c6e38da51bb60b346b089889bb74f5c15d898927ae16a45b182bb289a371c6d293cf1ac2450c12d825d0592381c009853f1a160f226e3d3d7057651349dd42bba7ae22fc5b193d705764ed49dd42bb96c64f5c9e191330576371c40b8337263a26ec8578479059616a44f894170b160bdc17a8f229b8f42746ef42bba7ae27349eb93cf2266096c01d825d0aca44a466982bb28264e94a768efa85774f5c5b1825b0076120c8948cd3279e2e14101816305760b244a29163228e378c6ed8d9b1512371a15dc25b0026097429f827f0aca2d6415d8f268faf15d43eb53d796c6427435953d19ffe4edc9dd53cf955a205c4e644a3a15e41cc25084a30afe05429e1cb63219d4efe2ea861490df476c4ad46e986f21754374886f0c2905e6685827926e609ec0bc9266a777052412e4ddf9bbe0f841ee8fda9bbf377c1ed8ddaa76b4ed440b8da5139a01bc4714da59c420be46a68da4a76f29d440b899ea76b205c16685a9139a27c42c58e1d05060b248268f4ea43b48742ea8d4d19bd0ce619c833d066e264219cc975067229929d5c98f14c60cec572539f82460b9a9bfd20f23b6031a9bec5d724f1386e6c58e1b084a387a867d0cf04b54dde6c58ded054a36fa98ed133289a22fc6858817263934ce31a86b283e7142c6998484806700cc0f981ef10e5171e2ae859718d9075e1dc85c703ad4dc616386092835496e111925aa64f121c9938482a6cf16e45ff5365847652a29aec683090d4d5619d8afca34300bc8d05197a5361c8c64c4f55a32e3d52916c73f24594d262068e76999b3334668ccd1083a108c77e492f92622344256892ea68b049c94e532f8b7a1022093c483090e218c26493ba8247049c0918226a64f133423a531f8b7a103a98ec3371375450e40b833915291dd63ba92ae99771cec8a145bd8b7a32ea879d0f30e7633d637786328257195467a411f823e04aa79ac50528593916722800f1e694c5e7a28e4aa62350dc55153098e7e1ab2979c7350df94b76a798f748b6b16d46a352db8a8e15042d24a5794ae162c50152c98e461c6c35652c7817e2bea5fac54917e94a763818454a46717d491952979a7e296a94aca0515a22b248778a9ca517158c379858d0bc949c62a59520a057121c24184f708e9348e8258d232055331e2aa8cc70745496e10e81f8a49f139ca40469985e21a62921c5d726a92a260178a88a47713a4a3d509986fa5472334c4f50cd1196e2a5865a9a5708dc84c49af8e7626ba138c3991a55094e1298270a33f13c48cf409384aa024a911c7330c2d487640b8ace81b308f406c4a978d3e4dfa334c375152d16d62da8668a4270a1c9b350ed802a43b2430c483061e4b949bd938c813f027c43052038906121c27f84748107005404151d58e924c5a13ec547003609f28ddc50b099a120a2e3d13f0b8d46e625880711bb915be31f856ea36f376c2118de0a2e317ac2524d53a2e2354a51aca35149243a452a518589de46128d1d4451b09465e76482f31e6912062408d87082a3642240c423082e384a15dcb3b04ce2e12092c481024a0aea6d0cda1090d461639891bb27a5458639892708bbf177c39b91850196493a675cceb045545669f28b1ea1df0dd48775153a86e523237fc7370dfd3d8613d8f6104f1)) (q (ReplayFast.packedGroup 6 0x4afa4c3c98300be1a8c3448d688d47157c35186a70cfa350a4c1d0e3130619b484480150ac2261c2d492db0b4a2c24a1b82a10e821caa4c3c0b100be422400a90e3130619b49378013002e158418789871a76168c15185730aea0b741af835d045619b48c682a3090e23041ce8391044e05f494d850a949f3bbc7e981db027527fe73a8fcd05563f724c3c0b100be438c4c1866d0ac20c3c2cb865b22be39da4c1c05f0ac2260c4c2c5a925b64c449504983816215844c18fd10b4635a42b9874d090d260e2b08b090d9a165c63685bb11161d049078393059e240610f9314911745ec67d85e68b7f16fc2e1822e8ddb346c6d240b18076019c02f82eb189a44541828ddf0dda02c473f8d7f1cea516c73046ed93fe0aac37647a59cf635fc1438e46850345d415e832f21720a02336cefb1cae39f2058c15b267d01a602f8069016219b410387a518ba0a9c1558ecd19a600e487092e10a822fc41ce8d488f4b1a6c445466d80d246c44c140b180d2438c669890100d2438c6698561016101a600384b1066e017c1759115060a00ec844825f00ce1acc4ff86ed054e0aac52780690136352438093470f4a20da034cd7f1cfe39d40348e608a9f048c17441ed95461cd433e889c800f0cdc02f81ed130a19b400389ed031a062419d820717ca2e242ea832f17d22e5c3e694731b39001e88a83050076097c2a789ed05d6063419d8b89065e42ec5cb9133079a056c52c83711bea37940038dc88cdb07b433689ec9117317487082ab19a519b64c38985040e19b40f68837154a0fbc1dc84550206222c6694aa58bae4d624c3c66d1bbe261402f8987060a44541758be70dd9293e6da8f631ed23d5c034c069249927fe7e68fd51bb2516c7c949878076097c02f8305222a19b46ef898503da0bac380934708f21bb441b84a5043a453a376cde11fba1bb47f7498583da0cdc02f898513da019c01d8015236206340c4833b19a62e2419793b30c2526160f689ed2362019c01d898399a61594058d363016121be43785e692b706843f6466d83da19b484490e30076260c4ad89ec930727b44bfccd3040e06340c482ab1b39256e6698901840e222e1558c5c90df1a2402f48378bae2f623c8cd1b0946054423c916d094d19b609881ed80be07b445446139b2e0a946ce40b181623b32208c40720e5081e66f910a83db104433689ef13d617544308613139215842d2857503da081a309c86100be1a0c208866d13de27ac1e6859d097620dc41987810fda184c437805f0d0627bc2ea82eb04be438400a80170046049c66b8ead027649a405e8e9a8c2727ac2c2805f025a056c4b6837d0e5e175405e84f503d61e443c9885b112e479c30948618822179a3d2c47922e11bb6a2c863f1f2d104602f8aa30d2610442d2855d268d104602f8aa30e46311402f8aa30d2252542dd84108cdb0cdc02f866d0dda4b6c9508be70f4a37840388187175e3bbc0ad8a3d06fa3f4a376c68316122a8c34985a50aba3112336c05f0b3a1bb444593630821199e33685330ccd1046551869508d61a0c20888609117165c2ce8cac8ddb017c2f38be70dda1e962088cde8ddb179c5f387a4866f0cdc4c4888b066e2b3c1db944d00be25fc56986ed0baa179c4ad890119bd25fe1db944d0d12256c97d8a0692b7175c2788107017a48042f985f5108e2ad4541880f07721c0c1f884288ddb222c11d8337159e017c56985d50bce4ebc3ad8de1108e1c440c388591dde1bb4480c15b140d222e19b8aca8f4b37840c38eef08230574844433780be22a402f87a5111610445e7833700be1e94445841112fd222e4c38683095a2c243668abb0d2a1d0411544118b0a1e9402f84110dae2a8c34a85d70c2a21dc426888b12b6517c480495baa3213c406b895a911708ec256911709e227fa208c59d0b0a1e94208805f0bae179c30a8877109a222c4c59285130352ac4ad488b8576337a3d2c05f115216142088985031a1e94a2f8ac90bae179c0818d910e82254405e8a028f4b2b242eb890501721e9430a441180be22a402f841111162f3c4bf8337866e26024bfc4b1066e2a92445c41100be2aa44c284af066e2ae2437c69516d510462c2805f07ce21bc075845527b6222c20889870bae546427884ef12b6035c4c54411895a104425685d72a32138c27884ef13fe1a54551929b158d222e0758585130a2b249ea80b90bae185443b877301ea033421e874112a243940638e7c90df0f3402f89831202110c445898712fe17cc083886e9117017c2568a4f15761a0c34a8aa324f2179c4454a4f895a08ec02f85d70c2a21dc4269117275e13c44ff86951546179c341888a93ff449406b89fe9203241c46585d7047612b430a890110ee1a544268aa3275e242a4c1cac9120a175c3a08951299a280c2f38103017a39f2445cde11fc23f747f780431909104655d83378d2a0bf63418b6a857700ec12f40b1854a317202fd3d700be4edc12d912916c609746a680150a82159471c405fa7ae02c402f82cd057627b4471844113b202e4547876b0ee22044425863504b644a412e83ef002a15042b283a5081a222c06c40b180be0b349eb82bb01620bf440b93d508822b2c4848ab501722a3c3b8884b0a464f4c27893ce85fb4eec058c05f27ae02c402f82bb04b644a412e80150a82159422093488163) (q (ReplayFast.packedGroup 6 0x1c1f780b185964dca02bc0450046001c166815100ae513489980a9274a02c43a289511d2e0cec4ac8b888163001c3178151000e19b4165810d1ced015e0a880450046001c1668057076e4bf405c80a98f4a35e414482831ca1015e02b93a5000e18dc0a8818d12a2017c00380450c5e1104011866d07de0efc31b82cd0596072c1c982310436087410f82070076053412f80210a8202a42049021159624240588ad2831b001c31b8951000e01140a8862f00ae19b416583ef077e110431b93a50396008c0228007059a017c1c9821b043a087c103803b029a008405483f1045a0cec0c68939017235e2116c9a71376231c4ec420789060c3c0eb879125c9072e0118007059a017c88a83070d120cb486d88e3134e26fc4b889f5052619a202bc0070c6e2544003804507de4bbc1de86370c5e054402f82cb25be0e4c10e81cb073a075c9c88057286221ea0ebc48310c2121a0e5d2df0c6e18942b3830700ae08b20a8c007023f0b3431b93c281c70af44ff832f053e09f414e40b1940e49d494640578fc24b7a022c635000d008e02f86831a66001e02b829b00460cdc02f86830d12001c6548307008a2f642f381cb22660fbc071844325fa175c05c8d9105123aea003c05f00ae1a2434180b10536008c19b8987000e32a42f3897f06b9001e19b80070046017c02b8683130e1a2414d907305d20fbc4ac89628163445402bc29b066e017c359811f02a20c3c16e82e105be015c9d28bd92406120c243938d09fa175c2f38f09040e45ba02bc11f00be054418782df05c2121c058827512a2090c90184ff0e361c7c68d8d0b0bce015ca7682c90586115c744825903ae116213ac0b102a2017c243830f023e0c9c194829b286209d2196c18d0312081c6cb82a71b3909d6193832900be0b7c17086b322664c9c19683ef26e616048818391044d02c60a8805f090e1384187811f06520b7c16e829b0d66008c003945f229e1f3439d84fd059e031c118821b043e09d413b82c5057a08ac05880cb04b2008405483f122ce45bc4f891f511c50cb68998da10a8a40ec1154151823e017c0a8830503970cb4195871d2695054608f829b0d66001c19b805f060a00ec85d825f00ce056c8998bd90a7e0fbc3998b4f01c6110c06392fd10f6175c05c828109c23a3486d907f22dd047e14d8023066e017c0a884a313060c3c35984830cb6047c97285e7106e254412192031182071438e871b0072072c04d8c2b057e14641d04983861e120c972839d0f2225ce2b2936289470a6c19b8151000e008c35989870e66017c01d825f00ce128c0ad883686bb0d746d94837930e20dc19d8a31171e17541be8f08906f0d74784897106fa27d2251c6b30e02517c8a7934709c211e410e84a5106e260c97e4151866e001c011829b0d66261c02f907302a20c3c1f7913312b2128c972897313fe1e424b9d07305d2258e1ae89628f23453c10d914482a341cc19b800700460a6c359898700be0c1401d83ef04be019c0ad913312b214fc25181510f2211e4236944106ba25cc3f0916f201d27fe15e91b493074e1c83e4963993a27324acc4b110df0cec5c24861893250c2247c22b02861a82198c01b003a51e402842e9a61e45e4033429b8046001c19b805f0b0a123c14d8d3b05d2157c8b985a30ae642248718c4d060e005419686890662261c15182a129e6230416488610baa0d7452f818922622562430c20712e6260a198c05f05d20a6c2af85a3066e001c01191730ae60c1c1968689130e1ccc2ba9089002a313487193f31a761614058835d0c2a21dc426881921b60cc448a824309fe138423b9067081e149c2508225087a0824a57901f13cd0d762ea89f486630a6c174855f0b46161419b8007004645cc2b9805f060e0cb44c3861510ee2134871848f189a02c434483312532260a198c2c92532480452f8963110e257a174d0e310c20a6c5fa805f2112158462680170b460c3c2b9835d1182090c0fc82e904460cc21aec48f10c20a6c2b085a30aea15cc02f8c4d061e422400b801500263f4469d886f231a0a8c1af8cb506ba0e741158391044e05f4a1084a0930f27c419d8b8a9307081ca8c88e290df0a6c011848f10c215842d18c4d2112005c00a8fd1000e02c42ba857317ea161402f848709c221bc9d2833117b2049c114843d295e17cc9d3897090df121c18782e926f60e742854861853615848b9429b80be1a0c14d4613a41e0b3a14dc6132112005c626856100be2c24366830f0ece1d0490786b10caa0b3ca1b829b0e591d9e3a0920f07261d9c167461380be1a0c6e3917a891f218409840b1831a06243098cd280d300a40394023891e32a4437848f130602c4034833700be377c01186831399008e4ff8a4f25c2008c6ef82eb130e0fba527c5550ab23fb2437c86f091f260c03486b31bbe2734058805f05d60cdc03489831bbe123c52790e10a860c3c1f7811f02064cfc22a83b92405293e35989ff1ad6293c4c383ef1399293e014802f1b35261e33683a30fe21e04a7687a5149e0aac79b448f9bbe1acc4e6805f0aca0c3c1f785e7090e120c24784fd271a46a424c8c80930702c402f89830abe261c84490e3060e005400b866d0d0634ec2d182a3054215cc2ba94f30d122ae438d8951072608745524ab98d120c1ca79872b29fa41ac1118aa5a4ce) (ReplayFast.packedGroup 6 0x280c1be8acc8b03080488a87008a333614810949289473a0424fcf6b05523fe21fdc865151e4fea1dfc23511bd0ef611e823711910d761be837313f50cde2ec86bd2309075e241849b03ad0cb64328a8f01a629f2193c503291d0c1e6f08f3b050e3fb2182c09701850bf62c58b2885c302dc6c842df94e6174c53b42dd8dee179a141c103273509f681581e7044109d692585e6845b048c17242078a061c02003d121000d07b67678e3505523be20e5c3e11bed063624f843c82f3092499a4127859a1142054ca7f15664dbc560405f8e461a446a940079d42017c09388a9000e02a453a41738c121c0c07383fa815302a40c68127000e05cc0bc8b290396387404282c903d9072e2c58b0e82f3049c05481730a8a0fbc2c091a70f9e0634003805f165224841038ea702f2267c0358cf11bf905e68708ca9265a031c2a1815b240502a6093805f1152001c0c68a75163a3ffc09383ef077a0efc1dc81cb28be0b243e781030bce05e4054814d283a39dc8db8ae107e20a1c0a08b1683972c747ff83b9074a2ca40e58920840f0e941dc81cb933e2c5c03582391829063602f81271152063409380070596072c53a817303db4dcc7038b0e83970b2c0c68127000e0fbc9b9817314e90636093805f1152001c09382cd124229d458e8745059625440bc80c7015202dc50f4127831a072c1038126831b07b402f81cb024e1a8c36682cf0aba26142e385b9031907b60e58131024d072e3148126831b0f9c94e4127824e18d42d4920f2a51049e02f9089189a005400b863507ce072c22182cf01ce1c0c3048127031a1a0c9a241278ac231348718127000e017c8b985a31a760b1c2b9840f228232ec36988c1039e53f415a81ed219a3bfc0c28e1a83db266c63a9028839718d48448015189a438c0938585000e017c0e581ed19a6433477f8cdf030a108c6fe418d8b2e1a54a4e86ed045206320f6c99b133a265439985f30c3221dc42693b908aa533463a41cb824e34ec141418d859e06345b5412780be18d42b081270b524b6ca1b82fc831b19cc2df9314824f072c8448017002a31348718635000e161402f868326ba13841f381ed2626049c73b8ccd031226744cd94ab031a257430a91cf240107b602f935d0d06120c34a846d293a2a8c111821d18d1072e84480150ac2438c31a80071a762c7453a91730b46515c9d285752536103c0a68e76831b1a0c3668b090e8219540c6899d0ba607b44d0418d86762be42568af6829b4d544cf40458c661532003c04500be22a40038045031a017c3518b090d9a222c02f818d008a001c35186cd0aba1d9c4c285bb0b8d001e003805f029a038c02b805f008a08b402f814d01c6001c8718056829b01140c68007029a09d430981cb05660b7213ac045029a017c116c69b21c10536022818d000e017c116827503da09f4626814d20163ad466f8f1903b626020a6c14d256109d69bf8044845b3fac87190c91cf10156643941526ee0b8415283df1ef1011602f822d01c601540228275000e4ddc033803b1eca0b8414489891eca0b7c9bb42e19d6640241528f86845b08b40c68207008908b60c682cf000e09d40228055045a1594170914f043e0ba69b191a9058d0b860228067007615940c6800704ea05cc02a8d2726ee262416fccd318be06141528ed4853f02f405c88e6845b37747f48e791e723f6414f82b3059e081ea2f85e680ab063402285e70f9a4cfa022c00700be0154116800704ea0154866804520be387c8168b4b1ea10116103805f000e09d402a8045031a517c9be41cb80ae072c159829b821a3312103c05f000e09d402a818d059e0acc103822d81c6015a103c00705ba072e14d81cb040e0f7c11642dda0be387c8168eb51ea20a7e05c8c308537512c0e58c8f040e0a062eb9212845b3a541558ff4840f362c1558dec83973acc1559008829b334c1558c60808b05cc07180451c160a24116814c82e7072ca2740558206001c13a805502e60a0467f8aac82e7001c87081490a7e09d4103805e80ab001c870814904ea017c1f7829f00aa05cc839832f0502387c7c4900b13122a7c6328357060a3f02140c18d053505ce02f8007031a09d414f83cd059e0acc654829b20be387c7a8906327961e7c5a64055a1c2150429f80390502026c044918d17e22544121851702e641ac02a85eb17f10a7e87081490a7e081e0e58281029a081c1448dbf054e37b2103cf87054e40220e5c207039636c214dc0c70f9a4df213ac18d026209d2141c40d198909d6003818d1a76438c84480150ac2168c13a857322e631347e88057000e0a8c460827d0506402c66f8f191aa23ad2141c00704fa0634662937d19763dd213ec27d05360aac70f82831ea10a6e6f682831e7d09f66c582831c9d09d673c90c91fd5008e3048022831b017c0c6863511510636003805f023e0634071862f00ad08b675982a91f0d0636317818c840f0a141418e1c83970a241418f4e831b047c31a800700be063402b90cd0396321c67f82ab2829072e16687450596254496f832f155a02a44378e96831b047c00380570c6a0fbc08f800702a34bbc662414da0be0a2470f405780ae05347c482a52015053615582a91ed9015e72d8eb5054e3a1a022ce1f1b160aa46df402381ce0b1a003c023000e015c0229133059605e2022c057008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c40bd876106a501ee24184870e8a110422480a90c6a18941c682cb01d2142c460831f04421d8454b8353065a01ec40540e981520b2c1c686250c6a120c2438745088211b427f8473099a132c1158325243e0e841a8883f06620fbc1d690ed01d230b2198c33107950e862438483099611b435b848f215a0fba192c325044e503c12d43619ff63e6c1798ef0865b08fca7f9215169e42142a49202825304a40e884d10909036611c87e081530d2c1a08745069a11042248675065a523c1ce86fb0a32408427085090b2a0b2c84590430d721c8c241845b25ca02a41f490ed18a200d41d08da08153151406383cd07de0e9406c88ff190e2a6405440d9818e243436a8ccd198a03647f98a7481b30ef406c83fb09aa076c0c3895c81b31dac3b88c9b1022212c0ea80d914290cb631a83410e8a0d3422084490cea0f3431282cb071a1514196805b21da430c1b081d302b650b418f8b8f118213844b1840b053a220447fcccd1d5a23dc47f80b91fc624e44928f4104ce242247fce6315123a0247bc8f7054a0aac7ae8a891ef923de47b8a8911f7396474d48f79caa0a9c7374881921a1b5411e84d50ee2212c29387311659135685b80f7179e2b6a1b0c32d071a11241b0449b89aa102a1b0c03506120d84439432d86820b2c2a286250e8a19d42208449079a0fbc5dc815b0906121c1c68341069a0bfc196803926560c3424d8c8e865b056c24384ff1d22120c22d84e103a60e9418f88c120ce088496f81b5093208ac35c8c65189202a6054832d11ee23ec481888111fd0cb605c832d0ed61dc44088839109603642628ab098cb243436a8ccd1d5a29d464d83fb18ca108c20b8a891f75326e3b58771102220e442580d9098a2c4a5dcc3ef068218943a2834d0892422c35b8bb8991f4cac9968341071a32fa643c5a31fe531262d18c851e1231241548f6f050e36da2d1ce430b460a947b345a39f1e3cbc1438dc28153168c0544c69990a3c242118c68990b2fe47454c719c3e3d44143905e9017495411f880a98db3df40468e9a98d33cf462a4c6598aa319470282871e913196630828718923ccc79586991e8d315662a8ff698c3380c6e58de518bf1a646dc4c5d9c56107c7124c599baa107c6e84c55a06e3ec47bd86992069313620f84151e192ff67018df9123b10746c145838bf6160a0bacd1b02e9246e06381f517f9244e63a899a921b244c48689171236220448e4c459d8a0bcc7984c3185e20bec7614c158892179a33ad20b069a19d25fccd81050e39225e7c0d301b6245a437c34118e119d6317936b17f22f3c37b8c11182a0d142b1862f059e30c433a886e986318bc9864c15a6d62fe437b8c110c5e0b3c60a83530ac611549b1928b0646008a60ad36b0d122fe2437d18f196621ba5fcc62f00cd2f3e8798d689773075c2438bcf09052e5e5308a6714d643a45374b7196de12b45bd488b96e2222a5bac50f0a2614545dc407980f25262395c461286e1caa5b8cb7109c62dd21b2c365172e28225fad28114be13c45f44a2989de13d45144bcf8a16132c2474b9789e22b325c7c4ff2859051610f8229028a06b25bcd29912d92dae3978c5494fb4bd453e4699854e1a625a5c7332391163e2db858e84db0bcc1364791846a470229dc4330a750646258819086bf02748c041318bde17c43ce40cb964a43bc5814067a762179c8c1813100ce482c9868c390bce15949c480cb0e760d045a542e986be08aa033d20b061e1594033801726c646a498685e70e761e448a7872d043e0ba41674b4fa25e0fbc9608d2c96970fbc22a84390772123a174cc5905d10ef611d83bc901701e44054b3f89c627a2584c07b004301e40104af788aa2aee1f3843c94ab13c42718a5495730fbc21f83ca84f341cc38182788e731ce40659428954b32847078ff495474dec2074a7da6525182527cfad07a63eda518c3510b51280639787be93ff269c59f8b408e431bbc379872089bf088c26f49fb8e2247424c1c983201a3c6c1778fc2930f08dc294498595a62b2c2798a069307260c17d82f31f39260e77182f11de91d3665d84fd0e9911fe50380b712110486243847f024244da32cd271261e158ca7593f708790d868dd8486863f089410f81f88407080c241431d863a0c7c1b08f95044d15ee32c857b283e290a2bdc37b06da2e4213cd37304f215ec027843c8d4717d468741f38d4607ca4c0c7310e662faa305c58d0c1608aa4bfc71f2399258e091872c8f3f280488c474d8e3a4162334cbff0cd112963cf84a48caf3ef420b8e708b1f1bc432b858e8ae715cc3a64361844e0d849cf49598e3a1e7a445cb7116f521be01184548a8b151413c4861a0de0b940b581aa825304a4a374837901e10aa3f0c38b2a111f3e05b80f28f4b17cc991479f8e461ca46754767804641cc38146ed882e108c82a44918b8243d2186c1f503e2124200ec27b04f2341c186801b003a2de2369c37106fa2e421ecce0d208a40741ec90368b873f5c7b7435f8b860d7c677872c89bf1b2c26f46a3844a0d8a34dc91d016e286a349c23d25191a4606586fa812f025c90d43c587860f142a393428ce7321c3398d8f07b6360a339c3dd07c23a620a6c14d14e9118e64d84628cd310dc11346138bf217ec670405f8d26017a2e3ca1306ea2bfa2dfc1db1441168e9da8a7e8b2f) (ReplayFast.packedGroup 6 0x1ca43ad8a21291a42942c28a190c32473ca0541678eb62882049c23b0e6617b445888af256a50ec422884b10a243f43b8885b0c32258c0498a0b0c12285493f841d151d024e2a8823b0a1e0e2c069886b223a219407b80410ada16c4012808d00da164442f90870e92024c13981670ef1258e425877100d648f485b8a0b0c12285249cc05b000d09b647484ef0e6208f4293884b10b6174c42487d30f0e22c43ad86150e2a1c442f7858522c219742a989f7143e20ec68b895d141e41fc035833b02c602cc057818f06320c5c136887d26011d3e2dc874e921b2a5c1a948f782d607dc0af46b782d60b344ba8a7314ca29c40b184b1245d19be0b582cd0cdd1aae2d882968cdf263c5318ae715aa2bbc05f8aec8ca71a2481043e5895e0f92307c087000d16fe2ba83e72a55168e35586310b51165e27d91d88a7713dc236933b0a5e1c8c91b42bd85e64882071c2bd01c62d62253c973059a0902251c3ed294e021a24fc34b010d123e35b902a890b0f0425342df87ba0b7a1fdc50718290ef62f3835d8a0e1162186c483061a194c115430d890e163c24142df879e3822120c62f0cea1164103c2510c5e09d20f2c235016e07920ebd37d05bd00761a0801d0206080418f824123320bac164893903ae0bfc7b08509254a074c103830d079a110c87f81f31d5a23dc666430d82d60b3424f835c840f4a9410084e1038e081c1e6844321fe2e5c29d81f31d5a120466686e1077a0a1c9368e44840f0b3417e8a7507f6123c24285bf00e2389a0ebc01d02063cd200ec3410039032e8419010803b032c38084e103321b5c10382eb049a0b2439d839d003a408437d810301f6258c82181d7079a110c748853b09460c322c1c57b1edd0c3616681f3199a3ab453d88f706e22a741868a788a772e5c6348ccd1d5a120429d83bd050e464c7a343bd877a315229dcead091e0a1c8c99316891f123c62a41d78df6410c0eb853b0b4631a229dc6fb208605ac1aed44d00ad075e1668a1f05fa369c62a8a7518d2121424780710b7d032e103833505fe0d041648f61020614ec22180cb03ae0d7478485830b450d761668d4883af0f340b582cd06ba075c1db435da6fa183c2cb8cc51d2253cc1ae9295150a0c34504460f9d1a3be480a8fa31ff202f454440cb82d6032c58e81d783ae0fba065c2cd198a3a44a798b2d143e35240654595882e3d1a1fdcf0907f6321229dcf6102d60b3451485950a76127c2c1c10d25be53cc337449f893e168c4568f088a77165416685831b7614ec81e876115a60df40f9459582d60b3450f82fd14ea2c944c09139130e212442587a910b60a34875826715f5128e2d184a31e12108c642433185523212103c20702060b241a0844b088e05ac16682ff1ec20cc445685bf0c1e1654a798e91107e2732307d0111d1a02f43b045bf95ea0bf456c8a6904ce3d4a198c44b059a0cc4a0a8673055633640ed8761206a417c1ee8e268663112c16682fd0b7e505419890b9214e2432198c60f06612a6605e92468b7f33cc3038c9d07b216fc6114a7b95362acc53f90e915810cc6198905e946737d47fd83df202528c62a0840c945f4544a79850a9453508c899497f8476224a49cd25b0e7a496c28b416995ce263c57584af02d124960b582cd19952436225934c91ff1a545f74881890e120c84284ff186a17ac23a480ba73e0cca13ec48307de09f4405483f907e3312430c1db1d3520fe24081871999202e5fd83ca8f1f35f40078dd48ca712642be86530d4112062408bfc8dab029436a8f948ec34a5c52046d98bae50fa2dfc6e10b7d1b5626b840e893f168c24f45c38daa308a24fcf81183e0aa42e1849e8dab1e3c1528cf283cf0b1467641238246079a0b5c105020605aa369c2f3202505ae92a816a8cb735ac32d90370aae40d232dc5510aa640e2307c60f07b60f746e08e271c521a646e9460f98aa0f846308e048c1738ac17d8daa8b8f0ddc17e43a194520e82034c069005244120b5c10302d516562ca86d314860dcc51945958b8e2c420f3c22d03ce2f320b5c10502d6001a17eca7505fa2c3a2c1ca7b13fa2aac554830d14d105ae082908b02d515be4bf874c8a8b134489f43ad8dda1074811427d8932182a123d2f11881008e90282c700464a9a0b5c16b048e0fbc1a5909c848f05ac2218247035605b49608545079507ce742900682d7091c0d5816b242a4b040bf82cd0ade0d2c1648a31071e0eb4905825d16c62d642a18da104fa1bec0f9457b9e5236da2b7c247225e4b0468985458a7e0d2c12e44cd8ab64f12242cc55090a123e2118e5d1d7a1a6473644859f1e3aec79090651f9200aca3b43fb88463fda1dfd0111e420bec83243bd8dda3aea0f9c3bd115a12fc2bd937b03e50ef63c78cf3184632741ec8699001d09f624382cd088e13dc295827d09050eb60d5816f0cb621820b4cae915d62b940b48ad4874328bc2788b7a86633e1c83086991f7d0cb68048ded050e3cfa192c10f0add0c362fa810681bb0374334843c85b3183c36c41ef8ba62b32054c233077d01ee0548d4d00f505c601991ae81d30b6493581ef00a101ee22080a90cea1d1424180e900f60e7481086350c4a0e3416586b7229a05c454b854506a6160c8568b4e82e308849f0847481d3121c3a284410152031c995932d0c4a0b2c35b830d2406)) (q (ReplayFast.packedGroup 6 0x6060e9933e801f0604856800e865700d485a41818302003e00780068303041483b84a71ce206047e58fa5055600d4007860122ba01fc024832b1f3222a40a64601801e2eea253c1030c0606060079389000d003e3008fa506123ba400793891bae46c473881db094e3d7c152818104023ed412092a526ce195a300d20b001f003c3009128801f003c7e546019f6a0c247748fa50c0a39c40ed8fcb05d618046eb85591f86184e0c383dd2935181608186039f963ed401c80c5013a10547de46019f9600d400780fd018a17fe60690ec801f003c738449f820a127a2fdc5f91c5238141ed8e208bf317e41ee83df20c117e681b83e1205d17de35e83750b9d177621983ee8b3f1c7444e402380461c0a2c9d4b9189a3c0420c8efc8b233b8420a8ede8ae32d74167456f806203fc35245298a0215ba114c59325910636114818c89ab08d405a91c2899717cc2fa8b3c89830414003446ba116080218ec4f509e22c9a116c31d0459118639884ef2311011639b855f0dde177430e8c1b008911460828035292d01ee166807a889f145c40543e58446090c84581f9068703f434042d39812001a139c6271a8d09b632a8d74824f049c227416782ce257441d8a1e8303059c4ae893906a2287a0b3c181143a059c50d807d144209b41648a0b0302287403e8a2102ce4d9450d424f8bea4c2a0c0c2cd11d227dc035824f02ce286c03e8a210e6208ec0c08a1309de149c42582cb08821dc426a41818e6248c40c0910e849f059c50d807d14421cc450f8273142e0cd42cf8a1327c6212c3b882cd11d201b411d824e84e7059c16688e9143601f45108731047612b4294884b0ee227dc035824f8596093a03ec07d143d024e425821323dd01f61f28737012619ec03e8a170d2a5294a22822a80fb024c1f28167143609cc03e89f70cf610c45078343142608ec22887830f0e1f44424852309c226bc50882d3141a0d3465394450dc910c667d94451a2d0d0e1f289f701260cf419d8a0d141e0d0ca228cfa87cb27dc03e8a1302ce286c139823b143a4f244248787192a283c50f834708d501f650f92f101261cd4139822b0d2a285c4fb8655141e0cec33d816714364bcc27083e5109220ac218807d0c590f961398167143608ec291427382ce286c04984ad0962287c50b8a130e6a4bc434a822a842b18fc0878a508303084c10782150301059e139816711d109ce0bf80eb04e60cd4230860e84e709cc2308a1284e70f9450580d3047209cc50b8165095e24d2237c165095e4a1a0b3c44b142627dc1f28a0b059a28742fa8273142e12bc038858b088e059c50a4461889203ac1f282ce88a30594257946687cb287c165817f07ca28541648451087e183a228c9f711d201ac50e8273142e05fc1a6843f1426021c257858b213a38721f2c9f7059628741f282c911d10f96128823900d6035407b876b0ee6204443b91f107e628645b38a210e5e174c95742738126287c39f869504e628741f28a13089610fc4748a1501aa08ac9788a210e5e27dc2e9877516650f961398a1d143e0f944748447142a27dc2c582c900e227dc50580db08a2283c19d918a88a30d1c68543e582fe287c139806d01d60f3450e89f7010e183c2c5834d2306287451085e70ba642747134273943e1a5439f817f059a23a411c8449142601b41f2827318210f96049822a84e70b3406384450126112434a873f138a09cc9f7853f1902021c24042738d72138416688e9088a285422d84cb14320fcc2608ffd1079093e83a8a0a8127287c1398625012605ac22980930c1205ac31282ce82cf05941f287ff10021c1c43886188127059c2c28625143a024c50d871f08a2093c22391e124961de450a445182ce25743128273142623a4043806d08a6031c2b884350901059e3128a1d0126286c38f872902ce180450a86ad0cba180a0b3ccc10c0a285429f8625143a024c50d871f0e521ab432e91530b21024e1398a130a3e024c4ae816b11d208f422884e102ce28742fe85f90bfe17ec50a8a0b08c2288439885f71982285c237859288c317ec2fc87250e521184310927682cf1ca430992bd02cd184e28f809306a225720b3c51f012625742f6816b11d208f40b344518a3e024c4ae816b11d209cc50985ed08a228749c9858b13ed114628f809312ba114451083510c46184a228c51f012625740b588e90bfa285406a85ff141608f41398a130bda1cc4a1285f7074a4da450b442fa21249ea139ca1f0ce2287c50e84510b0a10bc50e871f0e962854139915b0f321de627b8a2129062862228ca1f08a2287450f895d012610fc50a93d90cba1ca4301d48d0b232884a00942b143110be4ae8093085e10fc50a442f92ba27dc049844b11d201ac11c85850bda035485b876b0ee6204443b842f0c2a4b640638415123909ce049895d02d623a406a8a1b143a1ccc2f6827308a2161430c91c510ee206420d842e88a305ac30182ce84e7024c4ae89f714361ccc0b588e9047a17b488b9393247a16143018a0a8127286c2288a1d143e08ec2c888e9012609cc50b44519436287c16685fd0ce211422c8c591143d1d2e2fe8609087e286c50f874b11d205ac2c8895c812712b404944518a3e11422c8c2cd143a1ccc11d85ed0e52164450b84ad2792212c42d86190b0a52340b34591859a2874139c7330bda) (ReplayFast.packedGroup 6 0x422c895456f851e0b242b783c9150515be0c6830d0d4611342b7818d051e0c3402a82c9049a0b3454e8293066e2b4439d810d0a123e322b7c103020a15c41c78006889b0634147830d00aa040c08282c902d60b3420c844d28ca224c50280bd09e2148c423878d101e47b454e85c303ae15bc75d45c3a8be322c1ce456f9b220f7c215444d82d60b344bb89f9150208ec05e84f10bae148c6c88ebb108e0f7c41b4419859a11342d4418d851e0c3402a844702060b3420c8ac90bae2b2c2e1856f0d3a0634501469da95642722e1c2c90206111c02a828f08320b345648acb0e82175c53f869d0b8652ac2b88a8b15360a4c1b58f708b87040c2238055061a0a3c20c82cd1592175c2e1469d849a0b24081844700aa0c341478419059a2b2456587410bae04342b885c394ae063605e8eb4821b043439e9043280a0634115457192a2422c460456f851e0b3422384191592175c186805520bd1066147830d00aa111c0b582cd083227ac2c585d7089a198c82f44a3869a483a226c3c9051d10661668105088e015414783c900e2198c1d68be48197389c9d68d8f021a0aac06543ad8b16175c713428f861a111c082816b059a0a3c33182fd075a29c420c899a875b0a3c53a82cd051e0bf4331830d088e040c08282c9075a128c20cc0711c390eb6164816b059a138427784f102ce11ac3e6844d12250a3e1868055088e040c164841909820cd41a3828f0ade1384278908b0e390a3e0b582cd16462b744cd8af90b1601c414787a70f5243f43e88871075915be16684a30476148c4248787192a4b1c56b44a382d60b344ce898d2772473c5a5444d95c602fc595441985920b3420c81d7299a19bc90780eb10160cd41a386b7026a52440b3430d888e05ac1868fff16320414003838f069a52b2186c105000e015408183c90cc6046e645908b1b760074076405582d6111c02a82cd0bce1cec9868c390aca15342c6830d182e16e48498105000e482c9c7811a861b3ffc34a8b1880ab01541864419859a03ac4058a7114c248cc539430d859a4c34a2881051c0d0156219824d059a179c8a78055261a514408182cd0aca348c12e834d05f9046e1e48c8b06820bfc08d830c80ab0b3498694510bc6040c08280548793040c08282c9241e0d340768b59213a170a076c24d071e03ec21c822d05924dcc0b5909d04b60974009853f0a820f2403a80ed06a50a3e19d8267051d0eb686f870721d50cae166827d0bcd0c168b68bee82db010c1eb83b2803305b420a8419003240c214ac10f0c7e2db200cc16d083a105474c80191e06069e08186be803305b420a841d1d3232a40b68415083a3a647fb81a7052a33947bd82a7007240dc37080c7265a0c1470080190ae10c160638fdb025a016c0c28509035e268214ac03919063fdc6728f7b054e40dc141844d1f610a0e17d810f0c7e1f1a0d6c2ff2121069e20a841d02063a620b6c16d1d5217241d6416da0460e542ac841f20a20a0c787802f0d3a05ac825803919ca3e142d884a302da069c708912f25ae1fa484a81ad043a41e40b7808b052a0acc1828d071e950c1612a80410e92043c2268fb8835b05ac01c891a834f00e40b5817f18fe067c0d39057060a40140e981f105f615bc1e6949a82db05ac1418f0f02fe15640d78fe5102606b40b680c703a6401417a949b079a0caa409c16b0072087448d474b8c4a116234ec103018e040c811841f20a20a0c787855903a607c40fa900520961a7482b82fb0c261a04708469da00a1a7423b90488d3b044434e8e11008e31fc1e68fe505ea468234ec3dd030e4b4a251c2a72009126e492816b059a4a7a13ec6f704f9008e0738022890b041425142d387d21d2a07ccc8b05a5013e02780f8831b1ca40c644518d3a1212054c23701510296052849a87d70fac22845e3859a25ca28cc7370a31065619e8194866f0dcc19b411b859a25cc08d91770bc5202e4ba816b11e901a62ac945500d11ffe11b84f1017a4f7488b478389ee053a3bcc2111d251c8612584f70a5d0a7e14f8167016e23d238fc72f1769167633f859d0d65012e38f87211e4a012c78347758ac253923a5c43324551c8639091b11c811c862b28f070e42105c2f285b91e250ef61de933e8e7f041422947218c5e3c9478384230e3e3902056c09d006229f402390791869012e2118e408033438429f8103184e012c90880ad0032031a38fc0390206536478991b11e4a105478345a1813a00e47ef45738782541a040c55d259e16842b9930e808f020497b8047009230d238ec20102cd1b9689084588d7f031c352c15b225119f62778b3e8ae325448a4871f0ae119c62839158836f1afc16b81b6808b158c0228720894f461c966423f835e129c84d40a397e2028c0fc41c1847e32ac8298b09225d008611f81fd040244bc04c81c100620082253c16b094d13a627184e9159916d60b582c9073a2434a2f454f8ab619aa13ec2cd04fa1bd408292070b6a0fba13ec4c10dea1bc40a184fd059a30e42da82c921160414166844304f9146e4308f04845b146c116454984fe15242a74657a9562a32316c7290e461c74009801704d9188e3a083471f51188633e91a289d713ac40944a192b2128218dc2ff06361e8230ec1db02cd186619a80068c0b077c09d4603820a0faca4b46018bfe430a253c031256d))) (q (q (ReplayFast.packedGroup 6 0x2fc1a9407d80fa0154221844b059209340b582cd0196128c4d389d913da27c44c485d701b61ccc3df89bb065e0d048a789bf110e27d2065c1050196037403e80550886112c16482cd159e2b2c265823b020e1d6c50380d715a50376082811b00aa110c225810505920b3406e80ed17ce032c5f28b4117122f145f480db140103b606e807d00aa110c22582c9049a0b349ef945f17ca2d045c48bc5066a175c0b1826701b6471c3df87c10e0e405a06ec0550896040c06e84a301da066406b86890e9a2952076c4e1285a2fd206ec07d00aa110c08282c9059a032c11d80dd16862e2c5e381630676099c8e387c10f861f4c42683190e0e149a06ec5d701d901f602a844308960b240b582cd09460374a2f8341164a29d45948ae1133e2c5c57e823b0e6601f406d91f3218901f627880d700f90376251816b133e040c02a844b0886128c06e935305920b340868b25165208ec076411b8682001a086c2cd0946352206ec055059a112c22184a30592059c18e80dd0466352408680ed164904361668b2881db132c8e840dd863a05ac166899b133a265424d82371035032e1a6800680ab015425180ca80ab13040658741021a42740768c8b0592032c02a83470206041408d80dd02d605a4a70866e81db063464582c9049a032c3a082cd00aa03ec1a38123066a040c082909d24162d646a6904d04b6097432d80172546063c10481e304ea0a2c1278b0d01da2d5a145cb0501da2d4213acaf501da2d120f1cad9165e03b60f1827501da390c2c14275877e3c24143860a83c7078c7aa424f82c6036c13388c7218a0e643e087c30f521f4c40c828d05160c6418a92b3244a161c383864304ae4b543df87f50b5e214a104c05502060414164816b059a27244d189c31396264c4dc873301b6099c3df81e381da390c2bd8f2c831f5384247418d80aa040c082816b211606344be920b04b6097400a8541081a20fa0c6d08b19160b2402a8103020a046c53180dda13a482c06e411ba13a096c12e80130a7e0f1c61183d905f6181a086d08b240d03765ac825b04ba134c77540cb80aa040c08282c902d60b3433180dd0196043408d818d031e078c2eb861510ee21b440c90fd049e01c44ec80db21ee41a410490c513ce277c2f3946913761a7c65d424f9b1e0eb42f18dc1054a37c2104c877103248941eb903c83c7040c08282c902d60b344d380711b1e0eb405e85e70a0e288a0c7c2c915c2015458b818d021a032c06e82cd031e20444369433230635220c7d0f728562c820c6ca7500aa032c08d810d01ba1d1c08182c9156a2a0c0c785d7140e185405e887709d620640c68ac48237043406580dd0206015416482cd05fa162c2eb8ab51506063c08d8d3e831f1d1c283857115a6221c54f411b85fa1d1c05e84eb158a046c90c87c310320636834853b1579046e148829326f62a7a086caad031a0154065811b17420b3417e810d059205ac4e68b3b0466082445f8377026a477c3dc87bd0f6a1e1c3c9881921fa078c8e3820f050e063a104c2cd0236032c17e8103020a03742eb810d00aa2e8405e82c9167613ac5d5818d049a08245b385e6841339f46c88341050e3d84729418d820a186208dc0cb020a063430c811a831b175c587411b821a040c06e8663161e0b3405e8e7b1d764c342f3856519161ce2086c0dd23062904065871f059a0374456874700aa0b245d085f30c2e21dc40c8b3b21ee165c5d540cb859a2ec416481050206198c06e824d02d60b3459489f1159e01c4065810d0ec202f413a82cd049a36449258d48821b4d3c06e40cb9652032c6c785e7017a141c52d40ed854e0cc206ec12700ab0414126816b000e0e3c02a834d213a322c845825b04ba03b405f93d9090e18b42a080dc817f42743934055859a015408688ad088e0b240b5811b1ffe02fa08dc663020a001c1c782cd021a179c22380fb059209340b5811b22660a3c645908b0039046e081829b00ad043602a844702060b24126816b0e76046c0c682092266093c2e1810d00ad093e0b582cd1616264c5868ad905fa08ec127428f86a6346c88884390459082608d8663031a09348a781051916422c00e85b4831b09348a7873b02d60b349868c390aca153460b858d0b72424c0c6839f09321a249c78482831b15941668c39261a153408d824d229e1cec437920a823709348a7834d241619ec126914f069a1cec2cf909d0d5902fe0b582cd1616264c586923315b1015605f828f00aa040c082824d0832453c1e4811a817f0c34147818d089a02fc1048055059a15bc2c085d9093608ec29188490f0e32545c694f717d5160602a830d051e11340818105059210646dd937318e115be1048103020a05ac166856f13e625bc24d8a988adf01c411d85231092211c3c3878d192a15bc05e917d23da36442ec8b8d16fe0cbc5cc456f94ba176470f42098b161b6205fc44d031a0b240b582cd09de13c4104856f2532297405f8a248adf138402a873b240e11ae645870084131384226818d051e0c3402a8103020a0b248fe85810412126c21280711b150826277816b059a08244f980711c3d0826399943310ee21b442690fd27924f8c10489c123f226a2226c18d051e0c3408182c902d60b34226869d0ade1384277846b150a2b444bf898a88d711ac3e6469d889a040c16681d70f9a) (ReplayFast.packedGroup 6 0x1d2213ac187004e0a52135d339057909863e282bc812b0a9c1ab80950d55093e0879302849b0d5404d42479f46076c73741ed83da0bac36f82151f36399415581668013095c9c182150c7e0024013866b1c0637e470088570d3216bc6dc853d0ada038c6d742098c7e46b20f6c02b03d904360868e8683db009c0178d8283c7090c0fc41a98aae156c7fc410d9d6e1b8475a40d983b600ac087863f06ae444c09f409f8d320a0c812407f8ab6043c31f826a807b048c086834b071a0d3401e803504be1504072830b000a0bfc175807f020a027c15082a3010e21cc16581c5073a0f3406c81db017223ca03fc49f06960e3401a834122fe0c2c184810510e601ec01a810500fe0124628825f0a8606a2086c34b006a097c2a1834122fe0c2c184849f020a01fc995810d071a0414439807b020a01fc0248c5103530b3c5ae872910fe4c9a086c34b071a0d3401e803504be1504072800505fe0c2c1758105013e0a84151808710e60b2c0e2839d079a059c0ed80d99a92036201ec34b006a097c2a1907701ca001417f830b06120bac089838d020a043432d807f18a221cc01e932b03c6404c7fd900304c206a20f1c1e320023fc42118e8283c7078c7fb8f9b035251b498041e38cb600bc1d187e9213e441c0d4c56b076a1224993410d820a0432089c035009a4e5a086c3cd292e2a92076c63f216503667378e9b24a63afa064cdf51bca2a246e440c5899a49a2044c96511d901f64de893a809f1594012c5b926c100161a68004803b154c0644005804a00e412f853f00fa0c24027830b0112001400e94d91e223c141ca810d0156012c790855305fe3b9c31f82571b5631f477c82eb01da339406380c502c209bc76d8ea501163b241ab85b3069615b4143879b10aa25ec08987af01b20a6208bc2871699043603e830b0612013c0448005003a009401c8f211b5643842d0853f12120a1c764826f01db246c2c94025809e01f41848e3f05fe00940c78cd0804b0c2403e80050112013c66c8dab06160bfc175804b1e0a00949348ef91dce3b6c1ab804b0fd21f1408b8f17035204241529095225a3c440c585ad0fe21f8c1c6838f06fe0e040e981e10dae3c7c2648bff056e47a42048363091e19a46d684ce81cb01d412040c98dc6043203ec07d04810016044804f06160c2402582ff05d64e2478c8ee71df23c84782865b0c7e0f6c96690d710fa001401687c505b638fc84683551db6026e65c90e0811302241a6850c8113013c185830900960bfc1758f191dce18fc04d8f0501920d3c04491cb1b550326331809b861601ec184804f013612146d5409b809e0c241e6830b00960bfc773863f05d65164782404f8192108c18482ff009e38c4185804b01da026c34c8e2e81370bfc0c7809a8193032404d80ed06160c2402582ff01ca063e7ba94f32281039634c8ed081930c2417f8ede8137013c18485c91999013e87185a100720c2c184804b01da1b84027855705fe0bac00c859104ae18fc072809b19ca438406482cd0a82074c5f8835517020e0c53b88bd16561f7c2e693cc81cb18fc370855705d6063c7688f7701c9066643e8664831f105434c8ed2831742543e2863f0315046e01c91ea81db0c24076811b031b168477941698b8a4b745f8411b8612105477840fb8f3a15a42d240ed86123bc4184811a809f0c2c184804b05fe0bac0768edd0c7e3bc40278ef720ee367477a808987ba5162027c30901da0c2c025804f01f6367463c854102d202245f84169861203b4778811b884638d207dc0e31d8a3bc42ab811b01d6339405c8e3481db013c18583090096155c17f82eb05561b8407180ed1d8e38dc76f8c2b21c6438431f82b31e0615045f880891b3e4f2c3a987a281db013c07182ab06160c24025855705fe03b431f80fa81db013c071830b0612012c155855705fe03b407dce311d8630ac87190e105663b942a08bf1011236641ef828081db0c2c184804b0dc2155c17580ed01f60436335919110e903ee185830900960bac20f804f0dc2155c07d90e321c23c742a08bf106aa19ac43e87c5022e105478a92eb1e1d03ee18482ab01da0c2c02586e10aae0bac33588830fde355c71d40ed8556013c18480ed01f641dc8718d7681f70c246d48e3d01fa17fc8708089277903b602780e306160c2402586e105560bac0768e2d0ada095c1ca85570cd621f42e8879c81db013c071830b0612012c370855705d6438404d8541054602246ca856d01da16bc2d08da281db095c1ca80fa811330ac15f830901fa02240e2875f180a07d4340404f86120434185804b05fe0bac87180ed009e0a9c7788edd0246367443a87ed10ae155c966404f861204340278d97024703f430040fb8a7a215c2a7404f86160c240258ed1021a438429f90e301da155c07d841f05663b5c2eb810307be484c760826f009e30d406340fb86123b4408690e301da0f7c1ca830b00960bfc765863f04ae155c07d82870ada046c07582cf0c1a31ec2e89264823700a41ef85d7180104362e481ed054e0aac71740fb86123b041a08f6081db3bdc1538ed881bb37941538db881b736ac6ea8e2b1512380a06bc67b048d032e1bd8166817f2b0c9bd8a9c80eb01f484e80fb00fa13041c7805508860414164824d02d60b341f7937304b60974009853f25460f2c116839f00ea)) (q (ReplayFast.packedGroup 6 0x45ac1d181d303b6061c3f48eb7212a00e41238f8b012a47ac827409180120014006810f007a039418582eb012240547fd8559013a28cc1d3900c813b03941858091202a3fec87184231d1d02461758005001a002407281a9004e031404e80050012024421181871fe9027600480e5000a0bfc185830920163fe40c383dd097d02460728091001a18fc002803d05d63fe404e8f8128910276072809121c63a32048c005012200240648187013903262ab800d000a002401382eb018b043c253813c813b438c7434091801a001401e82eb01225054929409185d6001400680091fee093c7fa4069894e04fa004c03d05fe02440048de500d2108c6c08169082a37a2034c091001200f46db85b100d237941858df5000a003420f8def01ca06a417f8423082a36046f48039013a37ac8f58df51bca0e5431f825703a607d40f880c910861dec40e879d25a215a424483a91a26379a04ec039007a00246f280910616107c6f78309051e046a004c091000a003401e830b0012027470284151c2a108c2d08d92813b0bac2ab86e118be4e0c34c807303a635ec01c841523d636f2004c091000a003401e80e505fe0c2c184809d018a155c37080dd270600246ff820103d903760e982471b19031662e8e04813b024401e830b013a381406284231b25031601e830b012201a417f809b19ca091c87182cd170217ec456409d81220034175863f0aae1b840cc8091001a00f407280050f8a207415e8355013603146c19157013a37ea062c423082a361c7ba8281097a42ac6c44091801a00f40728005061638ac6f98e03018a370c048938310861b8c3bd8e230f8a207415e8355013612047ba8281097a42ac70b40c58616039401e8e2b000a380c006863f1be60bac1ab80d9057a36443e587c500721dfc43e88430a9e074c1be828323d6384a034c00d007a0394002830b079a01a47158df3018a370c1ab82bd0f961fbc5a38e02818b039401e80691be60f3400282ff06160c2406d809183a6076c1238d9080d30c2c01e8069079a0bfc18482eb21b101a61e6800d007a001417580690c7e155c37080c3012201cc6c1409d85021202048c2eb000a0f34034800d0c7e1b84061803d0122074c04e40c3805e031204ec2471b720374141811b1bf1024603483cd001a001454480098dc2155c006803d01ca001417f82eb0d3236e48718169001101a60348005001a00f418580910072381408481d303be389420a8e15013a132420584430185091e01c8cc8821338142ac83cd021e0bac8d040919b26108c70240738056076c10a4069879a01a4185803d05fe191c002800d021e0394175865b00e61b84702802f074646843f48375245101ce185803d05fe191c002800d021e0bac0398e051c3200bc1d187e90f8a207416d933d06ae12f46e284151eea3852039c30b007a0bfc323800d000a0bac34c866b1122220c1aa87ef168e37ec6dc91570136360a034c30b007a0bfc32383cd000a0bac03986e100d101ce002800d021e00f418582eb1c0a15648d081db21c6364a034c5570cd6220c3f78b471bf6455c8718d82801b00f417f806901ca0034871878e80d30bfc185800f00e601a4072800d0ac20f34048828d0dc2168c0848a4f0aea169c2d28691069e0b34485807111c90426034806d00de00341e682ff061603942b080730122168c00786e1021215d452741098b4e1a441a7898a81230f341ee83d70fae3e9a034c06900e6003417f90e3274501a6002802705fe0c2c00780730aae0e8c3f6883300d202447ce818709710246175800505fe0c2c007828b00e501a600680690aea0f9c3ed406985fe0c2c0078005004e01cc2ab83a30fe21e0400682eb0122061c309888900d24674a3f8109048e0a6c8718e628537108c039424781d6122417f830b001e0014039855707461fa484f82eb0dc2077c0ed80c50a6e18e41238e691cd6399c23a83b309ee10b414bc12700f61152146c2ff1f390a062648f74848f438c0064091800a01cc17f830b001e0bac1458f9c80e70bfc0728fc101ca0bfc7d982ff0616003c2ad8005007a039417f8dd5001a0bac30990e3048d003617f830b001e00f4072800505d60a040488fc91baa154c0138fb307be21d43f487f10fda42543c0876310ae20cc7e081870c2622249b6919328fe01cc25d82470bee0df4006853901d6339414b8f5c81230bfc185800f05021b8401e800505d602446e98fb123260f747df409185fe0c2c1408091007a0394002830905d60a343c781030072372c017800f0dc2155c20a8dcd013a030c0e9828f1ae2373a147c1f5013a132497593070a962202146c28d05fe0c2c00782810dc20bac33388850fc64e8c08182ff0616003c14086e105d633947ad933f054e074c1c2428d85020bfc185800f000a0bac1ef828b8dc2464a140c2ff0616003c01e80e5000a0bac7d18cb11f4237246578f9b05023e741ef80270aae0e8c3f6883310ae1b6c0c3861326da12ec29b863b250a331c16c88448503001401e82ff1b920c2c0078fa105d60a32048c2ff01ca02447d18f9f083e3e6a048c2ff0616003c07280910dc61b847e3409185d60bfc00280e5007a0c2c007828105160a347d780911f590a361ef9192851731646e542819f8a3f246e98fbf0aae077c3098fb081231b8c0c38667230e181201fc03f0122) (ReplayFast.packedGroup 6 0x33a465194a107ba0a94583413b809e05440c68c3f19fa023c63584211a6a00b469883cf29a61b3a047c04f031a054409d81df0056023c67e8d3101b3144c2878198811f05440c6804f03be105c047880929d205b464f408f83be04ec20b808f0a2a144442b80d9101a0ffc29c8ce305f64db206cc16d01b10766317936281b31ecc20b8c9f0836342428888232156340467181db05f603641528167196e44b42b2818f06aa179c2f4858f25ca18ac0ec858d284e1a7c5c941df827630dc017855303be1fb41d183db188d077e31788570bce1b5c61982fb0ccd04ee289850f027630fc627855d0c4e09cc9b191a90b6e34dc61482e329d2311c6178809031220cc25b413b83be34e4313855d04e646a42db8d3705c634c466a82f9027633a20efc417011e3434313855d0a2a1444973827323521b5c2d685b71a6e0ffc1718809199e215c17c866683b31454288850f1626111458f41cb8ab649a486b87eb0a6e423a0e1c959253507061ed8d5483534344976419987b6065e4ad92688277144c28781db031212dc8ff813a831b040c0c6418f8a22143c338418d8c5e063405585c9267e179c38b8511041a085c385850f0a0e4f945ed887912a5063631792f90bce14a4063418b824e27142958cc282db18bc4b941698a2a143c2248441162905460a88d730aca00946a091b118ae105c68a415182a2315c68a84150b4235020a8c4231a2904fe28a851300860f4c1d8413d87da116209bd2431bc62bba08dc0192715045e08183bc80f3004c00d80788043054c010410f9956070c0e0410d9c0e04341ed82de821b04341eb83d51c0104360e59018821301b411c884910961e1c3b881970426032207dc5d523a103b6944846d09b5037658680b5147d032611c9234818b030c00782fb1dbe36641ef8ee481870bbc178804a813f435422a409d8d2a4a2204dc4330789025637b92e681230014187408b800a47da01ecef1007a3be420a8423031a38d203fc009000d00f601e93891b3900f6778805b007a001a039c5b928d501a603a82ce80c302747c882a51d7d010650280b514e500f601e920a803b0014894400d8082003400e4027800a42b200ec3e10af100368a5811680134274002c2eb06160014072800d021e00240488095003a01a401381db06ea0af43e5877f1112438c0864027807a018404a80050012009c00680e500e6406c816818726ea042409b8e9a80e70074871800900860e5c01e8061000a009c006810f04ae039417f82eb25563a6c636808f031e4092034c03d00c2007404a8091000a0024013800d021e095c07282ff06120bac871851b1d3601a40c780e3204a3d1c1cc808f00824aaa034cf7d06ae09ac15290e311f500f6030801d0ac2025404880050012009c006803d01ca0bac2ad807f00e60b34034829500da01c44858621121101a6072803d003a158403082eb000a003400480270122025403f8073059a0f3408780690f961dfc421813d06fa05fc0424069812202541758005001a0024013855b021e0af41ba806880ff156c9a04073879a16942ba868680c300742b0800d012a18fc0488257000a0bac2ab86e100e6183403f887d00c20e5406183cd0b9a03ea03fc2eb001a024404a855701d901ce04a8091001a0bac03982a70b62062c062407385d600140068009012a155c04886e104ea007431f80e500c2030c03983d321c6396c0a88e9e80c30bac002800d001202542ab80910dc209d400e90e30aae032474a401d801a025404880050012009c175801d00c2155c37081810429018600e8039012a003407280050616196c04f8061011601fc15e87cb0efe4cc203fc01d001a025431f80910012039400282eb06aa0d5c04d8f8f07be03741ba8a8880c3025400280910012009c006810f04ae0394175811b00fe010403087c516620af41888357049a3e0c8398f2e80c3009c3bd87e9027a01845a3407f872a043c12b87490ea21dec43e87c900fd046e1ca804307a6475204fc005012a003400e8109057a1f14072830b0cb6024400482eb013d0426048800d01ca0d541ab809b1ef9027e01c863f004e043c3bd887d027e19ac0e9837d048e3df48f5809e803b003404a863f012200140048027021e095c01e80e506160bac32d8109003a076c08d903501b204fc7be877b213e04dc80d8397008615ac9ad92ab0f3a10b41fe811d204904de002809103b602540048027001a043c12b80e505d60364104813f1efa0c443be92ef20e640947a38399011e01043a8411b803a076c08791a101b232741ef86ed25de3e3a00ec63f004e043c75d8e9b07be00748d083a301ba07643f486dd242e0982084c0e50616196c00680950c7e0244004803d000a0bac37080c90ce6030c74a824f1d3103761ef80c281931b8403940c590ce530204ec2a70556397a04ac30b013a40bc0028009030e031404e8091004e003408780e505fe0c2c17580c9007216840819027256e031c7bf81d3012a498c09b40c9821e3a740ed81370ef6425487d8f7f031e3ab2062c09d01ca0c2c81c409d812200140048027001a043c072830b05d60274831818707ba45ac09e85330a62196c3bd909f0f8a0b6c1ab8f9121c63ab408e92ef085a05b4823409d801200f4185809d079a0f742fc903f0ac21f5a04ec30b000a0034004809105d61564013810f2342)))) (q (q (q (ReplayFast.packedGroup 6 0x22e08180478056010c629841f189500c628885130a1e022c0188d05011a0294631804702d603fc6018187015a278c23689dc815b05ac28a8511088e13dc4e94047808e031c04540a588f202360a88043006234442ab808b1a02533c40e887d011a318c67186e128a60bac47b86be811b05440188d01299e207443e80431a2245a4671404782a2010c0188d1119c61b8402382a7193e022c0818ce4808f1414288850f163e14045934031811605440188047182600a40468c73015a0294a698b471a8a1fa4264909f220204fc2198d1c814b0f341e983df1a3a05a46ac408d982600a40218d5d011a0f341e983df1a3a35642ba84151a624ba42198101021502360a894d329ad011e018808b02a2011c04680a5006e07dc23c91eb181634bc0148198814b02340a8819701b2302c0528c6a832f00a40178bf681b304040a885130a1e03640cb816d879a0f741e78c19180e10cc2ba810b8a8a029a023c1510062022c046804718164ba45fb802f01b2306408583cd079e301c0b4c4330b7e1514093852d00a1042e0a885130a1e256c5a3404782a200a46ab83dd014a1fa4a69909f027e011c0858c6b266e31ba085d2e90d9d02360a88043011a00a41ee80a5082a534ca6e408d8086105460e40479a324ba46334031811600c402383cd011a02b41ed83cf021634e43018d18821700c402184151ada180c69440ad8086357420a8d30811b03fc53e80ad269e10dc09340478086011c6ae808b01fe00c40a8830118e600bca6984151a8a02346984047811603fc9cd8047008631f4085841518d5042e04580ff006229f41478482808f054404580ff0062010c289850f025a00bc5a394d301b21fb441984b502fe011c1f68d6d1a96105469c808d851e29f2045c02b008605446298c37011a30840178415187e311c06c8c4f0906132414091e9260e02940458bf2814b144c2878d57030e0f749d0408b8ac200ac28883ed07d604140458c3b297a53bc1a483cf184a0b1c5c18aa704ce2ce2047c3cf194a30ea046c02b08f2310c0158c3302a2533c40e887d0c7a00ac0218c530aae1b84a2982f7185e042c8368c4e805705b421181d902a205b42ab81690a22144c2878cfd005634041cd863d299e209c40f88230f661fd40468127086633e40d08c89011e3dd44628bcb193e12a42d88d5b0a7a0acc2b4827a811f076467e808d02d205440b6802b024e10cc21b84251a12134420184fd084a3424289850f09fe023c5eb8a4d0ba602dc5e982cd129d023e67c8d01299e207c3fa84a929860684644851300a6089ca5a85eb1a1a00d496a8c02811b05b42128d0909ee05b40a8802b1a02533c41387b303b233f47ba8c9f26ae0d5498384251a1214b429585150a22144c2828503210a02345e88bb71496174c222844703bd02367ba8c9f23d242bc3968cb70d32338a015c16d00561094684402b83b233f40b685110a1e13241408c9f05522c7c0ec8cfd0502327c046816d0b6213248f4930702a2155c0b4852b0a5a3414110847918c600ac0528433088a33e40478d0d03da1dd465b8325191107b60ba800522410296052932f093a089a0efc0b712a9076620e816c8343145428993a8831f10742118cfc811f144c28783d5011d05b60218d1102d2010c0a8802d1aba036420b8d6d1a7a063c6948ca502da30746a7819987ba534a0c7c04302a2144c28783cf24d21fa43f6909f106604fc25a8c1d031b05fc8e5416d8a2a14446528575086630741e183dd08da2e720b4c169008634440b4816d1a1a0fb403f416d82da05440b48d05079a145428885130a1e12cc417881d083a533c67e8d0108664bbc64f8425055234242648b1282db05a467c8d05079a144c287808e82d3010c0a8802d02d205b401683cd0086054493487e9213e108c6b68d2907da04fc60e416d80860f9c0b684231ad905b60a8802d008605a606c808188463572039c4231a9d010e0c68081008618bc1e685130a1e15944b98c470bca30a42dc84b3187e20bc3ab94e88087020402180730277145428782cd02d2110422480b91295010e3178151008602041e68417005a179c67492690fd242542b285e526c616b465182a52276063c1ab8167197a076c948408f97aa4bb2021c081079a14542898565011e0fb41f38c0319f2010c1d887f7100e189c9b190e5193e53a467e408f831a30dc0408515011e112c21f83fb0cea1acc58b80bd1491023e040850f011e19d43598b250172255a047c0810a2a143c16684430bce2dd447f8bc4810302040c6808f0276105c2098c4a827730dc20d8d08811f05440c680810aca023c09d816d186e34140cc8d0507aa0f5c686907718050666289850f0332327ca7481a1101106662f185bb2102118a0b6c13b0aca156c20b8c47079e05b4a7481d9185105b628a8513100a1d5c3fa87e919220ec209dccf9082e30ea047c5650102023c0c6815103be11e409d8d01299e208440394e903b2327a09dc1990aca05b40a8818d011e02040ef8479190215f420b8c471886533c09d88210dae201c99294e9196630a20efcc63082e30820ccc62b0dea179a0b6c61f235104ee0a8818d0c7a533c411881d0fda21f46ab906d17e62da46274081809e06340a88513187e33f401684211a6a04ec68c85651a62036469c862725ce2da404091a912e61bc437a8c0b05c6) (ReplayFast.packedGroup 6 0x11240804045811600dc03b802b008a026c2dc80a5011a358c0218d2108660f1429d9380811b01dc210802e808b022c015809b0c520112045c0ad005e01dc0458417084634f401b802b0dee30542828095032e03fa045c02f00ee105c69840378a22143c01b808b175201dc0178421011a0464053408b8a22143c06c803714a614545de802f0886022a046c5110a1e145401b8bbd0866144c5e58077005604e423b9507011904e669083cf1aa9046601b80d900564f1c05640a78a22143c28a803702d22ef201bc11901b200bc28780bd006e0b3434d4037805e046405b8077084604ec06c80470056144c2878139031e253c22c83cd05ba0ee40538c7d1a52100401b8d6d0abe070a09cc02f023202f428a850f162a00bc08c80bd0a1e110c585802f00ee108c09d802b03321004219813902a1066601780770846105c0158d3d012a34c40cbc3db1a71046609d80d900561454289850f149a291c23b8a590cfe541c08c85730866137a09dc0d900ee00bc287813b059a063c22081a9032e066451e41a9805e0364166818f088201dc28789410333108404d81c10c4e358a0cbc13b005e0364166850f016a1a6a0c7c5150a1e291c05b894a827700ac05681018e9e026a06cc04704020404015813b0dee0364015813b0dee158c2e484e100ee00bc32e87170e261444385850f09fe2ea45ef84170dce225442d818f17b64b8c30883db1a61063e2878511005e0b344a980b9163d04ee080813b09fe05a20c5c637045505a603b802f0a22143c5d48417084634f421981519a520f3c6ae413b89fe539c28785110a262f2c01584772a0e2f72080c5150a22143c5de84ff024e14542878511177a071c023802f1a0605a206cc4410bcd011e023802b08fa02b603b802f082e108469a40a780ee00bc01584170846108469e82dd1a69011e023809b008e00bc01585630b72029423d80a7027618a405684a509420874219852f024d02b603b802f0a26143c0568ba5084207046b140ad859a00bc28a8513088a476406c40a78e9e00aa052c5630de618ac2f0409b80ee00bc21184211acd0236288850f17b9022e05b895280ef01dc017808b1a12023468680ad1a1218d401583cd014a01162af85b9008a4b8c3538cf50365023e2bb862728a102360458077005e02346888d0507c2300c68483cd07aa33e405685b908660b4c04d8127081215f429d871b01d90236017808b1a1200ac67181e10556445438e408b8056022c68886f70bce022c3178d10811701dc1e6802f01160b340c7808d1806020c04784352821023e16683cd0106172c0268cf90056023c68683d51a09023e2af8631045e18cc2d3408d811a18d4686404d886601340c5408b80ee00bc045808f18060f3439f408f811e0234686408f879a107467e8545138a049c682852d0a560f5c31980a719f102361f08d04811701dc017808b031e10cc67c8d0507ae0414601408b80ee0f34017802b08b2341404584f708ee023420e8cfd086633e43d683d507ae3434a778c02811b14442898a4b016e2532045c3cd0a0a116203bc02b01160544220819705ba3444017807701160234080808f02a211040cb85110a1e13fc2848bdf0ba62f6a0cbc08d011605440178077020200ac6848c8d217e1144325841b19fa53ac0524151811e00bc045815102d304ec22a415180ee143c047851518c605ac08289d51806061c682408f805e01dc045808d02021454288843f0892141c60a8d11011e2efc2e98bc28203318c080843f089614540a8810b11dd054628a80bd016e245a080c5150a22143c0808bbd148e02dc682846d1296340408294cb18050406221850f020223c4085c0b902cd0406221850f017a1a6a046c08b005e144c287808d020229345ba8443016e253a080c5150a26112c21f80d9948a02dc4a4408d811614542888513011a036421f84fb176d036628885130a1e2f2c5ba850108822f5c2f394f117a5023603b808d1a11022e03b802f0a2a1444289850f01162e8c5d28b9b088e24f405b8a39011f13ec0e3824503f5022e03b8c63005e00ac28a85110a26143c04780d91a12077451b8a3d1476111c222841b084a33f468884010ac64b8c37986c701150366047802f01b203fe28a851109ee28ec5ce8447016e24fa06cc08f00ee318c017850f147a076c671408f8a22143c047850509fe2ea2047c02f0a2a143c684808f01fe03645cf40ff9a1201dc01785150a2209140fd81c7173a036621980ad883633f2047cd0900ee00bc01585150a22023c283824503f608940e38b9d088a1964052c4251a21023e03b8c8d00561454288850f17522e7c32781c70ace1144a2e408d89c20802045c45908a6141c21a8ceb147100be0178c2100ef4454015404788fa00aa017c047187e30dc0178c4b083e314c0238c3f0056158c01240458b720114a85402f986e00bc01584771886311ca6288230fda01dc627809518a6156496b83a3011e2fca03bc3db00ed011e61b802f0056105462980471896025423b8c4f1886311c1ed8555237e5312023c413186d010e1e880378352130a018c5130a1e061c1eb87650a2a144c0de402b811600c4021802b008e023401b841f29b6104c69e4037806200ac023808b011a00dc0218d67082a536469a402b805630dc04586bf011b00c4243408b806200ac0458103186d)) (q (ReplayFast.packedGroup 6 0x6a45038a7502022b3c1be81a0820329d40d48a07017a0b341658909150608d4920876d0f6e040484c8ad28203040400587991595040653a81a9140e0b344848235017a06240058acb05962a0c920876b102243f40638989010e358431784451b222ad42ec90f72492510c0808ad28353002c9a78aca8313002c56587470312435450341898382002c56581a915060b2c1648909159e29d405c8ad3046a2dac0c441c18016460c56541a980162b2c0d4844b121106a60058acb218e112456741a18e5e002c565934f140e05ac48482350e8e1c8456285d308fe22620c4c43f1569040656283f1153e13e430d400b94ea070428f800b130a2b4c5038101159e0b3448481038d264a14108949f108d04060058ad30382281c07d8a74801729d40e08a0709e204040058acf0382281c03a890923ea02d41bb8313117e35bc4c48d610d12040a080ca9f00162b3c0e08a070ffe29d2005c1c1140e29d40058ac502020ddc45f86c709fa329a080c00b158a0b344848a750382281c27890f10f861f740c48d6f05962a0c0698101153e1ff490f418980162b14166890914ea070450384f1018e02d439b8237131206a407a876d0ee21e3442581eb0a4606240d08e730482194a0d4c2cd12120704503851f042203548f28ab508825132005c2cd121229d40e08a0709e202d40dd800b0f22034c0d4400b8382281c0dd82cd121229d405a823706ee0dc445f8a9f1ade0cbc4c48a9502c6002c0d441c180ea07645698a7503822b3c2eb8243116e2424a8b823d0172070c56291d1222e0c4ca8c87110be217bc4228847109620e44078771085610a443283df227a155401483f70422034442f93990989076653a81d906f222fc00284ef0e62070456781dd02d60b244c493651505077653a8909127241f20ecc4ef03822b3c53a807523ae24220e1c4f109c6281c6b28ac483830b34484823d04860b2c53a8a830172034c920876b0ee243f442581bd15a6545c56284e30a4e1c2415c82910526495c54f41bd8e6250ba0d9c379224d06a61658a82834326246af8a068337518c4e6413d827a52fc54340fb86fa08dc27985d501f61c442e7419989ee3ae208cc735023219ec28192f10df1065e9058b630e01063e5c080770d9104162ec80c71d19014621981270a8a2714296852b00a2330a070c6790e55020e3a08105010e063c31a92db01061c84229840f032e19fc35493fd290e038421e4197831e041404387210c6a4b6c041840f08a6065c36686b101c216620cbc1052709063e31a810508b105b60ce81a3044d032639880c90962064c0b3818f00ea05b40cb83471241065e0bf83cd010a1cc40b688f5032e4e941329149123e4f8c2c5925f1091065e0bf83cd010a1cc43fd8918831f01d4064873102da2444064817f079a02149f440c9867a0324040c18f010223d20c7c2c911e9032619e8731096201b49ca91950c8a211442580ab02ce1f643b880c90422084c0c8812d05da0bd4460835914cd05b62588109272905a6240811b07c2331208ec11d0b8a19a20a3c16b224205e422c40e181c2336a006c3e100190256082915c80cf44840a882cf028e019c2b185e50b7202543814147a6be00960a386e5229e087c2ae82cf0c12009455d415180ea11520a3c075028e19d42294147a2421152050c0a1028d042e05b810a822f18bc08b945f0dc9045e37b81170d6618bc13e8066822f18a40a8827d02a2045c37a86f10c66157437b86cd04c619542dd800722aa04141678901229d0546314850328be11620a4c9391bba052463c414ba9de001a0a1c47d007904fe39a9020827b52ec4bc40a789d2029c563413b8656046416e81170cea04e6359813d000d04668c18c14822f0b74033410380ce0e72080c1b9052648e2077c7850f121e343b880ee81ff086c84b40d9a0ee001a006c287001902b61d28702814f13bc56040a5a25218d400288a881370d0454b409587d2001a047c22b0d964c7a046c64d0c9614d2045c173059d0206166806880ef142432882430e760e4c88f830302960b9a039c0f320f64ad2029c0530dee2452029c1030c5e1bcc12183930cea045a026c19d0336001a005c00b0fc1011e00585aa808b002c10c404380161dda01bc00b0e3100c6029827e80571abc095400b801632a4015402f84924b02005c02f00ee011c01b804d0062002c63994c50086207c6ac87f5027e06842118c13192635741f6808e801700c401b804d005e01dc01685150a22144c1e7804508ce1194005853326320ec2022c077006e01341e7802f005a1454289881f10461fd43f69379075d00c601b804d0056011423b804700ee31bc6a2803100860f3c6078d4b07da025201bc02b0116011401b852d08ee14ac03b802f086615144e280511986112416e8073005600dc0458433008a2714295852d0a8a0144661844905ba01dc0178081005600dc0458433008a2714295852d0a8a0144661844905ba011c03b802f011a00ac01b808b086601144e2852b0a5a15140288cc30892050c16e83cd05a601dc01794cb08463072026cd1d00ee01340458037005e00ac04a84490e9e108c6944095806e0114295802f21aa03fa026c07701160f3402280370a5a0f6c0b6804d1a4a00bc0158423012a34a2046c42318f901160178077008e01142108c76808b011404580370056) (ReplayFast.packedGroup 6 0x13dc00f407fa45a1a5c03f92ba803f27142a2840b23d24c1c113801b003e0682036c06d0125064e5b889b683232bdc22c414b8012052a0c5c3610186003c17d8ede829720ec0a5416b9e4e298a0afc2c105d1055e2e2931482ab174c27795188293006c00a9396811b039c55d407f80fe53bc0468083810601fa046c83b02920924004914f0abe05648cd808d0d15052600483ed035d049665d8124828749441d5413ba21221dc957410f82a6043a049c23d27c6024c0c8413989de41f2070c73109de20c204bc6a5012e057a012c26f1869008e0128735059e03842dd858d0b721a54011845281c30b3c35986ef01c104ce1ae867b0c6a18bc28492c90fe504be064912080630b0c0aa803081930d2c064825a822f0d4433140c9804e0322030c11700c23a3a08ccf5d054a39ba064c24902ae4b0400b834b04ba322c2a1902b068a0d441a5824902ae4b04064801704ba150c29f86a1191605ac6d0811881930d2c064411988b21d2c0c5411780c23dca050c0a1056904261c6822c81932d8c03d40bf94e225d45318a77019229a2020c00b00822b240848ad10e6201d4483823d007e075c05380b9037a040c4238a050f6e216408b82af25064b1414880be820713cc081411795a20de432b4109808201d4084800b0fce1162084c041001603c409d80d681e301d422c40419822141450282512496074c568803f06fa01d44838041020a00fa077c06b06ee065409a80ee810718d404140718d66002a01fcb290292074c038891f021600fc19a81fb133a07c458d80f122422c8a078c1d3018e08cc28f84ad09e23ac42918139109611f43b88e330f9d01c601f8335241e2ca201fc03f00e203c448f91dd165103c6038814903f626740f88b1b01e22c3408c8b2881e301b423787890ee21f3a038cb29165601c43418aef02920dec0fd899d026a050c6084071965607ec03880f1000e53bc35940f182122c34225891f029213d41a68aef06f603c2084c1fb133a052411981f1163612bc90687890ee201d43e7891e80e329cc0fd899d00d601c448f844b161900fe0fd899d029208cc0f88b1b02ca22ec45c8b23095a13c40f28109165634ac3988cf7109221144238133025e1e1c3ec8859241a2ca40c983870d7a230c851835b03720dd444d8eab259a00fc43e410996520794577868916460524278873b03e22c6c0fd899d095a08cca66834d123e045c29192f102122c320f2cb23029213c40f88b1b03f626742568165026a46aa0a4c167165252ac0a48b2b032f14240cb414983da059c59494ab15de07ec4ce81f116364ae4591823b095a149442487870fa607940a4920d068e29cc57d806b2142247c1648ade83cb059c59494ab03ca2bba0f6cb2902ce13bc95c8b22832707c458d81fb133a12b469588490f0e1d040b28b0103262bbc1a6832f240e2bec48f8a73067601ac954419383e22c6c0fd899d095a07b40c9414983f626740f88b1b095a0522100d0b10d4a47f20fec4f521e107ee41d8b2883cb079453941f5904a1f3a0f8cb2901b21a543a086ad0d0652b20f6c33d14e5045e37d81170df907a634a93f881e320ec539899d00d603c20f2c33d165220ec4ce418585120a1c18c40a7830a029c39d8243278213840c280a70f9a11ac0c284e1236208020f0d1cb000d029e2708c11030a138405381a3838e496412186a503f906160c281a306c906160d184e1030a1e7a0d1c4e11821061698d800a827f04fc27e81a311ea059c5388a77030a298c0dfc37b0e621de4947418582ce29c453b928510961dc4423878d10921f4c39881a311ea04fc45a829f251e07a43e782110426034406980cf0006299c02d9403065e53cc0968a6505a206fc4ba8185025e0c5c18a868d04a506fe1a581ae834704fc0b38a71046e0b3453984fd237229da09fc08101d6142c0b38a6f037629c411b84e1053e031c09f87050e1a1ccc0058a730cf6068c42e883d108220e43b88795108a03cc0f28523030e06fa0d1c1bb07e629ac2fe843114ca068c0228163037f20ec4ba41a381a6068a09fca7101d629bc0dd8237116622d4270888d0a4e21244228847109620044158839101e1dc407a80f3151e084c06880d3019e000c5358a610c1207841f88703027e10ac0df811100221fc443a9519059629ca0dfc3a5098a06fc387871114ce125c40a8a6d14e60ee41e0851d14d2177c24c83dd20b504fe1d283f507e21b5c27085c9082a07b426286b9027d07b62e4812d116629c445a81110eaa0044434882703da183422085db14d214cc2a8846909560f8a0f6c05b08b20f3441f875c83c308dc2938847101e493c21486b90b9204fe09f800a83470b2c530409782d6068c0ce809683bf49f4838923a820b1b5c9b5810480bf18bc02f41dd818607648948e8e83b3030c179803c80970764025803d05e23b920ecc1d91f420bec00741d985de1b4a041c0830b51070e002800683830aac30e41a9a252001408f413f8cf63102070c73501c1020e1f6808281fb16f436a40c181fa030203bc67b027d014e029807681b3002406c41a184da08aa0cfc19f07c9062611a925c820342b400340558216248405e88f28017002c5658a75031206a450380bd02022b3c2eb81a1131208cc0e08ad30bce0df427a872f11322b1427b8eb900aa031a0d0c00b159606843cc8ad28343))) (q (q (ReplayFast.packedGroup 6 0x3409b409f801a027a0e4c00d0ec106c60068bd88353003410e41a5801a28aa0cec00d169105be00689a482db00345b04157801a2f1a0a8c00d13ad052600689f0828f00344f5412b801a05ba08ec00d1365045e0068b76820300344b740f7801a2dfa078c00d13c903260068be0814b003407840a1801a27ca03dc503001a02840a8843300f613f47ba9145011502860068151086e01ec5ff815700d30034034407b8d12003433d86850a0603c40a8917325961772032c16706da0dec581839d1659017e0068150808b19ec182401b9e8a16547a6400d808a0014022805f0c6a006c0d4862f023618dc312908b04ba096c0138c8b199a150c0098017090205a47569305001a01944b392c902560b947224065808a01ec032405f803606a43178cc4808b001c16580450e8a026c1f691492242006c0d4862f1cee046c43d850b01421ad4359859d226a029402f81cd039e0a72050c1a90c5e002c02a828518f246947268e53082a392a00dc74500360e349e080051916097412d8541002a218a00dd121008a1d14080895100ae11040038c7918121504206801b02920284a3e409789e207d2031c0d101ed015e0a381e0809b01340ac809701ca03241a28c110e8e015c031811703e5018e0ce824b269e04740d28437086a1704202840100c605b40e481d0822f0d44064811701ca4d3c08d88bf0b8e1d820d2cbff0cd25404113404d8496069402681b0834b06948904241804622fa08ac0d50f49035e38881148047035c33d80231882052c964402381ca18bc011423f95e201020efc36f03bd066e0cd8988846f156ca29415382a608fa046c6090119076632e81d8846708c42cd40d780ce035a019c153006508c6283822e831703140c5801907be014a103c207045f18bc07880678c5e179c31780e500cd02c60588aae82d708cc11a815a810f273c557806b02f50196032808680eb01d40b5419180ea064209ec0750279008e03a8022826701d4099405580ea0152033c07500cd022e03a808a813f01d404f422b80ea0a5a0b8c07502e102a603a80a8845301d4995403380ea00ca112c075125d088603a8c50810b01d4042421f80ea4f5210ec07511c1086e03a88a0843301d444f421780ea24a210ac075126d083e03a892a841b01d4493420980ea24c20fdc07511a107c603a88f883db01d447341e580ea243a0ebc0751199074e03a8920835f01d446a418f80ea248a0c3c07511b1060e03a88e482f701d44a3417980ea23f20bbc075125905be03a893282bb01d4482415b80ea232a0a6c0751289050e03a88ce828301d4475413980ea237a097c07511b5049e03a88d2824701d4471411f80ea242a082c075119103be03a890281d701d446e40c789fe068a052d2ad09b9026e8e590ad000a051a029cde500a6360400380e5084637ca049d08b000d015e03a845280a7014c2d08de9082a3792029d1b11be5011602280530d120402029cc8b008b18d40bc862f073a1cdc166804500a619dc048859f00ae001c01a8c5121da0254913872c80af0014029c045059618bc1ce8d850d861b14114810106a6026c12d80171b410116165862f073a014c39b82cd204235340ad83272a2a05743808d850b3e138423c904321160aec9c893c10c1e001c29f8231088243b48b881770a3239dc0a6805703e64bf44ff916f00aa28d45ca92750716060c022405380a60b349a840898182001a029c11f059a031c3528c3d0ed218bc38080530a0e511c31a80a50dfe1b1c0a190e724a21a241658123010e0ccc9b9843d0125021e064835280cb01942229121068e2e840329121068204bc07589ab010e1114165807512fa1d0c04280ef050e022431a801881130de41bb89cf0a0e0222077c07511ae02e44d191c702821f0c1f98773138e041411a8597011103ae032807501d644841a3894481d701948908347001601948908341025e01ac043d12100ea021c222862f04b6007412e801514621202032c0ef00ca0cd4124816f01d606c2077c07500ca0cd430740b180ea23f44fe8aa9020629a203ec73102710196077806501924522032c18701de01d4587807d215e346c0bd869f0e8a4bfc121862501620194227843b024d01f6043874525fe18bc89981af027a074c1bc836b176a063c03e41d38e8a4bfc188862f0c1a402c1658635201215448269009065a42a479f41af9bda18bc70f82ab0352362a0c3c0ef068e4522077c0ef107603bc1a381e081df03bc03a817913922aa44a0806b147a061c3b78787010e2c2c05a81af0682376a0d7c075128227240358a3d29f62d549908377041e1352077c0ef148105e6064817881df01d44a281af161e01d405a80ef226651343079261068222fc1bb81b901e61db43c686eb175506e603a916281df06bc58787450c5e03bc4e6806b001503be08180b5046e03cc5da800b139a1dc4077884b117e148c3298bac835f03240758006830f1f3c51e4105835e03d206ec0b901c1013e0788bb1257228fc608850301ba2eca00ccff7009e108c74585a10031013e7fb9011020a3a2c20b804f200900f60c3803c820b46c480840eb82f20b3404340dd81ba01d44a140dd807e0df40e980eb01ba04120ccc4f5033106be06980d5166d04664fd9160821b0aac08c4051879a014408641a180520e8a0cac5d71e45024e1f78126803f) (ReplayFast.packedGroup 6 0x4082933f26d602f40cc401b8036060c27e8139045e075c000810503524cfc05e85d709e23ae200dc1d70002041409c80fb0351000606381230002008c0c140018dae00040c681d68003013409c80eb09ca048c0d4801b0cba1d0401694a500021614a1f402d81d6006c32e81230d76013409c8623024e0e240d48733025e1a3c0168243003619740918049003e188c09387410352077c0d781c512a2052c1fc92c906ce0b94837933320a500b62f680468003048c0278049003e03ac00d86610cbe013409c84e5079a08bc10c821b0352122425c882f1066427c09887ed006e10b40f483b902ea01749348b47000200b41d88ea3208207dc785405da06611e47d982f31e0900de0c3804d027203ac0d48733085d006e026813909ca1aec8b0820503521ccc37388970fca46f422d884d0a4248fc1f888950f76082c4478123009e08bc024801f043650041fb83f5030e07a4097848d08ba117c01b85f5028602340eb815b080e0de437482b1024e09e42c480bb04d2006a027c0a5009b4ae40914049a956048a013cc11004e00348c18049004201ac4fa404989ee1384013800d003e0dec005806f00d606e44f3843f009202dc96181eb037604d44f340498f26225c3c5883924763eac0ab4027804e10fc60884e1003e00348c1804906f60ddc5964049801a460c0248bc9016e03543c881bb28562f8a024c00d0092055c05b80d50f2206eca1580c880931cbc11a800d016e174c08a889928562f02013cc1109c20d14128800d2306016c00f804d035600bc0b08027009e015c1bd800b170a2e9c2e990f10d1e1f5443b81850c29009e0378021801a002a00fc01f001a22fa00fc8bf0e82007c024898f004e0794010805d2366212c42d823d0e66008c5798075026e185408c85850cba345ca5293ab0ff62baa02ec027003e22fc01184ef15e5010e02e8062804300fc00fc01f0256009c02088bf004620ec07b84610239007e2eb808b09c2021c12083a10042009c0218241042a08f404583a109c2007c95a943b1092212c38a882b0ee20254391888b0172326464b80f516de116c1098492812b009c0218241042a007c95a884b10b618543b88847101e08f43d88b6528761c548b28b35136e021c0458733012a2dbc0b28495074a1c0c1f880b9084e03d40798555000621d40359272812b0ee494d888a803f0904021808b0742021c2708193117e222c34a928908da03b400f8fe727f21242043c241117e010c02b822f1522021c2c5883b0296472c713408b8086009c00882410429014606b810680231ccc11e91b3102a546405c907d10922114423885123a61c5438885f30be217bc42787d910721edc40782110426033c0688003085210ac1cc83df0aaa019c03f84c507fe09c4406833f00a21e5c16b81b70022192203fd48910060ffa033c255055900462aa83df0732019c02882ad04aa0d5c008807f07fe20243ab88570fd208dc5a3875880ff13149cc887d046d019e406888507fe08dc26240518f660a641564043804e1ccc2ea8043047a01448d991d7102a546408c884723a60dcc2f785530f6e203c05c807d01ba10ac067800307be0ab43d5829880a31b5c27083a10346222a021c04303f6012641d88be8087009c02184ef0baa05fc11d8225032a046445f85850cba1d04a52404389de03ec0a085d527a60cdc687943f1092085c38a85f30bea1f4c0bb818f01ce090c28b81f102c222fc41d91db29ee07ec19a820d030a4f9a018c58b00de006483b8052804f22fc576825b002e09742a18027211600245b18a8b006a00c41e68117041208bc0118351068e2dec4d887a105ca17540358f0906fa036a018c03116aa045c545858b045e2bb40418019006a389c15591291b1d00c65aa80310411009e0038027014900c60378a8a803f11b404e822309b10036890800d25724cfa006c031182210fc1a8834d04a200340b8814b07de11f40749308801b00c4608843f06a209443a3801f01ca33340f9800d05f6322c756400d81ca07cc6668031087e0d441a3834d009204ac0ce811d02da08e406a838902c600343b58043036a07540f181a4809303940f98ccd006210fc1a8834d230600d441f92b903f626b44b089b7046a076c08a4031810609443c1814f25720d448e5834d01ca01248c1933f00621e848e58057009e174c0288f0900ce04f451382e1041d019e1bd837902cd014602785d30e5e05e454389fd154e05ac05b837b113101261a3807e806b009c04d403180a205a2013cc0920ee009c01a806704be42b429f854300d244840188095022608849cb80df0092030412185170116017a060c03500ce009c83b90ad04be14fc2a180310226025489080690d66030407f81cd00be0e740b940ff8d66002c02a81e0806301a4359800b02b205141248d6f01fe42145af80312406073402a933f03c339f475d82851ca501ee119807b04624944a238d650e76090c1af80fd03fd074600287a0831b060c2ea81a882f7015c2ea804e810f08540378a9080af021c4e7805706a22ed2043c18d176a05fc04391cb155e2c440bd834d068e2d6c5c38163228e014c521836b172200740e78baf04a22dca0c6c18d000d073e28f80a4801b003411f404f801a013a0c8c00d032101060068040807f003401f419b801a066a0e6c00d1a91022e006808a826f)) (q (ReplayFast.packedGroup 6 0x28c9cf802b00c1004e002801e8013002400680a4801300d4018838f071a020c0048207211600740028c8b04ba096c0348dbb003e14fc009818b078e316c073822c8063002c33180a5230600d40e68030806f00944604009806a02940068009230605ec331803100150026052918300ae05ec006800b006a081c0148009000a007c1bc8f088063081c0148db3060d00a6014918326d600a412887472782038c018912119160c6c0028061003e00ae0ec802b021a3e8c1548f588057076473182fb1c6100a6018822f005241cc01a802b21ba001c000908b107d00a6015802900bd00c60188243267d00c60d38039006201a416182c521c214fc65491290072069c07182290d8209fc22b809080633f7c99f80990ebd00ae07c80d9006a00ac0e1825a80571684018806905860b1401a8b530026005400b803b00560e3c1c88741006e1e8413f80910a8e2a8c2a44037840e19b403480590002011c048832f0252115a015c03b002e005400985a100d20b0c162820716a600dc000804304ee011412e854100560c840f3840f071a135c113402b80d20b14336802b008f205c00540458076005404882590652023a021c7a104fe02442a3857f0e5a434c2074037806a016412481d1072500c601a8007048601a4162801d071e0744191908b01fa07e2014c70300d1009601281c5267d009601280070052090c4a883430e36054c1b44029804a001c0448ce7049242f41b44025a67e44a40128069057e00941c78201186a0d2c1a086a5266608a40be802906ce02443918477006243540524031a7f2027a014d33306960d04114817d071e01a40af83031b590096012834125261c6c034937b21aa3a9418186d10ece08aa012d2930e36090c3928ea5045a435403480e700bd00461ed83df00e5000600880010142008c0a44001800200440148147047a08bc01f80b9037a040c277807d0bb20384423810100b6033406980d5101e05bc0a884290c120fc40208703032202941dd8007077200940d880c7295603c40d9801e804b31c475a802520b900a6008800d029100460088031008e0004014803713da25b4021872f09ea0df40fe8877112e47ea01bc0110062011c014933f0002042c8c1800d26d625c4a8f80371d721cbc9fa84f713cd00c64cd800d133d00a601485d7002200040348243008a1b5c9b5804913da002c3a3839327d6279c0188373137e071402689d901ce089c21f819f0336198c4e6806f1c4d013639785d7027500c600889ed000200c488d89cd0be610fc4ec4049802200a402285d7000202e400694ab003e0de415887bb112a48ec06389e2808b00dc0068043804627ba01bc9f5230627b2014c011269e266a008c001005202e445288a7016602bc008823d006e268463a85d3037a04643ad95191092212c2a987150be217bc3e9877112ea010c4cf94ab29ee007c4c883390cbe0b548864037800200a405c8036805301a428f805f0052175c0088045039e0ee4381807b000201248d991970cf90126000884b0ee2216c079861500b616141f7404580520044022804913c2013409989de809b22ac01485d7000228b4008823d0e660f346b289db09c62fb40ca907d109e205442288470422033c06880030e2217c42f78839101e131c262842b0aaa01fa024c00109de546c00f94ab13bd011601485d70022000411e81cf009220b4414877110b62114079861523662fb49d7805b0b0a13842ee80448093000401485d70022147c11783cd005a138427784e3008a01ec4f48471009a27d423884030802071ca4a80491d6a122c75784730bba090c41a404d8802147c11789f5292a10cc7518049a9be1772022c51f045e1c0c04683bb008a071c9f2920916fa27d433f92c8808b27a402289e6805b175c516823d0e6646cc0ca907d109e20544238213019e034400187150be217bc3db880f00ce10ac214855500fe0fc405684968053000411e88a5006e268463a85d3037a26d44248847131a20ac407842b08520fc40e783cd005210b438183a50772265c07081190eb6084c06780d10ab61c542f885ef092e0c4c001807e8053000411e8037134206f4425885b0ba61ccc9578994802300a400885d30bae26844cc899f0a3e08bc03b40118052147c000933f021602941e6805f045e49140088167131a13c49008847101e10ac21483f10e0602341dc83e9023633142408555163a06843f49087279610447294011800200b427890cb23ea0ddc008402d8a3e029402f822f12d600b42708b790d8e43044b8402d800249144af88a3079a10b411e87332366065483e8815109e212442387150be217bc10980cf01a2000c415880f085610a42aa83f100fe1c0c1d283b9092e25a2014c51f0002042c05283cd047a1ccc2718bed108a211c4258839101e1dc442d802d02ce228c2eb819520fa488c07a842b0aaa00a438885f10bde084406780d1291500b601680478ba6175c4d080378046267a016c00102162fb4423878d0dd61ccc0dd84e3111a203c99f851f045e10a41f8801b233e0bec73b8c8b1d7d006e00f8035038500060d48001020a006c07581bb006e00b409c80a90e66445c423878d101e075c05e85d700a20654446864108561554088837713a2029201bc01b01d6000408284e709da04e48c18182805b0034091401b83ae006c8c1818d0306) (q (ReplayFast.packedGroup 5 0x1400180a4800b000c009918300ae003417580090196009a001c035003a000c00982eb1a9a322c17580c707de08cc002810f0002230400781ad090500161c787a101c60c6c9b981e71d4a448c12e400380260bac6a68013000600141a883470002322c1758203001d001664580130006002c0028001001e004c17580012252000c12e825b0a86005c173839d002201941bb837914bd004600c8bf9008a108c7e74005871a0bac90a8345005e44bc03c800500d1003e02580110186003c17d8c31050e3662008c053050e31147a14005871a0e3c81d822d07de001412e825b0a7e150400a8ab9145e0a8a005c01305d63534009838d071e002c1758b630241002e90a8351005e01e481d800b24a20492005c2eb1a3e121a001c01305d63534014801305d60c6c1f79073068e43745b1898300ca000c4cf4005a0e64dc2001c03d00a50006010800114e2000c5018041004607bc008872f014e0014a5580c70296007c560840706f24a0c549888f0fb24fb454d80250055001605380010042000c5018243000a00b454d4005804200045388069006200a4020802303de0044397822f06aa0dcc3fc900b112a0edc42d92af15660ee40b94001814e00440018001004200140f680810066007ca55800a806701042ea821f045e0de480784ff224e03ba002c0110002008410f80050006059c01994f70015001e01a8006806700440008021043e001400181670066299c02091b3108a1f64532800302ce004400594ab018e007c9f68a6e8067090c0e28025006e07fc0968033000e0cd49ce8a6d00161d040a5847d2949001602091b31096216ca8d85d5277e007c08c85850cba00140384011800600840188023159a282412180a700222a84016c1c5004a00dc0ff80330125004653b80690052047c02091b310961dc4424882b079a0d540088a8f156e05cc1dc802d157d004653b80b9023d000e01180030042047c0088a768007008402080390022000c53840398082057407d8080806300c401c91cb0012008c0008041016229c40b3813f01020214399919500da02ac0968d8c807300c4004802314d202fca55803a8063003401d80308047008c0054031801229a2008c05f006a02d40c0806901ce182400380f92116001400f803103ba0ddc73140038e6200e49478003016e13cc0df823d037a211c40785d302aa046421580110395011601a8f08804f006402981c9004e053201dc03b269e0154005803b269e460c1e68009008a074c0b381cd031101161e68009007d010e1e68009010900ee1e680a4807308f404b4031871e0422015c01f0486081c5b1825d1a9a15042a18037063e) (ReplayFast.packedGroup 2 0x6c00380e52a1a00d40008005071a004c175801d00760d44021805316c609746a68543006e414c17380c480030014001801305d6002401d83510002010c029803f0b16389c00e8d8f1a9a07046d4400580260bac0028197000a000c004801305d6015c0058d4d010a00dc029836f15fd002e1a88b0e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31522 : (runProg 6 (evenMask 217) (s31522,get4 s31522 0) p31522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h60 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R Z7703 u94 94),(R u1 Z3 1)⟩,⟨(R Z722 u94 94),(R Z5068 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1911,(R Z5988 u94 94),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6845 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z189,Z3847,Z189,Z189⟩,⟨(R Z969 u81 81),(R Z5219 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6168,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3006,(R (R Z6982 u94 94) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u104 Z394 104),(R Z4778 u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1317,(R Z5360 u86 86),Z1317,Z1317⟩,⟨Z2384,(R Z6547 u98 98),Z2384,Z2384⟩,⟨(R Z3228 u94 94),(R Z7133 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z569,(R Z4931 u84 84),Z569,Z569⟩,⟨(R Z1522 u32 32),(R Z5586 u60 60),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2636 113),(R Z6720 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7458,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3701,(R Z7744 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z746 79),(R Z5087 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1942 38),Z6031,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2889 88),(R Z6877 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3975,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5257 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2236 u108 108),(R Z6312 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z7006,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4797 u60 60) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5410 u60 60) u86 86),Z1375,Z1375⟩,⟨(R Z2475 u40 40),Z6587,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3251 127),Z7170,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z602,(R Z4951 u86 86),Z602,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5766 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2694,Z6739,Z2694,Z2694⟩,⟨Z3500,(R Z7585 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7792,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R Z5155 u60 60),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2062 104),Z6072,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2926 49),Z6900,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4415 u60 60),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),(R Z5303 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2316,Z6428,Z2316,Z2316⟩,⟨(R u63 Z3140 63),Z7053,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4864,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u96 Z1421 96),(R Z5504 u60 60),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2526 113),Z6627,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7351 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5001,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z5830 u60 60),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6790,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,(R Z7625 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z150,Z3794,(R Z7847 u108 108),Z150⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5193 u84 84) u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2099,(R Z6128 u94 94),Z2099,Z2099⟩,⟨Z2983,Z6959,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z341 79),Z4748,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1265,(R (R Z5325 u60 60) u86 86),Z1265,Z1265⟩,⟨Z2348,Z6492,Z2348,Z2348⟩,⟨Z3195,Z7099,Z3195,Z3195⟩⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨Z1492,Z5563,Z1492,Z1492⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6688 u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3357,(R Z7423 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z691,Z5046,Z691,Z691⟩,⟨Z1838,(R Z5866 u60 60),Z1838,Z1838⟩,⟨(R Z2800 u102 102),Z6827,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3603,Z7658,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R (R Z7724 u94 94) u108 108),(R u1 Z7 1)⟩,⟨(R u15 Z728 15),(R Z5072 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),Z5996,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6853,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3861,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z990,(R Z5229 u84 84),Z990,Z990⟩,⟨Z2189,(R Z6255 u98 98),Z2189,Z2189⟩,⟨(R u106 Z3010 106),(R Z6988 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z406,(R (R Z4782 u60 60) u84 84),Z406,Z406⟩,⟨(R u82 Z1328 82),(R Z5377 u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u106 Z2393 106),(R Z6555 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3234 63),Z7142,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z581,(R (R Z4935 u60 60) u84 84),Z581,Z581⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u60 60),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2660,Z6725,Z2660,Z2660⟩,⟨Z3436,(R Z7481 u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7759 u98 98) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z751 79),Z5111,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6043,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u88 Z2898 88),Z6882,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z244,Z4081,Z244,Z244⟩,⟨Z1086,(R Z5273 u84 84),Z1086,Z1086⟩,⟨Z2241,Z6344,Z2241,Z2241⟩,⟨Z3112,Z7013,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),Z4814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5415 u60 60) u86 86),Z1382,Z1382⟩,⟨(R Z2479 u40 40),Z6595,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7296 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z612,Z4965,Z612,Z612⟩,⟨Z1773,Z5779,Z1773,Z1773⟩,⟨(R Z2698 u84 84),Z6745,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3510,(R Z7589 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7805,(R u65 Z116 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z5170 u60 60),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2073 104),(R Z6084 u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2935,(R Z6921 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4733,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5307 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2326,Z6444,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z7066,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,Z4877,Z491,Z491⟩,⟨Z1430,Z5518,Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6660,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7361 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),Z5017,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z5837 u60 60),Z1815,Z1815⟩,⟨Z2753,(R Z6807 u94 94),Z2753,Z2753⟩,⟨Z3559,Z7630,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z155,Z3816,Z155,Z155⟩,⟨Z925,(R (R Z5198 u84 84) u86 86),Z925,Z925⟩,⟨(R Z2107 u42 42),Z6136,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6965,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z349,(R Z4752 u86 86),Z349,Z349⟩,⟨(R Z1287 u81 81),(R Z5332 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2356 38),(R Z6503 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z7106,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4915,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5573,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3380,Z7433,Z3380,Z3380⟩⟩,⟨⟨Z695,Z5050,Z695,Z695⟩,⟨(R u104 Z1851 104),(R Z5871 u60 60),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6831 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3632,(R Z7679 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7730 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),(R Z5076 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6860,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1023,(R Z5234 u84 84),Z1023,Z1023⟩,⟨Z2204,Z6272,Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R Z6992 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4786 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5381 u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6563 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7150,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,(R Z4939 u86 86),Z587,Z587⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5671,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R Z2671 u60 60),Z6729,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3455,Z7488,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R Z7763 u98 98),(R u65 Z62 65)⟩,⟨Z758,(R Z5125 u60 60),Z758,Z758⟩,⟨(R Z2002 u40 40),Z6056,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),Z6888,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z255,(R Z4127 u86 86),Z255,Z255⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5287 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2260,(R Z6407 u94 94),Z2260,Z2260⟩,⟨(R Z3120 u108 108),(R Z7027 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z465,Z4822,Z465,Z465⟩,⟨(R Z1392 u95 95),Z5425,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2509 49),(R Z6611 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7321 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4975,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1787,(R Z5786 u60 60),Z1787,Z1787⟩,⟨(R u49 Z2707 49),(R Z6774 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7594 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7812,(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5182,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6092,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6929,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4737,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,(R Z5311 u84 84),Z1235,Z1235⟩,⟨Z2330,(R Z6456 u98 98),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z7072 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z497,(R Z4892 u60 60),Z497,Z497⟩,⟨(R u96 Z1439 96),Z5543,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2542 49),Z6668,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7390 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z669,Z5030,Z669,Z669⟩,⟨Z1821,Z5856,Z1821,Z1821⟩,⟨(R u38 Z2763 38),Z6814,(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3572,(R Z7640 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨Z940,(R (R Z5204 u84 84) u86 86),Z940,Z940⟩,⟨(R u106 Z2115 106),Z6148,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),Z6970,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4764,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1295,(R (R Z5338 u60 60) u86 86),Z1295,Z1295⟩,⟨(R u38 Z2363 38),(R Z6520 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3211,(R (R Z7118 u94 94) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z545 79),(R Z4919 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1508,Z5577,Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6708,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7442 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z706,(R Z5054 u60 60),Z706,Z706⟩,⟨Z1871,(R Z5934 u108 108),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6836 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R (R Z7688 u94 94) u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7738 u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z741 15),(R Z5083 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1932 38),Z6019,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6873,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1049,(R Z5253 u84 84),Z1049,Z1049⟩,⟨Z2229,Z6288,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6998 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,(R Z4793 u86 86),Z429,Z429⟩,⟨Z1366,(R Z5404 u86 86),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6571,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7165 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z591,(R Z4947 u86 86),Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5706,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6735,Z2684,Z2684⟩,⟨Z3462,Z7577,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3733,(R Z7768 u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z763 15),Z5151,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2009 104),(R Z6064 u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6893,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),(R Z4301 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1153 u24 24),(R Z5299 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6412 u98 98),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3124,Z7032,Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),(R Z4836 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1397,Z5468,Z1397,Z1397⟩,⟨(R u49 Z2518 49),Z6619,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7338 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4981,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,Z5824,Z1796,Z1796⟩,⟨(R u113 Z2732 113),(R Z6783 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3530,Z7609,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z139,Z3771,Z7817,Z139⟩,⟨(R u82 Z910 82),(R Z5188 u60 60),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6100,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6936 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4743,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,(R Z5317 u86 86),Z1259,Z1259⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨Z3182,Z7079,Z3182,Z3182⟩⟩,⟨⟨(R u106 Z501 106),(R Z4903 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1470,(R Z5549 u60 60),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6679 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7412 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z683,(R Z5034 u60 60),Z683,Z683⟩,⟨Z1828,(R Z5860 u60 60),Z1828,Z1828⟩,⟨(R u38 Z2773 38),(R Z6818 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3589,(R (R Z7647 u98 98) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z176,Z3832,Z176,Z176⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5210 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2169 106),Z6156,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3002,(R Z6977 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4770 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z5348 u86 86),Z1304,Z1304⟩,⟨Z2377,(R Z6535 u98 98),Z2377,Z2377⟩,⟨Z3224,(R Z7126 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z556 79),(R Z4923 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1518,(R Z5582 u60 60),Z1518,Z1518⟩,⟨(R u113 Z2632 113),Z6715,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3410,(R (R Z7448 u98 98) u108 108),Z3410,Z3410⟩⟩,⟨⟨(R Z718 u94 94),(R Z5058 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6840 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,(R (R Z7695 u94 94) u98 98),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7704 u94 94),(R u1 Z4 1)⟩,⟨(R Z723 u94 94),(R Z5069 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1912,(R Z5991 u98 98),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6846 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3848,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z978,(R (R Z5220 u60 60) u84 84),Z978,Z978⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6244,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u106 Z3007 106),(R Z6983 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4779 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1318,(R (R Z5361 u60 60) u86 86),Z1318,Z1318⟩,⟨(R u106 Z2386 106),(R Z6548 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3229 u94 94),(R Z7134 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z575,(R Z4932 u84 84),Z575,Z575⟩,⟨Z1525,Z5612,Z1525,Z1525⟩,⟨Z2645,(R Z6721 u98 98),Z2645,Z2645⟩,⟨Z3432,Z7459,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z7745 u98 98),Z35⟩,⟨(R u79 Z747 79),(R Z5100 u60 60),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1943 38),Z6032,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2892 88),Z6879,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5269 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),Z6319,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,Z7007,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),Z4799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5412 u86 86),Z1376,Z1376⟩,⟨(R Z2476 u40 40),Z6588,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3253 127),Z7171,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z603,Z4956,Z603,Z603⟩,⟨(R Z1736 u42 42),Z5774,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2695 u84 84),Z6740,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3503,(R Z7586 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7794,(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5156,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2063 104),Z6079,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2927 49),Z6917,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4685 u60 60),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1161 88),(R Z5304 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2317,(R Z6432 u108 108),Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z7055,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z486,Z4865,Z486,Z486⟩,⟨Z1424,(R Z5506 u60 60),Z1424,Z1424⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z7352 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5013,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,Z5831,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z6791,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7626 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z152,Z3797,(R Z7848 u108 108),Z152⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5194 u84 84) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2102,(R Z6131 u98 98),Z2102,Z2102⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6960 u94 94),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4749 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u81 81),(R Z5326 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u38 Z2350 38),(R (R Z6495 u94 94) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,(R Z7102 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),Z4909,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5564 u60 60),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),Z6691,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R Z7424 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z692,Z5047,Z692,Z692⟩,⟨(R Z1839 u40 40),(R Z5868 u60 60),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2801 u86 86),Z6828,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3604,(R Z7662 u108 108),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R (R Z7725 u94 94) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z729 15),(R Z5073 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1919 u102 102),Z5999,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z6854,Z2855,Z2855⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5231 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2191,(R Z6256 u98 98),Z2191,Z2191⟩,⟨Z3013,(R Z6989 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z408 1),(R Z4783 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u82 Z1329 82),(R Z5378 u86 86),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2398 u102 102),(R Z6556 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),Z7143,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z583,(R Z4936 u84 84),Z583,Z583⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5650 u60 60),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2666,(R Z6726 u108 108),Z2666,Z2666⟩,⟨Z3451,(R Z7482 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7760 u98 98) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z753 79),Z5112,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6044,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u104 Z2899 104),Z6883,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z247,Z4097,Z247,Z247⟩,⟨Z1096,(R Z5274 u84 84),Z1096,Z1096⟩,⟨Z2247,Z6348,Z2247,Z2247⟩,⟨Z3115,Z7014,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),Z4816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u95 95),(R Z5416 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u104 Z2494 104),Z6596,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3258 127),(R Z7297 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4969,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1782,(R Z5781 u60 60),Z1782,Z1782⟩,⟨(R Z2699 u84 84),Z6746,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3517,(R Z7591 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7809 u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z791 79),Z5178,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2074 104),Z6087,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2940 113),(R Z6922 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4734 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5308 u60 60) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2327,Z6448,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z7069,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4879,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u96 Z1432 96),(R Z5519 u60 60),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7374,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),Z5018,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨Z2755,(R Z6808 u98 98),Z2755,Z2755⟩,⟨Z3560,Z7632,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z926,(R (R Z5200 u84 84) u86 86),Z926,Z926⟩,⟨(R Z2108 u42 42),Z6139,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6967,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z353,Z4754,Z353,Z353⟩,⟨Z1288,(R Z5334 u86 86),Z1288,Z1288⟩,⟨(R u38 Z2357 38),(R Z6504 u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,(R Z7107 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),Z4916,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1505,Z5574,Z1505,Z1505⟩,⟨(R u49 Z2597 49),Z6700,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R (R Z7434 u94 94) u98 98),Z3392,Z3392⟩⟩,⟨⟨Z696,Z5051,Z696,Z696⟩,⟨Z1854,(R Z5872 u60 60),Z1854,Z1854⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6833 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3633,(R Z7680 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7731 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z5078 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1929 38),(R Z6011 u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2881 u24 24),Z6861,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1025,(R Z5243 u84 84),Z1025,Z1025⟩,⟨Z2212,(R Z6275 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z6993 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4787 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R Z5392 u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6564 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z7151,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z588,(R Z4942 u86 86),Z588,Z588⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5694,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2678,Z6730,Z2678,Z2678⟩,⟨Z3456,(R Z7567 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z7764 u98 98),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z5128,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2004 104),(R Z6059 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),Z6889,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4189 u84 84) u86 86),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1129,(R Z5288 u84 84),Z1129,Z1129⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6408 u94 94),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R Z3121 u108 108),(R Z7028 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z470,Z4823,Z470,Z470⟩,⟨(R Z1393 u95 95),(R Z5429 u60 60),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2511 49),(R Z6612 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z7322 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4976,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1788,Z5787,Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6777,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7595 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7813,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5183,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6095,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6930,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4738,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,(R (R Z5312 u60 60) u84 84),Z1236,Z1236⟩,⟨Z2338,Z6460,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7074,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4894,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1444 u84 84),Z5545,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2543 49),Z6672,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7395,Z3324,Z3324⟩⟩,⟨⟨Z671,Z5031,Z671,Z671⟩,⟨Z1822,Z5857,Z1822,Z1822⟩,⟨(R u38 Z2767 38),Z6815,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3575,(R Z7641 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,⟨Z941,(R (R Z5205 u84 84) u86 86),Z941,Z941⟩,⟨(R u106 Z2116 106),(R Z6151 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2995,(R Z6971 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4766 u60 60),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R Z5339 u86 86),Z1298,Z1298⟩,⟨Z2364,(R Z6524 u94 94),Z2364,Z2364⟩,⟨Z3214,(R Z7120 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4920,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R Z5579 u60 60),Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6711,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7443 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z710,Z5055,Z710,Z710⟩,⟨(R u38 Z1873 38),Z5955,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R Z6837 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R (R Z7689 u94 94) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7739 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R Z5084 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1933 38),Z6020,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6874 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R Z5254 u84 84),Z1064,Z1064⟩,⟨Z2230,Z6292,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z6999 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4794 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5405 u86 86),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6580,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7166 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z593,(R Z4948 u86 86),Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5762,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2685,Z6736,Z2685,Z2685⟩,⟨Z3464,(R (R Z7578 u94 94) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3735,(R Z7788 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z765 15),Z5152,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),Z6067,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),(R Z6896 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4303 u86 86),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1154 u24 24),(R Z5300 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6416,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u63 Z3127 63),Z7034,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4839,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1402,(R Z5471 u60 60),Z1402,Z1402⟩,⟨(R u49 Z2522 49),Z6620,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7341,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4989 u60 60),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1797,(R Z5826 u60 60),Z1797,Z1797⟩,⟨(R u113 Z2733 113),Z6784,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,Z7610,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7835 u108 108),Z141⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5190 u60 60),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6941 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4745,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R Z5319 u86 86),Z1260,Z1260⟩,⟨Z2344,(R Z6476 u108 108),Z2344,Z2344⟩,⟨Z3188,Z7080,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z504 106),(R Z4904 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1471,Z5550,Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R Z6680 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z7413 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z688,Z5042,Z688,Z688⟩,⟨Z1832,Z5863,Z1832,Z1832⟩,⟨Z2775,(R Z6819 u98 98),Z2775,Z2775⟩,⟨Z3591,(R Z7649 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z182,Z3837,Z182,Z182⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5212 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u106 Z2172 106),Z6160,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3003 106),Z6979,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4772 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1307,(R Z5349 u86 86),Z1307,Z1307⟩,⟨Z2378,(R Z6536 u98 98),Z2378,Z2378⟩,⟨(R Z3225 u94 94),(R Z7128 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4925 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z5583,Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6716,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z7450 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z719,(R Z5061 u84 84),Z719,Z719⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6842 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R (R Z7696 u94 94) u98 98),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7709 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R Z5070 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,(R Z5992 u98 98),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R Z6847 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3849,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z979,(R Z5221 u84 84),Z979,Z979⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6248,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z3008 106),(R Z6984 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4780 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u82 Z1322 82),(R Z5374 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2387 106),(R (R Z6551 u98 98) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3232 63),(R Z7135 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,(R Z4933 u84 84),Z579,Z579⟩,⟨(R Z1526 u32 32),(R Z5615 u60 60),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2647,Z6722,Z2647,Z2647⟩,⟨Z3433,Z7465,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z7746 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z5101,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),Z6039,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6880,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4057 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R Z5271 u84 84),Z1084,Z1084⟩,⟨(R Z2238 u108 108),Z6336,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z7011 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z447 65),(R Z4811 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5413 u60 60) u86 86),Z1377,Z1377⟩,⟨Z2477,Z6591,Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z7172,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z605,Z4963,Z605,Z605⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R Z2696 u84 84),(R Z6743 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3505,(R Z7587 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7795,(R u1 Z104 1)⟩,⟨(R u79 Z788 79),Z5166,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),Z6080,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2929 49),Z6919,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4693,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R (R Z5305 u60 60) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7057 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z488,(R Z4866 u60 60),Z488,Z488⟩,⟨(R u96 Z1426 96),Z5511,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2528 113),(R Z6655 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7354 u98 98),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5015,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z5833 u60 60),Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z6792,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,Z7627,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z153,Z3799,Z7852,Z153⟩,⟨Z917,(R (R Z5195 u84 84) u86 86),Z917,Z917⟩,⟨(R Z2104 u42 42),(R Z6132 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2987 u60 60),(R Z6961 u98 98),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z344 79),Z4750,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u81 81),(R Z5327 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2351,(R (R Z6496 u94 94) u98 98),Z2351,Z2351⟩,⟨Z3197,Z7104,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),Z4911,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5565,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6692,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,(R Z7429 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z693,Z5048,Z693,Z693⟩,⟨(R Z1843 u40 40),(R Z5869 u60 60),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6829 u94 94) u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3613,Z7664,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R (R Z7726 u94 94) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z5074 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),Z6000,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6855,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5232 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2192,Z6260,Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z6990 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4784 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1334 82),(R Z5379 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2401,(R Z6559 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3236 63),Z7148,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z585,(R Z4937 u86 86),Z585,Z585⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5651,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2668 u60 60),Z6727,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3452,Z7484,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R (R Z7761 u98 98) u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z755 79),(R Z5113 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6885,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z249,(R Z4116 u60 60),Z249,Z249⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5275 u60 60) u84 84),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2249,Z6404,Z2249,Z2249⟩,⟨(R Z3118 u108 108),Z7015,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,Z4818,Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R Z5417 u60 60) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u104 Z2495 104),Z6600,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7304,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4971,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1783,(R Z5784 u60 60),Z1783,Z1783⟩,⟨Z2700,(R Z6768 u94 94),Z2700,Z2700⟩,⟨Z3519,(R (R Z7592 u98 98) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7810 u108 108),(R u65 Z118 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5179,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2075 104),Z6088,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2943 113),Z6924,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R Z4735 u86 86),Z300,Z300⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5309 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2328,(R Z6452 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z7070,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4889,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u96 Z1433 96),Z5522,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6664,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),(R Z5019 u60 60),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R u38 Z2756 38),Z6810,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3561,(R (R Z7633 u94 94) u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z937,(R (R Z5202 u84 84) u86 86),Z937,Z937⟩,⟨(R u106 Z2110 106),Z6140,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6968,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z364,Z4758,Z364,Z364⟩,⟨Z1291,(R Z5336 u86 86),Z1291,Z1291⟩,⟨Z2358,(R Z6512 u94 94),Z2358,Z2358⟩,⟨Z3201,(R Z7108 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),Z4917,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1506,(R Z5575 u60 60),Z1506,Z1506⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R (R Z7439 u94 94) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z697,(R Z5052 u60 60),Z697,Z697⟩,⟨(R u104 Z1863 104),Z5874,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,(R (R Z6834 u94 94) u108 108),Z2806,Z2806⟩,⟨Z3637,Z7685,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7732 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z736 15),(R Z5080 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1930 38),(R Z6012 u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6862,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1046,(R (R Z5245 u60 60) u84 84),Z1046,Z1046⟩,⟨Z2214,(R Z6276 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4789 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1362,(R Z5393 u86 86),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6567 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z7160,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z589,(R Z4944 u86 86),Z589,Z589⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5700 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,Z6732,Z2679,Z2679⟩,⟨Z3458,(R Z7568 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3730,(R Z7766 u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z760 15),(R Z5136 u60 60),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2006 104),(R Z6060 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6890 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z261,(R (R Z4191 u84 84) u86 86),Z261,Z261⟩,⟨Z1141,(R (R Z5290 u60 60) u84 84),Z1141,Z1141⟩,⟨(R Z2264 u42 42),(R Z6409 u98 98),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3122 u108 108),(R Z7029 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z471,(R Z4824 u60 60),Z471,Z471⟩,⟨Z1394,Z5430,Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7330,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R Z4977 u60 60),Z618,Z618⟩,⟨Z1789,(R Z5788 u60 60),Z1789,Z1789⟩,⟨(R u113 Z2727 113),Z6781,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,(R Z7596 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z7815,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5185 u60 60),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6096,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6933,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4739,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1238,(R Z5313 u86 86),Z1238,Z1238⟩,⟨Z2339,Z6463,Z2339,Z2339⟩,⟨Z3175,(R Z7077 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z499,Z4895,Z499,Z499⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R Z6675 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7397,Z3325,Z3325⟩⟩,⟨⟨Z677,Z5032,Z677,Z677⟩,⟨Z1826,(R Z5858 u60 60),Z1826,Z1826⟩,⟨Z2768,Z6816,Z2768,Z2768⟩,⟨Z3578,(R Z7642 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z960,(R (R (R Z5206 u60 60) u84 84) u86 86),Z960,Z960⟩,⟨Z2135,(R Z6152 u108 108),Z2135,Z2135⟩,⟨(R u106 Z2997 106),(R Z6972 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4768 u84 84) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1300,(R Z5342 u86 86),Z1300,Z1300⟩,⟨(R u38 Z2368 38),(R Z6528 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3217,(R (R Z7123 u94 94) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4921 u84 84) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5580,Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6712,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7444 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z712,(R Z5056 u60 60),Z712,Z712⟩,⟨(R u38 Z1879 38),Z5956,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),(R Z6838 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7740 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R Z5085 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1934 38),Z6023,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2886,(R Z6875 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5255 u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2231,(R Z6308 u94 94),Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R Z7000 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4795 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R (R Z5406 u60 60) u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7167,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z594,(R Z4949 u86 86),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5763,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,(R Z6737 u94 94),Z2687,Z2687⟩,⟨Z3467,(R (R Z7583 u94 94) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z7789 u108 108),Z88⟩,⟨(R u15 Z767 15),Z5153,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,Z6068,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6898,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4311 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 Z1156 88),(R (R Z5301 u60 60) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,Z6419,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4862,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1408,(R Z5486 u60 60),Z1408,Z1408⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4992,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,Z5828,Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z6785,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3533,Z7611,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z147,Z3774,(R Z7844 u108 108),Z147⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5191,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨Z2965,Z6943,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4746,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1262,(R Z5323 u86 86),Z1262,Z1262⟩,⟨Z2345,Z6480,Z2345,Z2345⟩,⟨Z3190,(R Z7096 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u106 Z505 106),(R Z4905 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1490,Z5560,Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R Z6683 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7421,Z3352,Z3352⟩⟩,⟨⟨Z689,Z5043,Z689,Z689⟩,⟨Z1833,(R Z5864 u60 60),Z1833,Z1833⟩,⟨Z2781,(R Z6824 u108 108),Z2781,Z2781⟩,⟨Z3595,(R Z7650 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z185,Z3842,Z185,Z185⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5214 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2181 106),Z6163,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3004,Z6980,Z3004,Z3004⟩⟩,⟨⟨(R u88 Z391 88),(R Z4774 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1309 u18 18),(R (R Z5350 u60 60) u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2380 106),(R Z6539 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3226 u94 94),(R Z7129 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z562,(R Z4927 u84 84),Z562,Z562⟩,⟨Z1520,(R Z5584 u60 60),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6718,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7451 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u94 94),(R Z5063 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1887,Z5980,Z1887,Z1887⟩,⟨(R u127 Z2840 127),(R (R Z6843 u98 98) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,(R (R Z7700 u94 94) u108 108),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7710 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z727 15),(R (R Z5071 u60 60) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,Z5995,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6851 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3854,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z980,(R Z5225 u84 84),Z980,Z980⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6252 u94 94),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3009,(R (R Z6987 u94 94) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4781 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u82 Z1323 82),(R Z5376 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2390,(R (R Z6552 u98 98) u108 108),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z7136 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z580,(R Z4934 u84 84),Z580,Z580⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5616,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,Z6723,Z2654,Z2654⟩,⟨Z3434,(R Z7480 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R Z7747 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z5105,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6040,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u104 Z2897 104),Z6881,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4059 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R Z5272 u84 84),Z1085,Z1085⟩,⟨(R Z2240 u108 108),Z6340,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,Z7012,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z449 65),Z4813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5414 u86 86),Z1381,Z1381⟩,⟨(R Z2478 u40 40),Z6592,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),Z7295,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z608,(R Z4964 u60 60),Z608,Z608⟩,⟨Z1770,(R Z5777 u60 60),Z1770,Z1770⟩,⟨(R Z2697 u84 84),Z6744,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3508,(R Z7588 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7796,(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z5168,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2065 104),(R Z6083 u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),Z6920,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4713 u60 60),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1181 u95 95),(R Z5306 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2319,Z6440,Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7058 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4867,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u96 Z1427 96),Z5515,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2530 113),(R Z6656 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7360 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5016,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R Z5835 u60 60),Z1814,Z1814⟩,⟨Z2750,Z6806,Z2750,Z2750⟩,⟨Z3557,Z7628,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z154,Z3810,Z154,Z154⟩,⟨Z922,(R (R Z5196 u84 84) u86 86),Z922,Z922⟩,⟨(R Z2105 u42 42),Z6135,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6962,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4751 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u81 81),(R Z5330 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2352,(R Z6500 u94 94),Z2352,Z2352⟩,⟨Z3198,Z7105,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4913,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5572,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6695,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3375,Z7432,Z3375,Z3375⟩⟩,⟨⟨Z694,(R Z5049 u60 60),Z694,Z694⟩,⟨(R u104 Z1850 104),Z5870,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6830 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3620,Z7665,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z7728 u94 94),(R u1 Z15 1)⟩,⟨(R u15 Z731 15),(R Z5075 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),Z6007,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6858 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z995 u24 24),(R (R Z5233 u60 60) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨(R u63 Z3037 63),(R Z6991 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4785 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R (R Z5380 u60 60) u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6560 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7149,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z586,(R Z4938 u86 86),Z586,Z586⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5652 u60 60),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2670,Z6728,Z2670,Z2670⟩,⟨Z3454,Z7486,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R (R Z7762 u98 98) u108 108),(R u1 Z44 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z5114,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2001 u40 40),Z6055,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6886,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4125 u86 86),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1100 u24 24),(R Z5276 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2251,(R Z6405 u94 94),Z2251,Z2251⟩,⟨Z3119,Z7025,Z3119,Z3119⟩⟩,⟨⟨Z460,Z4820,Z460,Z460⟩,⟨(R Z1390 u95 95),Z5421,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2503 u108 108),Z6607,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z7305,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4973,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1786,Z5785,Z1786,Z1786⟩,⟨(R u49 Z2706 49),(R Z6769 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7593 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7811 u108 108),(R u65 Z126 65)⟩,⟨(R u79 Z793 79),(R Z5181 u60 60),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6091,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6927 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4736,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5310 u60 60) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2329,(R Z6455 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7071 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z496,Z4890,Z496,Z496⟩,⟨Z1436,(R Z5530 u60 60),Z1436,Z1436⟩,⟨Z2541,Z6667,Z2541,Z2541⟩,⟨Z3320,(R Z7389 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z5020,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z5855 u60 60),Z1820,Z1820⟩,⟨(R u38 Z2761 38),Z6812,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3566,(R (R Z7638 u94 94) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,⟨Z938,(R (R Z5203 u84 84) u86 86),Z938,Z938⟩,⟨(R u106 Z2112 106),Z6147,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,Z6969,Z2992,Z2992⟩⟩,⟨⟨(R Z374 u24 24),Z4760,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1294,(R Z5337 u86 86),Z1294,Z1294⟩,⟨(R u38 Z2362 38),(R (R Z6516 u94 94) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3208,Z7116,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z544 79),Z4918,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1507,Z5576,Z1507,Z1507⟩,⟨(R u49 Z2610 49),Z6704,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7441 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z704,Z5053,Z704,Z704⟩,⟨(R (R Z1868 u98 98) u108 108),Z5930,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2808 63),(R Z6835 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7687,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7736 u98 98) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z739 15),(R Z5082 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1931 38),Z6016,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6872,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1048,(R Z5248 u84 84),Z1048,Z1048⟩,⟨Z2215,Z6280,Z2215,Z2215⟩,⟨(R u127 Z3051 127),(R Z6997 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4791 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5395 u60 60) u86 86),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6568 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z7161,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z590,(R Z4946 u86 86),Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5703 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,Z6733,Z2681,Z2681⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7767 u98 98),(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z5149,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2007 104),(R Z6063 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6891 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4245 u60 60) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1142,(R Z5291 u84 84),Z1142,Z1142⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z6411 u98 98),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R Z3123 u108 108),(R Z7030 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z480,Z4825,Z480,Z480⟩,⟨Z1396,Z5465,Z1396,Z1396⟩,⟨(R u49 Z2515 49),Z6616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7332 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4978,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1791,Z5823,Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R Z6782 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R Z7600 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,Z7816,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5187,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2081 104),Z6099,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2955 113),Z6934,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4741,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1254,(R Z5314 u86 86),Z1254,Z1254⟩,⟨Z2341,Z6464,Z2341,Z2341⟩,⟨Z3177,Z7078,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z500 106),(R Z4899 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1452,Z5548,Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z6676 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7411,Z3326,Z3326⟩⟩,⟨⟨Z682,Z5033,Z682,Z682⟩,⟨Z1827,Z5859,Z1827,Z1827⟩,⟨(R u38 Z2769 38),Z6817,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3581,(R Z7644 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z165,Z3831,Z165,Z165⟩,⟨Z961,(R (R Z5207 u84 84) u86 86),Z961,Z961⟩,⟨(R u106 Z2168 106),Z6155,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2998,Z6974,Z2998,Z2998⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4769 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1301,(R Z5346 u86 86),Z1301,Z1301⟩,⟨(R u106 Z2375 106),(R Z6532 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,(R Z7125 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),(R Z4922 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1517,Z5581,Z1517,Z1517⟩,⟨(R u113 Z2624 113),Z6713,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3405,(R Z7445 u98 98),Z3405,Z3405⟩⟩,⟨⟨Z715,(R (R Z5057 u84 84) u86 86),Z715,Z715⟩,⟨(R u38 Z1880 38),Z5959,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),(R Z6839 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,(R (R Z7694 u94 94) u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R (R Z7743 u98 98) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z5086 u60 60) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1941 38),Z6028,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2888 104),(R Z6876 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3973,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5256 u60 60) u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2235,(R Z6311 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z7004 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4796 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5408 u86 86),Z1371,Z1371⟩,⟨Z2454,(R Z6584 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7168,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z599,(R (R Z4950 u60 60) u86 86),Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5764,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2690,(R Z6738 u98 98),Z2690,Z2690⟩,⟨Z3498,(R Z7584 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R Z7790 u108 108),(R u1 Z89 1)⟩,⟨(R u79 Z785 79),Z5154,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2061 104),Z6071,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),Z6899,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,(R Z4413 u60 60),Z268,Z268⟩,⟨(R u88 Z1158 88),(R Z5302 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,Z6420,Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z7036,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4863,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1418 u60 60),(R Z5497 u60 60),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R (R Z7348 u94 94) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5000 u60 60),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1800,Z5829,Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6788 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z7624 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z149,Z3793,(R Z7846 u108 108),Z149⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5192 u60 60),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z2096,Z6124,Z2096,Z2096⟩,⟨Z2972,Z6945,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z340 79),Z4747,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1264,(R Z5324 u86 86),Z1264,Z1264⟩,⟨Z2347,Z6484,Z2347,Z2347⟩,⟨Z3194,(R Z7097 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z506,Z4906,Z506,Z506⟩,⟨Z1491,Z5562,Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R Z6684 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z7422,Z3353,Z3353⟩⟩,⟨⟨Z690,(R Z5045 u60 60),Z690,Z690⟩,⟨Z1834,Z5865,Z1834,Z1834⟩,⟨Z2790,Z6826,Z2790,Z2790⟩,⟨Z3598,(R Z7655 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3843,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5218 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6164,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u106 Z3005 106),Z6981,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4776 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u82 Z1316 82),(R Z5353 u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u106 Z2381 106),(R Z6540 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3227 u94 94),(R (R Z7132 u98 98) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z565,(R Z4929 u84 84),Z565,Z565⟩,⟨(R Z1521 u32 32),Z5585,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2635 113),Z6719,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7452 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z721 u94 94),(R Z5067 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z6844 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3652,(R Z7702 u94 94),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31522 ok31522)
