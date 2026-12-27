import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 9002812838871671652388) (lf 57349)) (node (lf 1368227) (lf 1117002668415320080) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1117024662405972080) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679251) (lf 801715507710803976) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490004103) (lf 131952334995480) (lf 9002857875967457067046) (lf 13490004103)) (node (lf 11745452175) (lf 136352864600088) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 909804096918732812) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283577) (lf 6789149493632830849036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570256915) (lf 107214598209590) (lf 972875383295377458) (lf 5570256915)) (node (lf 135801968418967) (lf 8855419025868775440412) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 1098983323848310826) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 7969939272735994298380) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 1080983770423492698) (lf 1098981670956924988) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 1116988373153251374) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 118754504335448) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7748479269057321205780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3408249) (lf 9002857874867945439268) (lf 1335443)) (node (lf 12282355879) (lf 9298239956233342550032) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212802) (lf 1080981565829988436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867093) (lf 8117450172732132589576) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 107212853379100) (lf 9002812842170206535722) (lf 13624270987)) (node (lf 1466419) (lf 1135039055815114776) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 846758100181942292) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 765688909446594572) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704491029) (lf 1116999922454822970) (lf 7748515317645549535288) (lf 5704491029)) (node (lf 8120639513) (lf 927843783054671916) (lf 8120639513) (lf 8120639513)) (node (lf 6241820701) (lf 972882535221231672) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 6936714443421567451156) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 109960826650640) (lf 972885278900027460) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 9150512902146787754038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 6567671468958578475016) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 9002902902068126203924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 909817291930681380) (lf 13221568645)) (node (lf 58827026571307) (lf 13422133272) (lf 58827026571307) (lf 58827026571307)) (node (lf 892997) (lf 860264503768612872) (lf 892997) (lf 892997)) (node (lf 8121147479) (lf 1098953083654602760) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771571798154) (lf 10939433004) (lf 945849387484594218) (lf 85771571798154)) (node (lf 4094058533) (lf 7084387479601361141788) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038939215151126) (lf 1098959680724262932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672121417788) (lf 7748461250260765179916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 117661167542358) (lf 9002956965054864048184) (lf 14429905047)) (node (lf 138001394393259) (lf 131954818023468) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752254075040) (lf 945863680263340100) (lf 140752254075040) (lf 140752254075040)) (node (lf 3211529) (lf 747678908983590932) (lf 3211529) (lf 3211529))) (node (node (lf 516123) (lf 9297861653864642740240) (lf 972888577434910794) (lf 516123)) (node (lf 1614019) (lf 1117002671636545600) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 990873289130475540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 107212048072720) (lf 6789167522324991524902) (lf 11208302727)) (node (lf 33538124898317) (lf 1135007169977434136) (lf 33538124898317) (lf 33538124898317)) (node (lf 130855776895174) (lf 74774039224328) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528440393833) (lf 6125057699778824273932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 927837191689322542) (lf 9002839868166017318962) (lf 13892968591)) (node (lf 11363716799950966112292) (lf 1135017067730141212) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526426882133) (lf 1098983323445657636) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056891) (lf 7969876222341210996748) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 1117005968225271886) (lf 9002893916859104002108) (lf 6107389979)) (node (lf 8389107771) (lf 1117024657037197356) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 7969795161945964691476) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 9297978747454954586128) (lf 118754504409176) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 981897981886939214) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 738665112659066888) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 7305676355290286866468) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 7969822192339821985828) (lf 1106053)) (node (lf 3020201989) (lf 9150512881256066826256) (lf 3020201989) (lf 3020201989)) (node (lf 972888033719779464) (lf 981897974504915022) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 138551552344088) (lf 9002893904764476096550) (lf 900799099506311300)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 105012756545548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315284664) (lf 7453232280287582666764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 1098976173398753330) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 837765192095219756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 882810542271004722) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1958079) (lf 972854492306014220) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1117024659922944112) (lf 7969903274725300846660) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 900825490804703286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547813) (lf 120953527591004) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 846758101054357524) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539321) (lf 8117450188125295378468) (lf 872488965)) (node (lf 15503646887) (lf 819740897712504856) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 1117024657037197396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389566549) (lf 891787500258377736) (lf 8389566549) (lf 8389566549))) (node (node (lf 7453250302387237781643) (lf 1116982328255512604) (lf 8117396148228301717546) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 837755296490553372) (lf 3959840787) (lf 3959840787)) (node (lf 64327672078421) (lf 909808494965243924) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315707) (lf 6936777489418304241676) (lf 16846315707) (lf 16846315707))) (node (node (lf 10470203538) (lf 109964250579008) (lf 882806689282687032) (lf 10470203538)) (node (lf 16711622839) (lf 1135009369000722476) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 882810542942093372) (lf 14832853149) (lf 14832853149)) (node (lf 17248952513) (lf 7748371182666264117268) (lf 17248952513) (lf 17248952513))) (node (node (lf 6936696433977169445004) (lf 981863889643962384) (lf 9003002007648207601732) (lf 6936696433977169445004)) (node (lf 11806492703664705568800) (lf 900825491073138746) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621357445551800420) (lf 7305541231908302716936) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 10939293740) (lf 945846088949710884) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 136347495268376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 892941) (lf 860280996443275272) (lf 892941) (lf 892941)) (node (lf 7986667575) (lf 6567707499954620760076) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 119859854393388) (lf 93465736970282) (lf 3154255887)) (node (lf 7852154917) (lf 900825489059872796) (lf 7852154917) (lf 7852154917)) (node (lf 119311441748119) (lf 860290893927120932) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245757) (lf 828739304498331660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759285257) (lf 131954818441328) (lf 9002983986652628320312) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 1080977167783411756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 107759119622212) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 6789167512429386874900) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 927820693310373904) (lf 9003002010946742485066) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8043708263219759530048) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 666607518621007880) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 1098959680724369428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 6936777503711955402790) (lf 11208417415)) (node (lf 59927477723173) (lf 109964048203800) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071970524325265550) (lf 666609717040283660) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305946681) (lf 6936714439023520940044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 981880387217866798) (lf 846774593728774194) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 8855364982673246896156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510676) (lf 860290894061338662) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1007735) (lf 9002893890470824935436) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 117660831105108) (lf 9002920938456868274236) (lf 14698127515)) (node (lf 4362575917) (lf 7084369475098456277038) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 111057654505546) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 9002812830075578630164) (lf 3408159) (lf 3408159))) (node (node (lf 4362346513) (lf 900825488254566416) (lf 1098999263142969436) (lf 4362346513)) (node (lf 127007486189767) (lf 117661166649428) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 6936723444023752441864) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 8117333094534983532580) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 9002839860469435924516) (lf 1597573)) (node (lf 125355399856260) (lf 1080943082922999824) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746287240) (lf 9150548944137946316878) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577880243) (lf 7453331357280361742344) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 972868786225610790) (lf 5033271307)) (node (lf 1433745) (lf 117653516222488) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180837560) (lf 9002758782482003574796) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 7453331383668640809016) (lf 12013756563)) (node (lf 4362543159) (lf 837769590141796396) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 909824987639660594) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 990868891083964428) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 1135043456478969976) (lf 9002920942854914785348) (lf 121506572230797)) (node (lf 516155) (lf 9150449851752004452406) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 134153237332072) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 7969876226739257507860) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7453376408669798318116) (lf 1409392645)) (node (lf 1368201) (lf 927827290380009496) (lf 1368201) (lf 1368201)) (node (lf 614413) (lf 9150566962934502342742) (lf 614413) (lf 614413)) (node (lf 1135043461982863588) (lf 7969939270536971042824) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3020038157) (lf 95668450738220) (lf 7231970447087142141994) (lf 3020038157)) (node (lf 1089973376620322978) (lf 85767544471580) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610133) (lf 972858889748545556) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072701) (lf 7969795157547918180364) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 981891934036115520) (lf 7969903268128231079992) (lf 1237015)) (node (lf 33539064487979) (lf 963875879145439276) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 990895278490615868) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 738671709997269012) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 702640709660016656) (lf 909835983628353606) (lf 8117414155484147122316)) (node (lf 12953526433) (lf 1080973874214862906) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 630578721870413832) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8117513229723985657876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 89619861700624) (lf 972867686713983012) (lf 1105927)) (node (lf 837765199679471754) (lf 109962840096792) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315628045) (lf 882810539452432392) (lf 7315628045) (lf 7315628045)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 138549404860460) (lf 7231952437086679138354) (lf 9731956875)) (node (lf 7852236857) (lf 9150449837458353291292) (lf 7852236857) (lf 7852236857)) (node (lf 135804116164807) (lf 945860936114782244) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224522429) (lf 7453331359479384997900) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 48932092846089) (lf 136352864600131) (lf 1098979471933636664) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 119852807913516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1098986069003329604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 765693307493105684) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 1080943082922672144) (lf 972892975481421906) (lf 1564833)) (node (lf 125907571875973) (lf 1080969471202066496) (lf 125907571875973) (lf 125907571875973)) (node (lf 110016824881924623630630956) (lf 6272631650169745866760) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 13086588952) (lf 9002812839971183280166) (lf 1122313)) (node (lf 11068532865973856010252) (lf 1080969471201902616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 925713) (lf 860280996711710732) (lf 925713) (lf 925713)) (node (lf 113643749955258445950812216) (lf 7748371178268217606156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940489) (lf 1135002774548742190) (lf 9002893911361545863218) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 981870486714220572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 1098983323579875366) (lf 136903762043081) (lf 136903762043081)) (node (lf 974943) (lf 891789699281633292) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 131954482479188) (lf 972880880585080892) (lf 14698111115)) (node (lf 68723839311917) (lf 927851486078681134) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 972892974609006674) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7748461254658811691028) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 8855301925681393827856) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 138551887888468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 6936741458422261956616) (lf 1974385) (lf 1974385)) (node (lf 3277145) (lf 6789203550022498926628) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 7969840206738331500580) (lf 1597575)) (node (lf 10846928735012479320070) (lf 8855401004873196158992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081278475) (lf 9150666037728258162766) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007157) (lf 846751503984590856) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 864780749122306076) (lf 1098969576329019430) (lf 10403029131)) (node (lf 1974465) (lf 1080981565829988376) (lf 1974465) (lf 1974465)) (node (lf 48933972369429) (lf 860280997248581652) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496389) (lf 981886984287633466) (lf 846777891995222072) (lf 15944596496389)) (node (lf 66524816023607) (lf 1080963973643681836) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 105015306715186) (lf 8389369947) (lf 8389369947)) (node (lf 17249050873) (lf 6125057704176870785044) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682645) (lf 783705503086870544) (lf 945863681135755332) (lf 121506840682645)) (node (lf 1564859) (lf 1080973873946427446) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 9002893894868871446548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 1515657) (lf 1116978477548142616) (lf 1515657) (lf 1515657)) (node (lf 7315628107) (lf 9298276023513268551766) (lf 7315628107) (lf 7315628107)) (node (lf 138555110105316) (lf 9002983960264349253640) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86321394720901) (lf 102259078152236) (lf 9002857878166480322602) (lf 86321394720901)) (node (lf 4094107699) (lf 1134992876326191132) (lf 4094107699) (lf 4094107699)) (node (lf 64327135043605) (lf 81370840555540) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 6936804511016068513804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 1135014321366990912) (lf 9002920936257845018680) (lf 12282159251)) (node (lf 103916399648939) (lf 1135012667535654956) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832836769) (lf 891820491177246788) (lf 14832836769) (lf 14832836769)) (node (lf 3293443) (lf 6936723450620822208532) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 702640712344371216) (lf 7969939306820854759498) (lf 270351)) (node (lf 565315) (lf 109964048367680) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 6272559592575707807752) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 8117540251321749930004) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 864780748316999696) (lf 9003001990056021557284) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 927841584031383576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 990896930509520904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 8117234002149041668108) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 878304193596047406) (lf 7969822200036403380274) (lf 11745222795)) (node (lf 4093943829) (lf 963880281889751068) (lf 4093943829) (lf 4093943829)) (node (lf 1108004270019068054) (lf 105014367158308) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872513900345000124) (lf 846753703007846412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 113262784577614) (lf 7969876248729490063420) (lf 1269787)) (node (lf 35738222026781) (lf 1080981565829988396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 108864469827654) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 6936777493816350752788) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 783705505637187600) (lf 1098993765584797778) (lf 1237135)) (node (lf 1026930679425286276) (lf 9150666030031676768320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 7231862342004387381256) (lf 7449960527) (lf 7449960527)) (node (lf 3211601) (lf 6567806592340562624548) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188963496369373188) (lf 102265520603160) (lf 828753598149492774) (lf 1188963496369373188)) (node (lf 11142328850567594852390) (lf 13422460952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 846753702135431180) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554777) (lf 738667311950757900) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 864791194952532022) (lf 7969939293626715226162) (lf 1204243)) (node (lf 135802102669491) (lf 8043744272225569259548) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 8117477196528920117260) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025421) (lf 1080981571400237142) (lf 990895279363031100) (lf 33537051025421)) (node (lf 8389107741) (lf 1135017068938100782) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 828743702544842772) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 109960827142160) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1135024767264325718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657969257) (lf 6936777487219280986120) (lf 8657969257) (lf 8657969257)) (node (lf 3490139) (lf 7969795170742057713700) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 6936804524210208047140) (lf 90119)) (node (lf 1400995) (lf 1135017066924834832) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 1135039060915486832) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852679219) (lf 9002812823478508863496) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907717) (lf 136350381572120) (lf 7748515307749944885286) (lf 9731907717)) (node (lf 16040452267) (lf 138551887888408) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 972854491702034444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641107641) (lf 6936723446222775697420) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 9002983983354093436978) (lf 5570453523)) (node (lf 135801968320663) (lf 9150666010240467468316) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 945832894810177548) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 1117012567442522202) (lf 7969885260326791331908) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 9150666020136072118318) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 1098997064119607384) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 7969840197942238478356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7453367401470543560740) (lf 1597587)) (node (lf 11745419399) (lf 9298275985030361579536) (lf 11745419399) (lf 11745419399)) (node (lf 981897982089117834) (lf 1117010363385823316) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389599349) (lf 882780301003620360) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 6936804527508742930474) (lf 11476885643)) (node (lf 3959873587) (lf 1135043453861691416) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 882810540257738772) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 765688909715030028) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980732527781374738436) (lf 1135009371618508858) (lf 7969876246530466807864) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 102260219002924) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 105015709335608) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105593) (lf 7231862348601457147924) (lf 2105593) (lf 2105593))) (node (node (lf 121506572181645) (lf 927820693310210064) (lf 9002983993249698086980) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 1080963973643927606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 7748542319452104507412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 9002920925262728740900) (lf 10000375941)) (node (lf 58827831877675) (lf 113254932512792) (lf 58827831877675) (lf 58827831877675)) (node (lf 565261) (lf 630578720997998600) (lf 565261) (lf 565261)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 13086916652) (lf 972870985248866346) (lf 85771370446980)) (node (lf 4094058517) (lf 900822190524940316) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038939215052822) (lf 860278799299035172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852565098911132447113276) (lf 7969822179145682452492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 119860190535770) (lf 8117540271112959230008) (lf 963870385950048390)) (node (lf 102816351084699) (lf 136352864600108) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181671584) (lf 972885278027612228) (lf 17181671584) (lf 17181671584)) (node (lf 3293449) (lf 747678909252026388) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 819734300642869264) (lf 9002983996548232970314) (lf 778267)) (node (lf 1630403) (lf 1135017070146060352) (lf 1630403) (lf 1630403)) (node (lf 1126030764498567338) (lf 7453151213295266594824) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195205) (lf 9003001981259928535060) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 6936741474914936373286) (lf 13355786375)) (node (lf 59927477723179) (lf 109963645501464) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813011087502) (lf 1098983321566609416) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528440295513) (lf 6272631652368769122316) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842263877932630150) (lf 95668451049518) (lf 7231970451485188653106) (lf 7600842263877932630150)) (node (lf 11363716799950966112276) (lf 927827290783072284) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 48934106603545) (lf 1098968476817285156) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056887) (lf 8117450174931155845132) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 891816087560699964) (lf 10537361555)) (node (lf 33539064438813) (lf 1135039055815114796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892515) (lf 972888576562495562) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 8117369114535909539860) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 7084387473004291375120) (lf 1098997064119681112) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1080977173689270350) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 738665112927502344) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 7453250307880231714852) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 8117396144929766834212) (lf 1138821)) (node (lf 6778363941) (lf 9298086833846011674640) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 1080977167783460942) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 85764860043292) (lf 9002902911963730853926) (lf 1138699)) (node (lf 131403384971407) (lf 1080977167783411736) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380672499858) (lf 76972794044428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812229816) (lf 8117315066942334484492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 1135014320695902262) (lf 1098976173398786098) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 864786790262095916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241050) (lf 882803389875388466) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153058960071049406) (lf 972854492574449676) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914386186389) (lf 1117024662070427760) (lf 8117477227315245695044) (lf 103914386186389)) (node (lf 138551150198940) (lf 7600923349557583544374) (lf 138551150198940) (lf 138551150198940)) (node (lf 15369543845) (lf 1098999263142862940) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 9002857866071852417044) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 882795693897973796) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 837755296490422296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614469) (lf 1135039055815114836) (lf 614469) (lf 614469)) (node (lf 139104933028083) (lf 7969903241739952013320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 1116999920441557020) (lf 828755796904312874) (lf 1155085)) (node (lf 102816619585683) (lf 864776894657429532) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 945860935041040404) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250203) (lf 7231925394598193938444) (lf 16846250203) (lf 16846250203))) (node (node (lf 10000416900) (lf 927848738507571264) (lf 9002893914660080746552) (lf 10000416900)) (node (lf 16711688377) (lf 109964048203820) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 882808887433527356) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105537) (lf 7969732111551181389844) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 1080943082922508304) (lf 107759388131396) (lf 8117288054694580748428)) (node (lf 12953559225) (lf 7600923351756606799930) (lf 12953559225) (lf 12953559225)) (node (lf 1621361843598311524) (lf 7969624018563054534664) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440955) (lf 909808495837659156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 13423370275) (lf 9002956954059747770404) (lf 13221666949)) (node (lf 102816082649227) (lf 138546786959384) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628101) (lf 860285394489851912) (lf 7315628101) (lf 7315628101)) (node (lf 16712130803) (lf 6789068428839538032652) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 131952334995500) (lf 1098971775352242218) (lf 5301739535)) (node (lf 7852154901) (lf 864776895999770652) (lf 7852154901) (lf 7852154901)) (node (lf 135804250415303) (lf 882810541331480612) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067049149) (lf 9002839847275296391180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 48929945329673) (lf 131954818023491) (lf 990893080339775544) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 1117005965339246636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 107764958199876) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 6936741465019331723284) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 79170474704912) (lf 111057923014730) (lf 1319067)) (node (lf 6778691653) (lf 9150512907644345892928) (lf 6778691653) (lf 6778691653)) (node (lf 68727060930605) (lf 666607518889443336) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 6272640672762163413028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 59926403915789) (lf 927847081589604376) (lf 59926403915789) (lf 59926403915789)) (node (lf 925775) (lf 860277698176778252) (lf 925775) (lf 925775)) (node (lf 66527500640313) (lf 7231862344203410636812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 1080959579020197934) (lf 9002857882564526833714) (lf 9731956877)) (node (lf 30239992635415) (lf 9150512887853136592924) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854937112) (lf 882810541465698342) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1007727) (lf 7453376395475658784780) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 119859854393428) (lf 7969939299124273365052) (lf 12550627475)) (node (lf 4362575901) (lf 7084387489496965791790) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 111063493083210) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 6936804515414115024916) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 7600923328666862616592) (lf 134148204101736) (lf 10805813393)) (node (lf 113812943986823) (lf 119860189937748) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911023) (lf 7969741112153366380552) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 765702103586127908) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7231970443788607258660) (lf 1138823)) (node (lf 1368103) (lf 1116971880478834704) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 7748479262460251439112) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 819744752848519196) (lf 990883184735125542) (lf 2885902347)) (node (lf 1974447) (lf 131948912214040) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 1098955282677751820) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056315) (lf 6567806579146423091212) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 102265520816186) (lf 7748479288848530505784) (lf 14161240211)) (node (lf 3825655833) (lf 864791188308672556) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 945860937054306354) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 76973062553612) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730843) (lf 1135043458626453624) (lf 7969939303522319876164) (lf 121508719730843)) (node (lf 516151) (lf 9298023804341949300790) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 134148204068959) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 8117450179329202356244) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8117459195324550135844) (lf 2483134469)) (node (lf 12416508041) (lf 85767544340504) (lf 12416508041) (lf 12416508041)) (node (lf 6241738821) (lf 9298140915524447191126) (lf 6241738821) (lf 6241738821)) (node (lf 138555110105330) (lf 9002956938666584981512) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3020136461) (lf 100066497314860) (lf 7969840210036866383914) (lf 3020136461)) (node (lf 1089971177395601554) (lf 963856087935975452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 990896931314827284) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 801717706465624076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 8117477220718175928376) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 981890277923356716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 103361341284412) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 9002749779680795328532) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 7084252365015470014480) (lf 9002920943954426413126) (lf 8117414157133615890572)) (node (lf 17248559289) (lf 9298086856935755857978) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 9002641686692668473352) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 945837292588253204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 9002983975657512042532) (lf 1006706695)) (node (lf 1053944579064422562) (lf 95663149137944) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285399777292) (lf 891817738707189768) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16577880279) (lf 7453151215494289850380) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 138551552344108) (lf 7305739413381651562546) (lf 9731956871)) (node (lf 3825508373) (lf 9298023790048298139676) (lf 3825508373) (lf 3825508373)) (node (lf 118211661586583) (lf 972882533879054372) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 7969840193544191967244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84628054144109948558278664) (lf 136352865214584) (lf 1098979471933669432) (lf 84628054144109948558278664)) (node (lf 1548349) (lf 131948912214060) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 909835989198389318) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 765693307761541140) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 1116971880478507024) (lf 9002984000946279481426) (lf 1269911)) (node (lf 125357748953282) (lf 1116998268757901376) (lf 125357748953282) (lf 125357748953282)) (node (lf 1957999) (lf 6567779555349635563528) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 7969741127546529169444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271623) (lf 95668450738200) (lf 6936804525309719674918) (lf 13745036271623)) (node (lf 1433647) (lf 1116998268757737496) (lf 1433647) (lf 1433647)) (node (lf 184725470298128) (lf 860285394758287372) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643491687329514818043960) (lf 7969732107153134878732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715085) (lf 1135014320159031342) (lf 9002902918560800620594) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 1080949679992766492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 860285396771553322) (lf 16711885001) (lf 16711885001)) (node (lf 909407) (lf 9002902897670079692812) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 136352529055828) (lf 972880880853516348) (lf 14698373275)) (node (lf 68723839311901) (lf 109962840408110) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 990907373118521426) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7969822183543728963604) (lf 3195173) (lf 3195173))) (node (node (lf 1581217) (lf 9150449830861283524624) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 981902379933450326) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 7969759126551875895304) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 6936777502612443775012) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 8117414159328276348964) (lf 1204363)) (node (lf 10847144912193109418018) (lf 9150548910053085855760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314800843) (lf 9298239990318203011150) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 9002857859474782650376) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 878307490923020316) (lf 6789203553321033809962) (lf 11476770955)) (node (lf 1974417) (lf 1117010363385823256) (lf 1974417) (lf 1974417)) (node (lf 51132995625029) (lf 860285395295158292) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 7305676342096147333132) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 1080966176089964602) (lf 846777892263657528) (lf 1946361877)) (node (lf 66524279136281) (lf 1116992771199516716) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 97863783407666) (lf 6241869853) (lf 6241869853)) (node (lf 17249050865) (lf 6272631656766815633428) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 819734300642705424) (lf 9002956971651933814852) (lf 103914654638221)) (node (lf 1564855) (lf 1117002670965456950) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 6051162634893771505672) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 7453376399873705295892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 7969903257133114802212) (lf 4630814725)) (node (lf 101166211170440) (lf 1134992876326060056) (lf 101166211170440) (lf 101166211170440)) (node (lf 6241738765) (lf 9298276037806919712880) (lf 6241738765) (lf 6241738765)) (node (lf 2023543) (lf 990866692060708872) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 105564055535660) (lf 882798992701292586) (lf 702640716170477700)) (node (lf 3825623077) (lf 8855220867485170778140) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 105013293449236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658419804) (lf 7231952416195958210572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 113263121031246) (lf 7969939296925250109496) (lf 14429642899)) (node (lf 103916399648923) (lf 113263120072748) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248755873) (lf 891820484734795844) (lf 17248755873) (lf 17248755873)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 7895909104260166680592) (lf 8117513259410799607882) (lf 778273)) (node (lf 581699) (lf 963880284305670208) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 6567707497755597504520) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 972858890352525332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 878307490117713936) (lf 90167202086948) (lf 4765048839)) (node (lf 33538124898341) (lf 100061195714584) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 105012488110088) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 666609717644263436) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 864786796906020910) (lf 8117396152626348228658) (lf 13892706443)) (node (lf 7852236837) (lf 981894680399265820) (lf 7852236837) (lf 7852236837)) (node (lf 1108004270018969750) (lf 90166933577764) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606779068) (lf 9002857861673805905932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 8117450201319434911804) (lf 3959660571)) (node (lf 68723839311931) (lf 1117010363385823276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 108858899685446) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 7084369458605781860368) (lf 1098993765584830546) (lf 1564815)) (node (lf 125357547602052) (lf 9298276011418640646208) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449731119) (lf 7305649318299359805448) (lf 7449731119) (lf 7449731119)) (node (lf 3244369) (lf 6789167521225479897124) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496839159814) (lf 105564055535640) (lf 7231970444888118886438) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 117661166649368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 882810539720867852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 878307492667850806) (lf 945853785531105330) (lf 1812111379)) (node (lf 101717107859607) (lf 8855401011470265925660) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 909832139498405930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 909804097522712588) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 9003002003250161090620) (lf 33537050976269)) (node (lf 68723570745373) (lf 927837186387722286) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1098993765584724050) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 9002839851673342902292) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 963880281084444688) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1080983770759037018) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 7231925392399170682888) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 8117369123332002562084) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 7231952429390097743908) (lf 155655)) (node (lf 1466531) (lf 927820693713305616) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 1135043458961997944) (lf 119310502109321) (lf 119310502109321)) (node (lf 7718199347) (lf 6936804508817045258248) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490004101) (lf 136352529055768) (lf 7969876236634862157862) (lf 13490004101)) (node (lf 11745419407) (lf 113255335444504) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 990896930777956364) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956054201) (lf 7231871351402665394188) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 981891933365026870) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 860290894866645042) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 9002956940865608237068) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 1135026963804553306) (lf 9002902928456405270596) (lf 85837127663780156267462668)) (node (lf 105565801365660) (lf 9298276001523035996206) (lf 105565801365660) (lf 105565801365660)) (node (lf 6778560549) (lf 120959097700444) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 8117414150532183326740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7748515306650433257508) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 85764859985944) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576127045770) (lf 1135024762163740756) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121131093) (lf 9002893888271801679880) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624369291) (lf 1080953531236483100) (lf 7231952432688632627242) (lf 13624369291)) (node (lf 3691405331) (lf 783712100156801052) (lf 3691405331) (lf 3691405331)) (node (lf 64327135158293) (lf 882786897200971796) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 9002776796880513089548) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 8117450199120411656248) (lf 85771907383428)) (node (lf 12953526455) (lf 1080966172666970156) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 105015709368376) (lf 8389369885) (lf 8389369885)) (node (lf 17249018049) (lf 7305649324896429572116) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730837) (lf 79170474541072) (lf 990899677141106756) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1135007169977679926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 6936606350433440595976) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522871) (lf 7969903248337021779988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 7969939285930133831716) (lf 11074117765)) (node (lf 58827831894059) (lf 5637505048) (lf 58827831894059) (lf 58827831894059)) (node (lf 893021) (lf 860268901815189512) (lf 893021) (lf 893021)) (node (lf 7986896951) (lf 6124985642184786214924) (lf 7986896951) (lf 7986896951))) (node (node (lf 85771571798148) (lf 117658683621420) (lf 990885383758381098) (lf 85771571798148)) (node (lf 7852236851) (lf 837755298235498524) (lf 7852236851) (lf 7852236851)) (node (lf 119311441748167) (lf 860285396368900132) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 8117396131735627300876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301641) (lf 119860190797914) (lf 972878681561825336) (lf 31337759301641)) (node (lf 138001260109995) (lf 138551887888428) (lf 138001260109995) (lf 138001260109995)) (node (lf 17181638816) (lf 990899676537126980) (lf 17181638816) (lf 17181638816)) (node (lf 3326217) (lf 9002758786880050085908) (lf 3326217) (lf 3326217))) (node (node (lf 778263) (lf 864770297587662864) (lf 990902975675990090) (lf 778263)) (node (lf 1663171) (lf 927847081992372288) (lf 1663171) (lf 1663171)) (node (lf 7584194667) (lf 7748299118475156291592) (lf 7584194667) (lf 7584194667)) (node (lf 3260741) (lf 81371109064724) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 765703203366191142) (lf 11208351879)) (node (lf 59926403964941) (lf 102260219002904) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855776895118) (lf 1098953083654496264) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077785) (lf 6567779557548658819084) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 107214061338670) (lf 7969840214434912895026) (lf 1187857)) (node (lf 11363716799950965997588) (lf 7896134290838605381660) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 66526426882073) (lf 860285396503117862) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056879) (lf 882782499758440460) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 8117477222917199183932) (lf 10537361547)) (node (lf 68723570860077) (lf 1135043453861691436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 801722104512135188) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 837748701165731856) (lf 1098997064119713880) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 1117005970708299854) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 9002749773083725561864) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 7748398213060121411620) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 828752498369429540) (lf 1204357)) (node (lf 10773348923200854310916) (lf 963849490866536464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972888033719779464) (lf 1135020364117213262) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662515) (lf 828737105475076104) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 89620667007004) (lf 909818391442309158) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1117005965339246616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 105012756578316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1121531563521802424) (lf 747674510937079820) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 864793393975787578) (lf 7231970454783723536440) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 109962840096812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820175514) (lf 891817741525762098) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067577) (lf 9002983962463372509196) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 909834883848290372) (lf 121506572230805)) (node (lf 138551351550108) (lf 864791189650931766) (lf 138551351550108) (lf 138551351550108)) (node (lf 134155788124324) (lf 12818677864) (lf 134155788124324) (lf 134155788124324)) (node (lf 3506477) (lf 7453367392674450538516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 882795694166409252) (lf 2483101701)) (node (lf 1368229) (lf 864776894657298456) (lf 1368229) (lf 1368229)) (node (lf 761931) (lf 1135043453861691476) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 909801898767892488) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 24740957921293) (lf 1134996726765027356) (lf 828755797172748330) (lf 24740957921293)) (node (lf 133603213631667) (lf 109961632120860) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 945837291984273428) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846119099) (lf 7453286323483111211020) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 107215269298240) (lf 7969885253729721565240) (lf 85771907383428)) (node (lf 136352328261814) (lf 927847081589604396) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 909830485197799484) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 8117306064141126238228) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1116971880478343184) (lf 1098986069003403332) (lf 8117414157133615939732)) (node (lf 12953559201) (lf 864793388674187322) (lf 12953559201) (lf 12953559201)) (node (lf 1621361844068098150) (lf 8117197971152999383048) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506491) (lf 9002920916466635718676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 89619861536784) (lf 8117540260117842952228) (lf 13221798021)) (node (lf 129205167055019) (lf 819750793317302296) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241689613) (lf 860288693024784392) (lf 6241689613) (lf 6241689613)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239495) (lf 136350381572140) (lf 1098971775352274986) (lf 3154239495)) (node (lf 4094107685) (lf 7896071240443822080028) (lf 4094107685) (lf 4094107685)) (node (lf 119311441649815) (lf 909832139095752740) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 7231970430594467725324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48932092846101) (lf 131954818703472) (lf 9003002001051137835064) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 1135020364117164076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 107759388057668) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 7969759133148945661972) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 963849490866208784) (lf 1098989367538286666) (lf 1319063)) (node (lf 5704818693) (lf 9298086860234290741312) (lf 5704818693) (lf 5704818693)) (node (lf 7584194605) (lf 9002677715489687502856) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 6936723459416915230756) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 7969795171841569341478) (lf 13356032135)) (node (lf 59927477723149) (lf 105558753935384) (lf 59927477723149) (lf 59927477723149)) (node (lf 647185) (lf 738667311078342668) (lf 647185) (lf 647185)) (node (lf 113643749955258445950943320) (lf 7305649320498383061004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956873) (lf 1116988376039227438) (lf 7969876243231931924530) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 9298086840443081441308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 990896932522786854) (lf 14564384969) (lf 14564384969)) (node (lf 1007711) (lf 8117459182130410602508) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 131948912214051) (lf 945859283089244220) (lf 14698111123)) (node (lf 8389140541) (lf 837765193840148526) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 111057922941002) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 7231952420594004721684) (lf 3473695) (lf 3473695))) (node (node (lf 12953329821) (lf 864770298930003984) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 131954818023508) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040714415) (lf 747672312182259720) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 765702103854563364) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 7305757420083579682852) (lf 1204359)) (node (lf 30239724199943) (lf 1134986279256752144) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 16846315699) (lf 7969840191345168711688) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 878301993364799516) (lf 9003001991155533185062) (lf 5033517067)) (node (lf 16174669969) (lf 136347495596056) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369477) (lf 860277698713649172) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615731) (lf 6789167508031340363788) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 107214866645050) (lf 7969840217733447778360) (lf 14161436819)) (node (lf 8120639543) (lf 109963377033260) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 990896933328093234) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 1098955282677825548) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 702640708586242064) (lf 8117513256112264724548) (lf 88521223348365)) (node (lf 516143) (lf 963880283634581558) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 134153237332076) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 882786897804951572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 891802893152731172) (lf 4630618117)) (node (lf 1515685) (lf 963856087935844376) (lf 1515685) (lf 1515685)) (node (lf 7315480645) (lf 9150666042126304673878) (lf 7315480645) (lf 7315480645)) (node (lf 136355885498596) (lf 8117540244724680163336) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 80999653353768227677749252) (lf 100060054863916) (lf 846770195413827626) (lf 80999653353768227677749252)) (node (lf 1089973376418857106) (lf 1080949679992438812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 990873288258060308) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 801717706734059532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 1116999922857476160) (lf 909828286778523704) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1080969471201902636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 105015977803836) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 6272640663966070390804) (lf 3252619) (lf 3252619))) (node (node (lf 270363) (lf 900805697044971536) (lf 990900776921169990) (lf 270363)) (node (lf 9445602264933595545760) (lf 1080966172667183162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 6051198663690790535176) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 945837292856688660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 990882084955062308) (lf 2617319431)) (node (lf 1053937981793255562) (lf 864791188308672536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 909832137216704520) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 7748299120674179547148) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 819750800632234030) (lf 7453313365971596410930) (lf 11745239183)) (node (lf 7852204069) (lf 927851484870721564) (lf 7852204069) (lf 7852204069)) (node (lf 1108004270019068102) (lf 990896932388569124) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975708) (lf 8117414146134136815628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054252200188107210772) (lf 138551888207996) (lf 7453367414664683094076) (lf 84628054252200188107210772)) (node (lf 4362575931) (lf 136347495596076) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 108864469794886) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 9002776801278559600660) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 1134986279256424464) (lf 990907373990936658) (lf 1269903)) (node (lf 109964384813188) (lf 1135012667535818816) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211023) (lf 6789140484234552836104) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 747687705076613156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271621) (lf 100066497314840) (lf 7231952430489609371686) (lf 13745036271621)) (node (lf 25841409253391) (lf 1135012667535654936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 801717705861644300) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 8117306059743079727116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 837769597188259894) (lf 909824988512075826) (lf 10805715081)) (node (lf 101717107957927) (lf 1116978477548601372) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 860288695306485802) (lf 136354006221000) (lf 136354006221000)) (node (lf 115457138689183988937637950) (lf 7748542315054057996300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 138551552344148) (lf 9002983988851651575868) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 1080973873409556526) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 115455701016658) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 8117396136133673811988) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 9298023783451228373008) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093634) (lf 1080981571735781462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211049) (lf 765686710691774472) (lf 7584211049) (lf 7584211049)) (node (lf 3391835) (lf 7231925407792333471780) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 846766896878944292) (lf 1335435)) (node (lf 10847144907794593103878) (lf 9298122862643030704144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 9298276019115222040654) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306159701) (lf 7748515291257270468616) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624254603) (lf 109964250284060) (lf 6936777505910978658346) (lf 13624254603)) (node (lf 16174817425) (lf 1080983764853276696) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045651) (lf 860288693830090772) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 7969759128750899150860) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1080971125435793466) (lf 9002857885863061717048) (lf 46731190542357)) (node (lf 4362543129) (lf 864793387331960876) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 1098983324385181746) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 6567779561946705330196) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682637) (lf 837748699420622864) (lf 8117540277710028996676) (lf 121506840682637)) (node (lf 1564847) (lf 1135017069474971702) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 7748524305053594992660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 8117477209723059650596) (lf 9463472261)) (node (lf 1400875) (lf 100059182366744) (lf 1400875) (lf 1400875)) (node (lf 7315480589) (lf 107764958093380) (lf 7315480589) (lf 7315480589)) (node (lf 8121147507) (lf 74774039298056) (lf 8121147507) (lf 8121147507))) (node (node (lf 702640716170477700) (lf 13423108140) (lf 891806191956049962) (lf 702640716170477700)) (node (lf 3825623061) (lf 7084369465202851627036) (lf 3825623061) (lf 3825623061)) (node (lf 1761367) (lf 81371108990996) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 7305739392490930634764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 13422460963) (lf 8117513249515194957880) (lf 12282159239)) (node (lf 138001394393267) (lf 13422460972) (lf 138001394393267) (lf 138001394393267)) (node (lf 17181671640) (lf 909834889686761540) (lf 17181671640) (lf 17181671640)) (node (lf 3350935) (lf 7748380189865518874644) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 8855139796094808195088) (lf 945866979670638666) (lf 221207)) (node (lf 614467) (lf 981894682815184960) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 972858890620960788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 109964250185744) (lf 1098968476817358884) (lf 9597689991)) (node (lf 24741897609229) (lf 1080963973643681816) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 74773770788872) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 666609717912698892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 109962841055278) (lf 828760194950823986) (lf 11745222791)) (node (lf 7852236821) (lf 1080973872201596956) (lf 7852236821) (lf 7852236821)) (node (lf 1108003719927611542) (lf 105014367191076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054572732) (lf 7453367388276404027404) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107144219) (lf 981897979403911246) (lf 882808888037507132) (lf 6107144219)) (node (lf 4094124077) (lf 1080983764853276716) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 1098987173548294214) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 7305712375291212873748) (lf 3391773) (lf 3391773))) (node (node (lf 855771900466610318) (lf 819734302656217104) (lf 990910672525819992) (lf 855771900466610318)) (node (lf 1630279) (lf 113263120121934) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 7969732104954111623176) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 6936741473815424745508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188963496839159812) (lf 107215269134360) (lf 7969840207837843128358) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 119860189937688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 882782499154460684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775325369) (lf 6272640659568023879692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422724115) (lf 109964250497078) (lf 9002956961756329164850) (lf 3422724115)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 105014769811498) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 909804097791148044) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 103361341620284) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 963865983540953134) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 990910671653404760) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 7231970434992514236436) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 981894679593959440) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 1117012567778066522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17181843694) (lf 7969795155348894924808) (lf 17181843694) (lf 17181843694)) (node (lf 3514795) (lf 801730900605157412) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 7453313358275015016484) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8043708236831480463376) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 963883575726997582) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490069641) (lf 138549404860440) (lf 882796793678037030) (lf 13490069641)) (node (lf 16040452263) (lf 963883575726948376) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 990868890211549196) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284696) (lf 7305658327697637818380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 1080963977066709046) (lf 97863783481394) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 819750793317302316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 846774592856358962) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2023615) (lf 8117540246923703418892) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 138551351550138) (lf 9150422830154240180278) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443547845) (lf 120953259155548) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 846758100785922068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3506553) (lf 7969876235535350530084) (lf 1089541)) (node (lf 12282290311) (lf 783712100156669976) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173196812426) (lf 1080983764853276756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389566565) (lf 7969885227341442498568) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 7969822195638356869162) (lf 13624500363)) (node (lf 7717969971) (lf 819740897712635932) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076869) (lf 909832138022010900) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315739) (lf 6789203536828359393292) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 109964049014848) (lf 882806689014251576) (lf 85771907383428)) (node (lf 136902151184567) (lf 1116994970222805036) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 101162318291000) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 7453223277486374420500) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730829) (lf 963849490866044944) (lf 990899677409542212) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 9150666024534118629430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 7231754255613330292744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 8117477200926966628372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 8117513238520078680100) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 131948911886360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 761869) (lf 860277697908342792) (lf 761869) (lf 761869)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 119857706909740) (lf 9003001993354556440618) (lf 1171471)) (node (lf 3422855189) (lf 9297996768450533867548) (lf 3422855189) (lf 3422855189)) (node (lf 135804250415315) (lf 860288694903832612) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 828739304229896204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143619751945) (lf 131954818023459) (lf 972878681830260792) (lf 18143619751945)) (node (lf 138001260109979) (lf 113255335444524) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 107764958167108) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 6567806583544469602324) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 109960826814480) (lf 990902975944425546) (lf 778255)) (node (lf 1728707) (lf 7896134310629814681664) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 7969660047360073564168) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 1098959680724336660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 1116982327450206224) (lf 6789203551122010554406) (lf 13355835527)) (node (lf 33538124849165) (lf 1080966172666970136) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855776862350) (lf 860268902083624972) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528306077753) (lf 6789140486433576091660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140957193) (lf 963865988708352046) (lf 846774593460338738) (lf 1140957193)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 860288695038050342) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056863) (lf 882782500026875916) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 909830486070214716) (lf 12550643867)) (node (lf 68723570860061) (lf 6863008546213539004462) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 111063493050442) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 801722104780570644) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 9297996761853464100880) (lf 120953527664732) (lf 4362346521)) (node (lf 118211393167559) (lf 1135020369217814606) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943791) (lf 6567788562548890320904) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 7969759141945038684196) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 828752498637864996) (lf 1335429)) (node (lf 15369281669) (lf 981863889644453904) (lf 15369281669) (lf 15369281669)) (node (lf 118760746303624) (lf 8043744299713359953998) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577880275) (lf 7231970428395444469768) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 85766403620892) (lf 9002956955159259398182) (lf 2885787659)) (node (lf 1581231) (lf 1135020364117164056) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 76973062479884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315055288) (lf 747674511205515276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161207443) (lf 109964250529850) (lf 7305757431078695960632) (lf 14161207443)) (node (lf 1515577) (lf 1080959575597105196) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 909832140035276850) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067569) (lf 990868890815528972) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 1135039060579942512) (lf 909834884116725828) (lf 103914386186381)) (node (lf 532543) (lf 8855301946572114755638) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 7248609375) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 7748515297854340235284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 9002893903664964468772) (lf 4630585349)) (node (lf 1515687) (lf 109961631989784) (lf 1515687) (lf 1515687)) (node (lf 893003) (lf 8855419057754612645974) (lf 893003) (lf 893003)) (node (lf 1135043461982863588) (lf 9002920909869565952008) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 1135014318951071772) (lf 9002839863767970807850) (lf 1946296333)) (node (lf 837769598262853778) (lf 927827290380140572) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 972882532805312532) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298289549712696230074) (lf 7748434228663000907788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10470203524) (lf 963877535526600768) (lf 891813888537444408) (lf 10470203524)) (node (lf 1531963) (lf 105558753935404) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 972880879981101116) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 738671709728833556) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1134986279256260624) (lf 1098986069003436100) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 9298023806540972556346) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098148) (lf 630578721601978376) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522875) (lf 7969939277134040809492) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 734172510832263184) (lf 972867686445547556) (lf 7231862348606289805445)) (node (lf 129204361715851) (lf 837765192095219736) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315431437) (lf 860290892048072712) (lf 7315431437) (lf 7315431437)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 136352529055788) (lf 6936804531906789441586) (lf 5301985295)) (node (lf 4094107669) (lf 8855301932278463594524) (lf 4094107669) (lf 4094107669)) (node (lf 135804250415255) (lf 909817291058266148) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719037) (lf 7305757406889440149516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338296188937) (lf 136352864600099) (lf 101162318364728) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 117653516222508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 1098986074036666436) (lf 942115) (lf 942115)) (node (lf 3326229) (lf 8117333085738890510356) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 981863889644126224) (lf 1098989367538319434) (lf 1319055)) (node (lf 11953940565910645915652) (lf 963875879145603136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389500973) (lf 6125057697579801018376) (lf 8389500973) (lf 8389500973)) (node (lf 3227975) (lf 7231871364596804927524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 10939105304) (lf 801732000385220646) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 963875879145439256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7583948817) (lf 860278797688422412) (lf 7583948817) (lf 7583948817)) (node (lf 113643749955258445950943288) (lf 7453223273088327909388) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 882803390479368242) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 963856087936303132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 91266713640998) (lf 16711885015) (lf 16711885015)) (node (lf 974959) (lf 891789699013197836) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 131948912214083) (lf 9002956967253887303740) (lf 12550627467)) (node (lf 35738221912093) (lf 864786791604420654) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 1098989367538212938) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 7453313349478921994260) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 7896071233846752313360) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 136352864600148) (lf 118210990497927) (lf 118210990497927)) (node (lf 8855513644349823500462) (lf 6789167505832317108232) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178841) (lf 9002776810074652622884) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 7453331372673524531236) (lf 1335431)) (node (lf 56628540203047) (lf 8043744265628499492880) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181295691) (lf 9298140911126400680014) (lf 7181295691) (lf 7181295691)) (node (lf 16309182643) (lf 8117414143935113560072) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 837759151358033948) (lf 1098969576328986662) (lf 9597722763)) (node (lf 1581201) (lf 981902372551442456) (lf 1581201) (lf 1581201)) (node (lf 64327403610195) (lf 860278798225293332) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615723) (lf 6936741460621285212172) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 963872585778118714) (lf 8117414170323392626744) (lf 1220629)) (node (lf 35737953558553) (lf 100061195714604) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 105015306682418) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 1098955282677858316) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 79167790186512) (lf 945863680867319876) (lf 103914654638229)) (node (lf 1581247) (lf 981894682144096310) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 134148204101727) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 882786898073387028) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 891802893421166628) (lf 2483200005)) (node (lf 1351817) (lf 1080949679992307736) (lf 1351817) (lf 1351817)) (node (lf 5033730061) (lf 9298239994716249522262) (lf 5033730061) (lf 5033730061)) (node (lf 138554908754148) (lf 972852293551194120) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321394720907) (lf 102265520603180) (lf 846770195682263082) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 1116978477548273692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 105013293416468) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 9002812825677532119052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 909828287046959160) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 1116998268757737516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248788697) (lf 103361341546556) (lf 17248788697) (lf 17248788697)) (node (lf 3285391) (lf 6567788569145960087572) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 7600761199080276983824) (lf 9003002008747719229510) (lf 270359)) (node (lf 1597507) (lf 927851487286640704) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 6124985639985762959368) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 9002956945263654748180) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 990882085223497764) (lf 4764803079)) (node (lf 1053944578863022218) (lf 109963377033240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302214727) (lf 945860934235734024) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 7748461271151486107698) (lf 13892722831)) (node (lf 7852204053) (lf 109961632448540) (lf 7852204053) (lf 7852204053)) (node (lf 972895731106496662) (lf 990882084351082532) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606975676) (lf 846753702739410956) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210760) (lf 138551888470140) (lf 7748515319844572790844) (lf 84628054252200188107210760)) (node (lf 35738222026797) (lf 138546787287084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 108858631249990) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 6789203541226405904404) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 900815592649768976) (lf 9003002015344788996178) (lf 1564827)) (node (lf 1026930679425286276) (lf 8043744292016778559552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 6936714436824497684488) (lf 7584210991) (lf 7584210991)) (node (lf 3490125) (lf 747687705345048612) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188959098322862084) (lf 107214597963800) (lf 7969822193439333613606) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 113263120072728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 860290892316508172) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 738667311682322444) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720655664502898824) (lf 837769590745808950) (lf 9002920932959310135346) (lf 720655664502898824)) (node (lf 101717107957911) (lf 1134992876326518812) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 846770194809847850) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 7969903243938975268876) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 981902379597906006) (lf 990895279094595644) (lf 1286173)) (node (lf 8389107757) (lf 1117002670428586030) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 115455969452114) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 828743702276407316) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 927851484065415184) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1117010368754810966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194665) (lf 9002776794681489833992) (lf 7584194665) (lf 7584194665)) (node (lf 3440987) (lf 7305712384087305895972) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 846766897147379748) (lf 1597579)) (node (lf 10847144912192639614982) (lf 9150666003643397701648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768011) (lf 981902372551442516) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389566579) (lf 7969876220142187741192) (lf 8389566579) (lf 8389566579))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 801734199408476202) (lf 11476787339)) (node (lf 131954281660560) (lf 1117024657037197336) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 860290892853379092) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 8117333081340843999244) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704458261) (lf 1116994973108994106) (lf 7453367412465659838520) (lf 5704458261)) (node (lf 8120705081) (lf 109963645501484) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 882810542673657912) (lf 8389369941) (lf 8389369941)) (node (lf 17249050817) (lf 6789140490831622602772) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719763613) (lf 864770297587499024) (lf 972885278631592004) (lf 121508719763613)) (node (lf 1581121) (lf 8043708257722201391158) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 6272523563778688778248) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 891794097328144404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 909817291662245924) (lf 10000343173)) (node (lf 32438747504683) (lf 105557411594264) (lf 32438747504683) (lf 32438747504683)) (node (lf 761925) (lf 12818677855) (lf 761925) (lf 761925)) (node (lf 8121147495) (lf 1098953083654569992) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174300680324) (lf 13423370284) (lf 909820590465564714) (lf 79174300680324)) (node (lf 7852204083) (lf 819740899725983772) (lf 7852204083) (lf 7852204083)) (node (lf 48934106587207) (lf 1098983322371915796) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 13423370324) (lf 945857084065988664) (lf 14429642887)) (node (lf 103916399583387) (lf 117661166649388) (lf 103916399583387) (lf 103916399583387)) (node (lf 14765719712) (lf 909834883244310596) (lf 14765719712) (lf 14765719712)) (node (lf 3178761) (lf 7969741118750436147220) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 9150287701274697891856) (lf 9002956974950468698186) (lf 221199)) (node (lf 680003) (lf 1080973874617516096) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 9002983966861419020308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 89619862028304) (lf 1098968476817391652) (lf 10134560903)) (node (lf 59926403964965) (lf 1116992771199516696) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 105012488142856) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 9002677717688710758412) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 109964250431534) (lf 828760195219259442) (lf 13892706439)) (node (lf 7852040213) (lf 1117002669220626460) (lf 7852040213) (lf 7852040213)) (node (lf 1777753) (lf 90167202013220) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 7748515293456293724172) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3959644179) (lf 1080977173353726030) (lf 882808888305942588) (lf 3959644179)) (node (lf 4094124061) (lf 1117012562409111596) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 1098987168514957382) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 7453286327881157722132) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 9003002018643323879512) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 963883583377424462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 8117306057544056471560) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 7231889378995314442276) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731907719) (lf 13423370264) (lf 846767996659007526) (lf 9731907719)) (node (lf 11745452199) (lf 131954818023448) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 909832137485139980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956283609) (lf 6567788564747913576460) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570207763) (lf 927848737836482614) (lf 972875383026942002) (lf 5570207763)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 105014769844266) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 9002920912068589207564) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 1080983768276009050) (lf 1098981670956892220) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 1080959575597416494) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 118754235899992) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 1080973871396290576) (lf 1351843) (lf 1351843)) (node (lf 119310502125765) (lf 1135026966287581274) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990771) (lf 801715507442368520) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 801730900873592868) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p34069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x924197923b0d621acc35a9143222a41dc02381a7018a0e240f8872b0a8948ee2d985f70ba144b60458e0b07aa451c10691310ab6155491e9077887a3b0a690c55b0aaa097c92b923b214d1cee348900924c245242ad855722461cec16f82db05923dcc88a90d902120ad419c90a724a63b0c02181a102491cee0458e0b224649841ea820d22620ef48a485710eee1cec3e383cf086e10cc25c8ec322863dcc02181a324ce049a404c7c1100e0f3c31285aa8e7b188c399c62517e11a460458e0b0b16448c1ea820d226210d48a3468d8d221be434643d5805e00b49389122841b08342ac855507aa0efc89d9147084e13fc22291428a9f1c6c36a43d5841a49848a4857107aa448c2c59009228e112476180470e661de439e87e30a9d1cce8fc826905be030c88a81a11ee5153e2fb85590aaa083421384f724c245242b8855b0ee61ccc40485a90a9616542cb912d20ee01b401280f9088a450c27f913b090212947b981a3018515363f3883f0ea10f561ea843f22850f5693091490a9a08340458e0b07aa1f0c39987410f821cbc3ee854f09ee13fc925913b1ee61804240800508863b0c02181a3017a039403b477b809204b22a7c20d0ab21554213454d897212cc2508f73228644ec085925887ab15c42ac8555079e12cc250925f084d083604e8ec30892451a045d2612292156c2ac85570aa6348410680130036022c1ea854b0a9a153c30086032276436493191230b1640248a3925724de44c4053809d214e3b0c019925d0ee21cbc3bd8783049208c41979077056e0b9c10f805b225a10041fd84d309a20c2a937c42f228d498e106842b2262027493143d587aa451a92cc5590aae128492c526388863b0a1eac20d07aa40242c5926322450f56217913124e6083404e8ec30066029c85385b524c2081c2c6925703ee002c2b885590b2e47e43b8872f0ffe15441dd83d4841b49848a4820d046e49bc80443d5a25a10041ea5273846241da937c55b0ab20b7c1648f7321b200fc0848024a4cf1ddc39d87c7077249848a48571021644ec25083cea4ab00f4937420d8ab615640048015041a495488a92670b16448c01a80391d863dcc0d086390175499e106900900663b0c92a927322294956930914924aa0b6c8045255841a017c02e80091a42162c891803500723b0c7b980f1017606240ca81dc867f0cfc0ee47cb903a2042106c7cb00c241dc106912324ce4952939c05f00ba00246909272a4eb066c077c0ef017549ce07880bb24db066c0c781dca4cf017c02e8015001249848a4855b0aae348416f82db05923dcc88a90d9056a0ce419d90a703ba494c0cb92391d8508360fc9261229215c42ad85550b1640248a3820d04be09a41649267214d1f2e031912d00a200543e5912324da49c62c59008a4db00540288063225a451c3b8872f0ffe1e0c3bd806120ee07e42ca83bb001249848a485710ab6155c10f82e724da429c2da825f0aa2180c86c82b7065e09240478ec324df03c405f47cb8eee1cec3e387710e5e1f2c2ca83bb24c245242b885590aae0f941e784bd0942123489d526d80c644b42ca806120ee1dc4397877b00a207e410e82730ab6155412a526b8b2a49a62fb85a8a4c349848a3526784ae445419c90d8a4cb1f1c39d877723f1498e21a844f2262027476152618b0e1104891525fa28613fc89d525d8ae247e292dc65b02820c2292cd13b09fe123a92bc25f04d6429c04d8ec2a4ab08dc8045253806a07ec12e8585041949462b5855707b5493e30a86ad0569493632d814109b1492e27b84ff22760efc30080ff09010f5e02383d6a4931d5c3fe8826a48f1e7c41f881e825f1a8c2854129825e00340945245813602ea920c3c52481490e91b8124a48317040538424a47f15242d4523d813648ee13f8254a473049400d923701e602ea91bc107020a077291ac5ab244f489c3bd52338bda1192918c5ed08d148be1318fe88dbf0f041ea46dd8dba1bdc36f5207840a481a3c0c73d0f011f4e3bf87fb0fa548b61e083daa4571cbc3e552298f96489e4158806a43f0f0490f4fe38b6a16cc7f147e190561e0a39bc7370fc148962ca83e2a4471ccc40447cd8e661f32910c3c107b11df6416877ca43f161c1ed521d821204b290dc7130ce148469088e76a43320ac3bd521783fe084290ac5970b55484e085812ca423162c772474b90321d2a09fc13b027e0092907c13d027200925c8c1690a150e9e1c783a694e7027c140825894bf0424159463980fe020c01246338c72155c3194a5594be29cc190831514a929ce52f8b91062629ca52fc31f06220c7452f520d84020a24128520b86ba2eb2904d2090926129c8905209a246126c89d520782121834159520582ca05a42135203a40644dc227911ea40710f421b9128a403113c8aa4199831a06640ee51ffa3fe3b642269178a3ff113c2258ed4a3f70bd419651f983ee08328fbd1f923f647da8fecea91cd20b2476d51fba3f6408415d90eaa3f347e416882b9059a40028fdc2bf05aa3fca8fbd1f723f347e416282db1fe147e680882c121c147de80190cf059244728fad1190bee446a8f9c06500d207728f8c04707b547be021812ca3db12542538fb0a3bb47748f68029005a390a8f6d1dd1b6a00cc6cc51dd805600c401b8d9a9e0f3c1c785844d23b93c1e227844b1e0d) (ReplayFast.packedGroup 6 0x1c5c1d352bd8e9a1eea138c3a704e21e2c3dc52b5813a030a40dc7bd10354a5605985cd04e14a0e3ae8752a4eb1d5c3dd525f834e150a91ec5db04f91f1639b87c4a4731a6427d52258f0a1dba423c13502a9211602e805f03b91db6003876c9087072440248418bc217f241fc3e709b520ce08a8617056920c60048015025920262c08808905b010c91c472f805a1cba415d1932569209629892bc887710f421d481d805e4a0a3c1c6a10f0520661ca92948ffb0e3c92f47fb877648923fcc03d24e91efe101923c87530e3c1d4427b872a09ea124c1fb0491091e0fd824687bf0eec1ef43e587760f92178c39305e1087e0fc821e843707e410d421d83f2087210cc1f9043109f61ca827c84ef0e5413b42f387260bca176c39305d90cce1c8833284f30e5413c43a5871e0e921d1c38f07450e861c783a088ff0efc23f43e187760f821f1c3bb07c511ee1df847a89070efc241447d877e11f227ec53109f91ef63df87bc8f5f1efc3d747a58f7e1e923acc7bf0eb107263fe81c88ec71ff43b147d78ffa1f5a3d8c7fd0ff11d363fe874c8eaf1ff43ab47798f621de23a2c7b10e89001e3fd80068e8f1fec3a348179032205a3cac8190f291e2e40c878a8fcb20943f2479d904a1e723f5c8250fd5204e41988308feb20cc3fa47a990661ea23cdc8330f351e264198788900320fc4004739907e1ce23f9c83f0fe51f9e41f87e68f4f20fc3d3479f907e1e7a3f8c8130fe11f6e40e87da8fb320b43ec47ff90561ffa396c82b0e591f7641587dc8deb211c37a483d90821bd2402c8450de9200e42186f4900320f437a4551900215423ffc7ff0aa11dbe40285508edb200c2a841c98ede07223b5c76d03911d9e3b581c88e731d9c0e440078e72001a398c731000d1cb63968006a5a7012c916433587220cd219bc391066d13ee29884fa898314cc26044c38a66130a240c3bf090147b625791eca58f080c96352bb87324aea1ecc3c107b14a7e1cb929ea3e30f048f843db87820f6a955c20325554a861cc92a0a54f0f1c953524b878a492a690c3c51a41493e102924e90230e44408512d878a44b239ac3bb0e694b46023925087af0f041eb428d873a0a32128c20304a10956101825484a7080c12952cf878a47c21e9c3c107a510a61e2842888470f142114421878a108252fc20514bd0c1e1cd830686170e6c185430d87360c32244c3c709110d461cc835086970e641a5434987320d22115c2010455095e1018256a41b027c9064a73840629ca157c205055d0ace10282b289230f1c248448b878e122a1fdc3c307f50c161cd830486130e6c18442b7840a0ada158c20505610ad610282b484b3080c12c43fd87860ff21fcc3c307f10fd61e183f487ef0f0c1fb4425878a1092213c3c5084d123e1e3848e876b0e5c1da5205878a4812961c3c325854a36101928c8e77081439d525b8736496a966c04b243d41860d281288eab20943aa4e819d0241e413290608ed31da40e452cb80720f3a964c55f0c611fb63fe87ec8f4720943d1508f80ca0772841d083211d4b1e140809f04a94b162d08688a58701b42d183fc81bb037406c8024879f0ee41e75193a326125c25884ad1f1d464e8c984a509423e428c9cfaf0972464a36cc6a30a561b62246c3c70919420e9618f3d0972420a961c4a509423cea960c1e306b2056c0c052bf894a46528cbc4b9094a465a3b2c7bf0ec94af60b0869d08ee13ea95dc6a506950f6602083d8a573177c2ee856e9047209441152b7886a113c77f52b59f32468c24c919aa5673f0c8d484a323ad4ac637c86ff0da9123630b848ca55f195c1f684daa11f3d1484784a321114ab67c5916f09464582246c11509194aae1e285c10add4aa60219244869b0e641a647858f621e121edc04d07b54a9e085848ea54b16842ce870aa5470f1c085848ca5431a941a647838e361e0a94fc71f07694a761e3848ca537165402b85ab253301e494bc80d0e871fec3a15185a30a115c8c85295819209f2949c551043e1e04402434f87320d3a948c3990d4a0d3a947c167035d4a362e080a704ad08460ff858904214a2e2bb85aaa51317ac2f3856ea50f07ec0478248a50b1c9c2a25281947226b40568a489df33be49408ee3086a3c42940cef9250210cc77352838aee0f3a940c4391df33bf477c844b1db949fe22390a7888610c48c54def9bde3d240a590a6a4fb1bfc37b868e887710ec21b91a6a4f707fc93d47c78ff61f1a93dc045042149e636986328e9f1f243d8874ea4ef112c2268db0a4e715542ab86aea4e304840c0526f81ae1192933c3970e5607cc1da52638e56150a930c5d7072a032413d525f8e220e9292ec72b03e6151292cc0d701ed495e92b85830afe46ba92bd02d0af640ba177c39305dd083610687c2a4970274211523b827e00940b181dc8f1f20fc3c7523383a2076c07b475d90661d728a2c6a10d3e15ba062c5b90bdd0306060800b018944b604e8424a0ef03849194d21813a109a408c69d02c20cd23c1c5dd0e151d061cc86ad0e151cee30b8115056506ce303856f0c9a18d20d8c1b1039606ca39ac59900b60f92397d1f90d2301dc1eac773041b20b43a0408ba28a022c348823b0116382c348900907aa15c439d91471a4247e43ba873510221dc43978783041a44c42d981f724c2452489690a7012a)) (q (ReplayFast.packedGroup 6 0x311a625d3f5189634e42208d589897312c6658d138882337267dc4ff013a123c21380150aba08aa625c59500ae00b46258d4b19f61dc43bb877324561d0c9118d0d8ff601dc23785a899f70e641cb91f9058e0b046518d29070a09ac0d08c7a9897312c220802d00ae33fc67d922b0ff634343bb874308da01da686c399072e494c16382c1191a32ec6618d3499f700b42ca805707360e5c39f880700f216ac190865f065a3492625cc4b199a35ac21b8ce7191933361cc839d18c7170405382589897113c21a8c4b0136029c63f4c4b87320e7412845b398de4fd41cc839b073a33342a985710aaa155c2c5858704560144009801500c2096415b8c4b0b6635746c88d1d19c2365468083bb0b2a07f401685b504be47e43b8922b0ffe0f9430284bd253a35e22d9c39907360adc1ce82590b6634346628d1719e634641dd859503ee00b42da825f23f21dc491587ff07ca180468945b38e12076c6a985b31b1a119c212842f1acd16ce1dd860303fa0e641ce82590b2a500c91587ff18c61fec67f84550b66109467d5403900e16a416485f719b9318e2ca83bb18c5354e38481db1ab2119c212842f1aa5318e91587ff0ff616dc2da8455084a35aa625cc63188e0b246255401a63616a29ffc5b50ffd4ff6006922c999b333463753fb8e6e1f421eac3d523f14fe64cd8319133d344e25e929d1a2533369fa83990e12076c1cd839d08ce0f6c9168009001600340258047045615742af8425056e4fe42188ca7199a0b1c68753f998ce31cc1638c6aa7ef001c3bb53f587360e749f9c5a300da08aa9f8c55d002608aa9f7c08927db004c05e43df8b2a0f7a9f5c4ff1a414fa603183faa7cf069c1cc839727cb1b4c1c453dd8b0e47c2678c60b0c5d1f2e1cc839b022a185c15b45d18f961742676cbd906362e3a673c399073a4f6a672cb37062e2c6a661c1a10709325e2c5927a98df33b464b8ce519da31bc66183990dfa07440eb839b0e0e0e5c9ee8cf1046a339c1c28a5503561b4c3444cf18e060e6437e839724f60e142c48ce9834e1b52672cce907320e6c16e82c319e233949e2c60d056133b66768cf107360e649af8ce5278a4f941cc839707094f96676839b07324d7c67287030dfa0e5c9f281a50daa0e1a9f2ccf1278b0b146744ced98de330c675c049042131be9e28ce5058e0b041648c9719d233c409481a5034233b4637844d259a33aa9f1c39b072e4f86341832ca7bf068c8f753dd87320e5c1c353db813609429ecc65f06594f5e2ca805707c94f562c383d8a7a70e741cb829ea7a31814081847ea79f00fc9e6c10b02554f2e2c393c9880a0f629e3c6fd0e0e1a229e2c39907360ac49af860d192e0b7c67853a989ca4ea29e1c36d0ff94f063cf87b28c23185430853bf8d361b020c1c0af03c2060a9dec72725bd4eee0f89284a773074c28753b7889e3e429dac1730d5a142a345c7230d154ece06880d300494ec639193aca57b4af41d4526383e6498a9d7c65906194eb60f78540a75707c42a253a9826a190426053a78f461eaa9d2c7790edd4e8e2c283ce85e30c6c099864305e14e869d0914f0cd247aa9d0c6650cd6454a9cfc5cb0d894e760a084dca7371904338416382c606a2853d0a71df14e66089810f03b94e5e8e08f0b086e46828cec5cd0b922d92783cf0723394e5691b9393807e049a9c8c1e706da1c4418e83a4a71f1c4434c851926254e361cc816703b94e2e2948542a713059c1a7538784420a329a0c2550bca4d029c2c5ed01c2119a9c1c197246d4e069af91f6a6ff012c095537d866e0e9c3d487b4a64f0e049934787847e0d5c13787870f161e3c3dc827b0dca0e9a9bdc16725414de63068634a6ef057428b9270a6eb0754963834ea6e700f405d5367a6ce05b4157537180aa087a9b3c73b26ce0ac29b7c5bf04ad4db608d81df03014dae34c86c0a5f74bec0c35369856a493c30b850aa6cf18542855365807e02229b1c2a310214d861518334a6bf0424157535d8282136a9adc2ef0f4a1bd29acc3c7078a1422941d28302f94d5e37b86fb0a1a075423253558eca060a9a9c7650d7d13ee0ae84faa6a3488c2a8534fa4461f0a9a6c13525ed4d2e0f79316a69317841f38466a60f4c1c1d45347a2ea3e0c25c9158a68b010436f53438eaa1edc1d453418b82119299fc29104a94cf6084803f02554cee0b48529035d4ce62aa85650c694cde38085fca66b04740bf5333874e4cc60c1932f8ec61eea31cc16302ca18e291dc0b924754cb60b1816500494cae0b481aea653182c951532782ce4a42992c5870c694c8e329870a8c23184438553218bb609ea947c1ed251d4c7e0249216a63b16ac98dd2230ee54c6635185270db54bbe1b992eea62f1c9c2a153158b0e4882989c3a70d824c4640987b4a61f08fc19b52ed8e3a4bb2986c0470dbd4c2e34e841509f94c261d29307a4ea055a982d20f06154c0e356850ea60304740aa52ff8aae0aca97ec04301794bee3af875502a94be63f9875aa5ef1d743b447658eca20ea74ece9d04d6430a97ac16109f94bce15583048bc7178c2fe52f1826a055a977c711074d4bb60f7852d0a854bae0b4850ca5d3168c1fd52e783aa03da972c15d0a3a4b8e34c84fca5c31ec441c52df83e2150a96ec1730d5a143296dc11d03014b661f384670e0a136a96bc1e325ab) (ReplayFast.packedGroup 6 0x36e42cb85b5244a4a1a23fc00d001600243be847f05be366c3c0c4491bc511fe2ab8571242211fc16f84490b891dbe2ca805707c517161658ffe890316546ac447f8aa615c416f860101fe155c2aa83bf05ba0b5c15982b50f021f543f1880f08fe120425e84f707f6109c3c2859500ae0f8c2d4893d082a1dbc2e290408f0b40dc21e90308f030cbc17387850f024f8c94982f5201e400c94383391fb54a4e1978fd7250e3f3419c8fcaa50f16d41329286a42348441df860125254f9635286d6a7c7165c9b8529385be0b7416b82b3056a39e47348e6705ce0bd419c8e611cc607e42cb80550b6a4a4a908c2cb05be39923bec5570ae2009c006877d1cf636cc908939d858e3ada999c5950b55484673d82d31d96484478b454b8a9649a2908c2d905660ad476d82e705ea0ce47488ea50b2e015412f821f197e47e23bec0ff0aae009c00683bf0892417c72081f705a6454c163910b05b20acc15a918105ce0bd419c9099219a165c02a808f043e1cc63be8730a1970bd41594d798b922fb2687cd151af247ac2248f1498ab07dc013800d058e0b641698d0f221245fc8a882f5056a425c19c8055219631548fc4d799af20b7c82d4d7988920b7c9084d159f8a112472d4d0f858e0acc8844cf385be3782674c65b27393386019802d1b4d32ee0218d790259321663982c118ee32ec642844b191932fe3be877299770e641cb81a527c932ce3058caf89fe4a9a655c715074a327e6628670993332541218c991a120b1c6514c99993e32541218c9918e60b1c6334c9d8e721eca64dc68324f132661cc83971932327464d84b5097234546708d1c993b32641638c9d19660b249f38cbe993b12cc2538cbf195e4f8c15d8c9c994f078c9994c9999ce329c67982c71931329e6558ca719360b7c68e4cab994e0b241638cbe994f329c65593e7086632ca655c43519d1329e6558d0f058e329a655ccab197633a61638d1899a70ba46924cab84be33a464d8d050ee21f742258cb3034e1b4c29784f709fe32ac0818cd29a0b161401d91f899d34f9c163844b1a2933860d393e499a718142404c9f992a090c6698d05058e327a669cc950486334a66ac14b00f1334e16082d91935331e3418632998b1ef44144c958486331466a8cc7192a0b0c6644cd1865a197c2d54cc78486332c6358ce919aa33246638cc507360e5c1628ce127c6334c668940d05460d545c6540d999633241628ce127c6334c6688cc907320e5c5d68369164533460218495094e3342a05c7150ce220a43de83a8a8131c541d44cd5999631ac1cc8397070e0e140d387030dfa1b541cc8397070e1b4c66a844b19b931662aa8c58a80f042c9ef4cd199a233540d1921299d333146358ce9192a0e641cb82b919863322674c2bd19891f263c087c88487090ca038c6b07320e6c1cb935f05621834a0483870e060e6437e839719d20e12a04cce1192a0b74664540787320e6c6c8c2af056200342ab9216996f486410e4243840e33645b68243196e0b7c6808d90a80b003400d80bea80700f404493f7802602fa9f7c03d27dd4fd600693f1803602f26cac00d1af3006c0614d0187320e6c9e24c4785be311a5b6c39b07324d7a3e5c05500f1090e1cc839b26be4fd43e583990736090c6558c6716da12849e28cbe96db0ee4119859707360e5c5b68c4500aa20743e087c32432488c10f928b062a197c1968c9c96db00ec1198597079e1f0c91193f084874fd401d83b90466165c3e581f907320e6c1ce82df055e0ac400d85ff0aca183412c8d011af2128c6ca91f9079e1f043ff824104862db26cac3b9046607e43b887ff0b6a36529fac2a107320e6c9af8c4705be328a9f8c5a90be20e741cb80f1053d494e13591f89ab3015c6ac4d858b2a015c2fb8d6780ee4a5c2d44d5d8cd616aa6acc45707c531fe63f802f005231ea63fcc51006a3102638cc71199a31fa6aac5950b51343602b85951a19354e305929c9a732e2418d8bc09a47039405e4d17811e024467c8ccd1a7931be01783cf041a01da119cc6f045a08ca689c65f14a9340e18d8323162533f61cc839b073a16ce12993f104a108ce2d9823319b333642bc8577199533666a3858519b108ce2d9823318dd1d9e3d1876699f704d49cd8cf5a4920552644c4ff0911316e02b807898b315943184c55811e4fda629c009002a04aa119c23318a631546898c5305920b541178d0298ab332c1648d08846708cc62a4c5780ae052403c4c55988e314c2208d1898a70e641cd839d18970ac4157855f002a08aa623c3990736353c9e28d08846708cc6a38cd91b1a08c462d8c47089e3222623cc47086a359a623d3f51aaa015c01d839b073a333467e825f189647e40048771045648ac6234c4b999a33f412f809d27ea355402b803b045e47e469187770e8601dc03c80e50292112c05e8cb703463612623c55d0b1e44b422a83e28467312c623823304623142119c2330462317a119c43518aa333411985b51a2d08ce21a8c55046617fc3028c5298ab08c462a4c5387360e741188c570896113c62c8cfb188108ce01d83b918a607f41cc876f0ef247e415d825f1a724a3467a82331891314e9fa839b073a163c2ca822b00c2314a69cc70307321c241cd839d1a7215742e1822b0026094269cc399073a097c1298d1784623122623cc4b0462))) (q (q (ReplayFast.packedGroup 6 0xc845ec4ff783ce4c22792d0391e4a0b2c7fb54e181325382a7dd02d1cf210dc82054bda97a40b42218e78a9f305cc1a854c7a98e4104816843320ad53de2258e6aa9eb165c3f194f3a44e16a2a78d2931bc953be279832c85e31c540f382f0a9db0e946628674a9d7188c9cd54398c4650e2a74c06b099a0feaa73c33b056953963aa87a31046522c0aa82cb0ce1538e38686230ce1210e321813310854fb600493eca9c3063c05d54cb8086532aa6fc4e525e1537604c818f018552de00594b6a9b72d0c1918b2a85e30bc49e083a4a9b30c6451e54d780563762a6ac5c91671534e0d380c0a9a34a5c03b54cf8cce4792a66cb570c462d52a65c1a127e34fc409252fb8236077c97d54c9823e2ac2a63d4c7205210e481154c7886a112c81e54c582ce0d32a61c623063e4472594d4c306da0d5459454c3963a0d8459c54c19da210d476654bfa97e408c21e8e6aa97f113c21a8e6ea97b11042248e6aa97710dc76c54b9813602faa5bc013011152d6314862516c952ce8d791cf086e3c5aa58c10d056552be1a7938902de030aa56c02f295701543f194a9a89601daa53c03d017d5296051825490130ee44044cfb89ca33ea642c24319094e7e387939ea4bf07bc92f5491895a5242a51c0f126e5494e0199252a823165ca08526b8ae649aa985c161261552561329494a90704f4a4154a186de4b5aa4fc02d18a9338601d8ce0a71707bc9c552ef83c64bba99dc1ef267520761dc881ca93b0814101949b870e52661c6816706a1525e02392b4a92b023c2da8246a92712bc1e754918b020f3aa47c4ff084d52360d2812ca6bb196c9ae548b8c860bbaa44c5292695521e0f7853ea90b01ac1fb406780ce0772a41c22706155206a408f6105823caaa40c2d905863fe2a3fc12b035551f60f580d303b908762cb821ca8f751ec16482c71f4151ee7ae82df21e551e6a3c910905be3d92a3cc2c9058e3f1a642cc8518f551de30882b4a8eb035c0ee547383ce0552a38c1e303d2079c4ca4af59472047c57a546fa8de048408d8a6ca8df28b408f8acaa8db37746fe82c11c2951ae15182e2a8d317942b754678a86072c0e7850d0e021192a32c1f30e561502a31c0a50a06109aa30c09b04ad517e37d87010da9517638c8686a8b707b41da53fd8916155c9fe43db8b160f6a865c60d219551663068630a8af0684954545586720c22a29d39b0fce207a62bc02b18ad51460d092fca89f0684094544d834604a2a25d2190e7d5126021812aa88f01542d592270439511604d8254a8871d143ea5351a6a216a2a20c49718454ffe0fd857327fd50fe18e943d82aa49d41d2543b8036002c09354398c4a30aaa1bc0550e5d50d614f822f051950ce22b83e2a4d315cc934543195ea02b4509542f8b2e16a2a16c03323f150ae08482b487c7016c2cc83e2a853183415a54278aaa48b2a12d3110d79508e2c4927aa8430ce41c3541f86720e12a0ec10902554c8630686368e9f033c99041238e9e048aa0dc7170745506698886bea82f0f5403e477b82121deaa0ac71d0a5a4eb2a09c6ad02e60d3a989c7110d324c4a974c06d25d150462bb8d5ca81f4e6494e52e783964b9aa06c05b04394f9e3d48334a73b09746fa5293a5260b241658db4a52736ec16f8dd2a44b159412b521186724a3223fc041009611fc2248dca9ca31c843438dbd8e0a17f2687c4f32509343633284e898cf1a8c2834c558af247e22a5c4311c5d11fe23f82df0a951e0639385fc8a970134020878089ef1704213447f8082112472044178ae649ac080d31b23f100160238041009a012c013800d001600241e4858707a2105c00284a5020239042248db282030024005800d004e0014252810108fe3c5c25285711cf6155462a91f90ee6488c2a9854b18aa47e43b8922b0eee1d0c3b992231a1a3bcc1fd84bd0fba03fc24184f7084e10bc77f4c5584be09a47528edb04ae0ce49ce447f8012002c0068027000a129423f844920bd11fe004800b001a009c00284a50aaa15c42248c5523f21ddc3a1874701ce01f403b800308fd3156005826704ba4604866825706720b1c885447f823a01cc05a410181fe155c2b883bf23d6417478a8e3f04d63152002c0051a2902361df8101011a1cb2002c0051b9611246cc40058aae15542b8855308fe10c422480048f0b05a428740059f923cc47d586010f0a109c21287710eee13dc22a922b0fba1d0c3b78f9f07f612f424180e7000a01da49ec71d0dad1e1649e877d85923d9a23fc5550ae2154c72e8e431cbe125c3c2849d1cae1dc43bb87731cb248ac3a1922308fe3434728447f98ce0fe41fd84cd085e394c213850308b614e40ee44178aaa154c013800d00160024687847f0efa105c72e8e431cbe18043c2877124561f746de9031885e394a6dec427084a13dc22a847b0ede12f41fd8e509ab339143f1c59700aa08723c2c5570ae20b6c16491f91c9a392412f87e31c8d105e2ab85550ae2154c1df84491f923cc430081f70f0a3e7c02b84170e7e1dc403b80b123f1105e2ca922b0ffe1dbc20b8455084a3eaa3c2c60107f612f41648f67127a10c43b88fab0fba1e14213493da3f2099c12e8f891ea61f8e19c82b48f0b13dc23d477d877e372c6da8dcd1b3218040fb85570ae20b2416d82d51b7636fc6de82b3056a0bd419783391b6e) (ReplayFast.packedGroup 6 0x3ec67d884a11f2523ee38b83a890ef21dc19188faac6308040ff823aac5f07c492c562d83be4cd240bc8170bf558ae38b85faac531c5c2fd881b25a94f9e0e681d901ed45960f381e3145d1d963b2843f085a45523b2d1650856456a204c3c307821022360c69b02b61d9436050a7a7ce522a3d7c3910c860c5415186f50f4a1ebc77cd48b198b06f419a443b9df2429c21d8451089a463a339ccc50ce5589e2978542ac4b016c10f551f826a547c9cd52db8a464b6aa1ec4e528794f9e9f387a0ac470d7c1b08ad2a5d714a49755621a21a446c21a9110830f046c0c353c38c461c340f4831f2786587e662939aac3b079c0ef89b2ac0f3dac86782c720055766b038024a11f1c24aec908f0455586e1908a68ac33045424756178a4e1b52b0ad61513e60c844cf5615863a0c7c4d6550faa1e1512a76c643063253b29fcc03d0111277e4ef93f906460c6c4ed49df93e626b418b89deac27188c3128a14ac23072c2a1560f8e2a1c4c4f8560d83de15121eac3d500f10fae007801d017901be1f5806eac170734185487791f60c6443b56099e5600cc72b56078e1254860869520ac0b453c763844f224d580e38b83a4ac031c541d242ed82660bb2affc59b07f957f621b8f968b8b171479855fb8c1a0acaaa1c0d708c52bd6aa18af4a9db1c54a7655f98c82327a676ca5d063229c25d3cba719d9576603495d89f773eec82755f7a3460b2487655f589ce13945f455f394f229ec2708a80abd3154caf455f185864382af7d11d1ed60b2c86755ed8e2a079c67d5543aa86048454a55b98f361ed25cac13502662e52abfcd032afd2b1e1aa836b06da2b1aa1ec1352879061e1b595b9265e061aaf5c10923dd57a62aa85eea9870db4a6155a58ac25692aecc7090e021becaec55e78b721092af2c099012e0772af1c04701755786004800b01c5577e088833b055d57762dd8254abb7028c0ee55d9a54a08aaaebc189018557562b6848eaba716e489655d18012004c06155c186365702ae7c1cd061157362dd8252ab970dbc08e852129fd57263f687baab8f04d4320958d89ce0c84ac64cf599ea19d2ae2cbb9023a2b22aacc0b32ab1570638695c0957f046c08f8abeab87139cac655c183be139c08e86212b615396099864329c923ee43e831b11f556fe1b59376ab7b0c4c58955bb86fe2c92adcc1e306d60e92adbc55f0aca17baadac11b06d653fa41ec53526161a7441e54ff83be53fc1d24b51968e10545a855b3823a079c1b985230ffa53fe3db87bb0eaa1d8ca7f55b18266190caad55af839a1362ad6c36b06aa2aa2ad5c63123ed52961a594a5069956a6ad0830c993f0c8c9c88623193d55c62919570ab4f069436a55a58ace17ba938c15b06be49c2ad1c4f3275556860e98350ab3f11d49d4559d84020814183559b8b765112a7fd4ff02a920f63fa883c8d2300b4348949ea8d317a4a345599956a0dcc5b155978e1a188433854bba2ce52ec8af55959f6a12547cb55938022007c061559186f22aaa924d24928e5563e5a18a4109ce2cf2a1ec1e72879563608f86252ab550f608d836b28794cc699883a4ab172cac18b8b149a070f1c1e184d499cb340c6725589840a0f1c30b856eab0f014c03b487190de21c42b748cf919a233c2b755858322030aac1c2dd20a556061658ff8948b53245228121144955fe09f84daa76f182c31a46779f7a4edc72b46738cee1b8c339557d801208aaabdc35b0d3655e631086beaaef1144770547f89b651fc26a5575813e0952ab9d29d0a1d1cce3998c04aae31afc3b2c765030155be09a8ff6aadb18a47e4556b8f521da2ab4c82310265522ab3c51f0c521b12aa4c6232a9155963d182eeaac70c7c1908a3eaa471c343109522aac302cc1bd811d2aad557e08e8184aabb14ac9755531aa6219c2aadccf50ce155661ba870d0c46555e2e78525030a1d943625555815e2ab2aa9c01b002a038aaa8c4ed2509553e0a0830caa9b04dc260554582365512aa5c62119f5551608f8af2aa771bec382953aa993046ca64547b864e1a22a3cd47928f6551482e54f180ae4f5ca21d44300ed4a4e94994f0aa931af43748670aa8f046c0aa554585960b7c7fe554382362bd2aa0c477098154fe60084e717d92e9e1918317174d54f60f59474aa7713cc343547f8276123a0b2c01b02ca51faa9cc1d3061954de099948a8a0f1434283816d25394a0e08d9282aa6b49d4a3955338c82130aa98c813104151eea3c8f2e9e4b51ec792528383be4a0c0aa552f8a4e1432a96c7fd26224daaa95c375159d54a602b94d11aa9549e91b8142aa4b0d0c0ee55238a3e1b12a0bc02d282d548608881dca407035c901551fa492055a901c099013a51d4a7484628d73480c7648ebb086a3afa35ac6b90d6a4532a8ec17302d6123aa8dc02d293e015c3485519900e4864a065517807600cc773551582820c2aa89c4ef0d1d32de65b8770aa2300540444775805a00cc6d845d18ba21dd2a06c5992819543e0e684daaa1b07342a2550ba3963c4c21b91aaaa133cfc163906c9f773eec16390fea9cf0444a73550783c60dcc3fe5505a3c23c24227919eaa07372c1638e009bcf0b1c6f35293840e4a4c6e682c71c0537fe6ff8dc8830b06140da8186aa0300dc8fc4dff858e37faa7fc1bd030153f61648eb4a613069c1c6503994e2)) (q (ReplayFast.packedGroup 6 0x348ab6bc40326c95b562fb8d489b27120c23d80bd094a364a9f8c5370bf932be299866509d212c424b8ca5195e35026cbc0e50181364e0218ca49b1703bc6a28d83888a3532671c09d008602fa61fc09d017d03be0778c3e992711046c44c3f888210fc6c440ef8886338c23e855b0ab215542b88d831b1612843e2847b004e00bc01c87df0f9a0f7c220842b197a356c61f8c611ada068c649809d225a009408280ee9b1714442aa8441085631926c1c441191d35ee02193f09adf501c6544d5f83464bf26a8c4b9198134ae27f842b1ad1338e2208d8e998314d4298853317d6302460f83e709da101a649c5350a66014403183e11ab51f1625083cf0f8a11ea632cd89191e35b49f58d7688f714c4299860108f51f5607893ee81df00f4690845b013a140c07781dc8907068c0d38ca505ba34aa07cc6010a6214cc24180f901fe4f7c65244eb813a009223ec47d1aa211046cb447d88fa365c224930d192511f6b748c651b265b746608d6f1af611f46c183ff2dce357c3ea84eb00ae1d1491680471926039cb6b44eb8ae2162c67196d51b2d11f6299814b093213ac23e87ef8fba1fba6b7d6df0aaa365c2248445085e324c6c593eb1add5b7eb6f91f119255ba6020922d1b265b7466085551b2e1124222842f1926362c6b793eb1af65ba49a256eb81e202f2b74c4050802360c6af849907be4fec23e43df8a6a14cc1ef447d8a6214cc07f847cadcf14cc20283ff18ca4f5c6af56e58646556ab71c7270a795b863938840adbb5b84b6e8d6eadc310bc6cb56ddadbe5b7464956df8892365ab6ec09d2dba068c6c584451b2d5b76b6e8d510096030ab6ec42b1ade110c21f8c931b165b6e02181a32569057e3f080930492057c39656d98cd616bab6bc02900ed5b563ea922b0ef2201ca4f85cd1aa95b4e2c59216ada3149c93156cf8c5618b4a3456cd8736194438544f7814e13dab62c06d2d895b2e39385e10a86073c23356c9801e007405f56c7a3e608aab5fd6bf05be0b247ad555581625552b62c5a307f15b0e3118b42ad83195c26d536f86824dbab5fcf2305963fd2b5ec61105611cce39986290c462fbab5dcfc11f2e10cc7d5460f8c26183c38556b9a4523552b5bc6090c0e1c2ab0fc1e90e2a587c1d456b58b1218dab59c6a506a15ac634c85150d755abe1b883a6a47b033c91e454d823a138c0aa854d09815ab60c096ab8eba1ed41d051498c9a192c2b7513ba27645242509122ad5319042728674907f0f9c41f96a783b2119ab52c1350c821c541d487b70eaa1fac4119473275212943385533826a1394a995695853e03842f69694a4eb49d447d56a3803a109ab50c62b28b95a7e269806b07f501f632784da80f701f4000807aad3b1c8c279853cad37167c38556998b164882b4bc20105195a5683b9693a51a0a32b48d263053d5a3e0f483a6a417482c1b483551645482e9058b2eacdb59b48d6568da6fa2cac1b68b44a6fb0da41bb8bc2a14f22f445f8024998b098c80e47a980961b7a3c8c36d0e2250649c841b7836e06d485343378f6e1ecc3d187a7198a0bba0dfc22f061906e61ab823f0e2e175c19b827b037206fc9be43378f221e3c3d487b3066e06d496a568b8e461512a49c02b292559862c29660ac3b0794b0e552f8d4654baa9bc31b2a6d52460179490a4a715fc92955a38e46568aaaec6a32ab9545632d9514a6f70e049bd4efd889210bc75f4edd9dfa1104224842f1db95a26b44844108923aeab44d12908863b22b43c26b1fb55a16217911eac7359bcb1c4e999d3209ac1328fde9d333a6412f8e6a92f325e44c0847712e159beb42966ea31f16e421050c9a0b643247894efd9dfa10c4221918e9dfb3b9c2158efcad0b09b413182691cc559beb378e6904be3a5ab37c26b2cdd5a0e4159193095e12547db568188d62f72b3fc15724ea0e82b3ec4a51dbd59b68ec84a31f8d5966b3696591e6559b625084b91e513a7674e966cacef59dcb39567b823a59e620a84771f4559a6b3488faa157097c85556779fb609947335675823a53fab39d00f1d9209748565671805252a2b37c26504da3f726cfd66f1b3d3a7674e8fe704ca39cab37c26504d63742b36d0c31e160974828566b889210bc77b5669903658aa06ac0d501ed599e8238f2d094a4162b32c49520953dc67b68f7b09423dc2b31c57923d559862be857720b5597e2bc857f0b0a46aab2ed65d0972128c8a0565da2561294890565b80b607e404a876c9c3b38746e08dc50942373270ece1d0972128c7194e1d9c4a129470e56598946412ab2bd0251e46129481756558bca3484aa14d9f9b3e097c6cd4a5986322962864c25d21914e766d8939d1bc53a7612f8e9caca73cac0a49008818b11640625651a05a42ec12d915eac9f096c8b9564dac9646848d784972331592eb258495095a476ab25d1e509424742aecc2052bb1586630b9618ac9300dc6e056478afa495ab22d0a504be4012561cac315922cac1b18ba899cb339451f4b1f88d62cea561cac306de0d6458f4ac3955a0d5c5614b8b86362e2aa6ccce529b22922b21cec9086244dab20d14f04d64032b1fc31b2b6158f62fb963b9dae09ac80e56399db242dc12e901e8ce71c5433983a8ac6f1c24b1ad399091558ce007801d018557d60f880f6abe757ccafa8bef09c62fdaa6dd4db1481) (q (ReplayFast.packedGroup 6 0x1cda239c5350a6211cc60447f18a6a14c43f88be101ae31d623889fc8fe314c45fd47df895a3522241c46108c61c140ec84dc88f705cc98143df89061f7a000c3df000213cc07783d303fa1fc21efc3df08fa14c4299847b186218946b743e18a6a14cc1f044838e3a31d223dc00108f6120c6438d3f087e3592643c42b085a35123f8cd6908563522241c00103fa03bc643447b89060f7c00081fd01de11f423d89fb0fe2321e8f88c8b086235a23f8c1fd1a9111ee23e847b000214cc64383ff0fe1321e23095430bc23206506847118411fc60fe847d0fe234ac6a4448387be14cc24187cf0a4e2fa4640847d0c421f7a640c53317ed1f7e2998bf889070f7c24180010fbe4d5ca3347df87be07f4077847d0a6a14cc3ef44738a6a14c42394c758a4e5844a974c6d885e35324fdc43f0942110c21584b919dd1aae5f2862117cd1a9e35386ab0add000600081fd01de361c21f84471a924b3c645441d8a6214cc27a87230a864b7c0f78bf313f62b6420e80af0a42321c97e8cb498cb14cc29a84f317bd1f7e3ef8c0698bb0c8c617c6f1037607143738cf49017035c23347df9b0e12cc25b8d4919721f4602592208f8b183c24444838a6614c49318bd709be07f423e84831862307c29885330de20714373862118664bb454b8af9023a0c8c9248674890714c429984f317e500060fe80ef08fa1f443ef84ff000111ee29a853309e6149c1f0cc071822188460940018fe214d42998d571aea120c2028d490b0212843e2847b00020f82241cd750fe2355c29a853308163174241805708f60f869fd83e08fe30ffc2018c5d1a9235d401785810f891f7e3e883df08fa14c42998d6f09e6189461847dba46e47ba3e8c3df0a6214cc5f984ff07be03bc1e987d08fb328743108a1a8fa307f423e85331aea35242508be88f9f14c42998bf28f9b1c1422c84dc8e6f2fac5ff862117f9187629884ed17d513a60078021024d120e9698d75094a32e21efc3df03fa363a1efc0ef07be13b41e94473982a188460b43df83fa11046a441fd88fa31942fb844109d207f41ef861d187a10bc2248d3f18fa02742418d4108e61cdc26587cd0b7a16e429b870a8f9b133461e912d1a42116c28181dd033a030239bcd3f013a120c6a08737225a348422c85330a6e14a46bd85fd194a129461047378aba16e439b841b07fa14a49f647378a6214cc9f88c2e8907131427f948f0aca1222239c4410bee120c07285350e6e1f7c3ec84728e6f11ec2528d228c3b07f427480ef07fe0f4a1efc1fd09d2319407783df07fe111422483d7190d0f7e632844107be35122d3c71d0bf90f7e2228c6483fb319422081fd07be11146a243df98ca07f40778445089248b40238c8683fb11f4632844101de07f469d84490fe107f663285f7085e11f4220857501de14d41dd859507be1f443e7922b0f9a1cdc3ed880708e6169c22480e503fa1fc46a08d3f18fa02746c941fd8aea1fc469f8c7d09fe4facb0c8cc10b62342c30e81fd0aa11fc696991f107b6337a3f7c041081d13a623e8c650882202c27487f1088a31b2274c5331a86350433284970fde13a23f8c80b18ca17dc077847d0a6a10bc3f88d711ac64b4c65884a508f61f7c3ec847305ba11240728d2f1906069c023809d01791fc6077847d0fe212c424b92d319591fc623e866518ca17dc2ba87f11a1931b66be8d73092e34c2405cc650bee362c217847d0cca11042ba8445089231b469f8d4518fa4fac2b28caf0fe31fc440585ae98db31942248445085e11f49538c87190213fc1ed961918da0b2463a52a781de47c26c5cc65088203bc6a1844923e2320a6b7c5310a66307a6b0cc0f09da2f826a8c7230a7934c66be8d731a1a1fbe3f7847a9a5b32d42588d7c9a2312a425b8cb099bf31a416f8c6c98cb3194077847d25a632f41ed82df19bd31966a684431a9a11f42ba8c650f8a00bc01d8c61046e337a632cc65085635b2632c43f082635dc6c48c6509fe15949538d51197933be6408d651ade358266bc71d2755333e976829b01813286078940281f31c7429e40ef81de162c2aa847d01f2362c677842f19ae32846678d210a5210bca4b8cce9953069ca4b4ca18b16362c6778cd7085e0b2416d82df1952525c0d181a7194132a66888d2d1952069caf54cd7885e111466b8d6505b60b7c6988cb50342525a6cbc5e11ab71c842fe4d378e42349e32786869a37027492a4cef8b16337c6c585570ae233bc6c08d5b05be32f416d81a11a6d33be33296dd0fe2202c16f8cbd05920b542d58d1b1a4e165c52f82f519dd356e986858b19be365c6ad56dd9a1a12a424b84b11b1235dca038cbc9ab714cc20283ff18c2356c01694f09a1b14cc6864d8b9b16162cb6e8449088a31b464382db05be31e40d28c68adbb337c64784471b120b6c69b82df034a32f26c5c58b1b16337c2248c6c9b17362cb6e804b05be31a2b6ec2df18d20b24096810918e9362e2248447086236246b68d8b05be0b2465e921d1a35362e2aa800b000a523c6bb40f981f2322c2248d8e99b704a465c40f981de162c66d8d8f08fa03e42228d8703460b7c65c40f981de011c6c780c3013a10bc6b440ef81de03e46a44d23994a010c95a40f988fa03bc6c58d4d089231f42aa842f1a7e4fac6a0809d01f2120c3ef87d90a6a17dc2c68473008a) (ReplayFast.packedGroup 6 0x1f41f7870507d6182ca8684d887d71c14681947f07ce11641f581fd28d10fbe03e853108ce0f9c2fe93ab18e90fae298894281df161c1e9407d80fa119423383e707d60f4c077807d08ca119c1f383eb00021104232846707ce0f4c61e8d4307de350426885050e150fbe61e96b709263514280870b0c9e18d21f5c0010b0e17f407783eb1a8635242fb853d09fe29fc239953e87d700042c3844101df35346c08495094e35dc27f8d8880fb03bc03e81fd09fe14f21f0c4412da901f600080ef0c161c1468185e50bd201f42b741fd8002161c085cbf31ada10ac6a640ef8e0a1d8423a407d8e0a003c91693ab2c1a15141f581cd09b6116476e400188fa03bc0fe800100fa1f643ef407d80fa00041f7854503a2073c0e6810b27560f8407784a90837218442f87e508361c14a34848509b1106e353870b08ca194c20d856e895301f400083ef0a8a073c085853d0a4e1444b0683e124ba11c4254868b083e30ac9a48bf08d172ee49a48bd089532b5c9a48af2883f070c3738c8680fb042c00083ef0a7a149c288960d2756497429a81c30dce01f45e28c0d15c6321c502407d80020fbc2a281cd021614f429385112c1a4eac1f0925d03fa11f429a841f26ba01f450584a9179a30745768c5d151d12a629a81c303761b9c3108bcb15d62a345d08373062e1a2a20fc4a908fa03bc000810b07de14f420f854503a207340e5852707c214d41e187ef0d564abc4ae86a70a1e121426886f292bb258431089648fdf000469b83e08de74ae438544a980020fbc085853d0a4e4eac1f0847d0a6a349c50584711791107e27f84a925a61fba1f7c3e1021600040fe80ef08fa14d437c86f70e4e340c4ae89fb0de6521c29f81cb039a07c4286850b255e136c1f78b9f0952107c2748ae6973f302c577c47114091bce000810b12ba1c74393925d03fa1bcc29a81bb0a522e7c5e28c0d18162b8c2e48aee973f257438e87270e4611f429a8bc9173e17242e68b4c973f14d423e87230e3a25740858727179214a45cf4bc99836188460c4b9f92ba1c74391800124ba07f423e86f30a6a06ec5cf8bcd183a2f24b344bf3885e110469f4bc986462a3a5cfc6f30a6a06ec31085c917962bac577c3732c51282e5058621141127ee000895d03fa11f429a89fb0fbe2f724fdc00112ba07f4077847d0a6a48840258ae717b9257600083e112ba20fe37d86f9107d1f962af856307e21f924aec0ef0e4e042c38e847d03fa00041f086fb12ba363c6bc8bf092bb257423083e707a61f7a1f0c10b000211f429a853307c227ec37d87230e4e1c746088c39186a11c42e48a1b03e249bc29f84ff1aee51046c049fb8216000429e85270a2258349d5925d03861b9c29989fb141a2bbc6128c87179d27ee000810b03fa03bc23e87d9095227ec6368d3e8fb34b4c57343e182160004077847d0a6a14cc1f08b9f0c421f6429e85450a4e073c609895d08c91f6623e8b9f0c420f84085800101de14d429987270e3a304c3ec926f12bb25742544b9f821600040fe8533173e1c9c38e8c21184a17246c74b9f8a6649745e781c303761b9c29e93ab2c1a14442938a0d15de30940578a9106e60c8c99843e18cbe042c000847d0a661bec29e93ab0a4e0f842f08c810fb3197c31087d908e230da573cd7f096232e2503c6fb08c12576916804b1a2234b427f87ef8fde12c42528d708fdf32c424b8cac890f1fbc916416d82da009220fc487090a13fc2b7841f004a012c6888d2c8953257425684a9092e351427f8d4092bb350c25084b31ae213fc6be47df8fbe35fa3f2d46908c2119c20d81d92d8215ba3b0c70108b21cde9dc84d888eb135c26a81d90e0a119a0e3c1eb24b1042e00085310a66071c0858475186511ceb45864f2b5d042e0e38001021611f43b084d909aa0734b45853108e60f9c39b476180021be429e960d038e14ba345c183265e0e9225dd6a30add071e000925d021607f423e92ed0e3a15140e681c7249a330426c864f09760f9c65744bb8a6a14c45e48c0915ce2a245cf8c15023a0c5c2738c2e838f07f42988533183e2be454b811d19b5042e00085310a66071c25d8c3325da1c7460f848b15f24eac006801b0216285c54b80bd023a02bc63444bb800214cc29881c708eb11f423a87231862188460f4475a4ba14cc2988bd72c1a2be41b984750eba1ed497744758a6214cc54b81c303764b6c60f41c780022fcc92e81fd08fa14d429881c3037633041f384d1179230240e38473182e5a2c391868b03de14f4544830f15ce144408e83732d59071e298853517e611f407781fd0002303c66083e71812257492e8bc909a211d41e381c30376071c37392ed0e3a4514573853d275615142888a0703a21c2c54480af231e047499a89fb0ebe1d843ae87e50e961ed425d80e902a20ea2660d25d0a6a14c466081cd039e07bc26d807d0e0a119c6048bc9182a2a245738c5d823a139c62e4cc1ad16151437c86fb0e3a136cb538472981f157c60785450df212241f6947e981f14d42988533039a073c9578c0f19170fa42f48466990f0dcc0578ca697e714c423e8001190e322c63a853317e634dc657c53117d618945fe4c7598ea2fea645d3ab03e21bec37e87230e3a14fc9cc84730a5e122c247926f08ce1594269920503b9321e000847d0a62073cb4585450e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e20dbc3150546190c34d870d0c4611f43cc881f105e51ac170866f0d7a15cc0db87ab066a0ccc0e1825f0f5e17cc2c881c4895307bc94241c5806e50048fc41b78c461a6c38682a3062a11f441786bd0d7e1444321881f0cde538c26f8337036e1ff43d19537291607143d785f328ca5b8c53841b7862a0a8c0db447d8f3e1e9c77c43eb8d7a1bac2fd43e182d207bc29481ac82e3145c27d410b86fe4a8203ec39d0bd61c2a000c10b0a6614c403e85351ac20fac000817103fb4bb4319417183fa042c00081710e3a1a8c2a181cb0a160f843058587245a03bc00681bb89da4a720b8c1fd021601f400086190de21bb429a81c303760714373853302e21bca1f5c10b00fa13bc63241fd821601f400086190de21bb429a81c30376071437385330a52149c0b8868b09de2f7a0b8c4df09da13cc6098ae5180e2a1c60883eb0d562f1a085c001021605c40fe87df0b0e14fc29e81cb0e4633c435341fd82e21fc403e85350a6607f43e78ae483fb0004085858702e248b4005807d03fa151425486f90dee159430584250e6d07f608580010b0e05c4916804127ba144496687f10fbe497403e86190dda14d40e181bb0dce07c430e8a31134629ac5478373015e11f20b8c10b0002161c298853500fa48b402092cd27ba1874544410b83fa01f4085924b02e107f63e6855500fa1f940fe47cf8fbe497403e80010c321bb429a81c303761b9c29987d88f9b1fc43ef925d00fa00043768535038606ec37385330f9a1fbc5e387cf15c91fc629494868f9f304c60386190f9d1fbe00086070c1618242b2807d09b2074c28787e5a25a05c23e6c7cd0fbf1c74293853c8f9b14cc37381bb038614d4376800100fa1f3431787230a7a13fc08547d9980e2f1c60987cf8d562a1a3e6c4a903de072c92e8619025e18bc2398c07178e304c54386ab15c91a9e28586f70a7904be293812e8953151429f968b0d9a18ba0b8c6a7095235320b6c17102d913ae01e84ea8d4f11242208c7c8c3b1a9c30e84491886052c641461d9b02052c630447da6aa1afa23ad6192499107e11c8410883707c429f407d80fa1c8c38e847c83070ffc077407d8836060c288807d0002186437886ed0a621b9c2998c1f0a4e30944208c210b9211c435d8be9141a20d4ad193ab10462a4461184df0ce20c8c14b8bce8837107c276841b00fa11c44208bec883f15140e681cf25b2583492e841b0306144403e853115ae2fac5dc8527083e2fc220dc18300fa14c430e8545275607340e781d1141e106c0fe84ff13f20f9c23a461d80fa187427784ed09be060c288807d0002186437886ed0dce4e2c2938ad713f229e45f78bf10f9a0c8c14b8bb88f9b19c441088130d7e0dec59e4183830614f427680010de703bc1f04183a5be01f40c185331419060e03e853308e22104610407d8a6214cc03e818325da1bcc57c852725be26ec238884115f51bce0c192ed0de51d86b5b86348307060c32f847c87d704741f5955b06a60c3c933441d82e611ec246841c8eaf48b476e46f3824204a4353c001197a11242208c6927ba329220ec6ad06990f7e41d87bd074d060e03e80010a6206ec373853307be107492e853d2c1a4eac2888183152e2f5c57c8a17015e061e18e81868307144403e80010c321bb40e186e70a66149c37986a7146a29bc4d3837326a6060a353c07d0002186437681c303761b9c29986a70f222b32379c533143a11c44208c368d4f18641f5837306f62cc220ec5310a6613cc6188a9b27162bf4290811d083a149c2a18cb503964ca4097441d8a662bf454d86190dce30e4ab08b5a87bf01f4353938b0de6000430c86ed038606ec373853317ee2b643418a7b023a1d5c1ef8bf90a4e10723abc3eb06a60dcc9338bba8de74e2c00086190dda070c0dd86e70a66497429e852717762b6453d8bf90d570dcc1f546a78f9e01f6298807d039e1a9c355854509da13bc5fe4487890e101a355c07d039e151426f84ed0d4e000430c86f10a6206ec3738a7d064219c441487bd07521fc414c8bbc8d4f01f40e7854509de150c345c52708f912a62218c8e87e3156c2b6862e87c30fc46498d4480fb01f427783e108fb18cc00043eb8a464d4c96d43e187d600041f0807d09da4e2c26f86190de206ec0e286e70a4e5b442a192df039604bc26296cb095211c456e8a7f08fa2efa254c9b5134227a423ec11d2dc90fae1f0807d09da13bc1f585270a864b7c0e5812f098a5b2c600847114010fc621f8d8287d701f41f0938b000213b427786190dce2b7c5408c052ac22d0a1f0c3f100fa000429883eb08fa119423185e50bc20f0c1f384ef09520f845fe44a98b0e4884007856e87c313bc26f853117f60f8453e447d80fa13b403e84df000214c4077847d098a119c2f08bfb09de29f45fe83e186420f8223ec00101de01f426f853109de2ff453e847d08b20c841f085fd17f50f862988bfd0002186437886ed03760714373955b0ce204744108adb102607bc976854317fe14441f086ba88fb14c403e800114fa13bc5fe84df0c321bc40dd81c50dce119c67485e50bc21f345cb81cd063619c4413875702ae348463a807101ed0fc62f483f108cd06360c6812687d701f427686e7038a06ec29886f107d600021f7c2392c5d0fae30684ef14fa2ff4ae1830f0636496c5cb407d8002) (ReplayFast.packedGroup 6 0x216eaa1847110b533be0bb8ce787820f14ac98edc99470f0c1e28ca2999b149c6664cc185223302672cadf15b1338e099839325ee4db266fc3c5078e243c23d894499b707b41c1929e99830a3c6604cd9912a33a44514ccd878a0f1c6334ccb88da216a660c2931981330e09086292ae1330642d8469125611bc4994cbd8a5232ba65cc64f09de340a234c5ed07860f140708468996f074c0e681ac996b32d49179056996b096c13490c499630c8cb524caf82d24d62656c51f0a26261a640cc81114132961b288c2994717842304c819902059c48a88c31946498c4964ca387820f141ab8764990f0f0c1e280c90196321a649c3c3078e04cc09a8968991f03849184969920233a44b44c8792b248c44724c8585260952641c2db1ff132060118011025607bc0d64c7f8c26122263ec62109ce56c263dc4f11a6d31d6a5f94fa98db1a8c2474c6ba05e44ac1698f9898d33e2480f82df2301319663282db15b131966328f33058a3c72632c2c305ba4002282c70b0a0a2bb2630c35b277d317622784371ad510a6052842898a3167c32793e88f335afc3cc4c4783e25a2a60fc585183d310e7df8f2b05923d8261ed545024228da61cc7190d1d30de61b902d0856410261bc441085e408a619c1152499305e391960c971f2e3c1898c169863409c82284a31e552f5e09d8bd6985f1c1437d868e984b597cb30902d0ae640aa611c62b0c5a15ba60fc03b24ca0f3a60ed04f0cce414a60dd4cf23c123de39288f6982f0c445384c15a68e30547be84ad1f15305625784b122c1304e38f93e49823448424b912a971f297418e8b8e981f303c7de84ad1f91303e25784b923c930363788f0109423c32604c25504a2301e2df834c97fb488ca174bf78b3e193c1fe4bf38006091a5f7c4491d092fa63e78be91e252f7e2208bde97d31f3c2208ee497bf10bc8c64bd78c9e13625e7cf2f05863ff25e4c441228d2eee06b80d108492e7e8068665202129b62958a6c972f20cc92d4b878bc257fa002c6df000a0f4a5b5c72309de4eaa5b4c65b2a9d1e663cc902e96cf13fcb0c4961a2a625847654b5b8b2e3572588c5a3045e496c1154b09aaaa271a583d2970b5514062de8501084d2be605385c104a92bb6307848e95d7161c31b4ae7a4561dba572c4ff091d2b7e16482db05be3d6256ccad9058e0b648754ad99f160b047b4417188ee1bac0b8476782661d9ca9b4ac78aaa159431b4a9b958e588c5604a978c1618da548c2a3219d2a3e30882b6951314849384a878282196c110830c94fb48dc0954a7ba6f60d34354863694df07c404e926f0df61c242f492032755293e0f581ac949b2e9c54f4a1789e64972505c6e9066927ee02a857718dd25962a9855f0c6d258613290ae836f0d840db452b852e0a644d28471152506be0b4955d0a5606b467181ae92bb09444a1c09f2bb523de19388b98ca21a3a45ad65d1ee11f663ec8f1708823ba241dc405268920860f393428fdf0f0476e47e5888e111477347d9888611248d747cf888611248d547cd8cce3bca3d7cc8518d51e7ea9381dc8de739e412d8ea289f7110427d461d84da399a1dec7f103de151437c8083077a1bcc37e925d2d1618740a080f104722954b4445178a2e339230ecd0309b2136c031861d022657549964799840e5afc87882c71f311cde2c28579224d1c0e2be85770b0247aa379d345245a10042ab947e877b021c1de46f1892a12b478246ed8892110477046e78862472a355d66b1e1610c48e046a78b9a173c615468ba33a2d842e78c3a8c3b03b40ee43bd81e24d140f7925d0fe25a2c1de84f7046e08e4af996891d3a536a1ded3451db90cc6101969685c7188c17142a98ca20c22152d32d035107e674c90bb205a097477340fda50e1f843b89252800f001c66580fd054a328a07ec00719960cc40198d17077a03f411981f907320e6c9af8d09054622d415482bb1a3e08e46a38c5100aa1cc49f1433181fa001c1cc839718f6090c64c8ce71a1233e41988cc31a510ef60038ccb077a31ec6738cf904be352a07ec00701fa328c66582a5858e311a07ec61d000e332c11981f907320e6c1ce80fd161222e410a868b1a2e00cc9af8d09054a1cb43b88cd923f11a2e0038ccb18f6090c684868b058234a2345c399072e330a07ec39901f91876003839907362c441de861d19310ef600383bd199518761cd8399162203f607e8d29000e332c1cb8385034231ec1dec26b1a9503f60038ccb04d2352a003c0070d16342411a8d1f28460afc6a740078466351c2cb868b1a1208d468f82e9046e314402a821f0efe18740fc839b18f631fc68b80fd0d4e001c1de88b51a7a08fc6668cf88d4f1a2c1548d0881fb31ec68b823718fe08cc6a385970d16342411a8d1f05d2314402a821f0efe07e41cc86fd07361c1c47b800701fa328c6758d4f0d12199c5c3468b8d1608d468f461d846a08cc38183990dfa0e6c1ce83971a3e18743458d0905d22da458383571a5208dc3538ceb070e569c1c246a798a2347c1cd839d19460524526468b9a022db46a782d71945187668f839907360e741cb8b6716d60c5c52745fb862e291a28bc39f29b113ee221843f1e2111f623e8fbd2342128c8e8447dab2a12bc24c919886670134b4c42e18e220c7c3fe87b72ad21ed20e2c579293e4c6c99941c3996e)) (q (ReplayFast.packedGroup 6 0xf1c4448437195e049c959443792fa22241e183c719d21e1428f80cf0c421c3434d8cef0ad61564482862f0722340400f8011197a228c29988251002227c0618436913f174c29b889f0bfa229a4bec889019e33bc65e8cd891df10ac97187f3105e110435d48898f0a147c06786210ad61564482862f07820f1444491c9235210d48f44889878e1e1406786210ad61564482862f078214bc3f781a7034620f61b092ac904b1884386869b1a02207c417939b2af61afc187885b06a6499a3fbc1e52c7d1e1648283c3078e1e14674897d19de22bc0678975100a20f44c3882508ee1fdc3f593a9111120f64828cef197a22ba402c511195e32b23c2ccef120a22bc4ba8cbd195a241467788af197a261c067839112ea1e14485880512ce07bc6878d0126161fdc3f588ef12fa20f44c7955112ad20f61c88713107920162988d0f1a020f0c1e283c708d2328c479898f13061c4c40287ed11de120c4be4785878a0f1c349869d0f0a261a4c1c5db0bae259c651898e92f713b44be49738a4a14844ba496983ce23ea4b1c715064659d24a9c4cf0cb922ae06783c3078e22aa490c9592a8611c4430489f87860f142e985d508c2227a41ec5d51079241600f83c100220f1497680c31db923be23b954c91571904321896890d30f0c1e386410c86241229ac3c3078a0f1c7d184571f39033e4c58ca312c625cc2b58559078a0f1c43493bd277614d44a984ed12f6033c65e92ed130618bc20a8477237e110c442c4b91dea068c7d140cf931621a49dd897312a613b44bd88851946258c0118011078a0f1c4558127023a033c66696791305033e4c58953110a22ac0ef8869277a0f141e389930a5e11ec490836702b6033a29acd29130632f467340cf9316328c4b1829511de033c1ca93bb0a6a25cc276888512f64d3496d4d29931621a49dd8ca312c625cc1e083c5078e10548c3895308ee34a2434c98b1946258c23688689a5313b44bd498b93160f0c1e28d292a8611ac4b14d29931611c443448d987220e5446c4d23a736491ca454d0f87860f1c3208d0e9a3f3c6c7a382c91ea9345e1be83bc9a230eacb1c49778a6614c44bb495b8646541a47fc3c3078e23fc674895a91370f0c1e381350266226a687c643113533661e183c70c82190c66c490592ee33a448247abaaca1eaa686c4992329124e2498f8e9823304425684952281321e0638c869a03343468047ef878a1fba686cd0d10fe138c49f4d0d89be1022680cd0109be10244a04d0ba2de12548b04d0986e2230a681c499095e455a680c4df1a061be41e183c72a1a135a67cd011215e09747654cf583c605740c04ccb8d321c4435f4c31815a329a5e4c26b203124e66068ee092671944183472d998223921dec167069104b6396812d00a60ef445fc011003e02fa21bc3c1078a10dc8d1484b85b60b647df412d87820f14096472d87820f140968053003e0044b7544f99792448a096d397025a462421e8ee088f3073c2a2440987820f0c203412d886a113c77b40538812008c00c801f078200441e18cf500a6460c70f9027005a04b4853820b08f2448c396831d063e4a6c8cf447987860f1c674894106520c944a9885b10fe1c540f395c7127d04b61e0856b004623f415990ed05920b1c15191a31f2204b44874053881233d42b5802307820f141e380532076411423c88fd05663fe41518cdf121e13e4826884b203222fc618893e917f008c008948c90973fe41629481025a414a23cc40900a611e4665872d8812330442d8299052e212c42e4479878e33d48228479094224fa23cccf520120f1c822872d126510660d080ba80a71024029829b10ba328c236893a80a710244a6805308d20a4449d846f10b9014e204894d19ea10641e183c708f233a44a088bf0b0a237c2eb884b10ba0a5c42d887f06d21c5c0f38135063a0e84a1f87b3023e1e3c637805500a609f2425c0e524ba0a7a23cc56b00460044159847902560f1c87c8f610e5b128c49f44798ad6008c15988fd0ab20f141e382c1058e0a8c66f847918863e947c18faf09f224e47dc447991fa0a8c66f82c10592008c00883c5078e11e48ba91c323a613e4a4691de88f323f4151890f0ad6008c159812d8ad6008c2ac80110c6e4dec0964419881215ac0118559078a0f1c7188e2b1bba106447e82b328da37f416482a31c72337c27c89391c6910666ee8d011c16161467c8409083237f416482c71265106620483c3078e33a44a083c51c5638c4713884b0ad6008c1db82f5056a37ac197805b19be11e423b83cf0f8248ac396841907c534061e38e31081215ac01183c3057637f415982b519d20cbc4a08cdf08ee24fa67cc02f0076377267ac5590022485a665c31d10fd24e6369863692670c3c1e183c719d20ca4192894112a6216caf6887e886f3c3421b91c292630f041e283c7231212848dc492f8b325892496cfbf0946474a495c68912531bfc36b489b921633a44be487d87860f14aa1485b9266216c49c802300220f0c1e283c70e3a33344988929275613b4496954325da21f4093892f125659ec44d4933998224cc14f493589be5a0a499cca3199624aa42dc93519ea24cc1e183c510b533d6499846b125524d6677889b125a32f449881ef0d6215ac2ac83c5078e328c495841512525544687892f126a18bc23b8621237d) (q (ReplayFast.packedGroup 6 0xc3c19388d502660a8c177ca0b05dd14d610282011266235418982a302363d5a234c2050406345c448856d0ab611a495d834911e2072c0ea83790a6a156431b8567840a07fc56c90208ab30e5c00792428a6b22441bc8205004207fc0078873024a046c56f8f2088d308141018d171122033c474815d0042003c1a9837f11e222c428e869910e604949b6811b0ec620e4478856d040a07fc2ad820311c618dc3148d1f1e66097c36140cf82e6033a204c5e705190f2e36286e10d850f1e1558350878b0d341a485bf28890f0e0b38d17069e185437b82b3064a516a1e0c6790cfe1c2a14ac4b5094644f20dcc5970af216aa0a7c7050df61a1a091c03901fe048c1e7412da32620ac49a892c82071c44a0c83a2819f081410186ad06a1014ea3883a0804711c423589a2803f4b9c0d4401983ce49d4a394011819e340400c8011003e014c62384090111007e00f80cf004613cc238885c80470f0c1e29543019e008c0088cb909e6250443f893b127e04ac081811f029e2512081c01f0ad6008c2ac8011199a04ac43f893f12ae18dc08f85c92ad9007e14a801f0ace095401181b90032004485388df025a23f44a6856b0566033c65c8ca3128221fc49d812b127e047c29a84770206251419782a3047e0d746668cbd0716427214ac1b9052625320a7c4770a6904b60678329025a0a6c0a7801f078200441e280bf0d7104b609680cf09e62532096cd010259053e0a7887f03731664067414f829e06e406795a3079506e60a780cf052e216c18b887d2b461c8c14a80230032007c00885f1121e23f414895a511be5b3434981b9214d054e3288512829f053c1e083c3080e053c27980ce829f053c234885d12760a4c237894c829f340414a83c3078e23643178ce9029e243c42e88df12821a5c0f280c90a6604d439c875102a6047c49f45db9b3e4e720a7c8df0ce2084c0a2814f07860f1c3178ce9052a2364487885d12820324299869703921e5c0118019003e00442ed82768d2f05840ad8945197a2272338c0cf0c5e0a54187856b00460ad4499462f862623f22edc23f214d16662798408852b0c7414a45138e4613cc3474295861e216c14a9266898319441854295861e216c06787250ac2144c45083c7078a11ec1e18cc110b60c3c26080cf0e4a1584289859919d225dc2ac8011242e007c011812506a6077c08d82970176176c0ae8295113623cc469886d072a032405687390eb605f22edc01f0ace095443188c9015a16de7218e4704be397214ac1df02ba14749b6875b19260a544308c870e71166618989008ac30df4a2d4513861e1304067885b0e4a15ac2ac86370a2614b632886888a270c4c2b5802305660c3c26085590c6e0044093890b112a18a408e8f690576485c79944c1819e216c3928cc1003e159c352837f076a072c12a834e879b189418f961e87970a6c4a643818d2e1a542a841bd88ee13040de9238852b0e3c1ca872c8207250423b8cde819f040c067856b004615641e0801107860f141e382950796328c482862f070211ec65e8925122218848c2842b079a128c0938fac87030a541e5856b0ab2241431783810a5a1c9c06783c5078e14bcb0685130b32110c2db91bf0ac23bfa2dbc3c5078e1284442459987820f141e39187232218844c3847712f6255a289c905052a0f2c2b585590c5e328c06783c1085610bc2898621235d14b600f83c100220f1493f852d277a4d2c21580bd1dc5158625181a31f5914b61e083c5078e462c8dd84a12391144e4c3841512cd120e32183190ce10f361e283c7085646fa1e5cce7078e0f1408183cb123a11ec14a80cf0ad615641e083cd12f24bb4317898f0c42476c220919a879b0f2c1e6848312bd0f3667383cb078e0f14081891d08f6260414a8d010ad6156420a851312f20f34a0a89310c5e470a289cce7052a0f2c1e383c50206247423d89810a26033c2b58559078246ec8c3852d0c5e263c2208621239d120e1e183c5078e120a1e6c4ed12990f2e3f7801f0022030c08183cb117e0f0c1e29543003e159c1e6933f264d0f36235891087970a54067856b0ab20f041e2862f079618842e491cf085646ba1e5c01f00220f0c1e287ef08d6259caa180be870325cc28f8805115d0a7621591c6852b0a544ba8103122a339c1c081770a5a320214ac3c5003e0f0400883cd052a216c14e80bf1db90a5608189151156033c38683cb079a328c4ac829508da218214ac38f194625641e383c508f625ac28c86990a620a5447285db100220bc684936a886f457c2159166879b25c41e183c508d62482081c78502060f2c3c2810319de033c38688a1197a25ac28c83cd086e15841e088c306ca457a2b0c3c1078a069c76e44378782469a1e6c8a1197a25ac28c869b08564bd43f9882f194a4daa1e5c5cf11850edea5992b7232210f47744103819e24143c2843719ce32f419780230ad60adc28f86210ab218bc00c801f0ace0edc1e0856107860f141e38869104a330412c822b107a47248eb91a9236e441486390950c0a040c1e583cd0b3216dcb2d483d87820f1476e802307820f1c0d393df107921a628f86210e1a1a6c1e083c3078a0f1c320864310d2240c0b088ef230a120c47f48258a3e1c34680839f2af620d441188772b2d10de3c2851f019e18842b58559120a18bc01183c10022) (ReplayFast.packedGroup 6 0x57c0ff82032c7109d60be815f06c20814101837106f612ec1de889882fb057c1b08205040624dc0be835706de248c1de88ac82fb057c0d7856d040a07fc2ad820302fa248c11f909d1fba0a8c164890921721e14318417d85d60c3c0af8361126e08140ff82030692059c0ac88ad03c60e843dd876304ea42747ee82c702fa02acb1c427585d60c3c1b08937040a080c1a48167115a078c1d087bb019e26142988567121205641b08937115a078c0d78395004208040078887024a04cc08d81c904ea3ce2175c15f035e0d8449b820504061e8411f8923019e0d242b38167130a056448488ad0a62078c18882eb0f760e823d0c361126e0814100820320c6427485182e912121e144c88323110d1a5e64e83a088d323d43c2891e85d706bc1ca82050402080c18890cf20e6428c175827503910856391854282bf0d8445d88d10d2e0854446815f25de1ed4409820503fe08048fb87a10c3224cc23488b3118e201406788b682bf4bbc3d987a70f761d8c0f1823902be22dc06788c726ee230210ac36111a21a5c45d87110fe622dc40d830f04720e8c3d987a702bf1a6c3888849040a08040af88b316d21e1446288cd10de1394afc415f835e08140ff81f50402080c151909d1fe641a487383351bf2091410a949f005a057c3b8481b8fe622dc1b088d10d2e22ec10282010f42201449988b2900b0c4454847f3840a080c1de469791760814101869706e60d240b3888c8f4315b410281ff0ab656aa3c2c20504020ca449946978d2e22ea193c20504020c9a2b3c2050402080c1a583490dfe54e21b0c29706c1147646681b7116d0d860d7820504060ed43c283610532241c28e8d1711ea22cc2e58365047e42da28ec78506c20ed444981ff003a080c00780bb11660decb1c4361a4ce0cac2ad856d0c62081401081ff0406003c28e8c65024a345c1b0451d8f0a0cac2ad856d0c62147410282030ace345c3d081b70c4622dc3f7c5cb23011e860d782050406247c151909d0f3708fc4664567840a00840ff800f024a159c3118adf1152220c08d8f208a3b0a6443281af019208141018299110226240f281b71236033c68b834912fe22940ac85310a3a0de4671478590d60ed448482990f0a26321dac20504020c9418383050df207341da4785910e07943c28991035e03243d089230f3623423d0c713035e175c1ca82050406033c1a58349130a1a4c0ac853110851e6e4438785132206bc11f92610f261e8c15195368f0b081401082010406003c195872528b60ed44998887115a04940e5890902360d2418983611ed51d5e0f6932a864f0c9c4994751912e02b442b472d8e5a22dc1ba88968e5b0d741af888c86c31cb41b08377116d1cb6468835d12451c7e79882bd1ffd1b66010800f02551b16b59838486b3216442b8359109d1b0eb15881b28351a5e1ad88b68bcf179c4468359116d179e1ab836f112d16660f488fa8ad72da427a44bb917624dc1b2890c86634a7409741af835e0a4419883f18ad2156cb64801d084a003c3ab433181c217b419841af80221664b1983f1035e15ac14f925f0df61bdc0f881a70a7e03ac475856d0042156c2b4856308d6238446e846509da12ec94e8b908b3306bc2b5829f11d611ac47088dd010e58ba2b5c59911ba1c9c439856b09be4eec429846d108223822b5c1af11b6079c45881ff04063a7427684f311c6239c65888ec87e315ac45881ff040658e4b64856b03fe0fc480f88b10b9a179a338d6332c710fc61f8856b040622c40ff96c92c710fc61f885e7853623aa1f8c56b1162179c12f820303fe58e40d785f1053e58cc46e92ed2b4623c447183f111da18848c045e78ad6080c45890b70b9a080c2b588b103fe58e4475859985365b222b5c8b1035e0da446d45358ada156c31b44698a3a332a0d7c8b1035e19c446a88730bce23b418d85990a6a11a446b82a3036e54dc47887a107061e6c448811b28d506be33888d510e6179c476831b0b3211a446b820503fe080c15181b7219e3fcc84e88f10ad609744748ea907620a5c00e800f035e02ea2f3c67111aa1664102801d0402003c392832b052e214c2f3945b112202ec0568e831d720ba475445e78ce223544398313052e07fc14c832b0ce2235423488d7040a0a8c2f38ff08ce30c94439820504022da447381350b3211a446b802103fe080c0078933060e0c14476863b0e0a0764272867111e2336c44881251162056c08d83211e3e4a0c12e8f488ce323b42cc853508d2235c34d870d053223ac338862f116119c6439853308d2235c1c88835105e1fac40095330baa0f7423388e08c5f1c3c2e586bc8bcf23ac45885e705a618bc4588205003a080c12f85cb04d63d1c4788e9319b64bf2317c205003a080c7b3909f04ba514475a45e7840a080c84d825f21bd14d629a859988d2235c1ae88b08a6b14d4478862311da0cac29a88f10c4623b423488d7040a07fc100893311aa0a8c458829911d6172c86f82d51ffd14d629a88910c321c7c1c18cdb0db223a42b5c46911ae0cac19288ed10e623541519363274e54da29ac8730a6a23b40bb802103fe003c190811b024a15642b583ab1e4115ae10283ab15bd156610281ff1eae0b2478f453591c611a446b88730a6a077c54445358eb61e9c3af87a308d2235c0ad81770042003c43981250a6a)))) (q (q (ReplayFast.packedGroup 6 0x217c75b4021819e057c0d7820503fe080c010830f063e0c54190887b075e21bc433862305aa0afc16b8fd91e3a08fc193886510a23994056889290cf0084187832110de14d40d78857047e219418a832110e92196102820104060c1c18286ff2b4221e242fc53503fe0af415d8f33064e39ea42bc20503fe080c85082bb1fdd00860d7827302be22540104855a93e1dc43b9851da432488c9f182e719a1106609a943e864f057c00e800f08310086010862510aa2302010c53510aa033c0d78273040a07fc8709011058e3dec14f8021001e049432f815f040a08041c1851d11a22da4182886f118a0c9c386813103ca1394aad48558a6a06bc139815f040a07fc00e8203001e0a7c1d5885521c2404467c82c7017606847bd4855835e14d40af8273053e0eac248823f075e00740078623109a214405d879a90a3057c2b083831245213629a849102be081400e800f04ba0b2416f8ea708321562248c20503fe080c84d8fdb059242ba067c89b019e219c43281ff0406213419088512d921734b3940cf91361e1442a8491019e215c15181af040a080c4268313213608fc4284491913622743c288550a6a15b401081ff0ab60804007884d06262244278823b0922217c09593c91169224644d801703fe08040078890913b14d4346489b82be06bc139889491331394ab7451d82be0e0c1be851c912f3ee48f68f92912b0eac14f4891811208ea29ac15f112206bc13985350da65a42448c8911b2e0fc2448c56d0ab618d2444c20503fe057c7998f6905760eac7bd48878d32330c4604885916e033c46343278ada156c2b485630c821924467832711651476468851d1165019e035806691071c3c311831f0d7a4c44a0d48818dee4cda3b6c0570ed921fe81082cb1fe5037e06f802490fb1c442e783712a59182e369860b2a3a4a82329c4d526ba194c15948778d461b5a439c0992bad21c638286fb0d1116be08f831d09c604d4a9a83a08b5b012c9e645478b5e151c2d6486d80563352435c59b2d351f4e3e9940c8023004461144eb802213aa0b6c01102d90a9600882a490d3004491d486380224cb2430c01122912176008930490b70044b6748598022576231cc0110c71214e0089468909f00449d9484380224a2241ec011257106ce00881b2905700448a248258022483a09fc011027d009600880248adf00442b7481ba6220f2a404c52928c90bbe3db87b30f461e9c177480584be09ac73e47f39cc209947e547ada0ca097474747a183ce59fa3cdc1ff040659da3cbc1d70e15179e1bd85e68f0f07a41d4474b8e2231823a4c35318c91ce60368b1089fb1c5427e472da93a057a1e3c16b078d11ce27784728dcb192cb5046c181364dba06ec01104e606bc06e469d8e1a55221b3c3670d811a5e18a94e48bcf02ccaab456780762022298d655101513f6191943c830f079c0c344bb8e22327a1dac31d2b690d66305940e86631674847406f81be01ba178c1e32b7d09d618b82f082fb07a43a4874b0f1e1ee440c86e50751057e0be92ed02bd05f60be82050406057c95d8897097613a413a8331035d09d610281ff0406427413a8fdc866308fc446417d86620814101815f257606bc00e800f02fa0ed4428835910ae02ec11f80b31d2d0ed60be82050406057c95d83b51176179c0f182050406057c95d88b702b60a6c46586710e2e4b5446387bb0d3a146c3d884fd0862329a1dac15f2c6605f41028203257607fc1da890d0bce58e21dac1ff040659bc0d7823f06c642da0bec39f052e0cc4102820302be4aec0d7801d001e214442b80bb02f90cc60d783950ada08142ad801d0ad2158c00780e50192078425d8331073e499c298815b0176159c1da832b1166233c43882a31a0e1d9a2b3c17d035d14c625d80e5040a080c0af92bb004207fc00e800f017622dc0568ea91cd204941638e4c866312ec07282050406057c95d81ff003a003c05d83312c7222da198c3310ace12ec3cd815d0a6206bc0f080c9040a080c0af92bb072a1a5c39c81c90e5a1ecc3cb87ad11665a3c1d088110dca0ba440c4697840a080440288b316d21e82198c5670976039400e800f066202ec3f987870d2e22cc402c13310dd1fce0af820504064aec48c88b70a4e02b476a852112251a5e2b3879b02b60cc40d784bb03c203240728395040a0074100800f017622cc0578ea91d0631e417486968f37039400e800f01761e1a198c5670976078407282050406057c95d81af003a08040078b6901760cc43cd872d0a6633dc48b823f11891e6e3cd87870f43231409a886e8f0f07840d780c903fe080c056966f0f0d1e6e0af820504064aec48b813510f10cc60af820504064aec2b6802106611cb60d780c9072a0814100873903921ecc3cb968f07421b9438a830f04f624cc3cd891e866305640ad8331123119c638e93188acf0394102820302be4aec48681af003a003c05d88bb02fb08fc0be44bb82be081410192bb0e590d861608f3685d706bc139829e84eb0b1c7a5417d840a080c1b1909d1d2e02b442c83b5054621520afc1af02be05f411f8275040612ea0bec36105d605f428f891286c305f40af85cf02be0d8413a820503fe080cb1c901f21d245e40d182c71f1112ee85b815f0b9e05f21b0c27502be07fc101867085d70bac10282030692059cb1942eb84ea) (ReplayFast.packedGroup 6 0x5446dc498f8caa0c224c6c1e729d9262e19c82b10aca51824c4c655061919d638986748b0b047c0908a268b0316042c2964720bd04b6096852a90e7010c43949879866496a4c2c6a906a1260637f8980867f0cfc4ae4983a58a1a24328822a90d302dc43449798b7e25e24c0c5c30ca91ab635694f892ff491404d837d04a124360cd890c92fb579406149038026240a4bdc06707f925e61a082528c1f183c94e497784a2094c0058555242d25d6aa28c3d152525ce5cb924c92e33c243338f0c90a31c94428496b80ce0fea4b3c1eb0355257e37f833d0619256695296c692af1f2c21d46d18d961b424a6ccfd039e2532283c50709112536aba855d2d8d251632a870a928340447f882cb1e3d24fe47581dc926f24dc205493b8abe4a72484d00f12123de249bc41109e257fa09dc73b027524c625a8866925b219c25c92b2924b4c8c32b856e9143310c450958120a501e6a25807880230044438465d8aba1972471c8e31b96053471b4923a742306a490c4a309723c1248fc60f281d24767278e5f09423952368c6d10e15246e76186651d8d2466afe8faa922f393c72e84351ca5245648a84b5096e44aa48ad12509724532489c4b31ee924467ba914d094a44f232ac6590caa15ba286c16d0a19243e0cb8844921b501405f81432bc9242e2de870a92130b1c86f4907981e468232ec5650cb9241633d86810e15240e00d814292031c2c1a886110cb923469c181970316234247fc61114bd23f619688f98cfa1a1438548f586f629d2477c8ef11ea45fc334917091eb199c335917491e7199c8b048f1816602c44da48efa23a4464332911491db278c1b289f491d7102c266841091d3490476e48e781360f1412848e59bd23ce40a5907c91c705440a48fbc91c337cc0a48f4c91bf0264ac248dd842608cc0ee88252d8d236e38c86d691b3218c52748d783aa073c0d648d58dfe1bdc344419d833a06440ee44cf899e0c0c0a148d391a60dc41b78af691a72f541bd8aca91a3050c0ee48cfa23a0b7c7b548cd85be3b6a465c0550b2e359a464c2d72041231eaf280be918b042401248c381e603ac0ee48c18b0e2a5a45fc8bf023e04844ca48bf934a046c4dc48bb917639e42b98e76917715e42bf8f12916f20ac36a48b3938a270c18c89d289bb04fc26e48b1821a050a457cba719da2932456cbcb062e2e82455c2db05be0b247bf833b1ebd085e10b8f1691530b7c8ba48a78c220aca44ec89d114e3bc412e90bc914f097c1358e9a914b09a4451c2671e15228662182df058e440a44fc2c705a6436244ece6d206e09947f0416f9fd239d4132905682d705bc0b580249137488c2a3484f909e03da449d499069522460f5938c90ff339443f8f20911b4dac97092389113188429183ca910f0374146488584fe2be243dc575242921e607a81dc90eb1604965486f83120772433c86710de3edc2598f8e90df126c24e8f9890cf3ec47e1485789ce4c02428c65128f521360f6816706fa06a2424c849168217245a248498b9a173c60147cb884a108c2de850a8f37077443192428f0b1e143cd815102963c7a3cdcdd5029a36d23c2d6531bb91df6386957885e3078c1b596ab05e11d4683b93408e531c8c2778d268dd71dcc9118d548ca751142aa927a8c4f18049ff45c585ce4f62106c02d274608342e2461f892a307a2e2c02d0f9515b6084948c8ad3006c12b456393360c444cf44bf897e1cd22acc05510d914d6005801b025510660f38418866f192418882a3066e0e92248d56b261d0fc600493f687071b7c1e980090aa60fe2193c52725bd0bae41c87b1106a1fac0de42458b8a0b7c3be42179cba0b7c73c42039e2e097486641f58336491209dc6530276135a07ec1730d5a504c1a68af90e7611ea05dc27b0dd64c3a007c00f017621041f840cfa5da0e1a05dc7290dee1c6c39640219cce3b2c1648ea6801f0084428853502be08140ff82eb075e0eac0078561070602ec870901101fa0b1c19388888177214410281ff01760c9c2ac82cb05be3fc205dc53510a2124401081af040a07fc0fa82010ad222cc45b884911a20a8c122861f0c4e3fc4753906721be085c9d29252801f057c1d5802110a214d40ff801d001e02ec067837f01fa158c45b8751109a399a07ec20503fe080c8708cf911660a8c45b40cf803a003c05d853510a212440af81ff07160cbc067901122a603f476540cf82be0e2c197801d001e02ec42880cf0ad321343cd4563892206bc10281ff047e22cc15184e921c23fc4234c2df1ead00861738851004214d40d7827302be15b4102855b0ad208042b18203053e1e141d588cf09220c1c182823f0dfe074c1a8846890a300842b682050ab615a4100856304060c3c42b82e712660c1c18286ff03a60d442348851119d215e010815f003a003c4378313063a23e4459885708d20df4433485790de0c4c45988518a6a057c0d78205040608fc428885729960afc16b8f4690df14d443c81af040a07fc101886f10ea0a8c11f885705aa3f6243cc879019f06bc067815f06a609cc14f88cb116e22141be837f111a23440f0815d0e1e221a43cc30f035e09cc0af829f075e21ec2b0887890f7007400788678176214610281ff0406214416a82bf1cca21967ec82651ffd214629a81ff10ae214412e885f84ca417a428c535040a)) (q (ReplayFast.packedGroup 6 0x44d433291389ee302cc05889b88d5f16fc3574f6bac823b1a06ac1f101a9178e39385e29e9b068c06043f5ad8a0fd27a4cfe51ce20994824424f849e0a3279ec5ed191e0384b494efd8bee151a77dc65506150fd6a8a83f5290a167c1854ef9816252b277bc7e3244e21ea770c26b1dc13bce2f68ef29dab193c1fd4c1b9daa306c134825f21653b5676a90509de703841464ee38caa0c1a42fce7b10be3fba74cc26304d23f6a2bec5770afa453a5d0d1ef2876041c08288c325f92a465d0900e8c3b187474c8a91201d16ce1d783ad12f216ccae6920d0e160c0c19f4a4d8136030a30ece99149a187248dc91b1d9520b6075882c9a6f34dc61787252d6e18da76fc2832bb93b567f382632031230646084109d8b04441a748cf919e400a751d52105693a86392945a9d333ae4801826b22353a5e159873b17ad343673c817b1e612296221915e912f22945e18379159112ae16390e2892747b444b84ab0925225e8f68d0d112d3a561338f129d2758ec8be4bc99dca40ac13591aa914b0db41b58ae09147228c5e488a49cfb3d0c3f2c2c720dd13ee27d87e48ffb18843fe4e47941a26942728a128fcb1f948d384491dc538d62fe88412bcd38c6b2c965695df11ac5774e2b892e12c47944e279c4e476424c8fc69c4f125c2588fb29c17125c2588f3c9bf33c5ca7e8e78986b138c61a4df3a08a3cac2529052979309b45e446f3acde1bca1a0c341070d37c65c385fc9bd70bdc19d81dc9bd317dc8154dd5a3d609ac78a4dbd9b7a40ba6e8c4971dbd36f68138497204921fe256849722ad1d263a4887e91a7234c5ab8b2f06e62ac26cfcd5d2039364e2f695fe9a9f13dc83b450f83a6353a0cfd0772585064e0cf819303b905b60b6850e89d3057c0d084e893031c144c04d8f856a56dca3b4d378e0e1bf43474d0fa2a20b2486e48679a1e219c25b8d369b171c8c38e863291731c8c45c4d8998ea0b4c48b49199eee403416390dc922f245c48c843d089e3e326c3c579263a47e26c1c90b084134be6978ce895cb523c2b28ae49b0357ec3068cad8222043465682b09aff242c2134d7daa8a2a4a6bcc7190d1129e653c811b15ad35de31b8d75ab6e5ada485c5b9121504060dc8579020135ce59f8a4109ca2d0a6b5cd6b15f135a601d8d689ae339fc224906e928b0e6c4a24d6fabce35b6280870a9ad74e149204cb1806a32c26b4c033006e393a6b2ca4716b2138c5a946878dfe1bdc3434d6390a6119a6b0c70108cd226638a88989abb357416c82c11ec9357687382c71f0d355eb0480311ce5353e0e681a8899f01a42674899864622621e6c4e1079921f628c887c85d7145417541238946048a63ec70d18f931b634f8c6c854b057c1524d4583ce35122a6c1df0a9933b61b495ac929b264c676428985122532241c715090533f630a8cfc9a9b04e497943278e3a0c9a6a5c03b2745352627f8555084e006c2ab848e9a8f02140408087001e0092668c21319a131f618d8c7c8ecf0e4c3b34a7b82ce29ea6a2c4e12d49153609a854c87870df41e14c3186de30c24b1c4e712c5350e16c82db1ef5350667c8b368ddb1bb48d084431e1534c6220842b226d34a66988d289a7f3cec163906a9a7b056c9b64d3b86125674412498f931e08041824d39ab8a29a269bc49f1262466a698c43f088a44a2697c6172a3a20ca42ed59d10b92f4e1908bd29a5b0c7c18e8a949a4f0c745404caf995e349c2238eba94af0c4418e8a569a5710d48994d29a29611048924d27995e449268fd32f0309345ea408f8320320b1c87247fd8e2250943fe4d0fa56624b495f88669a13558c524831d166d2496492870a99db33b4ac88b389a0f079c170c36d05c1340638d86da99fb0cf415840a5814a108a525ca4b147d22461c68891070d33e655b837316c92646352899099ef0f74a99485783be215a677c135260d292e5258373144933b61b6836b1571339e25c84a522ad338e38a83a299bf011c46f4cd98882112476646c58d8a0e3266ad3b5091a1ab2668c23325492d7e59b8ab716aa0bc45af4ccd831e230a4b5c86b12d516be0f385ae998b15d44654cc39c1e44340a48f7c998305b428440a983a602a441247af8f5e326265ecc510d11259e973896692f74b9c919925912f532e60b49272996300e47214caf887e110c7624cad87320772630cc6104d2318412f90b4994f308c6f147098dfa1c242fe4b97972e3f5a652c59729e64f8a5d3cba704be09a48314ca38af2232a611cc231be9327e851900304be446a3d6c7ad1fad327637c8dbc992715741fe4c87885e3bea640c25f04d63a8263cc68927961a3a621c579188531966328dd104c6375a632c25f04d237c2630ccc51fd50e260c7833b0711310e01695288de758e4379826104ce3fb2452ce73114a3b4a619c5532591308e12d8e189837593c8614bd5834e4ad25d3cfcb04c63f325d0d0ad04b6446a5cbd06504b641fa588d51509e92b7e2df825295b344a475d826521492a6e73c84312081228e8b988a320a12a5e77e96429523099c7644a4d84d209ac75c49e393c65302513ce7704ca3faa505c251120625724f1c43d2401266eb39899b04ca5a1a4cdce6704be3a521b1ca9b06de0dec1b18bae93231c6c36b431993222a0452b831914d1264e1b4837506ee2b4a4c8cd39062e0c8c5cd414d829a) (q (ReplayFast.packedGroup 6 0x9b473b4a27a192289c64090c899e738fc6798dc8a163097c7524cd984be42c2452ccd9114946a62208db0914b229476c51a79f8a113c72d50b59e86113c7224fa7889610d47d3413ba6ba04ea5c3c46d168d229e85a88a6963703040218b1a8a131f2c284418b83160492591c70516d20c3409e8b86962f265c2368a42836f2c5c5aa8b57036e2c8a8cec09701c5465e0568b04a32b272c4d889c313aa274cae0899680fb196403e512ba8e228b252cca5914d5448624f91209c7344ac16490d09bfb38e46fe82c91bb9464e7868eb1059239ca1b3c52506cd436e88b900b0582436a8c8c1d325414636668822aa3170ffc2314b9386262e4a8c4c70d0d7545d60f492bd01d13e0e8ba916b094a3e0a8adc7130e1e2c12498c93122b647dc1cc8610a30f15e442a4b8b84621042542ca85152611bc4d248ad971622b2498d38111910636083818c8927137c249492d925a14444984d45864635125d7cbaf165138861be928e98271c8c710424f8e225aba06cc0d9049d16ee1bf8c1285130754144428b8b760a2a462c20511892526007829b129124061cc890091bb080446e433786aa0cda8c2c4e52a3d220e1b68882925b0f244964931879224c2491c30f1245460e76f8568a2f750748fb5179919248748fb515b9192297c8fb4b8b86462e2a8abc2370815455601494f0a29b1f8c02a914981ce59c240fc81f12392b06112828c86bb0dd4676835d158145161178ef3053d44ee76f870a975f0da41ae8377175d3b161598ec5056144e6a958b34931f04144c748f391e645727c5c0af13953c8625696648ad315a43854d4f9a9e3bca088c2b3056204449484f1f846a499a467c221053d0a2e14595749193233c7c58f1f11923c8278fc2d1059e3cca467c8cf1a87350c80882dd1e3d01be0408227027a01ba7c5c2d3059a0b547c55133aafa08ea7accf592bdd3dde7bb9130a2473eb42188e5ea23f102c9f9823a91535484157484b9152212cac18f2a9e03395c78684a51e0143e62798c168d871bbc36150a788c2118c37d90a69c5738ac82584991e6543b67c2901b05be45ea454cf8311524062873cd9b1b320b7c6d94cfd99fa577c4ac4c19a9ce06aa504ca0908e211b460c4a09943e11ac50450d9893212c48b750cf89ca190409a9453098515ae2b5832ca187065c0c58844a17b0034a8850b99efa0b7c8b050b587320aba859cf95058e43ba275c0df09d6118a856c71d25bd429e0e7854295df2bbc508846d181530d62738c349a1713844d3487f90fe342a84fc2e7065935b629b8d6c833f067c205509b805e00e46da508fa5d249349f94bad975a0d7c56547c98f924f8a839c1d5039e06a23cbc53502562094084830c868f0bdc17c83470f2e0772822c4590815037e06d80de951f548454747078e0e1362250d0450942414a833c2d905b63e622a5c54b1b650d6e1ad81028387165c0e15065a6be297c831c61527110d1e0ee83471d454136412830c98ff1a8c63f5049940611c460143f789e613bc1fb4ae395e611ac571503b81ce39a2812d5c92a65408e28f852115c140769278b909ba75864a098832858b37941628dd2995b3cbc16e905c990740bc16e8f22924b249465682c5190532b688182c120a524968ba90e505924062383c6ff0e0a1c1c4924b4d995a0aca590cb4d165a0d6c59045bd8b7a44b258dc195118d245648a831306422c6a7ffd2771c4611446d34ff5acda465c7d984a11f2915a62df83450ad22a3a490c71b11021b5a48ec91d124259f47744fef888210bc8aa4fed84a62be41288565003655ca7e1c0550b2e3f0a7f5c6690cd63c527c8cf91222d3d667f582d7057e3d627f5cf8b057a43aa7f3d575067d3f963568af908f53f2e53b846d13413886327951291eb23d47108a2c91eb0dbc47a4ed589e6104254aca95063e29b240fc0e71c39141619d83048023207c282823b05321c9c2fe8c9d10e200442898a5716135ad43068932903f0a645848505149213ec3848727082214e440f4b098a0a1c9c14d85fd108232742ef8b09053208ec060960d1daa508c3444ed589ea545418c4b0985361044276840b07e20ff2478c8f11611141611d829b1f95131e263850497130054071952086c70d8c594464d8c9a3b5252bca5714d20c4c5c44fe19a4234aa486c8711ab5004614d800f0bba177c00846b7818202fc009890c862f289418b8aa68d6b1ad48a986b7229538861b88a3a8d5f0d143574ca7ab162902632cc65194d349e2278e2094933f8418f8d26922b28f418a8a488fa71f4c1f14913922a3db44898f7a9fc3586c5e040a18142109a054c1d9015135be4e289d30646265a40fcc9d09f63b744208d831ade140c40f4fdd8d4a0e127dccaab015e271249fd1ff1d9a457c228915a91db23b41b88fb8903f207c050893e9fb722c4a924f57858a0b747ab4fd994ea0c845ed4fb993ea0d5c4f3436586ca0dc45d54d2b9fb23ee42258d2a9fb344a48a58433226d207e2fe840b00ce2e1a336c81f0cd93a6682484a31e61327eb22912895232a4474c8c9e9f975a246988045187d3f0e94c85a89f73449421c911e9823304489d4fb19fea0afc8174faf9f5e0b5415f8dd29f5f380c15d8de49f4745d48ac84a122d53e768689005059244aa7c8d10d0896446a7c7c00907f517462e891f89a6334c4b4291289eef) (ReplayFast.packedGroup 6 0x7ac34280f68e5b0f1c39680c48e5f031436b81eb01d648dca24472dab461ea21e3c6d7018a0f1c97393e728fa07ac07b80d10e5a071c14b832d046a0a4411792ed2676108c76e815f01ee034497393e70536012c96988c50f2e155460386ff294a1bcc5948eff1d5a52d48c0472d878e1b5c14b832d018a08bc0d293e725be1be4186810926fe13ea36bc129018916fe12a82510b7e531234fc5bf04a911fe292851915b50f1e23f815f018a010c65d8873016e0a5c1e388c288ff513c06243f79c9a233473443c7904a0cb2062c0c508fe0f1c14b823507ee0c3cb1783272bea034421195a3003e29cc379872c87ef11fc1e380c5046a58bc19395f501a2108c069871d19ae08bc14b91dd01ca1b5c53986a50d3e1cbc32f832907ee0ac4583472f865a224c5b48edd10660e0c674447f846a031414b829108fe0f1a365cedd15f207e223fd2e727ce0c3c0f88cd7215a0c9c97695f52c5e0344211847f0d96568c396872f12be11242188faa92bf40c410b472f85361cbc08f8121187a11ac518472f853635f42e6821701662b8a396c29b1dfe29145af862522451b2eb1795f501a2108c1e98edc88ff1b2c14d85552bd23f9c36888f908fe1b1223ac47516d111fe17c832c878f031414b83c7045e08d400f894d053631a442495a3003e2534634844912f10f1e062822f052e08d41e38329078e4f9c448847f188e1a16391867d12163b7223fc3c727ce224406b80d323ba197c0728c472b460fdc36f83d3160e003497f43c7870e4f9c196895f0e5a224406b81cf08fe013c42788e9078d11fe196838727ce257c396838d12ce224406b80d301a2073c072852908461a141558339109e25e4224843108fe423485f9041239e01548db872e92f3477414d80e5042e25e434586230c4a1a9c5ab497991763c5c78a8e9112ba36ca449c4f52be63a749104685a3ba475c94994791e4a4324a9485f71bf210c46e440c5818a4bb406281eb046a0a5c117829101d61a1444983290e9222a45a681670d52474c1a748abab464c32449c15f01d602dc05c81eb065a20940ce938d11262f6c4198ea310ce15949058b1c91272f6c9288ea28d0b03ac1488297018a02dc05c81eb053622440d388ab0652224c34282050e76548480e813f10ce01ac298840b23b11a16455868512f2566c47e8c16912703ac05c81eb11261a149288b4c9127509ca224685870e1a1444948ab81d6224405b80b9065a209439686858dee497a062c0c50d0a22ac1948d952ba203cc19387290286230caf281750d4a236a455c685018a08d414b80eb01e60cb43a4952105ee0be446195e5215a0c9c38e8cdf1afe05d44558c830856405c82182dd1e4d405e16d82d91f59320e8338c8291571b942159017115645a2372d0b920251a16062823524060a5c194838501d603cc342833b169a230c37295d109de22c2342c3852ba21a1401383850d4a1c6432f80e50e52568c8ed8b06a407031411a829701d603cc1c2832d1bd6480c1c24685a9ba1a12901d0ad2406452a923c09b2681480e0238cdf0d0b030c04d96b2818b0a5c5e79247046a03144a68c4708360cb417b88c319be104414d9202818b2f3c9238d95018a0ca434282af052203cc07e9626818b2f3c9238235065a0bdc461829101e625f4023894d053616346ca820518d2212420592490a6e14bc0b9924f056a21ac2b280c4a493111487640c5853625140628feea48f08d45e7874897b70c3437c92de803f07ac00f4b05960a2f6c1bd8ad0a48b0fe427683fca47737840a58f2ea4631df4917c6e92b2d166e2cd80c4a44335cc355521d808e237c4614eff96a611ac5a34ead885e11247568eff059239ba035c06b0285485626684f492bb17dc465447f88fe36c2287c50f12ba143c9c6520585ee4812907cb690282481605181dc960f3c9494994790b2a015c03b90c9160d09d65a18b15165609d45205203909231a2900c64f28b9324eacc8b349777034c06b8c9317752c7652792050ec90d76676835d163947fe264940e8d5f1844357870aa3db52a49f151e19b4211247004d7d853635f2485c90b17753c86a6885aa99ff09841368cfe9b7b1bec38086d689433c842508dbca3bf1ba43374c07aaea301c4ae5051a09e17dc8284e139c26125c70d4dd1a02e10bc80f4c0d981a374261cc68d187218da790cf211b79476e43583faa3b35a045f651d796d24ebc1fe4a738e3a1b5c2df86a514e52fce2da8bf2a3a7511447385651699452e3cc8441048b0914885905f058e3f222c0c58124ad42a6100806d0049402e854900b04be452a8e8c5870fa1472689282951ee934be1368dd6868734bc92d40a381460d0c9128ea2a38f161c9bc51ab8c1a0442381c703238e46b42bd91aaa38f15cc2ba91aea177096c13490ba858b0b1416082db1c05367e6cf8aad06d62caa8e0d29700f546fe56192a1112d12ae25590129b3f0da41ba8ac8979f0a5c1c645039aba2f3c6cf40a58a06029258ecb1d06be2aaa8ddc0131925278e4f183b705b631d24f1c9e3297546968d28ee51e26112c78751a5a34a46ac22691e6a34b114422791a4a373075c0ea95212bf533e6974823a960b33e41b8836f160946de12e825f042d1cbe2c1872ea1eb432482d857b20b943262bc85750ae6417a71fce011bc60b247204dc9a39e410416490f49903)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2644875804300aa016c2bc85f904e6070c12d94b9214117e61e38f6900b6347414f8ba10a93068c93143c7812241c41238e0300224004884857905a643842cb81170e920eac42a805b078e16a4a7a880704e6486414f937105ce0cb4390910b0bfa097cacd90a08113010403184010111091e02d8549048e3ada2a4c0112002442404890710b2e016c2bc83c70b52110c40390f12456010411c90e105a63da448785ad011243f4200840521e612fc88143c79166442202dc05b0022400468e80ed01e203d475b823921c247dc1698f69272a0694223910480b744242a490f3012241c402d80e50b2e004480085791c060f1c0168077119653c439f87450bf248644079371266604dc18a8d228a9320b42a490f0905b347454a89b108863adc21f882d22092a5607884431d6d152604885491362100411c829721c229244998a56936300448008f691a3a0b4c06290e08a9303940089001221215e404890710a92380c01688cb116717dc885454988021ea21e3c0e5012241c48848597002240042bc8d1d1c0600b402a80770e8a203c2d58b5b0cbe0f1c87042478472004480090e123ee0b4ca658f688123442454a827f214209cc00890010af208c4701822f21c20a3c148822113623adc048825d285a1dc43b987e12446091c2a485ab0cbe22ca375c5790dd6527a54ac9b11d6e00448008a95154b09ac8854a958462380c11790e113623adc552801120024424a4f87770e86546c54a4aa593623adc11880e71c052a568798a952206054403d4a9588861ce497483ff21e126c600889b1045e47da512c6511af126c611790e1002240044c882d31ed126460d08d1d17410246048808f21ee2214850401180220f6c87889911d6e0114885844b086a44145ea90f693230f6c22190f0802308d49339109046a438411b8e0307b643c42bb801104e608b483885970fc653d490c88072516558c2e6910a80230f6c878823521c208dc701822d005e4424838801100aa165c14f80e500ee1cfc3a29219101e4f8c94582e71a25233611b88cc92bb00a42b980e712b924f62cb87e32432201c93448cd846a233249cc3db002122ce07388b2921f438400a80091a3a47dc80082d31ed220c40c5890e90f303b443c45fb853617ea494d6c3168922de38583c1267206ca447cf572be23dea445ca951a5a2f4a41fcf6f21aa0b1c80348038df224a23edd0670dc91d9602a83d4886710cc3b245d18afe17420d8c1b1280a0ad20d8cc1903611e461e986df0aa63e3a398c55d0aaa4ce445b46f1ad763e9c7c984391f1910cea6390bb196a096c1348433217d088e111829e8cd30a7c323c2850475189e8ff81dc8bc306fc19645339676271c2378b40890f1bc449c4479a1023f34164906887cf2e7c335866920b90d1e1a38b4c866f1cec9da9366862f0efc31341c9ac7a17dc58e8c8081f7121c1e9409397de0f9a03ac1a30fb501ce512807513620a5c0394075955a01cc0f284791566178450b807513222ada03ac72b0bf901ce5568aab062e11e455987910c321fa455b893d13621c8c2f080730b3217f455a407388f22acc3c8861915561fa455b84f3107e01cc18b81e7026a1edc3aa87eb25e2130c03883dd081d01ce18b8337154a11e455987910c321fa455b893d136203240f38395026a14cc447888b0dc61bbc32386490f0e1edc3dd87b30eaa07243c7881904f6024c40181e7026a51cc97880fb00e601d43989370862f11e455987910c321fa455b830f062e19442898aac8fd3079c27286410646502a3c8c7e91362079423c8ab30f222adc5588d4515560a644c8cc0d15691fa63c88ab7156211e43f4493dab462ab23c8c791127a1e44558847915660cac55585af06a625344c88cec927b0c3c23c8ab31562138c09a8ab506562aaca6480188f232ab4343c4f30d190cde23c8ab3051e2aac19b8d4515610cde556828f155611e45598ab709e60cdc3438aa7127a0d4c3c84aa788f22acc1478aab129a1e462d78ab0866f0a3c5568ab705262aac55a871708f22acc5578329154e079c1ce85e10c322414349833715521a9455c87910a225a72557caad156e13cc557847915662ac4a64812909c63dca557caad051e2aac1878323062e054c55b483f88f22acc401c4e3156111e623c8ab50e4e2ab427693ab136217841f38c8288f3178455683e708d62aba1f3c4ed07ce20fc23c84668bc32ab437d8a2517b62ac42f089b1275613b43f4cc0715650706320869908ee4ea43f487eb0fea200c0e092388bc31784641c46d155d2f6e2f08aaf156e568c23689b08bc32fbc51285e1156a2acc5ed8ab7190626c45588c079a8a301a641c1e518192f6e2f085ed17b52fbe1f38bee981b1c4cae38ab0980f0a5c5554bef8df61c14276950e97b7568c50b829e965343fc1609170963b09a4b1e482d834620b234fc69f0e150ac615782b100364892583cbef210d2b6eace83070c1a15ba539d36f227509262da8248946335a465845fb966a0a6c2fd8b1889bb193c26e449189223c1a4bcc4411a49259e9049125227a12548a1449192ce55dc8d04391872203242484967889a112c785495f8a524eb21eac02d07a92336116801091270694a43406b899a01aa439c47f15c11bc63788c0d1dd11cbe3f18e1e8e5b41fc77c915e8daf4bb409446858dae1cb41e3872f188e) (ReplayFast.packedGroup 6 0x74637e800703a215142028243000e08cc10983db0475090e37e81d10a8a0e6c1cb94ee83c30784b0e912a800f0e641cb8007070e4bb41c241d780aa00bc2bb85971e41001e0e881d707360e5c5f783b9046e08d446693d301ca098c35a8c4f189a145c00393c7015633ac0d480911889001e1cb839b0d6a31342fd8007048617dc30146b581ca08cc2cb80070aee0e6c1cb802f00aa01dc3a2880f0b56197c28b89788c0708cc2cb857707360e5c62f8d2517c6145c32f8aa684c7001c11986030486098c62f8be3005e0e7602a91ec84c715dc1198399073a232c6208c4f27b6098c62446038aee08cc301826d1196313a301c399073a34d467f8c6318b90ee61dc86030d6a2f7c66e46b584da09ac6644603992a326435a8c7704d232321dcc23317de165c00383b917fa090c3d78c95193200ec62a86b50ee232446398c8d0c0610d49ff8c7097fb110c0034bef9b1a11040034be38466334c68c47af8f5e1ad464c4bdf84ce34d2366c6c70d9a3342333c66726652f6e5ed826904b63d4a5edcf3104c63c6a5b6cb6d2ca12f5e02a886d0cca4a5c43d4bd58aca109a526c04514992e8667392ac919700bc2e688ca973f0114061450fa0e6143a5b6cb6d04d233625b6cfdf04c6404a58ecd9b1a5e378a58dc0b7031220944614ae58bae09f256fc6e123bd2ade958945c954b112407dc0fb07b639da1f4cd49245a002c0068ae481f72adc72d84451e1e15fc10388ff15be3c542c380ef243e00340208daf154a3c2407d814b05a63b1c1f48a270eca3a3416390cb1d650fa692083e9255618341638eb2954b161c10382d31d8e326c341937915492b7e55b82df1cb52ade2228f0f00964b3455b8f14957322145134ab785920b6c759856d1dad242e5eb924d056523fe47f842f088a4714a26842f1f522f7c9ee91cd05be0f6c81f48ff8892321a459cb6d11fd03660af88b2803b007406c418b83aa062a0edc1db121528c635a8b1a92871c744a1482d8e0a20b2437c3c914611e5e0e591b88db3065435a886e89d700f4275460f8db21e5a263c4c70c1d292e56f8fec8ec3161c3b0486983d621a247ac8f514952abe238846d17c527f639181f12c4d250e3519616896f1a644fe449f9286095214ec441087e0a720f0c1df03c2078c4cf449dacce1274799849f2095127624e84b71e5124be55987e2901b052c3b247bf84be42ba39ac2df235919ae3938df0887b49f461785c285d310f417487351b990ba67e48fc705d224bc7bd42e99f8e15cc3df8e5f00520ba418780e70bee54a433588cb1f423d141ff8bd5155d1efe3df8b1d1f8d1efe02396d31f8e203455b892f00e23ccc11d8579008e1efc1ff8fa1188635540728807017e48ac04e876f08ae3eb255bcfc70cd624be11a822f15723cca335cfbf1f8e0ba47bd868d0cd6054454f47bf9f920f5c19985551e661efc12f8f54901b0ba45a08fc705d220347d083ff1f7e24bc79982351ef60544523492fa93e2ae42bc877324465b641178f7a901b3f1c3758c971e650ba6174843d956e3e62174c80d1cbe0ba47aa8fc905262be421e8fac901b0ba47aa829b008e52e2174cfc905d2373414d800f0be220341168f331f8e097c375842f08923e847d68e5f00da02740239405004920361748dcd07b63ccc55c8fc685d30ba49a28f99079220347d08b9f00c60a6c9fc480d846e3ccc7cc803b1f8e15e414d85f11aaa201c406880f24321f1c3bc8d4b18aa0ba4118829904723d147bd88c9125e0aec1738311002227a439d80b11742219a1eac15107a92f562fb826b16812f4e97680c08e6b010436f82e9956e3e6420284011f7e3e845e988072456486411c82311ef63d1439a84bf125e12f41748fb697a73f1c55b8f9908023e842ca82371e6610147df85790b5619ac11c8f7a9743534c72f4b9f8886397a174c48d05d200423fbc03d187d087e0168c550ee6488c2bc8597183e4a2c10f84e70ec9087e2cb8055005a31543b89219043e1dcc91187770e8615e49458077285e1d9438987f695732ae458ec5f71f912ae67a28ab5156e3e6455c8047005a15e446580e529723d5412f8fc8956b15e401680550d222ad462a4ab99cbe11247e44ab788823f2255ac77308e22ff2559c0550af200b43bf92190e86201c03b8471285d2ac615d8010955f08b47994aad81ce3312555d2ed198d2aa696183068f831cccb46911c8a3b1f0428e87c28d6b1bf40e881290346150a359c6b5223a445c359911a954f48d49f14aa59cee3acc1608ed686a3059c1a8434982ce41941a4446388c20a2c23144a584fe08ea1a8cd8106a10cfe8cc91af094a3e5a0c5c1d303ae0cfa083c107031518460438410868f18441a34a0b954a09ac1348e8282d7057c505885502d63f6c6044aa5a0fe099c7474a958bee40324d8c1df03c628fa1c9c393071e2c4a4c8c0330201243e9d081b8916705ac94840d98ade210c06c48758da635e242ac903128519f633e84f4905b1be417c88a68bf327e42368bdc878f006c005824b110d091e25c887482f71ce4974409182f601ca02dc29f075608ea008c011200202448389109048e380c02a805b1d6e039c552869080b70f1c7b480112002442404890710b2e091c7018579132243ac02d85f10b52203c3bc949f04d2442a02dd109048e380c1e38f69002240040489071005a)) (q (ReplayFast.packedGroup 6 0x2f6c12d84a321811f2e5d38b968e6304441488731065a0bdc99c81f1093d1cc611a85a50472007437987310aaa58bc33892ed0842291409489168e634de4088c01d0c1a19ec38c83290221169600e860d238e1c6433d85a502230acc088801b1929028e07980eb0146230a2d2c329238d0a9e43c823a80fb0a442f7401d8da61b3c96f801d17a61b4c27d401d8c1a007403e82b4840b28e418f8a2c803b007403ec00d243d007630682b3003a0dfc19c85870c1a539c36986cf0d92081415385a5053e01f477981af0ade5b342e193b70f9516962c386d30d9e1b243068205107a5b343988944854f0dfc153401d86fe161c00e82a785ea0bfc17e8d7e803b0dfc2c386cf0d921834102801d1b1a21ac32c82a70b493636102860d0b0e15bc36486cf003a0dfc369829f107a5b34398401d80fa00726c1c28104a135fe30682051aee0c2c41e8ce690d303ac4344d7d8536003c41e4d25901634920d7c273035e210a0b2c00b02c935e614195cc854f20f414f400180020a9a0e0c00103810e4600083908ecf00043b3476980021da23b5c0010ed51bd600086f4900300044004d778d9e1b243854d758082487a69dc8c51a7514762cb851c9adb10143d44347868e1d2236cc25f293d1a5602e9364835714a40b481ef0355017e2bb83ce80bb017c02e86d8838f035c43481c6854f0a9c34a935a960f2c6c5834d63a71a32326a4c8ff2a1534f670684491b4534d67338449201d34be18b90d91f0512269fe84889a5b059c1be81ac9a4b4e1414f4d19889210bc77a4b8188ae33fa5bfd6372aa6122a5bec73305d12dee380850108c92dce174801109320b1c8254b6f834a499a529c27302ad27661958ea08e53186439443a98752055c4ec847108da2dfc6cb8b7a875334645b78d2d02ae27640f48b810e2a349468c8b7307521edc41187eb0eaa294c2f88b7b01262df427287e92a665aa497885752d721dba696c15708da2762692cd191702294c1918b6e9a332dfc0ab847113b12dbe14c8b6e82af0a440ab4d13863a0c4452d415782ae568c5b941579a4a2dcc5298d1917020c8c14d8b7f0e2e079c072846b0752344c3db84e5026a1d543f5947302ae54cc0158cfe9a4b2dcc5c08a531a320c8c14d8b7f0e2e079c1d487b710465aa42358d129a4750e46144d1d86be34f268cc29705222dba689cd1301260a445bd4d1385222df267fc76f00ae510a67ec4ed275533b65058e6099d308e48ee4ce7850e0a7a36ac6dd1fba1b5266fc945114d2b062db826504d63c6a4a0cfbd1cae09ac79545eb8bd60a7a234c94108d20ba4408c2c7002111a616484688bd717ac560433590220cd40ad8af099bb0dd466cc11b062d2c6e22184411d1d02960ea80a528c615946b1445d88ba0772003c007163505ae003816a99a7001ca9e4cd1800e490a42ac00710a901d60038074999b001c86148b7800e22da43cc00710f116ce00385b294e7001c539450f800e143a062c007018933260038cfc998b001c8ed4cb5800e48121a3c007068d32c60038dea9933001c90740a3800e028a357c0070d5d22a600388a88d6f001c35b4c95800e460a2b4c0070ad132460038d6c8333001c0cc4a8f800e2a3a263c007098d1f1600387c4833b001c0ce48c7800e231a3b0c0070ec132360038ea2990f001c6bf4c83800e54820c9c007032521a6003886898ef001c9364c73800e360a638c0071ae925ae003896a98c7001c66646d1800e1b424bec00712f9234600388d091fb001c47e4959800e2562482c007120923e600388f898bf001c8f948c3800e230a3cdc0070f35019e003806690d7001c43543c1800e0f0262ec0072d792bb60038aec8f3f001c3cf4a7d800e29f262dc0072c69313e0039476989b001cb5b4c49800e5b1a5e6c00728e90d6600383589767001c9c14845800e21123c1c0070f05247e00392368e17001c38541dd800e0772313c007123d0d96003862686af0d945d983571799311688691152006187c8894c41857a0042259c4b5096530fe15d82d31ec930765a18321148130661698f94981b0b541744b89800e363c00d8b88980f301c5a04c0986ea048418b4c07815a2b725fec11125752fbe1d58316838715e40e14be386465802342c007010e1a125efc6190b752b7e00682ab1a752a9e0038d7694b312b425782e891634fcc92692c288c74e1457c8462862f3e2418b84491c990c5e4588f7f062e3df40348987808e30fa458c42f1f1115ee33282e8896712cc174431788823e22034cf89089210bc22084451c9a3dfc7be8f8501e20fa49ee8dbf1f020ba42bd80691e723e1c2fb859729ea16a4139880715f20c5c7a54069800e3e242208f7d085e3dfc2228f85089239349ee815f013a011c90e8825027e08b403488b10e9125e69eb8c5b09ca4cca456c0070d09208618e8b2a8f5f1ebc410902104d64602410c26704da417a3d7ce7b1e2e09a476d449f800e127a15cc2cd05720b3c78e405382ee0c7408d8d1f00a51c266c585428dfb2b7c35e46b5864253aa282c1d30a091a7e7b88f8b00e5180e8ac844f22e517ee1f38c1d20110ee62cb8aa68737261c854428ba64a102a131c00705161a7a0e8c02d0201001e13181d10dbe001a1ccc82128e50e5e3b992230bee50ba131c709000e0104023923327a5090e4568a59151908ce2bc825d2859) (q (ReplayFast.packedGroup 6 0x150a483c907181e3e5c25891ae806b00d46708dd9005239aa53cc12925da2b1a01bc12903d629f2013c86f00624774013883b006d009e67484df10de00c40138a53a43e1a3201bd609006e355a518c6d5071925f61c6887292d7161c3068d7c806335a473580311e4513c600580130a6a0a921fcc3f909e20ff2488c65110b90e6ea8a839b2afd240e21091bb084523f65228b9691cf1c543898b3487bf1c441ef8cca91bf27142388b3486cf1c3c2e483668d7f1c34a9886be91bb186445648d782b64d82469d4b52999231e6b586f28313057c954809b03120654462802511ce0a0448f4873808208dc11c921f22f623223e4c23922351e5618b960705a60af47f947919d261db63b68e9520b51db61348c808ed73e5c1348f228dd7183400e86368d831f2440e427b8ed61e5413d40178012005c00a95d1109d184e5ad934f00bd180611c840e815f02bc0588072856b006c1e382b48b6f04a42adc98b0a1b237453c450985be262a27cc12928de262a267ca450252262a1ebc12907ad030e061890312f913265bd896a87af2914684898a85a318cc5a542cf85a20b3c174408ba28e112476184cf09f2022c4c383d7010e103c20884c90476451c2248ec310c6133e21791308993021c262c3db08210a568e4829522411276613815d1861123e47f8fc488ff00ec84d4039807200dca6b447b94aa0cb44c5442daa8a0efe0948316868f266c0fd828b05ae417a17dc7150e2230ea0fdcac10b6e3cc412e8f52837704249bf418d976e11b44f44113816e209463b40ff9962323205ec2af20c60aca04ac3db008e20ec90f809481331c2c19e8c4e812b011c05e8095032a512453e810501d628c204ac07d23e2155c05e809511ae32dc3a481ef1ac5025605e809923e21554690855b0aae15c403e930d008e060c0c7819b08fe07641b2918b01fe025482b91e905be3f0204ac113031a02540dd934b1dfd044e23f81d903361274145891102260eac9a58543115a1beca1a41bb9796097c16f90c681ff348422280fe8227518404d86c103ea3b7c5d3882511fa11a207fc42d1f56410416f91ce817b01f409480bd018242b45e740bd80fa026405e91f10aaa34840c180ff093a0bec16c82df03f631a207fc6dd24c6234c876844518d102f68f885570912123c26493f50226230a03ec099037614dc29c852f008e03fc8f885550aa6487c1ed8183017a534c298897d1b2a0a6c1a3807d0da10d1e2678c0c817b011c6de83bf017a025c1a343bf9b7a03ac1a3c347119106ee0d381a3013247c42aa8d21008e487c1ed818303760bee1748317077e23fc2fb842f1e4e370c17d8f9a877f0b6c79841bb9a4206ec1df905f05b246021dfc1fb11fe10bc2fb9043236638bc17dc2690dd507ee21791688377348416e82df1ba10636a5c8a532889026604c85290182011c04c88df07b6011c90f91f11b2a03cc075855b25a24c344618365031a317c012809d08f613b4193814305f60e2c8bc418d808e487c1ed8c0c81ff049c0c68d7b020a230a04cd30d0132011c0c191f10aae156c07f898707e250140dd8cc081ff05a407580f3016e0d945c88d610a11026602396330182030cae8949701d603cc04c850d1982184c1b240959bbe3cb4015904720b2415481e8fe91fc640cc1df80ff0c02165404a81fb0ed911fe631819b118d116622c851b10e5116623f8bfe87070b74798418387fe4c341ff84c503061e4436f800900160f4c00283830aa60fec2658f03086211648de4c3385b20b6c1744791898a060c3c88c33088e3c0a619c3ff00091e46262818307fe00148ea44c587fe13143c84c0d915a08ea0c1c3ff0666060c98683d30dbe00143d4855300120fec2628c0d089239c2606c4491e0a0b7c72a445988b23242558c2d515612f4e4ef846d04852c165828d408c1f183c1964bcb9e9e3cb412f8fc08047008c545846d135526de238846b136d201640287ac93172f4c7258bcb1eda3de42228f7527ba262a5e9c4491ef12f2e2208f7897770ce42344ba783da34b24c5c3db119210bc6548f6e83eb0ce4a30809b131615946c182b529ce32340068139118607d25cbc12905d12d2e31482e8955335dc6194a2f8a4a347c97748438cf635dc315862d108500d601a802f0076366a46ec11f024228ba431c047013a01b42d18201292e02fc434886301e62eec14888dc94872d2c52183231659167e92d83fd0b3e2aa25afc321179528f61888a3c919b069c0d2891c906f04d4aa0481787b6233240ac191017202dc41288c28177056c11f80ba8dfb077c19095468ddf33b47eb826d1f9919be34188ac87d71c3c1f588230dfa19bc41b86ef102d0fae3878815106a0faa4a2cd7706822412366c6cd12c924e649c823a919701948ce482190422902422cdb11b3609a46d2483d9e5612e482946958d2a4fba3fcc02d2c911cc64a6860ba7122eba2d2d4b7007a4fe4a7087f910890a2e1698c0c84b735e4627801b1b06320a088c09b26e5028eb0c860a80d30a5c187801d0c1a186411c85a502220cb48fd82f7046a1cc407980eb1186028c6418c8d271a05cc8f793791ba615c40348a45062e367c208828b07ba01cc14d8b5f06d644e451f8713219e13b4598406981ca2db4632825b00d231bc02a8b9680d301a474c425b974e232c630406984b601a4251916c84b7) (ReplayFast.packedGroup 6 0xe061778d230c6604a44ba82e885df4bb461582ef02ae2a4c5f690f9185215d46108bd10646055c3888a1103d225b44b787870f6e1ef43aa87eb10462744a6f8057070115d60498aee85df2d4c54992ed0d4e30ac0f6872b06ee150c2a2938b17da144426f84f3184e13b46148c210e1a4dac41a88230d69055e14b8b530bb22f4454981e702322fb497695a3185630a4127887d0f6e309c3f5852927160bbc37b8c212b3e2e4208cc5d90cfa2bcc0ab8c2102322fb40438a932b46335c6148c2b2a0e1edc3f58cf7081d04665498157184204d457981df17da137c171836f07421e843db87551046055408c95a318521c5407287e913a25aa42ba952882af2bcc5f684ed05de568c0498cd70a2214bc6058c2b152630a44ad87bb0ec61ecc3c787b70f46055c3a7923d047a084c3708d1d17691b866148bed010e2a4c35682a12a6e2e8ca8a8633115919f614b8bd08c37035c0f8807519a200fcb1744cb899619f21d2c12912ea262a177c4ed0835056e0ad831d03c60dac09982a305de0e9437086e30f5620da2ecca93052e0c745e843818e220e3cb5495330fd219042ba8d550b2a186c403922324561ffc1c087fb0bb21bd25b1cb5d062d2d864e989971a8a2732556cfd31bba413c556905290f7199443d4b5d832a32ea168c6b105a12d661bc8cd892571c644954b49825222fc4c5465b8642196a59acd63081d2c96190808a91fb234c47e47578e4a1d5a3dfc7bf22a52c66033845f07f92c3e2c4932095bf2e5c8fe4a47832a4aa24e8c1e7204a50220dfc1bf061121fe23896148433015465f8218904f21fc7d1480990be09ac85847eda17a4d9466693928f3b1e7411b905e8f3b08e48a9879d05a60ba23cec23922a600fca0e8ab08ebb15fcb314753852e295237ec13f11851afe00a817500cd03ee07d8f12899f46a46d342e385c62d6452384cf02ee2d4c35f8b3506d216ba2a6c54d2b462d0235fc54d142e2d022a6ca4716a60b8c5ac8b611a8a2cd432084cf0a42047427181df02ee04d409483210dfa1894174854d0ea618cc23b875d16ba49c4add86708cb72fbc4c544cf899e2d84523865b061e0c4c58c86510a262d0232dcb41099e2d8432d8b3505c63594279832b0115196e32d831d148d196e52382e316b204d432d8b630e222d4c6b2811f07310d6e34d835a8cb74bb403945d383de0852267c2e316b2291c267807325da2d8c32d85d30a3e2d4a32dc321148d174e03992ed16c60b8c5ac8a4709ca19042e98529035a0d4c1be8b250c461a6c35f45d396ba01cc9768b630e1a0b8c5ac8a4709ca190435a88270fda098c5a944cf966a35145a942e3948e133c5a082e3082b193c195851285c7133c1718b4109da20245ae872b01262d2420a8cfd13a22d4c9768b6316c2139c31085d31632196c63986332385174e0f2811f18f9133e59a82e325da2d8c5a9836d05c64bb45b1871103ce0e9c3db87b51046204c26785d30f3a2d84391895f16ba18a4665479d86461df4273922e8ba7133c17192ed16c61c440f383a70f6a204c3db882309be13bc5b083232461133e17192ed0a3e2d8a171ccc105c6324c1c6842c85c70b8c0398cc116c60de41d5842c85c701cc08d8cc116c60de40f9872b24ce0e2c1718b190626133a171c65b0282545492d8adf04260a8404c833b0ba60a1c0ee8b0f018e09f4609879316c21e7419082e299831c745a0809319fa2d2423689d0952b0eb414f446988d22a5416a8cc0911f223c7ac4d6b8d4e35aa6bdc2e9029239026b5cb530d4e17245ab475790c21a3a2c2c585075110de7f78436835b499c0f681690eae06540d646b9876e245c16b86b89ad318cc0084d63812a102a6b0c64105d5349e7ff8d26832b14d40218195017d2f162378bc4832b068c0ca80f10e1222b2543ca870659355e37c85429a4f36b46938e3a9a87457483d8e0f10cb165c8c3425d9562008442f82bf10c905be0b7825d04be09ac74f4c57846a1bca301c6031da5248e9d089230115313e62b92971aa92e7607395288f9b1f34777460b86a6182a07fc0ff0565263609488bf062e26341b4c36b06d201ca4c6c9c506ea26ca46bcc0517862e744c68a82906f0d7c46b426389c620da04fc09f04c5199e2ba86668b6709fc2d9488f859e223a269c2cf1a85043e08784d290df002c627403190de00c217dc71705f5350604f8d828ff300ec3fc4adf80362b7a5f1c1e717c534b62c393b68317072c0c547c18c661f020e0c5150381347e1a991be9a2300a45564b21956238e21abc35716412eee5dd88c899d3229c17f809899830afc16b8f1c952b0ba400882bd08d124ee54a900e89a7134c49d969e996f34444cd4b97875600860108ab1172e39ea654c3ab1d8d324605789d3016626fa446cfb50bee3eca0dad313036a22320d8d42b0361320684f8ca498c7052c4c54c61809629f2503ca072c19317e2ed899b029207ea58ec09b2bc521164228b1d04d6099c70c4c4f8036026c4434aa3863a0c7c5514c3181e20302607cc1f0c27022c257898a8313262c16c911a82230b5c16a8f3080bb00f4088945700ba06222bbc5770c252f3e81c831d063e2a7a5e5c1e903ca29c25d3c3a725aa0bea57fcd4515fd28e651c831d15a10976788825d218914b6391852c972f0afc732497389de25ca5adc4ef27612b0639581f320c2)))) (q (q (ReplayFast.packedGroup 6 0xf245f4402f852208b4129802f0792110403f8db104c207ac6fa402f81ca00bc58d81d7073a197c173875284a70f2445241eb95f23b72093c07f223e295a003c043123e001c093415f8b9a5352098c9b100e503c614d82e3052e239c03f80f101562cac5249631148234a42888815030e01ca07ac46b148503c614b80ed00fe07c407b80d324b24f9cb18840b082249142a9855d0b463bea076ca492d11021e1168b1081071c8c65e407f847201fc9768087268a07c4041829701da03c411b829119a2143476e898b15f207ec410407f846203c403f865f010e4d1414d884901ea07c410a829117d23b74583823715f2165ca5e95171b0e1bcc169906103f501fe0438297149201fc07ac0f12d1101fe038829701ea03c403f40f5810e292407880f51ada022a07ac4df01da03d448f8041046e021cac781271126187203fc087149201fc4c582370536057c0f58b41117a2cac5a188e70c720f642c380871482079c1d387b70f46226459f823110f254540988b151fee522c16383e683d708dc14880871492266c1ec85550b0e2eec129415f810e29242ad407f80fe03d41a98041010e0a946cf40d982be07ac93d80450aaa0a44a22884f01b2205452786dd14e503664a6835d1006520c06c484f800e32ea0f5c15f27ce0c2c4018baf129a35340f5801f0092213a5daced3089245ca549c297149105b680f816d16e215cc5da901910e6375c81d85f71526400c0a891c12db12a4e5b8816d1cd221cc6eb895d17a105b60b68445203505b65da815f27ba2f4c549816c97a740845b88bb5203221cc6eb831711922f5c5e8c22f1f992ed65da80951cd12ed60c188730156375c81d8b71202a00a480f85731b09162e2c587d0972f08e40974b71a2fa2dc45cb917d17472a944c388fe972f2e5c5c380471746487c8bf8bb5062e1a1416b9118976b2e5c5c3809522fa11148bb815f19ae05b25d1cb97261a2e1a5d0c14b062d2e5e8ae844122f92e1e8be84491dad2dc6220915c95ab508423449359ffa3acc135910691db3d4472d82651f891fde72d826b1f891e1e19c825a8bc70074319440782525a34286838d062d0d5e26d8a7a825f0d5c9a283570e4e17f41188c9d126a5b8411b829905361014942960d2dc6072c0e68d75061603045e98a9707d2579c9208c73025e50ec4cd919511c22e1a1abcad5080e1c9c2fe85dd0bc6327444084f32dc20a6414d808516e2529c06087f7288a1e1c976934b034e10dca57835708da23b46b74b718e4e3b7427d8c732912149c1c6894d1149101e56a96e10e4e0a6c942960d2dc607340408c9d080e03043358edd09b213fc6394ad58536500c393829b1dba52dc71a4a7b8116266c6b9405d80ba4aa40ca823a94bf052c7e149358e4231e21cac4e71a9509ee1ca827a8f2b11c42368add2dc22b523aec1290a1a367c18b44b7896e280a2c1c55f0452297a065c0c901962dc2161c5a300da491215cc7950572262c16c82c31fe112662c1875c892f126424b82e8919b38ac6f941559c6230cc51c8e310516420c45a83ab06a616044338511126a08e46068e1d0ff23fd402d85f11f86329465181e5023e04cc17380e7065a055448e88cd25f61c846ad875527da21043db893707422b2251ccba1062d20f651c883d204d09662c3812914f214d453d82589723143418b4b6f8012041a539c94d02ce2eba125c24b14e50f3e01783ce96a7415c73a844f20510fd642a8a7286870fd40a0834303b9195e14d8d090b9a2f3a26bc3171146052c42244d5a11e135492684d70cae074c6244b4b871a2322473c71711ce2cda402c5532265113682b8e79089a40b23f9cb3b15aa572c5ee44a1ac9a121c13584a08f5b1eb440287f295e7074c17e86c495cf13b43354abd96de498a549ccd71e9920c62b9923f0ba10bbe14b82ee82db012c96981a30aaa14bc7a693ab0c36501c41886f7225a05b202ec0f100b90186030806d081d2a361d58109283e0ce40cb8d41196a0aba2b6c04b0ad929666ad896b1ca1120e67187b71046120a43fc87f179d14f629e853f0df2573a18fc31f151928e652c8f23096240ba514cc4d2d691c7e38f900e9437081c135890914230b4c15d8f6692df11ac67f496d9aaa54a4403846d15cd256e14893f291c3022c4c584990962450242dc11f16951ffe141856885bb0b7417482db1b690b7616c82dd1bc910262e084088fd31fa4516831114511fa618e831315790816102832114711eae68589ac8cb7516462c865a8f43138c2738a1a8f0f34c404e96888dc7011c05f46e18a7a14fc37c960a8dab0aec7b0414d829a238235ac5db1d3a05444cd46a79bb209a4711467d97b60c5a14ac2951315196e7718a54807300e479145d99b820b1c6fd4575a4c61b4c933449d98ee067436e442d914a348421b438190b635da177c15705de43e44fc42ef80a60bbc23888be85df0e7c536832b0252262c189815713ba194428989f882af11c4029c2ef07022a4c02983a506262e8c328851317d9014e17782e315e60dd4549842d07021c8c0ab8a11015a0cac1948bd100a6144451893e10a790e0624e86b10701127661582e305de2bcc1ba8c290e3a15d45e88715063e127454983a509fa10b4117832d18421b5400e8b68893b0bbc579815714221444293849c8aeb0b8c1778af306ea2a4c09489750cb5) (ReplayFast.packedGroup 6 0x29242f8917529ea169c1178c5916f2188c84040cd811e5114acd823d0536009c1e6839f149208cc3d9878f16e217c40979003047638142bc802d042603345bb85a718b2530c5bc40cd84ee09e406480cd0b22359a119cce3074207a4500409f811e02ac01383cd073e292414d89c716862c340f48715281203243d991750f1e027c5b885f10466407c0b68441202508ce2bc949f10ca1dcc13e92230b2216a204fc29b223610bc2209111130e4432047c027079a0e7c52485f1013e1bcc5a185230ac22dc475c90032236428c0198233011e16d43b885d10fc21144311835b049115861cf968d25da367a291c3cd073e148c2b085afa5da5a322b0c3cd0536027c37989c703d2009c1cf8a49168650243d9878f161a03242f88b710ac215e42e3942d0ee6488c2d4942f0b2209f22b0d01f02da39a422790128a470f341cf829b1b3e148c4788e688a470f341cf8d9f0b5d027e1e6839f15f2027c6cf85230ac216be2d785c796e215e41e6839f004e17c411c822f1b4a320474145af853623c2291c3cd073e367c0138a49053623c475c409f813e148a2b0c16d18e9027e01383cd073e292404f861d0939027e0b38881069a32741e6839f004e1c9c0f7809f196a0cb2291cd790f011416528823f14c512ee0d3934a893b0a6c4e396e108da2cea1fad6e105364bb4501846d17cd0f9e0f28a68879b0a64b70829b031903fe0948b90804f0a6414d80ff25da23c4060802701de367c97681290a1a0c5c72e8e4f0da6112c72c4027853203fc14d92ed018223c432f890d102e08bc6cf81290a1a009c72182e9062e396c7228101059207eca0f8e4881ff327414c968d2dc20a4c390829b1102356c2ee840703de4d2c2948c17079a1084277868916fe0ca41f383f52936534c76e83d30dbe155c00695e101fd0f9e216930d000a34648b643cd81de5b8414c829b079a22046ad968d158e574c06092eb2696069c21643cd89f65b8414c8d5b0bba101c29484211db90e960f380bb05365b842fc824f0f6a204c1b887110b9e559a18ac22f22a50a96271884681770b8c05d8c0314fe0c54178805306ee0a945df85af18262fd2152c05314fe047c17882a5074a2af44c543a58176300c17883150e460a942b08bb10d360b8c1bb8a7f06262e6414b828f117227fc5ba84ef03ca2fd409a839102c24e2c5fd42a585c602ec601837700a618a456e8523054a1d8c41c85cf079502ee05d8bbf25da29fc178831d074902ee53f92ed15ba077c178805324ce0d4c1bf8bb116822a243ad878f0f4e0a5c14789ff16ea032405d42a595ba29fc0298379054a0a5c60389fe862b29fc18a832118010c5618a82f107490c566008a7f064230041788a7f2a7e4bb460183cd24ce2efc1b68314879b29fca9f82f125da300c600805306a60c545df8633157a216a18ac0530c4229fc67181e728161ed437488130a3e1df2178c3cd0e460c541a9830f00a62d041d58bbf05e24bb453f8c0303ce16bc5fa84ef12be21f45fd42f195ba0c541e683ab177e0c3c0298949071a0e141788bfb0a4e250c0b992dd003a210c1efcaf90d890f365a083cd18060c541d58a7f2a7e30040298625061e251c4a58bbf03ce12ec3398d070c7e18f42b985c726a10f369768add062a0c3c02983df177e0e141788bfb0a4e250c96e8173003a1b1457c83cd215a27fa1e6cc01177e014c1e68a8717e90f7e1d58315862a2b740298a7f07ce12745df92ed1806216c0ca81e700a618a41b683de893b014c53f811f062a2b749768c0306560a5c4ff81e500a6300463e832517310f9e53f83e7177e0c5456e92ed065618ca1f3c053023e0c5456e849d062e06541f3449d86da4bb460143e783ce186418a8add07bf014c99d92ed17f6300c28a83de862b0c541ba82e2862b014c0908177077d0a96291955e84c309a41338ee684a701fc11d40f7974a0c5461640f3854a09840ff80f72846011407580f3052e0a4493d86530aae2d3412983e729ba1b121f3c49d016e04fa129c0f7008a0a9413092ed01e6030a07bc1f101ed075e764914f1c1a455489740f780fe03dc14b823501a64964152826103fe0f6c0eb92ed0ea60e1438c86a507ce295c208840b126e22dc12943e78b12094c2058a56854b0a5c11a822d04c20a94a118a2501d607fc022811301560a6c1a98207192e0e1428288c3104a02746988205179e342494a878d0f161d8c3dc90ad29421444a378184854b0a940e7822d07b619640eb42a580fe57d2130c07f07ce4b9c9f382a5046a0a5c0ff889107b60e1c11681cf01ae18e4006820f0cb2295413088e92936261431b88d484c30cf4130884e8cb301fc9f395150616130432c897b08162922427ca55056621c42b2872319bd18e606b80d107b6485c2aa85a3884a3b721f3c29703fe011407583e701d60114a1182a5046a0a5c0ff838d0522044c3298a5511aa526a152c23507b60a940eb455b80fe156a0ebc07f045a075c894855b9d76381c83a895d224d0a9614b81ff008a03ac15283e7a42e0e344488557022652c2152c29700fe0394a27822d07ce0a94894914f20f227ec70643e7a8464c2448942a5a89e262c14d942305490f662fb85cb11ad0a9602985f721ba0b2c8a84261a6f21304afd425397ee1a220f5cd1314da0c4c5c641d787925a22017c2350792075c017968883af)) (q (ReplayFast.packedGroup 6 0x1c7466b90ad064e01b41f7861b14de025429884cb190e143424785f71f2e10ac7d5406d88d64bb466b84df000e0a5c1878a77176e1c5c3f94037863a2d7a017c7bf2021007e89a85f7226d001e003801f0666001c03f803701e608b4b17801f053602ec0368b1f005e156c894406d800e01fc01b80f324ce08b49f3801f1492130452b4037803e001c079829b006e02ec8fa8007003e03cc93385af008a225c56186a5149a52ba01bc01f000e03cc9338a49284614b452b401f80fe00dcafa80d101a658bc00f800722ae1044922855d0b4500de003822d000e007c07580452b4603cc0ff927b006e155403680b707c21d4c6908d3080db001c5cf809d000e508c00f861109da0114079926703e201fc06180d9086d007e1ed800783e2094c1008291052e007c03a93f301d603940038863008e01b41ff841b19ae205466893dd169501b6075806d03e25b140bd8a6f10b249ba003c253003e01fc0f8829101d601d49f9806d052e080400396c519f205ec5248a6f038e491c0a08c83118603c4548838906760c9c0ba40f583e214bc69085430df649ba003c29704a62e2c100801f00ea01b40f8829127e6001c07a83d701d60e7492380ff003e094c100807500da07c414893f31716001c07a80eb073a491c14b8385071a42b43698af311860cec23440ff96da2a44220820501fe2f6c1b7946e81ff0c5c169901e81eb03ac05c88150226236203ac01f00fe2cd407a90ad00ea0a5cb4680e5149207c42a186fb1016007c07584df04a6084c27a87330e120d0c18a827904e903d60728075003e0a5c03f807d0816292413b40e5803e07c414882530e462dac10a80e50dfe19448c689590012064406140e5803e22ac0f882152b461c8c14b829104a61a2407281270d9a16dc0c88c4881cb080440a80e505fa183446194e70eb9039640a82a903a6347c203887501fd01d620d801f19ae07c4b45829701d601fc207829b01ca01d49868c25149221248978e0d2252015c3098c6e803f094c03f95f500ca0a4400f87232b46311c4c1867901de076c76e401f80fe094cafa80d100ca58bc14b8291003e335c9d586f901ea075c2078a4883af080496196c527e622c42cf839b171658641e8804b19e21fc45a540f5803e4eac37c841b00fe094cafa80652c5e0a4407a93f31162167c5b38a9681eb01fc04593e7081e136c1ab8d73241a0a24a2a861c803f01fcb1795f5052e007c97690ad064e075c14d827d01ea0b8a13ec0d1084609f409482051812222a13ec6d30252195c1458a9a83af01fcafa80d12c5e007c1938423152d007e129807f2c5e57d4032839d0536039400f84f5097a2a4c42481d6803f094c03f962f2bea01941ce827d052e0a6c20582a7003e090e12188ae854f094c153825300fe58bcafa8065073a0a6c07282e306b634d469e912f2a36453a00fc11900fe0d1c00f81bb23ed0d1e08c825300fe57d403280d1052e07c432b8d09068e012c8308d571a750d1e56a8346873b4b0cb6283ed2489090e235824284fb09f414b835b129a0e34319812918d10d6e03f829b109217dc552840a84fb094c14d854d04fa0a9e4cd8885152d09f614b829b179d09e614d83d9017509de13b92ed0b6d09de14d88492d1a446c9848d28816f07c440a80b9016e09da003c0eb09d2001a13bcd5710b908ce72387a10465096672b84491f7909266d584491c6d08ce3d589a484072424508871e823303bc066c4f30c6502d69e78b7110e6457c8b6907f007612542bb87c880f70b7c18b40778b96018601380ba80673864030803307b6375a030c4411c1d00ce0198e0f08823862019ce19089236949ee8e1b05aa381470d8b711c32110470785f7088a10bc04a8e171c2238541f4809d05be384c18b81951abe0a6c08c4003889200cc055857910e63864073800310e6386407380330156081c03083ff22c62e04463916680c321cc0558bb51c3201dc3a2880f0e7e486403d80e7016a018432f86650406460418b8587058e4de48744061840e1bcc2bc81b90b5626b40668a0b0b1e018413f822b11ee0a7a101c665259a460205ac2070de621cc70c84d702a2446c1178a0b03721f8c43d865f04e646042c3937904b101ee05a8077252e01ea05ac8730156386407380330af2000e10194170d22546c3bb800322c61d1c05a83ff02ee2ed40a583be80f721cc055820725ce4f9c70c80e7006601ec14b822f141606e42e2839c80f702ac37982a7110a10c48b34077815621cc70c80e7006601ec03b805500ae282c8b1822f07fe446c0a88bb4840715e4a4f942d1b4906161698316819b17c42a38b708197454c16490de813f217c4048202811f188432084e11955009e40b8293004e023c1fa83cd0be20e9424e408f85365b847e54027811e0a6c01383cd073e29241a9838d0e3621042fc809f0f2a26d204fc8f104661eec3b1850d0a420612047c3cd0ac2009c1e6839f149217c45b8809f011e2a4411c822f18ca1f2c64080c78af215cc80f408f8536009c1e6839f149208cc3da8789013e2dc404780ab047a03341378573018e0f3414d8027073e292411987b30f1e275c3a796e113ed031e11e829b004e0f341cf8a4904661ecc3c787bb0e9a2dc405585f103d2031c06480e9190209da063d4452b3602ac12480c7248e032a124c3cd004e2ddc38a8b71073e) (q (ReplayFast.packedGroup 6 0x10bc737442d958610b223fd2ed018100e623f87f90071142ea378bad062d0bc61608f5a842b030497682f1198e0bc404a82150d22184411782350182063c0d38195033613b42a186f70a1612348a5450b8a16219c6a784e885e3085411c84110d22184411780c1034e19a443786fb275908563488611042a03841788205955e11ac10242158d2203040cd81a70a861bec29f821525da0eac1a980ab061e31dc29b823d242a349417888490a6609bc3c587b928360632348c4bb0181001e0038b168d0b001c52344b7800e2e8a1c0c007096d003e00783808bd7001c2f5405d800e0172339c0070f5519be003887e8ac7001c2b1465b801e196a334c0070dc5196600396d68caf003c3ab4655800e2d8231fc007169118f600387ec8c73001c4c6461b800e2a52308c007112917e60038c908bd3001c58e45e5800e237a2e8c007130d0636003818c8b8f001c4db45c5800e2a122dac007286116be00386948b4b001c2d245ab800e232a2d1c00719cd029600780a48047001c011459f800e1a7a2c8c0071711078600381e08b1f003c4c44577800e233a2b7c00726c9016e003805a8ac3001c334455b801e4132044c007011115360038f8a8447001c1114533800e14ca0d8c007036114de003943489bb003c26e4531800e4512297c0070d6d148e0078ee289ff001c50444eb800e42f2274c00715dd136e00784ea81bf003c06f44cb800e4122264c00f0e0d127600388f0891f001c7dc4485800e35ba1f8c00707e108ce003823288fb003c4c040a9801e02a222cc00712fd108e00786548837001c45f4407801e1e6a1fac00729710fce003940487df003c43043ed800e5a521eec0072c390f66003960e87a3001cb0a43cd800e277a1e5c0072c250efe0078852874b001ca69439d800e52da1cdc007250106ce00781b28713003c415436f801e209205fc007017d030600380c081c7001c071429f800e0a7a1b3c00713490d6e00389aa804b003c0124359800e272a1abc00713a90d2e0038996868f001c4e24343800e274a193c00713850aa600389e6854f001c4ce429b801e15ba14bc00713910a4600389a28513001c4f5427d800e26ba13cc00713f109de00389e884eb001c4d04253800e271a102c00713ed08060038a0483ff001c4dc41f1800e28520edc00713b9075e0038a12838f001c507419d800e27b20c8c00713c905fe0038a0c82f7001c50c416b800e27c20b4c007139d05060038a00827f001c4cc4127800e2732089c007134d043e00389ac81ff001c4f040f5800e288a079c00713b503c600389b281d7001c4de40e5800e265206cc007137d035e00389b481ab001c50f40d3800e2882068c007133d02e600389ee80ff001c4f94075800e26ea036c007138101a60038a1c802f001c4fa4013800e26a2007c00f000f01b4003801325da01d2009d5a300d9001e05c832700fe004cb1795f501a2108c06a8cd70e3a001c14d88ad0d0631c49928edc802702e419390ad19ae1c740f8800700fe025445686c701b221ac00b8069248a004c35f40698522035c92380d2802f02e4856807f000e22b4363871d19ae025406c886b193601a419381f106960d3404d84f703aa005c3a8924481b301fc205806c81a702e4003807f115a01a466b90ad19364aec14b80b919ae001c856807f115a326c3418095064e4ce4062c35d085901b6003829b00da0bc2061c5f7154902e600380c3053602e417840c380da02e6ad18075800e18cc342406d80da0a6c03a884901a501d6061807500da001c1878a83018a25a41f78a6f0f761d8c06c8c0517e22a0c4aa82971a8a2fe4072816901721bf2072c0ab15c2225c811955e81b302ac54181f1052e1c8c10a938b17e2144457088972abd034e003807f01a619bc62340d388d601d403f80d909be034cb178a771a0e2f92069c0d9018607c427a80d3271614a40b486f70a1603ac242836481a701d4036829722ca034c292851f15ad036603a80c30fe2459420d851100da0a5c069c897000e0c3c47d87b5102601fc46e83ca818701b406180c500ea001c187846b14ee2f840f3887d167503162358be6818701b414d80c51092030a062c06d018a001c1f7853107ba02ac03a830f12aa2a0c5ff8c0512d227443dd8bf90ec60fcc434845915c20574b168bf0818b001c1f7853114de035c0f8872316d608544fe81910991030e06185190a3e2faa061c07f000e0a5c03a806d061e22b430c968d016f206ca0d407580da0a5c5348bc308d617245db8075022e5714003829707de29bc06b892703e201fc05c80b7271614a40b486f719a6142c09f8359018902de00383ef00fe07c429880b725be085437d926f1a42316445640b7800e0a5c1f780b914de035c49381f1032206745bd8bb9261a043c033813f08fa14dc6624075800e0a5c2358bb707de08d453780d700da2f0c2e4892703e201d405c8195165602dc5de85310a323f040d38191102a067418b806712b604fc5ed8d4f02d502de00381950fe214a404a8fc1087e3e5a03ac007052e11ac5db83ef015601b45e185c914d207c4564852503be0d9c5d48075082602dc5de8173179a030c7e084ff000e01fc45682911fca365417b95fa818704148f740b782ba4b9497c817e80eb001c1f781f124de550c37d85e90bca4eaca748bcd02e603d2036c00725da) (ReplayFast.packedGroup 6 0xa94598834708da2cb40498b2a82af01cc29081e1061e055cb55955e82af01cc290896302360b8c18785f9015e0d5cad984df09c612740938c7b08e608e4460411b80e6047429081e1061e057408d87172c0653fc3dd84e30ec6557c24e80af02ae024c093415d8be207842f28073023a1484187960302b7258c3dd87632abe33d42fc80af001e250c0b4415780e6047429081e1061e046cb0187bb0ec6557c057846b052d046e060848f02be3b6472e90611e21038e007868c8147003c071832b0652200ca2e94ef01c6003c401945d25da236c35086a50e3221dc19580a30859038e007892a8147003c36f818311b61b746de800b0a02248423080ba801f055c3418575014603e431680e30712028c36b800f02b6046c34184f309de0f4c63f8295047608a452b40e386aa18ac3168157078206bc14f404d8ac217aa007c62d242e028c08d800d009a0124022800f0c9e19e46a9815c801f1c6400782350d1d003e0b8800f1aee1b2400580a30c56579c07184ef0a0d038e97680a302e2003c0058d772bce1a0c004862b0c5a06bc071801d001a0d54633822d053e186c183837f02ea0774277814282e31c64051800b001a0134024804502e219e436d86a3190e10ea0b8c0a302361c6436d8c6d02bb124c248415b82ae1a0c33c851325da028c0ab93cb073a528c27d41579aa2028e315862d066a028c369811b25da04a418b8c3d02520c5c098c4710835028e316862b02620efc293918f0236055c08f80a325da04a40ad86831f7a10bc7d2415b8c5618b40988d7d077e1c1428980ba82af18ac31681311afa0efc01140a389be18ac31681311afa0efc08d815b02ba0dac293817109c6028c144846b02d5028e1b5862d0c5604c41df87050da6055c23680a3178e1364485919082e329ac23680d082bb4bb4316862b02620efc6be815d15d211b4075415da5da18ac3168131077e171a0adc4df0c5618b40988705065630e2098c6c70da6241493392ed06d204c20abc35f08da2eaa098c62d0d8e1c6438583ef0c9e2414b6686d3023618ac976835d17fa08f42e0824d083a04c41ba87e909f104c60398b0b07260d1c0988b1316622ccc064813702ba1da413d87f502e1046e0c0811b02b61c6448296cd25da344c31f85a702ad060608d871902b62414b6682ef25da07ac27c415b85de18ac31683bf1afa014c0c382ef25da060428881e10c5a18ac1df811b0e321b6c00e8353035e35f402983a90e0a1c5c1d387b30f1e078c0ff820106ce48f43a7831d042608f431f86830a82072c0e696b3061a06440ad81da83c718b43158d7d02ad0606177862b0c5a35f402983bf0302061e5e2819c8303163c285862b0c5a06bc6be805307520efc97681e325ae1eec3d987630f1e061c100874f047a04a420d831703024b0400e81592d6606420c3c58f0c5618b46be80530e2e0efc2378691030e1712348c0ad168d163e315862d1afa0efc9768ae28a170bbc976850b06d22b2a285c62b0c5a35f41b583750d210d56315862d066b35f42d3411b82361e9c3d986a50d920bbc976888103c2142c029835525a9046e31683890d421a8c35286c90d8e1a4c17792ed0e3204a42858355062e046c34f833505421afc35b86830a820734114858e8d7f2afc52d46b782521bfc15c85130666508c49f42ef85320bba285c1290a15046e532811b15890d561aa836b15891a7e41b936315e11a5e3ce8d7a8d2b0fd4a57414d829a37ba0eac1d51631196600e91aa87cf06548f741e983d20f9a0d6c529035919163ce8e4080c7018c32c44238cf62512000c64500010dce1b98a2e83831c340e042f588462b6a146ccb505ea0a32348c2ef165d02661d78098840b0f4431f40bb840a02ea334c22b16de31222b1d25d053d14fe252829e899f246c7f58970888f2d0c058814086270c8431f40f38ac60c7418980f2888b05b48094417825233721e5c3ab0c7d0c6e08786b1025218cc42d81d6855304a420d82d085471ba43fe41f19dba322427d41e783ce133c2248e2283cf110c26740ff8b0e06cc63c40d381ea09f40f880ff03ce0a8c18d80f501a6190c41483cb2435079e13e80f501fe005c1a98be30f6e079c0f8c4e703e1079e0f387150d2d0a8e07a83530f7a0a8c00b8be304f9034e14c80d2854703fc18d80f50f4a09f4a9b82a300da04cc13e875910ae07c2151c37d05460aa218dc0f5063609f2048c095012203ec96680950306161c9e483db088a024422391dd023214fc4228da9082e366a29fc8bb0a7e39b42fb896c8a7f17dc45d86b10a7e09a44b68ece8a7f527c98d8830888f39e472e82d91db1024622283db0b0e4f2404a92cd0892111c42280331b9619a40484447888e112422283db01de060c96680e70a7e000c133951b05b23e7a223c449088a0f6c9668b711f8a0b6482d4445888a112422283db0d22046436992cd012a161c9e491dd03061a7c34a844723cd1a7e22281190da6161c9e484471c751a560738695088e46d234ac96f188511161ed8691023200749668095088a39741638eb4888b0f6c04a88bb02321b4c9668587279247740c1844501f6030c776896d1b591a4608c86d3012a1a4473a84451cf11a46224853f82321a5407793dd0d2214fa34ac6d3088e415a348c3ff259a05b44638d0d00e619a697681188a7f30dc9ee8a9b0892))))) (q (q (q (ReplayFast.packedGroup 6 0x46e162803281f7184c02040af85f21aba037c2812935015e1308e6a806f030410a8c77099a33e2013cc23042a176a003c299102e00dc02b84a9071a015c40b8027172e104425496e301821c9c2a281cb081e01bcb708037110202bc07d834f06c605b4001881702da0a4c05786f31db210bc76883e91c6a2ad400388b12876239207dc7270bfa015c2a281cb102e009c2548b97082201bc01b8881052602bc2f88af90bd235e476f834d287629644b591dd1192432411786ab01f6052c52f88f5027903ee18b82e90cca2c1203ece7f058e391202bc07d025e01f401396e11272015c161840a80af025403e881700ae04bc0374057815e17c402b8579005a25b408d8057102e009c03880fb081601f401b82931d7a3bc409c8af9085e3baa09ccef1015e17c474d86d90ee6488c2a381190f99046e05780570af2205c03880fb00fa0a4c2f880e70892310c897811b15f22274a4f9417068e1dcc191889a823710c48d84057902e009c03880fb081601f414980570236112481b411b8526205c013807d00e203ec205805701ce00a405785f12a5202448644057815e17c445d8e671cf239b41dd8d550b2a015c62788071c8648ac24083e51cde12f457c8e6327fe17fc9518e710c0a06ec73240fb80fa24e4b7082c280fb05d408d80fb027201f20bac11b01f605d440b823900de08bc05785f1018e0cb41738ca5027b41fc2248e82823703ec0ba8817047201bc1178037065a2d74173811b015e17c40638317194a04f4319908082eb009c2798881102e00dc39385fd0bba055e1a9832d129a29cc5d7873103de0d349ba8cb4827b0b7c7e64139804e13b419682f705ce205c01b9421071a08e4037822f015e17c4393934b03de17f4319819320c2177c86481d523ba32940ab88d312da422a08dc4bb071901f603e80fb89e6009a03ec32d193a178409e81cd027208bc5b48817047201bc0138037015e17c431990c90cd64c5c205807d26fe47744b68f2480df009c01b806f21f205d2037c03702ea00dc08d87270bfa061c9a5960d03de03ec08c806f1dbe176c469854a80df046400d937f09e201bc2ed8787252501be469806e82eb25341c680328237009c208840b15ce0fc40f3406f8c8a10bc71740378be201842d38881193a0a4c01b92ed00de0f5c08d854f1a024c5c00e81cd0bc1046e38d884125da0f5c5228129193a1e0c6678527084205d40be811b000d05f69768c9d0f06169c667888106a60d740be892082eb167c5a88e5280df003ca9d4037806e003c03740378e36210464e8783199e220414980370a9e340400e818102ea06bc642800b243e10ea0d7c6c503961c220c0d34b006f4bb438d8841193a1e0c2d38ccf11020a4c01b89210de64904ae6817d9dba25aca52403782fa1c6c4208c9d0f06333c102852708422a5c236803682fb02bc36990c9193a1e0c2d38ccf0be208bc11c832d05ce055c642941f28762c8c8ee817d25262e74792417da1ce32947308e9105be39120abc5f102ad05d61ef838502e610a20abc7ad194a176a01bc037063e29aa067d41f0672033a074c23520b502be01380e9015e055c11c83f102e9055e0ab80e9083e009a0abc187015f05f405780fb269502beb7080e9053206bc7898431015e472c920818100e60d1c0ab854c835f12dc5f440fb8e4e5b842948c9d18e503a62f88061025e24e407481af01f607040578c9d102e112421885130532453c8e58ab90909070607481af01f65b8464e8449086252243938c73239506be07481878182025425440e997d204bc20883f115ce03a20c0c817144d05f66a488ff0dce03ea0bbd14f089e3b1a0bacae7166903a62f88061025e2cd202cc2a32b2d010600f817100820162044c06108e2094a02cc231224e44a42fb90050e6e41d4a178449101e3aec3bc803d07ea327ca808d311a525b6c4c54041846e05c200fc171046e05c4044883b003e01642e88041243e112426740598082487c2178f76803f05c4044842f00b2007c22480611d7e04bc07493dd0d1903a62008c31140e13fa02cc0890ba2030c0b8804100c21004097925d14a6035427f8bd908da2f2c9c28b83154a3bf422488071d7a48ac1f187fb02fa0164074408982e220ec0b88175226e403c0c0808902e208c483c912f02e2010498a8176830305c41188171080244bc0ba9137201e010483c921f02ef05c48a7808b0af20104322892305be4ccc4c58807245612fc89f83e9290e484a0bac171201e05d40c0840102ee115c897418182e205d4118808920f2453c807912f286648ac40381b90cbe248c2c391d126f2080a0bbd14f046241e42cb8579080244bca1987d3245609cc40385a90be2158a0bac171279619146b68509201d05c60b88e071c1a10bc69e85d11c1105c670683c90882381a0afc4710c4a0502053c70d0c82098c0e082eb2d621f9c2f9866c80df13cc728402580de17b40708221270e41dc64583ed0812029c6a680251a8e057410784a482bb0a6c156852282b70d2c0ef815b06860c9419382990266190c17187132b19056e1a5817702520eac5ac80a306ad055e0ab839f02ee0d2c08d83530c71055e0bb839f08e20b8cb70800706d6046e039852103c20c3c08e811b05c6055c0ae815b074105761a3846d2dc22cb20abc073023a14840f0830f02ae123caaf875f0eaa) (ReplayFast.packedGroup 6 0x481c0a788b280f31f8c02a807881431c1414195a881232d4c22894f6800b1c74976800524ba03e42a28129039a0244050800f26724f742c38d2d018a18d40d984c90c1a1aac11980c308e20de2061c1bf08f5028600280a124ba030c02992ed01de0c34238809304f103be029847102fd030e050800501221c742a281cd25da04a407c87df24ba03bc06187051b7a04c426c83d711c208540af8497046611c4097813882bf04a4780824904b2039c20d413187b658641f4812908d20914a3c8215085e11242fb83791ca5030e002809107b61c74976812901f21f7c07780c309125864576800d0dbe103c26886d10e91030e050800525da04a492e80c3249a295419688e08187001404883db25da04a446680a101f249741eb88e1065a030c1198c331a5e1b4417c8b7308e204be312831f0511030e002925d01420cb404883db25da04a407c884b11420be436840a1800a038c05092ed0182001409487df01de1c74900814f0f8a08bc061837905d2096424b8e271c1637146888e54818704a4061847108360962061c129092e04c444640a1800a4bb438e87df0a8a073c04880e3025203040a7805307b603bc117830d08e2030c232841b1b963cc47e28f4309ee07ec55a4091a5da03bc002812f018204a4048841102f502463ec86ed120e12b425884491c9d001607792ed000a064405083db012a02440c1815f0252477423584710186106c6e58f9f19fe3f120afc12906f20b8c17481fb08c6189419140a1a5da04a40c88005025e250c06080a10fb213b40af8060825f4bb40ce80c5025d067697680c109f5064600281c7032105fe0eb81ff033a0d9c27e817e838f0d4c02984df25da11c413c81d709da1c4c20d836702fe106419083cb03390646029800509be4bb4338847104f2071c0eb81ff09da146c389812908360d9c0bf83b5062e077c190819d06be33ec5ef8190800b13cc002817b80a611c413c4005800a4bb4094800f128613bc06080a0800b4bb4094800f128613bc279800509120184286888c814313ec76e853902d607c462d8565014105ae48e844308920cfa077d2ed018203bc14e92ed025205ac6ba84010c0204ea0b5c0ef053a03e49768129083e10c40628edc81df03bc11887df24ba02ec6a7829881df4bb4077883b0faa08dc11c83df0fb25a2416a94bc81df1c742a181cf073a4bb43ea80ef12864ac4a2f8c8702d503be07784fa82d7119405d40d581aa0a5c0bd8d4502d51186319862923d110c60bb8237053a10c409d883d022211fc230413b880208dc14e843102ee11a4088813b08c217dc029848d1199118679782d720b910c61458177886201c402084731a961f0c9118461131608dc0bb914f0312080c16f86450462007483c81b9090b197c3194177890a122c03881770081122e242847308c2262c16c823709162dc40fa8918891712142398461053a01c402090ab181d1216218847f8bee014a239c071008208dc220900e88c310c411b8053127610c4029846100e2010411b8c1f04d217dc8fa944f1ed511862188071008208dc8078d4b0f86488c2308231229e41e40dc865f03fa04a2230c431053a08dc807808b00e201046a587c3244608c483c890f229d10ee2278eca886301c414e80fb0082022c24a83c9279e44fc4b393cf00e2010409481a3089e3b02216c99b05a607ea214c65f1df910166f4902c88071cd47ca429d847210a4202829d1dba13ec279840322ae52f416a87d9018a18ca214c29d080a5a22210d267074a498a14ec29d00e2108411c80408843020420183f309b613cc191832100450a76040829c883b3f148f396db23950a762158441080603041f98d1b09b60a74a26852909da0c347d5848b094646f2204cae51032561a1f6c27d0b960a5a1f2d51924d501de03b830487c7173402942a384e60a620d7c37905d20b4415181ae87bf031497680ef025f030476e40c58da6003c29392ed09ee04bc2ba933928c6109c948800b243e03121ecd58f011504be23f812e800f001c29f404d800e0132012c00700490f5e003866e80a7001c02943c1800e35aa121c00704850eee003861085c7001c17143a7800e2e9a1c9c00717950e260038bce86ff001c2f242fb800e0bea1bcc00712e90dd600385a28047001c011436b800e2a9a1b1c0070b2102ee00380ba86bb001c2bb405b800e016a1adc0070ac1088e003822286ab001c2994347800e476219ac0070a6d0c9e00385308647001c27f431f800e30d2186c00709d10c1e003859a860b001c26542f7800e2122175c007171d0b16003868a8587001c1f642ad800e0f62152c0072bd10a8e0039438853f001c2f74299800e0a7a14bc00706b50a560038a668527001c5454289800e2a7a0bdc00702f505ae003816a81d7001c075427b800e2b3a131c007153108a60038a5c840b001c51b40d5800e0352100c0071575078e0038a9c83b7001c53841d5800e2bea0e5c007160507060038aa0835f001c61d4193800e2c02097c00725da1b4c293800f09ee08d4379807305c64ce4050819308e204ba0c9c00709ee14c48c78536830f03240f2876683030da40398b3706be0de459385bb16c903d65b2919701e905f61b78304802f005c59c80ad15a505d6160801082b717dc41841118516044482f413d801e2ada09cce3301ce3c12097c15b06b1)) (q (ReplayFast.packedGroup 6 0x336c36495d12319043604e822d01fa040c118822f00860d741ad8097289e2954101883f086a327a081c22f24ce0a6413f822d152208c41ae80fd008641dc1218c13033e295a07ed3dd013b08b4021822f013a2324068829906ba09fc07e809515221a34068829920ee090a07ec22f045a027446480d1053209fc0218cbb1192068c219409d846208bc1168043013a0a641ba835b044a09fc08181a1034e31dc234810d01fa1bdc09b809508d2170c2c6958910ce0f8c0888d2a826f008c3c2814d04be238c087c50922a5040e04e80f3800a0e3204ec043051e024c04e85ab01e6117c08180050715040e0d390a681e708b411780d107e6040a062c09318950276116822f01a211a41d683af01260a3c04e81dd05fa0cc4547409d831e030204bc01d06ba0e34035c19b1b0101961878096808708b44428043018208c411781290261010e11780c5008603cc1ba4043808608b4118822f018a01ac1ad828500ca336c1d7809d0dfe46343288632813b027403581cf018a010c118822d045e0d6c1d78c4d06fa06c4142806519b607641848965045501ae04e8043045a08c411780c5110a04dc1f98c770336043c1ae81390dee16f403593ac827301341a881390d9e0e1a035c06b08cd04e6626870b275a19e44a9410f808604dc63b83f1051e0ebc08786ff06064632087c043075e08bc66d80c50e16043c93e8632821f03141178cdb021e18ca09bc09d008608b4118822f018a2214089816f25da008c62f86b50c664b345d981970cfe19e40b284c703f233a464386ad070e0bbc24d8f4905763abc22790fa813b010c1168231045e22140d381a50261010e1168231045e221463286f31522027405f80430cfa0524011410f8d06025c06040c5845a08bc062809d017e010c464813706ba043a09bc4210189043e04e80bf00860fcc1d28215021d031644280c502260c3c1ae8375026e097408481390e462952062c885144e04dc089830f013e1bcc1d78231051e176c12e810919d2160c2dc80c5060e115444e876f2452199a09cc113061e1bcc674825c826f08c44428113061e04c662f8022822708bc4cd410f88d20acc19b8bd482070ebc07ecce908d1025e04b80f399b603960048632816f02dc15e82d31ff502de7b182bb1e59025e0688cdb016e025c0d38095012611a4419886701ca0f0408840e5812a025c0d380d1012602dc234818f03da0fcc0d893690aca3f8205bc009012e011404981ed034e485c2ab81b1034e025406880bf013a1bc469582d70285025e66d81ed01a2024c750945b0df21bdc05b8045242e508c116828f0aae223c3298c8d1d8a025c42e40d18a9232ea064ce31186628e2049c09306fa0302049c09302ce499c192828f07660f141f988a72b360f0a049c09324cd02de31988c881270a3c6ca91ef064a0cac1cf80fd0e56497404980b3046a025411782390e920a84b0c82b3114e055430a959b069e319433e85850d7e29b40ac814708362bd406487668127002400280258c6623f2011c02505c600140e080b705121c34011820500a618841bc85e68047009405b828905c600140e085cf01a2024c0f185190d3214ac3109189106a20e43f587b101ca098c011806081cb190427081bc81a3009405b828905c600140e085cf00260e4c0ed824f06e21ed4409952300a502de01282e3000a07042e780130162002414c839303b6093c1b8938f0f6e1ed40f187a30f12204c236826f052608f42f680e11de60cd49c38213182608a413181370c920bcc15086ad052a1d2c28f80528167001431940938cbe14a435881390a55009623880138696001413e801301ca0094004810f08365562012c00504fa004c072852506960fb4059836706f60a5c068829903c2093c23583730f761ed414887d7102641dc9cf84130972114a009c275004a0024002863306ce09f40878623027e0a5c38785c90a3e1aec8f48529002611ac1488093022619cc6b0402586ce001413e80d106da04fc05b80250c5204c4009851502060c3c1e8897301e504c6294800504fa00945ad8130827f001413e869b054e1a64009813f06fa06b20afc6610c5d04fe05b83668047024c0114131821e02dc153869b01a20a5c1a585cb11050096358802507da0d2a012c113030602dc153869b02fe03441c782970e1e043c31086410d7a20d44178823100204c42ea85d7061e0f3413a8291004a04fa05bc51f01a205fc1a582970b9606440af8c13061e1ca405b415f82fe0a640c8872303de044c0af80130a524b7466a93b50b824b1c141862682bf0d2c14b85cb08ee057a0c8c2970696172c0bf80d1021e18841e880b6830743e413a417f81a20dc41a5415f852e1c3c0da80d082870af49768d688273147c23041318c821384acb412f98a615ba08ccceb047502960bb8170801b24cc587823a80130cac044925d001219e4325926324ce418417784f30666304c1d281f102d50026931832b01124974279833303e61cac609800502321c2c3448589284608444b28ac7051e08b417a836b001200341fd81431dba029422e4119800a0cac39580890e0228a43444089a4ba285c195828f000a04bc044811910761b7c1e98851100904be19580f99582499a044c0050656498c93383a5142e0a3c17b80f908861b2c04440f99d9203be73c82d31cb90316143829e8187) (q (ReplayFast.packedGroup 6 0x3427680d6822302548ab40bf90de02fa06bc00707e60fd41f88d93110d02ee11b84c5001902be0888ff881373d9c78e826b1c91018e0cb8c60807b375482e400d851e0034031803d0002197c524806104ee00141828371013602bc1f5862104f102be67187b510261ef40028305071e018438986630bea1bd41c087f101ae222413c409b800209dc1b88ce30f6a204c3db88230d39018e0028076807b000432f8a4909be00f403180010cbe292426f803d031a0014182800100c20dc467187b70f6a208c409809b2b2e0d1a031c18d00c200040028077060a0dc4031403d800e00f4779409b8dd2057a031c71307461edc41186c30ce900f6000865f051e2924031803d04e6001c04d8005284215aa04dc00702e208ec1ed80050002001c03b8305229e41e489486231df2454ca118ec880f7001c42291dd00f2282c377406380c6001414782350002197c524968d00ee446a031c28f00c600f404180050002197c04d928d175e02bc028844500f618cc00d87af04ae0b7c2aa87d1062d02be1e48edc80f70144222863326fe01ec3d7409b8002197c196809b017613d204dc0010cbe0cb400382f90ad5018e01e8083061e137c000865f0d0a0a3c031824d01360014057863b0dfe0be41a681570e92059c18b861903c2502c69c40af850200f4041828f00c6026c00286850506000432f80af051a18cc3a440af800a073429d85e10e8202ba05dc2830502001c5438c99068a14ec385409b8002197c01e8083051e0cb2031c09b04ae15942aa828f007a020c34280050002197c3188baf00ee31a201ec237047204c401e85af051e02ea01ec063026208e411b82b9068a0a3c05d803d0d2902ee000865f14921872031c131073a08e411b80010cbe001c12b856500c60ae42758b11056d018e00380631e7a02ea098c239046e000432f800502620ce431e863308d104c61478007058602ea08cc24b049a0fba089d1a11dc2409a088d10104d63ac2087ce4f1f2e09ac791410d9f3a2c847d840ef85ae310201bc261006e09b481640cb800e0462041c007047501462228ecd04d6457a021c85504aa197464a402781262132000c00100120504006c47100c10006000800d004e02ec14c80071de608dc0028ca10c3a010c99d8a4909ee304c64793e912ca020a021c077112e127476c402781760d4c0138723001a0a640038ef3270a0b0c628824a804f0a64002807700c2001c0a08bc103d20e9c23787b517ca1e24779823d088e09ba006c00526fa001c000823b040e018400283050e1e01dc013800d02822f040f480e704e100360008027000e08ec002807707b6003452b9079229e44a42be804c801b0014006402782e229240b88005000e295c006c00d0a590006002830500ee001c0008235047238f46f68de30b2e06e4403921900860a64139821d281a086c1bb80511c520b9c0198387065a1c8c326824b004d010e11c83ab06ee00ca000c2350086032c1d58951129e0c3c0308005060a1c3c03b800706ee0a3c1928b7120fe34cc80f8b7717362a0406385970372175c0999223000215442d88241216e18cc12a853518d1032e0a08005060a01dc0308bc103d20dc41d3846f0f6a2f943c48327047a039c137404380e2001403b832b053208d4139968d00860e1c087820b0222032c5ae80ef05920432088c32b0416001411a82c7042a0432087c32b000a08d403b80071fae416c026857107a63092086c0070206508449a804d20dd03be11c8299000e03bc0818283084647ac02690988207001c513804d0f5903be32285db0d0219ec12540cb800e372c7e2804d1e85027655880ca81130444087900e809b0a641398597288d010e00380a316e200cc03b901f20fe06e491387e2800f013430c822f045a001c081809d08d1001e00380431dba01341168007022608bc118802318be1864025941d04b9013609b8007045a08bc026810d013e044c002808900ee47440774089845e01340868007045a08c40448130821b08bc1168005000e09fc08182990012499c1a9863315bd01361168005000e0134044810d013e044c37980e50532088c1ae838d050a23446098a4881cb0014072410d800a09fc14c80090c66040c0268089045a001403b905f15620c52044c089013b09fc07c8298811308b4003809f259a03f45c5404d821a0274081822d00861834044813f0462161c92e804d053610f48e3413f813a040c1168007008636240894089811204da081c27f020604e69338298826f001c0218edc821b02741168005000e0432081c005020502261168005000e0224086c8c9013e040e19c85b3284102261168005000e161ca2c86eb01121c8c33c86f306ea0d742b4409d845a0014234809d0c662bac044872306ea313207ec00501990276003822d0086286ca5f820280af154c2ae859d0b42195c554403780ae3b32003c22d013a03f40818007289e00dc04983ab0b660fcc06083a52852336c032898b193e402c10184b5078100de14c82850462040c00380fd045a010c0608c77006e23ac0cf4037806e323c05d409784be0aec1698f46800f001c07e8b8a800f08b4118822f012e09fc003809327b5025e04e8103046208bc086927d01c608b409b835b012e526a09bc10d045e0a3c47b8136821b4974086413782060ebc04980d1013a08b49e2820300ee) (ReplayFast.packedGroup 6 0x41bc47c82c90c664262033c29904e6016607394aa808b2dc401980d71db1010e01480070056005c14e823b006a0a641398095184a01145b8803322be41fc3f1805916c500a6003802b002e0a7411d829904e611040338069005202546ec80431f9d01a666390f4805311040338029002e00ac14c8273053a01a40218dd880d3110403380290056005c14e829904e60ffc0348de11cee40d402a9149281901a608883e51bb500a600b8007053a3f3c6e78fd51cc20ffc2b980291fa2039c6c2406780ce11040038017053a08ec135857f00d201b403a8e851b3a3a341ff8cc71d0e3a449358807245612041648e89242239fa03ac02b05321104135857f00d2005c14e827300ea369c0888bc880eb01a42bf826b00ce001c0158017053a08ec14c827307fe01742fb94f5285e54646d4406d802e00ac14c8273000e0a7451385db02221eb2034c04500cf110401a8017000e111413580671d06025483d4067853a00d4019801716e2031c015829904e6044202ec299144e0a0c1a0942111f224d41648633007901663bf87c7079e047c0114045800e005c14e8215047500d600b8007053a0d4c01a8095008a3194353805d0882378c16c8dca808b005c01a8095000e011402c902d2176017416c876a80b3011400b8035012a3094003802b053a08ec14c827300b2019c07494f508e252b2033c02b053209cc00b8035008a0164497843f08560b6420e405986a6001c3e58fd700ba0b647a14045806a0254003801704d201142208fce808b09a400b8035012a00ac14c82730882010e612902b080a53d201ac02b053209cc1a98035002e001c676829d108a1db43f188bb29ea07245598e78806b0d4c00b802b053209cc003829d0156099c13688451fae00a407394ab0ed9005e002803500560e344c98016806b00ac14c80450069005e00b8235053201140988eb8805713b400c8005005601641d58325046a04a466380430e9236541574059a4ce00ac0028019071500ae3958009051e13b400c8007053a024c02183ab00560f6c0338af900b2157c2b285570d52057490b800b084a109c82281731201019e09480050c661ae202cc4ed0126010c1d5802b07b65a2427680930086006400283ab001218cc094802b07b61cac0f98059053a01a4246840b000a18cc034833d06760f6c14e806710d6491403680d3103e03da036c007055601b40ee830b01be116c107847c80db0c0438583bf208a083c05440438e5607cc0048005051e00649338325046a04a46638c5700861d2202cc059003201b40ff805388e2014a036c01900da0024358863302520aa431481af10b6172c51586450126039c78b406d86ee0024358828f00320cbc319862907161fbc34d832f001213b400c82050396075407582010c4204d40f2823f072205640b08193149603040588ea480b30064004805900da014a02cc01908e20162036c12902420b4202cc0090636004c18983ab082d00d601a83db09f500d61ed80190532003414e800709da14a46a7840b12063b7200cc28f003200d402c86f303da00142878af913b214d431985bf0376278a02ccf1f006b001c1be803500b201b40068251073a016a036c37d006a01641d5802b800e00aa02cc28f12ed00d6147803507560d4c00c800700b232dc04f82d703f600ac003863d0475016601a837d075600640028059000201b41908001060a01dc3118505219901b6000873d12c1016601a83db0756006493181a500b201a44b08ad91316110c1658ea680d303bc17482bf1c923d1c1328f6680b3008c00c8035046e0f6c93181a506fa20cc6c882e700d2001c02c8703000a0c84162869705ae23b47a183b91b9501a61d588b50756001c740817115b21b042218ca880b300d41d58686806b00140668005090a000200cc28f006a0fcc04993db01a2025400280191a36020c1d5832b064a02f4319914a806b08d4210401981264f6c068809500321082015c29d0475006661b83ab086e0b6433e4017802e0064056801280330a640068017053a001c00284f309da28ec1cd81e1146628b451a808f061e00ac11d4017803202b40998017046a18fa00cc299001a04cc00b8235014a039c0998299001a137c0ff800509e613b400c4017806a02b409983dd0532003426f800509e613b4034805904f6005c5688acd22b61884073918480b302b417d805915fe03d202cc3a10f6e208c056806d15fa07542e5805880db039c6774069815a0f7402985b515ee2b2c2e582e0806b04cc14c800d09be00d41ff9385000a13cc276830d00330f7400c80f100da03640478074803303541ee811d003201fc00b80b9055a552a00cc11d2b66006409a8068806b02ac14c800d053a00d413980070f9e2c1ca5581e6826f112484341338532003414e8007061e08ec14c8005005504c6022823704e62dc4019813102660f6c06b4133846e00cc0228b71026200a411a82730ae60f6c0998ef9009a01e447980cb198504ce1ed804516e208dc0198131000e113c83d413184e6001c76c893d1d0504462fb94f481af001c396402b801a08d4088815301ae08dc1398007071a4c7c32d802a822308dc00683db1daa295206bc235046e003413980070b12083c343838d005629543bd943b02f900ae1678b7100660c5c015814905ae02ee03c9080808b011405d800d0222)))) (q (q (ReplayFast.packedGroup 6 0x307c68287770f8e02dc06b88650eca047c8d340d78966420c85a8b6705be425206ac031040e011422790e6814b039c1d5806701a6029460f40d381ce0eac06a80e101a6081c0188039080608bc06b8865021e044c14c814b04e601e2070c3ab01a6005c11780d710ca100a06ac0e70756019c06a40d7a1120b7c79d40d581ce100c10380310072034c11780d705be035484440d7845e100c0698f3b040e00c401c80d580aa070c13983ba81a700c46e082df1c4902de48b8247076d02d6103828b0a1231aa052c4fb1dba2d9c0b540978bee44a41698f9680e30b24874404185be204201fc0110cca43ba018c239006100ee10380d28063010403880a50062038416682d5053a00ec65d92ed007e18cc0208071014a00c4070803b01a20a64118829d185e035201fc68d11de0b14322403b808201c4052803101c20b34118887305760a7430180b5267a03ac2278ea88063010403880a5053a00c401d823120c200fc92e80818dc2295201fc231053a49f40718c2f0d1a01bc53c872501fd00ee0188041007604ec03880a505a60aec10380d724f2471c2e880b7040610e47af403b8062010409d8587053a038c69b8041053a00c407190f912f900c6018803f0102010403880a5046200ec99e80e5156100ee52a941d0a6a05f2018c04100e20294145808105a60aec1038231010a03b41478023064200c422c85e3040603647ad8f37012e00ec0804031808201c405280ed00460c841d783ad04620b4c15d829d040e00c42168787013503b60208071014a0a2c0408207071234242f185cd04050206020829d01da30bc071927d04620024037c081007e0a641c68387078e351c462806f176503b6020829d01c608c404280ed01de105447b852e81df0e3498493b081db010414e80e30cbe01c405282d30576081c018842d0136508419c8725075a096a06bc071014a0b4c15d82070276471c10184491c91017e8778eab132241aa018c207006230948fc87732446017c06b867680bf393c7ca89911e75010602f85af047201c407680e1008211040c440ed8b4a017e097823900e203bc103805f01c218744c580f505c5017e10380f1184a00c4038839d01ee03b414780fb085a47e407c87770f8e307402f804081f70eb41d7878704aa09440c5810b18b103e607882312d122c4448a40f780e2081c14580891316010416f843a81e3197c00082e301e203844c580f585b247d2078c0090462039c007865f0002081c171829901e2508410185f701b103c6779835481df007c9ea828a81d701c402082cd0576438a074c2070fb5017eb0280fb00bd039e145968881c30b340c240d9840e30fc48c40d7a34e504485a40d590de4952063c0c7062d034e06982d90955034e1788316818f0b1c83440bd802e107a05cc5db013e3a745138665020502c600387af108a33b445188bb0f2202b6332804c8157306c632814b0cf902a60118299001200141d48633023e497401a885b05d218945c2402b80564972053c3ab1649023e04580351315020e69782351866233203bc7490e76032203ad4650e464ec4518406d82a2318a024c06706a9010e24c91f8806b010c0dd81290a6a01b4024801705c6137c002800309da13cc14c83bb0b7e0c940d683bd036e11c401a404380da2d740248017000a03f4279804280db012407c806980060a62024c069001201a409492ed18a615bc03a8299009233ac11d86790cfe12941ad822106ea1c2c626863709de07bc468879f069232e2024c06900ea01b460988710252314c391852d03de234453e8049126101b614c806902524bb4629856f0a6a01d432f800109be045c0ec828501c2191c2608049263e4f342a983f909ba295c036407580d2197c000832b00ea0a64070835480eb04a46298069065201dc03a407f992a419203bc1d3039a13bc3cf40758332174a036c2e3168a1c3c5958a41172a0e62034c069053201b42c581bb02524dfc27a81ef09d6247c543835a80db01a403380050c6601b45ae804280db01a403380050c6634245a2806d0d66513c657406d80d2019c0028d0920c21f02034c0050c66034409480190f52010a033c00d053101766198cac80b3022411c8045000a0c140bd885b0c52004c82f80e71866085c10a8c68808b19146e582df1bc500d61718357006a004a021c8d30fb1000e279828f09da001400184df008613cc14784ed000a000c171837f08e2195201ac127068600d40b4404396aa2d3c5978b5727860d62001c003001900d631080a6805356f451f4017800a000e00b802b053209cc003829d047600a402180031cf203a47eb914d1bc5000e0218029006a011402c8b7100063b6202cc04507fe010c014829d000e00ac00b823b053209cc66380590bb637b471486450fa6115c71692110592380202cc05d000e00ac00b829d04760114663804300521dd414c8273070e019c02c82450672039ca5587ac80b30a64139805900d1019e6fc81bb042d0176003802b002e0a7411d804300b901160218029053a1dd4003802b002e08ec01a829904e60114036806700b901b614e802b053209cc01a80290086011400380170476176c663864505be372c5468e3e80cf309414c827300da165c3f1804d00ce486432f8ee70ace18cc78b406d800e1eb40348f4328421f92034c299000e1eb41418a8d0682) (ReplayFast.packedGroup 6 0x2dc418b8015005a0b7c84082a300f1007e005802f012a011c0188207053200f411d868d000e088428b801f01165074022c06d004500f610a802f808a00f4017828f001600c410383ad07560ebc02d8cc900ca089c17e804b021215b409288c5080e388406d8362805f00bc022c60d008a002a00dc58700350116575800f264900be017803d8016081c0dd8c3307ee1124634402f80e6002c1178299005e012c084856d006a2a3406e88870df6053ca2f8a31070e065c658832c805f0a641398073045e12640188207009200bc173804519e601dc16f803d23c6203484b40779cb63d043fb821928590116039822f053209cc024802f05ce081c0228077019e027a03bc031040e47740218771243201da022c073045e0a641398049093200c41038045019e02e2022c2df0062081c8ee80430ee248640228665011101166e387e31e7d00be018820723ba126404c80b905c6010c3b887770fc21d0c017808d05be396c7e294951ea100be018820723ba126405c80430ee2486401785f70062081c02287e3213100be3b992230ee248643f08031040e0b7c03f802f292a356487340498532000c03980052842012204cc339056102361748031040e478c6798559212d0226018820723ba010c3b9922305be345477e807f85be3d0c43d8fbc805f3cd4432802e80ef01dc2248031040e439c9f18e9080ef00c4103804527c64262039c00b0376019610380890516262c16f84491d95013e0238dbd017d00be0188df705be36e200acba1006500362eb84088017002c139802f040e0a3c032822f00fe00540068017009e481c19686810cf61ffc5b6867d183612bc018820716da1f2c055820d18c9013e1048031040e013c5ae8c33109600cc18b8b7105be052c05d404f8062081c01b8791108a282c77c80b0802b01fc032802f00160a3c117873b009e01ccafd8015240e18341038c2500620cb405193e10d0219ec4b28e970ffe0c9c1fe840d2d1a0232039c20700ee00d45ae88272c9a121c16d844f0125013e03f806500160a3c196804f006a1c8c061404f805e0194005828f00fe0cb4051822f0062013c9f0841100e501fe032800b016a029c0328329045e02dc01a8b5d025207f420f8207184a00c467091f90ee248640058273005e563c002933b00fe52d4b0c80992c9502de05380650652081c01780050c66009406483e12c31029e032822f00160a3c19480a7016b02f400640a7805e307c05282db012600140fe894c80ff4214397919e80e7307cb4680a480cb002c1508207006208ec003822104260a3c0328003171501961718253162a2cac5208ca70b324f04176404f983e03a200dd37901464c82005c04f005e081c117801b00ca01cc084941d07ce20b400580b70e76481c24388270942593416d844f01260ecc03f812880e7019400d804f005e01cc30680b729620a641d8832b267218cc24f8658811b0c5c6818121023e4564091916a80e730cc60a4065809e081c612822f015200bc150803103ee019403982db016e1cec9038b5d19c21ebc8fc8c1f0ee23ba48cd91ad1c4a422490c810127c61d94a1b8055011a061a049c031235a3894432908880e7019400d804f045e00bc1038b7105320c945ae92070c0601cc3798af913c501ce0188033183e458483d866503a1019600d804f045e02a401782a10062029c14c83b10656019416c8c330f2e4f1404981a9082202d460f8b43162a01cc1298a411c9e05e40c340658e7600bc018820700660c5c0328797278a024c0d48603148a052c01b820d14150196425814b0259006e027802f00ca1a0c6639339016e57ec32c801b04a902de053804e816b099c1348e5c814f0c9414c40a58062350a032c207006a30cc3728035040e30cc2208c6880a300c410388a30f5e2114a488037806e0142027c139005f00bc0278b5d045e02949af873b2bbe0ce40328ef3283a002c09481a512ad02960178035009e107c0278329005e00d45ae83ab00ce00141c681a5275a362cac788d323ca468c04cc44f1e1901961dd804f805e00d40188411009e178c0178207006208ec003804f006a01945a18a412b1e029a032c02f006a081c018823b000e013c032873b0632304459e4065840e00c41ae823a809f00bc01a8031040e08ec346920711ee0d72017c04f005e0eac052806500621044024c3270091013e032802f0062081c027823b00d60a3c06288f70bc5013e05a83af075a00c4103804f005e019430694e704760a3c3c38cc911ee0bf417f937903ba026408a8411016d026604c80df054902de003820709aa307453d40b580620194208802f014a019400e8633040e10b40188039184a47e43b887e111724f1452b832f181e429489492871d750196017801d198e0192052c01d2841025e0188ee51b4e2194742406580ca025c017406580ca00bc00e80cc80cb00bc032801d00c20c14b4485c905a6110c72e4065805e019404bc06b01260fcca14406b840e00c411d801d071a0d6c1ae806a80cb01940528017012e0b8a052c061012e019660c9604805f02940178065075607d4193841f009100be03280a5040e07d414580b51316303c16f802e80cb029410a80b5014a00c4103823b000e307c1d280c1125a244c0c7819b0c2e01941ad8364814b02940188411014a039c1d580d3002e08bc06a82070b02)) (q (ReplayFast.packedGroup 6 0x2c00a8e728023002c91d814b00223c6477b82e8802b002c8288aac8023002c91d814b0af5003625280a88017002c008800d009a00440068033002a03440108015075a00440068033006a0a3c0058031040e08ec0218048801b00540089267040e0044018823b002a0a3c016800d00760344010c0e50041003600382e3042602a40058031040e137c01a8039007e00bc62a87770e8600343c987eb004600dc1908145038a361c01e85930e72130c2388126806f00fc005898b006e4342016c3ad000e0b8c005802d0076034402080438b0e015c9bf866914f2263a01dc02f008a00ea016c207001600d402840158022002c016804d002200b40198035002a002c01882070532513c010823b019612941ae805b0a2e5812019c00b01b100b600a8011001600c410385790476001c02a82b9006a010c019949f005a1dc413984a50fc2017c16682bb07aa43a45f9909c80bf081c00591f70572017c1608c451f2232ccb10405f8016081c15c90d121be113c2258ea7289a436a019c03100660b340b8402d8086081c00591f7057200c411d80070af200b4a4f87710eee1dcc9158743244625e402f82c10576443c62287392651017e0168207006208ec003949f0ee248ac3bb87430af21dcc9118979001647dc15c805f059a438c22090e880bf001c00590d321a21ce430f932921ad01561038011006208ec00380150016015401a829906ba1294a27906100b6145c657405b81c649f4a4d40218016081c010809d089e043202ac207002200c411d800b000e0b8c10380518bee080a017c03f001600c40b882d31b750056008800b005e0054026cb71059a0b0486e40158016004401780d90092161c103803104760a641ba84a5044a005453c829a8093002c5588d0e805f0044017800b040e0ae496691f68087002c04582cd05764392017c011001600c4103802f02e23ebc15d82d3259a36ea017c207002200c4005802f00960a641ad84a5020e018c3624041840e002c0108449013900fe15d82c7131500f60058f5d05a6434a01dc00b113e1b54045402f840e002c0088203006208ec003949f0ee6488c2148207001611a41018007293e1dcc911802d0c661ac40ad40158c0e18246bb949a802300440178014806f047c60f402f803e497200ac22f005e00dc01e803b16ba005201dc00b040e00ec5ae85028077081c6128b5d005a002c103803b00862194033804d002e345a01ec215006f00bc117800b006200f401b80330582478201bc00b006e2dc41608eb321de113c8834037807e00d40188ce1040e309402d8041006e01345054041801621940208d7105823a0c227907e8083002c05282c120d500fe0058d5d0086012400d8864807b00bc008822f006200fc8308d27045e0044017803f20c24694117802f002200fc01a803d0081013614c82730a3a01341ca8078808308bc0178011007e00d48308491006233841038c2523f221943bb87c7008220742538e8b089e424a020c02f045e219409b8096807f002c018803f00a20104227805e8083002c01885d8807f081c612800b003e010401f806500aa24d416387f680cb002c03e826b1cf9015614c8273006233841038079009a14740a58395021d00fe0188ce1040e309400591f90eee1d0c01f805510ca21b48d390b2807f00c467091f90eee1f1c0058d3f292642d2017c01127ba0044117802f007e4b34024405b8016081c451805b10ca2ca202dc00b20fa0b048364049801600c41038d171aba00540218865053209cc03d84d702960b0404d40438016010c16c83608087002c063403f80224b34117800b0062010c01f804900a2016c929805f9b320b1c6d0405b8af20e5a028c00b0062540a024c00b0062379c6db40438022161c117820700860a6410580b30cbe003c340810302320e1a021c043001634541638eb30892441a021c00b10ca01f42248e7c8083002c103804112820b1c05740418016081c7dd88652a1100fe00580311bfd00be008801f800a331a00dc01700cd0056005803100660b641608dba802308bc0058031040e010400f80150756046c3a48b7108f200d45ae892515be006c4c880110cca16b410f91608037007c00582070f5e09ac0384011805a2dc424c800b008626443b287710cca139427387dd00224f448b74015802a2d74005821519c9005600a801f093208bc0058031040e006c01a802f170e046c23c88650a3a0142017c015003600d4017803d883e019a017c015003600d4117802f007a307c25684a720c200c48d28d2710ca425201ec00b01260b2401f805e805f002c01882071bfa464cafb844f2a0a2194848401b80160104103824505d21e64164844f1c9100561178015012a126400580410062081c5ae929328f20ba445082c90cca013479b4015803e1264117800b0062081c00a801b006a2e1c08d8479124a219405687ae803f002c16d8174803708bc00a80350096002c14c90610036065c00f838700ea150419686f90df60f1c2ad401f8096418401a822f027a4ac4307401b806a04941c68105027a4ac42f04015801601040188207252651e417482c91e6e026c432400b805e0054005809524b9005600f800b0036005200fc015005e08540354015801600bc0238207003e0054a0e88c8802b007c005802f012a011c117941d0062081c619884b0066) (q (ReplayFast.packedGroup 5 0x4c1ac863310b5001e23882e28007003c001800700160f6c11b841100ce34240458171000a2d145958a412d1a24a49c8814b2b72005a005c00707b608dc001868d19d61044033800b011605c40368a408017019c45c8028800f000c005801b00220034003823b02ee0e2400a800515463f62006c01b00220a8c6848177003e08ec006835d0166134c01091f720ca060200dc0671a120f62005c00305461a340718c2f24fa002c008801b003a0bac014802d002b172c1bb8014803b05dc00f800d0c16253200dc2a306ba24cc260823b0c1a0094042836e8017000c071800b05ee0072005c0671041000e1518003004e002c00d84df010e34240028b4316562c54b4689290905009e15180030016006c26f8005004e00a40478a41023e2cf2005c01b00160a7411d802f06ba00a6014831d1479002e00d82e31042002a017c00b05c500b6016831d172500b653a831114c1009e1168b090a59000e00180a88017002c49d4025856a02a2010c00b0bf5007e0059002803b002c807401780160b9200ac00b203d0046007801d046e05dc14e82990462021400880e324fa30bc1c3806f01de0f1c48880150046005c0f54015803a003c0428011053a294a008c01d046e005400f944f000a00441c6401f803a003c218800503fa0e3200ac00f003a05dc52a8231053a0054830808080230694008401588620a7400a401d800a0a6400184c5001e0a6411d84a50442000c11d8007070e0d6c1c6801d24fa1a340f78350803b002c1718a551275005e005811f1e62390c2278f22802b471c93c853c8023002c048844c801f08d4002801506560044005800f03fa005a008c015001e002409480050a1a004200ac235001e018400a8035000a0c1400e86830b92016200ec00b000a003c31980178e660bdc82f4015802e305c00a4017801e002c002823500ce18ccac788d320a5005600780f30eb900463198b7c801f08e411a80170022003c00a8095003e00d41d983b107561d241478325004e0d8c4548c5d08be102a00ac017006a00441d883ab001e2aac00a4017a4ba004200ac84d02c61d2419282ae802301a40078015032a10440058215046a011c9ee816d07ea1d24008805d1ba6020c23f4015882208d4007822f002a012ca0e812b020a305cb0686f90bc100568ee8005182e1fc4319832d002a11d400b80530465005e00581ab09122332007c00f002e001427980248023002c1c1905e801f4974094841f001608d4007816d000a2532007c011045e0a641c68385001e1b24367801d065a02843b04011801608d411780f302da212c02e82dd05320da44a68273009e004403d8a3e802b) (ReplayFast.packedGroup 1 0xf00060014015800324ba008c00180050002006419085b6800b000c92e80030012001401a800706ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34069 : (runProg 6 (evenMask 217) (s34069,get4 s34069 0) p34069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,Z7226,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5786 u36 36),Z1848,Z1848⟩,⟨(R u49 Z2920 49),(R Z6816 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4110 u76 76),Z7352,(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),(R (R Z5019 u36 36) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6071,Z2108,Z2108⟩,⟨Z3110,Z6920,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z424 1),(R Z4444 u106 106),(R Z7625 u118 118),(R u1 Z424 1)⟩,⟨Z1383,Z5184,Z1383,Z1383⟩,⟨Z2329,Z6346,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7022,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,Z4700,(R Z7732 u118 118),Z694⟩,⟨Z1536,(R Z5492 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2549 49),(R Z6683 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7122,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7247,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z4902,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1918 u102 102),(R Z5840 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2977,Z6844,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u106 106),Z7422,(R u65 Z233 65)⟩,⟨Z1235,(R Z5055 u76 76),Z1235,Z1235⟩,⟨Z2144,Z6127,Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z6943 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4508,Z7646,(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),(R Z5355 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u38 Z2366 38),Z6474,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3295 127),Z7042,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,(R (R Z4741 u36 36) u76 76),(R Z7761 u118 118),Z714⟩,⟨(R Z1627 u24 24),Z5630,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),Z6718,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,Z7144,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7270 u118 118),(R u65 Z65 65)⟩,⟨Z1027,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1027,Z1027⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5954,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u63 Z3024 63),(R Z6883 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4286 u86 86) u106 106),(R Z7477 u118 118),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1293 26),Z5127,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2212,Z6167,Z2212,Z2212⟩,⟨Z3201,Z6976,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4568 u36 36),Z7677,(R u79 Z557 79)⟩,⟨Z1482,(R (R Z5379 u36 36) u86 86),Z1482,Z1482⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6547,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3352,(R Z7065 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z733 15),Z4767,(R Z7810 u118 118),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5715 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6738,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R Z7168 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u106 106),Z7295,(R u65 Z117 65)⟩,⟨Z1084,(R Z4990 u76 76),Z1084,Z1084⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6023 u118 118),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3073,Z6901,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),Z4338,Z7577,(R u79 Z346 79)⟩,⟨(R u26 Z1310 26),(R Z5156 u36 36),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2245,Z6230,Z2245,Z2245⟩,⟨(R u63 Z3232 63),Z6996,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4642,Z7696,(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R Z5415 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,Z7102,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),Z4837,(R (R Z7846 u116 116) u118 118),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5763 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6761 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7193,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7233,(R u65 Z19 65)⟩,⟨(R u26 Z881 26),Z4881,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1866 u104 104),(R Z5818 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4120 u76 76),Z7361,(R Z189 u76 76)⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R Z6090 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3119 u116 116),Z6924,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4466,(R Z7631 u116 116),(R u65 Z440 65)⟩,⟨Z1390,(R Z5315 u86 86),Z1390,Z1390⟩,⟨(R Z2343 u111 111),Z6410,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7028 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4722,Z7743,Z702⟩,⟨(R Z1550 u86 86),(R Z5598 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2576 113),(R Z6695 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3528,(R Z7126 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,Z7253,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4908 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z5850 u106 106),Z1923,Z1923⟩,⟨(R u26 Z2984 26),(R Z6854 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z244,Z4182,Z7430,Z244⟩,⟨(R u26 Z1241 26),(R Z5076 u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2148,Z6139,Z2148,Z2148⟩,⟨(R u127 Z3163 127),Z6960,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4516 u36 36),(R Z7650 u118 118),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1429 84),(R Z5362 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2378 112),Z6494,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3299 127),Z7047,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z718,(R Z4746 u76 76),Z7765,Z718⟩,⟨(R Z1631 u24 24),(R Z5653 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6722,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3591,(R Z7149 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3911 u86 86),(R Z7281 u118 118),(R u65 Z69 65)⟩,⟨Z1048,(R (R Z4950 u76 76) u86 86),Z1048,Z1048⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5970,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u63 Z3037 63),Z6888,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4296 u86 86),(R (R Z7486 u116 116) u118 118),(R u15 Z308 15)⟩,⟨(R u26 Z1297 26),(R Z5138 u36 36),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨Z3210,(R Z6980 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z579,(R Z4578 u36 36),Z7681,Z579⟩,⟨Z1494,(R Z5394 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z6559 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z7070,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),(R Z4791 u86 86),Z7814,(R u15 Z741 15)⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u38 Z2767 38),(R Z6745 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3641,(R Z7172 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,Z7321,(R u65 Z128 65)⟩,⟨Z1094,(R (R Z5002 u36 36) u76 76),Z1094,Z1094⟩,⟨(R Z2029 u111 111),Z6031,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3087,Z6906,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),Z4350,(R Z7586 u118 118),(R Z374 u24 24)⟩,⟨Z1343,Z5169,Z1343,Z1343⟩,⟨(R (R Z2263 u36 36) u48 48),Z6250,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3237 63),Z7000,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),Z7711,(R u79 Z648 79)⟩,⟨(R u26 Z1511 26),Z5432,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2536 113),(R Z6619 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,Z7106,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z766 15),(R Z4849 u36 36),(R Z7851 u118 118),(R u15 Z766 15)⟩,⟨Z1797,(R (R Z5768 u36 36) u106 106),Z1797,Z1797⟩,⟨(R u127 Z2849 127),Z6768,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,Z7198,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7237,(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4886 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5826,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2953 113),Z6831,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4130,(R Z7390 u118 118),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5036 u76 76) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨(R Z3123 u116 116),Z6931,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4484,Z7635,(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),(R Z5340 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,Z6419,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z7032 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4730,Z7747,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5606,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6706 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3538,Z7132,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7257,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4913 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5855,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z3013 u90 90),Z6869,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4254 u86 86),Z7434,(R u38 Z263 38)⟩,⟨(R Z1283 u90 90),(R (R Z5081 u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2152,Z6151,Z2152,Z2152⟩,⟨Z3177,Z6966,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4536,Z7662,Z512⟩,⟨Z1452,(R Z5367 u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6519,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,(R Z7051 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z4752 u86 86),(R Z7774 u118 118),Z722⟩,⟨(R u88 Z1649 88),(R Z5669 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,(R Z6729 u118 118),Z2700,Z2700⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z3986 u86 86),(R Z7285 u118 118),Z88⟩,⟨(R Z1070 u86 86),(R (R Z4956 u36 36) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1944 38),Z5990,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3051 127),Z6892,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4310 u86 86),Z7568,(R u79 Z328 79)⟩,⟨(R u26 Z1301 26),Z5146,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2229,Z6210,Z2229,Z2229⟩,⟨Z3219,Z6984,Z3219,Z3219⟩⟩,⟨⟨Z585,(R Z4583 u36 36),(R Z7686 u116 116),Z585⟩,⟨Z1499,(R (R Z5398 u86 86) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6567,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z7079 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R Z4796 u86 86),(R Z7835 u118 118),(R u79 Z745 79)⟩,⟨Z1754,(R Z5735 u106 106),Z1754,Z1754⟩,⟨Z2775,Z6749,Z2775,Z2775⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4060 u76 76) u86 86),Z7331,Z141⟩,⟨(R Z1102 u24 24),(R Z5009 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6042,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3094,Z6911,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z391 88),Z4366,Z7596,(R u88 Z391 88)⟩,⟨Z1366,(R Z5173 u106 106),Z1366,Z1366⟩,⟨Z2276,Z6290,Z2276,Z2276⟩,⟨(R u63 Z3242 63),(R Z7007 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4664 u106 106),(R Z7724 u116 116),(R u79 Z659 79)⟩,⟨Z1515,(R Z5465 u36 36),Z1515,Z1515⟩,⟨Z2541,Z6655,Z2541,Z2541⟩,⟨Z3488,Z7112,Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4856,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,(R (R Z5773 u36 36) u106 106),Z1808,Z1808⟩,⟨Z2859,Z6782,Z2859,Z2859⟩,⟨Z3729,Z7215,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7243,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z4891,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1886,Z5835,Z1886,Z1886⟩,⟨Z2965,(R Z6837 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z4146,(R Z7397 u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5044 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2140,Z6110,Z2140,Z2140⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z470,Z4494,(R Z7640 u116 116),Z470⟩,⟨Z1401,(R Z5349 u86 86),Z1401,Z1401⟩,⟨(R u38 Z2356 38),(R Z6442 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3291 127),Z7037,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z710,(R Z4736 u76 76),(R Z7757 u118 118),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5614 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,Z7136,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7264,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4919 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u38 Z1932 38),Z5862,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6877,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z284,(R Z4267 u86 86),Z7443,Z284⟩,⟨(R u26 Z1289 26),(R Z5087 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2156,(R Z6159 u116 116),Z2156,Z2156⟩,⟨Z3197,Z6971,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4552,Z7666,(R u79 Z550 79)⟩,⟨Z1478,(R Z5372 u86 86),Z1478,Z1478⟩,⟨(R u112 Z2493 112),Z6534,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3325,Z7057,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z4761 u106 106),Z7803,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5710 u36 36) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6733,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7163,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4006,Z7289,(R u1 Z101 1)⟩,⟨Z1075,(R Z4983 u76 76),Z1075,Z1075⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨(R u127 Z3062 127),Z6897,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4324,Z7573,(R u79 Z340 79)⟩,⟨(R u26 Z1305 26),(R Z5151 u36 36),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2238 u111 111),(R Z6222 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3226,(R Z6990 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4624 u106 106),Z7692,Z618⟩,⟨Z1503,(R Z5405 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6594 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),(R Z4806 u106 106),(R Z7841 u116 116),(R u79 Z751 79)⟩,⟨(R Z1762 u106 106),Z5750,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2820 63),Z6754,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3690,Z7189,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4074 u76 76),(R Z7341 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R (R (R Z5014 u36 36) u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,Z6059,Z2096,Z2096⟩,⟨Z3100,(R Z6915 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z406,Z4426,Z7618,Z406⟩,⟨Z1371,Z5178,Z1371,Z1371⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7012,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z679,Z4684,(R Z7728 u118 118),Z679⟩,⟨(R u26 Z1519 26),(R Z5472 u36 36),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7116 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4861 u36 36) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R Z5778 u36 36),Z1814,Z1814⟩,⟨(R u40 Z2876 40),Z6807,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3739,Z7222,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7227,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4867 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,(R Z5787 u36 36),Z1853,Z1853⟩,⟨(R u49 Z2921 49),Z6817,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4114 u76 76),Z7356,(R u84 Z179 84)⟩,⟨(R u88 Z1159 88),(R (R Z5020 u36 36) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,Z6083,Z2109,Z2109⟩,⟨Z3113,Z6921,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z426 1),Z4448,Z7626,(R u1 Z426 1)⟩,⟨Z1387,Z5190,Z1387,Z1387⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R Z7025 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,Z4704,Z7736,Z695⟩,⟨Z1542,Z5506,Z1542,Z1542⟩,⟨(R u49 Z2550 49),Z6687,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7123,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7249,(R u65 Z32 65)⟩,⟨(R u84 Z949 84),Z4903,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1919 u102 102),(R Z5841 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u26 Z2978 26),(R Z6846 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,Z7423,(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z5056 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R Z6944 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z481,Z4510,Z7647,Z481⟩,⟨Z1413,(R (R Z5356 u86 86) u106 106),Z1413,Z1413⟩,⟨Z2367,(R Z6482 u116 116),Z2367,Z2367⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7043,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z715,(R Z4743 u76 76),Z7762,Z715⟩,⟨(R Z1628 u24 24),(R Z5635 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7146,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7271,(R u65 Z66 65)⟩,⟨Z1032,(R (R Z4944 u76 76) u86 86),Z1032,Z1032⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5955,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4288 u86 86) u106 106),(R Z7481 u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1294 26),(R Z5128 u36 36),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2214,Z6170,Z2214,Z2214⟩,⟨Z3202,Z6977,Z3202,Z3202⟩⟩,⟨⟨(R Z562 u76 76),(R Z4570 u36 36),Z7678,(R Z562 u76 76)⟩,⟨Z1490,(R (R Z5380 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6551,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3357,(R Z7066 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z4786 u86 86),Z7811,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5716 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2750 u118 118),Z6740,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3633,Z7169,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,Z7296,(R u65 Z118 65)⟩,⟨Z1085,(R (R Z4992 u36 36) u76 76),Z1085,Z1085⟩,⟨(R (R Z2025 u104 104) u111 111),Z6026,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3079,Z6902,Z3079,Z3079⟩⟩,⟨⟨Z349,(R Z4342 u106 106),Z7578,Z349⟩,⟨(R u26 Z1311 26),(R Z5165 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2246,Z6231,Z2246,Z2246⟩,⟨(R u63 Z3233 63),Z6997,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R Z7703 u118 118),(R u79 Z645 79)⟩,⟨Z1508,(R Z5416 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2533 113),Z6611,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z7103,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),Z4838,(R Z7847 u116 116),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5765 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6762 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,Z7194,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,Z7234,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z4882,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5820 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2946 113),Z6824,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,(R Z4125 u86 86),Z7369,Z194⟩,⟨Z1171,(R Z5033 u76 76),Z1171,Z1171⟩,⟨(R Z2131 u106 106),(R Z6091 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3120,Z6928,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z441 65),Z4468,(R Z7632 u118 118),(R u65 Z441 65)⟩,⟨Z1392,(R Z5316 u86 86),Z1392,Z1392⟩,⟨(R Z2344 u111 111),Z6411,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7029 u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z703,Z4724,Z7744,Z703⟩,⟨(R (R Z1551 u86 86) u90 90),Z5600,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2577 113),Z6699,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3531,Z7127,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7254 u116 116),(R u1 Z37 1)⟩,⟨Z969,(R Z4909 u76 76),Z969,Z969⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5851 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2992,Z6858,Z2992,Z2992⟩⟩,⟨⟨Z247,Z4184,(R Z7431 u116 116),Z247⟩,⟨Z1273,(R Z5077 u86 86),Z1273,Z1273⟩,⟨Z2149,Z6146,Z2149,Z2149⟩,⟨(R u127 Z3164 127),Z6961,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4524,Z7651,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1438 84),(R (R Z5363 u36 36) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2384,Z6495,Z2384,Z2384⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7048,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z719,(R Z4748 u76 76),(R (R Z7766 u116 116) u118 118),Z719⟩,⟨(R u88 Z1643 88),Z5655,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6726,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3593,(R Z7150 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3934 u36 36),Z7282,(R u65 Z70 65)⟩,⟨Z1063,(R (R Z4951 u76 76) u86 86),Z1063,Z1063⟩,⟨(R u38 Z1941 38),Z5978,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3045 127),Z6889,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4302 u86 86),(R Z7487 u116 116),(R u15 Z309 15)⟩,⟨(R u26 Z1298 26),(R Z5141 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨Z3213,Z6981,Z3213,Z3213⟩⟩,⟨⟨Z580,(R Z4579 u36 36),(R Z7683 u118 118),Z580⟩,⟨Z1495,(R Z5395 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6562 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z7071,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4792 u86 86) u106 106),(R (R Z7815 u116 116) u118 118),(R u79 Z742 79)⟩,⟨(R u38 Z1729 38),Z5730,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2768,(R Z6746 u118 118),Z2768,Z2768⟩,⟨Z3642,Z7173,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,Z7322,(R u65 Z129 65)⟩,⟨Z1095,(R Z5004 u76 76),Z1095,Z1095⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6034,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3091,Z6907,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),Z4358,Z7587,(R u88 Z382 88)⟩,⟨Z1355,Z5170,Z1355,Z1355⟩,⟨(R (R Z2264 u36 36) u48 48),Z6254,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u63 Z3238 63),Z7001,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4656 u106 106),Z7718,(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),Z5443,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2537 113),(R Z6622 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,Z7107,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),Z4851,(R (R Z7852 u116 116) u118 118),(R u79 Z786 79)⟩,⟨Z1798,(R (R Z5769 u36 36) u106 106),Z1798,Z1798⟩,⟨(R u127 Z2850 127),Z6774,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,(R Z7199 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7238,(R u65 Z24 65)⟩,⟨Z917,(R Z4887 u106 106),Z917,Z917⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z6833,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4138,(R Z7393 u118 118),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2137,Z6099,Z2137,Z2137⟩,⟨Z3124,Z6933,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4486 u106 106),Z7637,(R u65 Z450 65)⟩,⟨(R u26 Z1397 26),(R Z5341 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2353 38),Z6426,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3269 63),(R (R Z7034 u116 116) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z707,Z4732,Z7754,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5607,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6707 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,Z7133,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7261,(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R (R Z4914 u76 76) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u38 Z1929 38),Z5856,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6873,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4262 u86 86),Z7439,(R u38 Z267 38)⟩,⟨(R Z1285 u90 90),(R Z5082 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,Z6154,Z2153,Z2153⟩,⟨Z3194,(R Z6968 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z4544,Z7663,(R u15 Z518 15)⟩,⟨Z1469,(R Z5368 u86 86),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6525 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7052,Z3320,Z3320⟩⟩,⟨⟨Z723,Z4757,Z7775,Z723⟩,⟨(R u88 Z1650 88),Z5686,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2706 49),Z6730,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7160 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3990,Z7286,(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),(R (R Z4959 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1949 38),Z5994,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z3056 127),Z6893,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4312 u86 86),Z7569,(R u79 Z331 79)⟩,⟨(R u26 Z1302 26),Z5147,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨Z3222,Z6987,Z3222,Z3222⟩⟩,⟨⟨Z587,(R Z4584 u36 36),(R Z7687 u118 118),Z587⟩,⟨Z1500,(R (R Z5400 u86 86) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6570,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,(R Z7080 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R Z4797 u86 86),Z7836,(R u79 Z747 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5736 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2806,Z6751,Z2806,Z2806⟩,⟨Z3649,Z7183,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z146,(R Z4062 u76 76),Z7332,Z146⟩,⟨Z1129,(R Z5010 u76 76),Z1129,Z1129⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6050,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3095,Z6912,Z3095,Z3095⟩⟩,⟨⟨(R u88 Z393 88),Z4368,Z7604,(R u88 Z393 88)⟩,⟨Z1367,(R Z5175 u106 106),Z1367,Z1367⟩,⟨(R u112 Z2285 112),Z6298,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3244 63),Z7008,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4668 u106 106),(R Z7725 u118 118),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5466 u36 36) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6659,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7113,Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4857,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,(R Z5774 u36 36),Z1809,Z1809⟩,⟨Z2860,Z6788,Z2860,Z2860⟩,⟨Z3733,Z7216,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,Z7244,(R u65 Z28 65)⟩,⟨(R Z939 u20 20),Z4892,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1911,Z5836,Z1911,Z1911⟩,⟨Z2966,Z6838,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),Z4148,Z7411,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5045 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2141,Z6118,Z2141,Z2141⟩,⟨(R u63 Z3128 63),Z6937,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4502,(R Z7641 u118 118),(R u26 Z471 26)⟩,⟨Z1404,(R Z5350 u86 86),Z1404,Z1404⟩,⟨(R u38 Z2357 38),(R Z6443 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3292 127),Z7038,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R Z4738 u76 76),Z7758,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5615 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6714,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,Z7137,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,Z7267,(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4920 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u38 Z1933 38),Z5872,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3018,(R Z6879 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),(R Z4270 u86 86),(R Z7451 u118 118),(R Z294 u86 86)⟩,⟨(R u26 Z1290 26),Z5099,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2158,(R Z6162 u118 118),Z2158,Z2158⟩,⟨Z3198,Z6972,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),(R Z4560 u36 36),Z7673,(R u79 Z551 79)⟩,⟨Z1479,(R (R Z5374 u36 36) u86 86),Z1479,Z1479⟩,⟨(R u112 Z2499 112),Z6535,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3326,Z7058,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),Z4762,Z7804,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5711 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6735,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R Z7164 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R (R Z7290 u116 116) u118 118),(R u1 Z104 1)⟩,⟨Z1081,(R (R Z4984 u76 76) u106 106),Z1081,Z1081⟩,⟨Z2016,(R Z6018 u116 116),Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R Z6898 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4326,Z7574,(R u79 Z341 79)⟩,⟨(R u26 Z1306 26),(R Z5152 u36 36),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2240 u111 111),(R Z6223 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3227 u118 118),Z6991,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,Z7693,(R u15 Z621 15)⟩,⟨Z1504,(R Z5406 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R Z6595 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),Z4827,(R Z7842 u118 118),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5752,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),Z6755,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3691,Z7190,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4078 u76 76),Z7343,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5015 u36 36) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,Z6062,Z2104,Z2104⟩,⟨Z3101,Z6916,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),Z4428,(R Z7621 u118 118),(R u1 Z411 1)⟩,⟨Z1375,Z5180,Z1375,Z1375⟩,⟨Z2318,Z6318,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7013 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4688,Z7729,Z688⟩,⟨Z1520,(R Z5481 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z6671,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z7117,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4862 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5780 u36 36),Z1815,Z1815⟩,⟨(R Z2881 u24 24),Z6808,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3756,Z7223,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7228,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1859,(R Z5788 u36 36),Z1859,Z1859⟩,⟨(R u49 Z2932 49),Z6818,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4116 u76 76),Z7357,(R u84 Z183 84)⟩,⟨(R u88 Z1161 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,Z6086,Z2121,Z2121⟩,⟨Z3116,Z6922,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),Z4452,Z7629,(R u65 Z434 65)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2338,Z6406,Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z7026,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,Z4706,Z7740,Z696⟩,⟨(R (R Z1547 u86 86) u90 90),Z5508,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),(R Z6690 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7124,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7251,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R (R Z4905 u76 76) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u102 102),(R Z5842 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u26 Z2981 26),Z6847,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4178,Z7424,(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R Z5073 u86 86),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2146,Z6131,Z2146,Z2146⟩,⟨(R u127 Z3154 127),Z6945,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4512,Z7648,(R (R Z506 u76 76) u90 90)⟩,⟨(R u84 Z1425 84),(R Z5360 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u38 Z2368 38),(R Z6486 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3297 127),Z7044,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z716,(R (R Z4744 u76 76) u106 106),(R Z7763 u116 116),Z716⟩,⟨Z1629,(R Z5637 u106 106),Z1629,Z1629⟩,⟨(R Z2645 u116 116),Z6720,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3579,Z7147,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,Z7278,(R u65 Z67 65)⟩,⟨Z1038,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1038,Z1038⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5958,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u63 Z3031 63),Z6885,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4290 u86 86),(R Z7484 u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1295 26),(R Z5131 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨Z3203,Z6978,Z3203,Z3203⟩⟩,⟨⟨Z573,(R Z4572 u36 36),(R Z7679 u116 116),Z573⟩,⟨Z1491,(R (R Z5381 u36 36) u86 86),Z1491,Z1491⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6555,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z737 15),(R Z4788 u86 86),(R Z7812 u116 116),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2756 38),Z6742,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3637,(R (R Z7170 u116 116) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R Z7305 u118 118),(R u65 Z126 65)⟩,⟨Z1086,(R (R Z4995 u76 76) u106 106),Z1086,Z1086⟩,⟨(R (R Z2027 u104 104) u111 111),Z6027,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3085,Z6904,Z3085,Z3085⟩⟩,⟨⟨Z353,(R Z4344 u106 106),Z7583,Z353⟩,⟨(R u26 Z1314 26),Z5166,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2252,Z6242,Z2252,Z2252⟩,⟨(R u63 Z3234 63),(R Z6998 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4646,Z7708,(R u79 Z646 79)⟩,⟨Z1509,(R Z5417 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7104 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z4842 u106 106),(R Z7848 u118 118),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R Z5766 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),Z6763,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,Z7196,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7235 u116 116),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z4883 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5822 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2947 113),(R Z6827 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4126 u86 86),(R Z7375 u118 118),(R u1 Z199 1)⟩,⟨Z1181,(R Z5034 u76 76),Z1181,Z1181⟩,⟨(R Z2133 u106 106),(R Z6094 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3121 u116 116),(R Z6929 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4470,Z7633,(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5317 u36 36) u86 86),Z1393,Z1393⟩,⟨(R Z2345 u111 111),Z6414,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3265 63),Z7030,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4726,(R Z7745 u116 116),Z704⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5601 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z6702 u116 116) u118 118),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3533,Z7129,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7255 u118 118),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4910 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5852 u106 106),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z3002,(R Z6861 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z261,Z4186,(R Z7432 u118 118),Z261⟩,⟨Z1274,(R (R Z5078 u36 36) u86 86),Z1274,Z1274⟩,⟨Z2150,Z6147,Z2150,Z2150⟩,⟨(R u127 Z3166 127),Z6963,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4528 u106 106),Z7655,(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5365 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2390 112),Z6503,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨Z720,(R Z4749 u76 76),(R Z7767 u116 116),Z720⟩,⟨(R u88 Z1646 88),(R Z5656 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6727,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3595,Z7151,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u76 76),Z7283,(R u65 Z71 65)⟩,⟨Z1064,(R Z4953 u76 76),Z1064,Z1064⟩,⟨(R u38 Z1942 38),Z5982,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3049 127),Z6890,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4306 u86 86),(R Z7488 u118 118),(R u15 Z317 15)⟩,⟨(R u26 Z1299 26),Z5142,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨Z3215,Z6982,Z3215,Z3215⟩⟩,⟨⟨Z581,(R Z4580 u36 36),Z7684,Z581⟩,⟨Z1496,(R Z5396 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R Z6563 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z7077,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R Z4793 u86 86),(R Z7816 u116 116),(R u79 Z743 79)⟩,⟨(R u38 Z1730 38),Z5731,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u38 Z2769 38),Z6747,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,Z7327,(R u65 Z130 65)⟩,⟨Z1096,(R (R Z5005 u76 76) u106 106),Z1096,Z1096⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6035,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3092,Z6908,Z3092,Z3092⟩⟩,⟨⟨(R u88 Z385 88),Z4362,Z7592,(R u88 Z385 88)⟩,⟨Z1362,Z5171,Z1362,Z1362⟩,⟨(R u112 Z2273 112),Z6278,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3239 63),Z7005,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4661 u106 106),(R Z7721 u118 118),(R u79 Z657 79)⟩,⟨(R u26 Z1513 26),(R Z5447 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2538 113),(R Z6623 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,Z7108,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z787 79),(R Z4852 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1799,(R (R Z5771 u36 36) u106 106),Z1799,Z1799⟩,⟨(R u127 Z2852 127),(R Z6777 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,(R Z7200 u118 118),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,Z7239,(R u65 Z25 65)⟩,⟨Z934,(R Z4888 u106 106),Z934,Z934⟩,⟨(R u38 Z1873 38),Z5830,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2956 113),Z6834,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4140,Z7394,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2138,Z6102,Z2138,Z2138⟩,⟨(R u63 Z3125 63),Z6934,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4488 u106 106),Z7638,(R u65 Z452 65)⟩,⟨(R u26 Z1398 26),(R (R Z5342 u36 36) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2354,Z6434,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7035 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4733 u76 76),Z7755,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5611 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6710 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,(R Z7134 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7262 u116 116),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4915 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u38 Z1930 38),Z5860,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6874,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z268,(R Z4263 u86 86),(R Z7441 u116 116),Z268⟩,⟨(R Z1286 u90 90),(R Z5085 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,Z6155,Z2154,Z2154⟩,⟨Z3195,(R Z6969 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4548,(R Z7664 u116 116),(R u15 Z519 15)⟩,⟨Z1470,(R Z5370 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6526 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z7053,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z726 15),(R Z4758 u36 36),(R Z7792 u118 118),(R u15 Z726 15)⟩,⟨Z1655,(R Z5690 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6731,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7161 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R Z7287 u116 116),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z4980 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u127 Z3057 127),Z6895,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4318,Z7570,(R u79 Z334 79)⟩,⟨(R u26 Z1303 26),(R Z5149 u36 36),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2236 u111 111),Z6218,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3224 u118 118),Z6988,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z588,(R Z4586 u36 36),Z7689,Z588⟩,⟨(R u26 Z1501 26),(R (R Z5401 u86 86) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),(R Z6590 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7081,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4798 u86 86),(R Z7838 u118 118),(R u79 Z748 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5737 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 Z2814 63),Z6752,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7185 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z152,(R Z4070 u76 76),Z7333,Z152⟩,⟨Z1141,(R Z5011 u76 76),Z1141,Z1141⟩,⟨Z2083,Z6051,Z2083,Z2083⟩,⟨Z3096,Z6913,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z396 88),Z4422,(R Z7610 u118 118),(R u88 Z396 88)⟩,⟨Z1369,(R Z5176 u106 106),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u106 106),Z6302,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3247 63),Z7010,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4672 u106 106),Z7726,Z669⟩,⟨(R u26 Z1517 26),(R Z5470 u36 36),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2543 49),(R Z6663 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,Z7114,Z3491,Z3491⟩⟩,⟨⟨Z811,Z4858,Z811,Z811⟩,⟨Z1812,(R Z5776 u36 36),Z1812,Z1812⟩,⟨(R u40 Z2865 40),(R Z6791 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3735,Z7217,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7245 u116 116),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z4893,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,Z5837,Z1912,Z1912⟩,⟨Z2968,Z6842,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z227 65),(R Z4152 u36 36),Z7412,(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z5048 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2142,Z6122,Z2142,Z2142⟩,⟨(R u63 Z3140 63),Z6941,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4504,Z7642,Z472⟩,⟨(R u26 Z1406 26),(R Z5352 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2358,Z6446,Z2358,Z2358⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7040,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z712,(R Z4739 u76 76),Z7759,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5616 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6715,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7139,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,Z7268,(R u65 Z62 65)⟩,⟨Z1023,(R (R Z4939 u76 76) u86 86),Z1023,Z1023⟩,⟨(R u38 Z1934 38),Z5915,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3019 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4274 u36 36) u86 86),(R Z7459 u118 118),(R Z295 u102 102)⟩,⟨(R u26 Z1291 26),Z5116,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2189,(R Z6163 u118 118),Z2189,Z2189⟩,⟨Z3199,Z6973,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4561 u36 36) u106 106),Z7674,(R u79 Z555 79)⟩,⟨Z1480,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1480,Z1480⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6538,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3328,Z7062,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4765,(R Z7806 u118 118),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5712 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R Z7165 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u36 36),(R Z7291 u116 116),(R u65 Z115 65)⟩,⟨Z1082,(R Z4988 u76 76),Z1082,Z1082⟩,⟨Z2019,(R Z6019 u116 116),Z2019,Z2019⟩,⟨Z3068,(R Z6899 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4330 u36 36),(R Z7575 u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1307 26),(R Z5154 u36 36),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2241 u111 111),(R Z6226 u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3228 u118 118),Z6993,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4630,(R Z7694 u116 116),(R u15 Z622 15)⟩,⟨(R u26 Z1505 26),(R Z5409 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2530 113),Z6598,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4831 u106 106),(R Z7844 u118 118),(R (R u79 Z757 79) u111 111)⟩,⟨Z1765,(R (R Z5761 u36 36) u106 106),Z1765,Z1765⟩,⟨(R u127 Z2834 127),Z6759,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7191,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4080 u76 76),Z7348,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5016 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,Z6063,Z2105,Z2105⟩,⟨Z3107,Z6917,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z414 1),(R Z4432 u36 36),Z7622,(R u1 Z414 1)⟩,⟨Z1381,Z5181,Z1381,Z1381⟩,⟨Z2319,(R Z6338 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7014 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z4692,(R (R Z7730 u116 116) u118 118),Z692⟩,⟨Z1529,(R Z5488 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z6675,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,Z7118,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5781 u36 36),Z1817,Z1817⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6813,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3763,(R Z7224 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7230,(R u1 Z18 1)⟩,⟨Z864,Z4878,Z864,Z864⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5817 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4118 u76 76),(R Z7360 u118 118),(R u84 Z186 84)⟩,⟨(R u88 Z1162 88),(R Z5030 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z6087,Z2122,Z2122⟩,⟨(R Z3118 u116 116),Z6923,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4458,(R (R Z7630 u116 116) u118 118),(R u65 Z437 65)⟩,⟨Z1389,(R Z5314 u86 86),Z1389,Z1389⟩,⟨(R Z2342 u111 111),Z6407,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3259 127),Z7027,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,Z4708,Z7742,Z697⟩,⟨(R (R Z1548 u86 86) u90 90),Z5596,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z6691 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3527,(R Z7125 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7252,Z35⟩,⟨(R u84 Z951 84),(R Z4906 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1922 u102 102),(R Z5844 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u26 Z2983 26),Z6851,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,Z7429,(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),(R Z5075 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2147,Z6138,Z2147,Z2147⟩,⟨(R u127 Z3162 127),Z6959,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4514 u36 36),(R Z7649 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1427,(R Z5361 u86 86),Z1427,Z1427⟩,⟨(R u112 Z2377 112),(R Z6487 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7045,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z717,(R Z4745 u76 76),(R Z7764 u118 118),Z717⟩,⟨(R Z1630 u24 24),Z5650,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2668 u36 36),Z6721,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3589,Z7148,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,Z7279,(R u65 Z68 65)⟩,⟨Z1046,(R (R Z4949 u76 76) u86 86),Z1046,Z1046⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5962,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u63 Z3035 63),Z6886,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z300,(R Z4294 u86 86),Z7485,Z300⟩,⟨(R u26 Z1296 26),Z5137,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2218,Z6186,Z2218,Z2218⟩,⟨Z3209,(R Z6979 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z576,(R Z4577 u36 36),(R Z7680 u118 118),Z576⟩,⟨Z1492,(R (R Z5390 u86 86) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z6558 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4789 u36 36) u86 86),(R Z7813 u118 118),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5726,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2762,Z6743,Z2762,Z2762⟩,⟨Z3639,(R Z7171 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,Z7320,(R u65 Z127 65)⟩,⟨Z1093,(R Z4999 u76 76),Z1093,Z1093⟩,⟨(R (R Z2028 u104 104) u111 111),Z6030,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3086,Z6905,Z3086,Z3086⟩⟩,⟨⟨(R u40 Z366 40),Z4346,(R Z7585 u116 116),(R u40 Z366 40)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2258,Z6246,Z2258,Z2258⟩,⟨(R u63 Z3235 63),(R Z6999 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R Z7710 u118 118),(R u79 Z647 79)⟩,⟨Z1510,Z5431,Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R Z6618 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7105 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),Z4848,(R (R Z7849 u116 116) u118 118),(R u15 Z764 15)⟩,⟨Z1796,(R Z5767 u36 36),Z1796,Z1796⟩,⟨(R u127 Z2847 127),Z6766,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7197,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7236 u118 118),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R Z4884 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5823,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),Z6829,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4127 u86 86),Z7387,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5035 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6095 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3122 u116 116),(R Z6930 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4476 u36 36),Z7634,(R u65 Z447 65)⟩,⟨Z1394,(R Z5324 u86 86),Z1394,Z1394⟩,⟨(R Z2347 u111 111),Z6418,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3266 63),(R Z7031 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,Z4728,(R Z7746 u118 118),Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5605,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z6703 u116 116) u118 118),Z2594,Z2594⟩,⟨Z3536,Z7131,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7256,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4911 u36 36) u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5854,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z3012 u106 106),Z6862,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4188,Z7433,(R u38 Z262 38)⟩,⟨(R Z1282 u90 90),(R Z5080 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨Z3175,Z6965,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4532,(R Z7658 u118 118),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R (R Z5366 u86 86) u106 106),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z6515,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3318,(R Z7050 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z721,(R Z4750 u76 76),(R Z7768 u118 118),Z721⟩,⟨(R u88 Z1647 88),Z5662,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6728 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3596,Z7158,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3978,(R Z7284 u116 116),Z87⟩,⟨Z1065,(R Z4954 u76 76),Z1065,Z1065⟩,⟨(R u38 Z1943 38),Z5986,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3050 127),Z6891,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4308 u86 86),Z7567,(R u15 Z320 15)⟩,⟨(R u26 Z1300 26),Z5145,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2225,Z6203,Z2225,Z2225⟩,⟨Z3216,Z6983,Z3216,Z3216⟩⟩,⟨⟨Z582,(R Z4581 u36 36),(R (R Z7685 u116 116) u118 118),Z582⟩,⟨Z1497,(R (R Z5397 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2522 49),Z6566,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3420,Z7078,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R Z4794 u86 86),(R Z7817 u118 118),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R Z5732 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u38 Z2773 38),Z6748,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3645,Z7178,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4058 u76 76) u86 86),(R Z7330 u118 118),Z139⟩,⟨(R Z1100 u24 24),(R Z5006 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2040 40),Z6038,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3093,Z6909,Z3093,Z3093⟩⟩,⟨⟨Z390,Z4364,(R Z7594 u116 116),Z390⟩,⟨Z1364,(R Z5172 u106 106),Z1364,Z1364⟩,⟨(R u112 Z2274 112),(R Z6287 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3241 63),(R Z7006 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4663 u106 106),Z7722,(R u79 Z658 79)⟩,⟨Z1514,(R Z5457 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6627,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z7110,Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4853,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1800,(R (R Z5772 u36 36) u106 106),Z1800,Z1800⟩,⟨Z2855,Z6781,Z2855,Z2855⟩,⟨Z3725,Z7201,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,Z7240,(R u65 Z26 65)⟩,⟨Z935,Z4889,Z935,Z935⟩,⟨(R u38 Z1874 38),Z5831,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2958 113),Z6835,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4142,(R Z7396 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5042 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2139,Z6106,Z2139,Z2139⟩,⟨(R u63 Z3126 63),Z6935,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4490,Z7639,Z459⟩,⟨Z1400,(R (R Z5345 u86 86) u106 106),Z1400,Z1400⟩,⟨Z2355,(R Z6438 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z7036 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,(R (R Z4735 u76 76) u86 86),(R Z7756 u116 116),Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5612 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6711 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7135 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7263 u118 118),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4918 u76 76),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u38 Z1931 38),Z5861,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6876 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z275,(R Z4266 u86 86),(R Z7442 u118 118),Z275⟩,⟨Z1287,(R Z5086 u86 86),Z1287,Z1287⟩,⟨Z2155,(R Z6158 u116 116),Z2155,Z2155⟩,⟨Z3196,Z6970,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R Z7665 u118 118),(R u15 Z531 15)⟩,⟨Z1471,(R Z5371 u86 86),Z1471,Z1471⟩,⟨(R u112 Z2492 112),(R Z6527 u118 118),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3324,Z7055,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),Z4760,Z7793,(R u15 Z727 15)⟩,⟨Z1659,(R Z5709 u36 36),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6732,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z7162,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R Z7288 u118 118),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R (R Z4981 u36 36) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1978 40),Z6006,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3061 127),Z6896,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,Z7572,(R u79 Z335 79)⟩,⟨(R u26 Z1304 26),(R (R Z5150 u36 36) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2237 u111 111),Z6219,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3225 u118 118),(R Z6989 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z590,(R Z4588 u36 36),Z7691,Z590⟩,⟨Z1502,(R (R Z5402 u86 86) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2527 113),(R Z6591 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R Z4803 u36 36),Z7839,(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),Z5738,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2815 63),Z6753,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3677,(R Z7186 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4072 u76 76),Z7338,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z5013 u36 36) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,Z6058,Z2084,Z2084⟩,⟨Z3097,(R Z6914 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R Z401 u104 104),Z4423,Z7611,(R Z401 u104 104)⟩,⟨Z1370,(R Z5177 u106 106),Z1370,Z1370⟩,⟨Z2295,Z6307,Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z7011,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4676,(R Z7727 u116 116),Z671⟩,⟨(R u26 Z1518 26),(R Z5471 u36 36),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2544 49),(R Z6667 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z7115 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5777 u36 36),Z1813,Z1813⟩,⟨(R u40 Z2871 40),Z6792,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3737,Z7218,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7246 u118 118),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),Z4901,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1917,(R Z5838 u106 106),Z1917,Z1917⟩,⟨(R u26 Z2972 26),Z6843,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4160,(R Z7421 u118 118),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5054 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2143,Z6126,Z2143,Z2143⟩,⟨(R u127 Z3151 127),Z6942,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4506,Z7644,(R u26 Z475 26)⟩,⟨(R u26 Z1407 26),(R (R Z5353 u36 36) u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u38 Z2365 38),Z6454,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3294 127),Z7041,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z713,(R Z4740 u76 76),(R Z7760 u116 116),Z713⟩,⟨Z1606,Z5627,Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6716,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7143 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7269 u116 116),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z4941 u76 76) u86 86),Z1025,Z1025⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5947 u118 118),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u63 Z3023 63),(R Z6882 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4276 u36 36) u86 86),(R Z7466 u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1292 26),(R Z5120 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4564 u36 36) u106 106),(R Z7676 u118 118),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5376 u36 36) u86 86),Z1481,Z1481⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6539,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3351,Z7063,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),Z4766,Z7807,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5714 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z7166,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u106 106),(R Z7292 u118 118),(R u65 Z116 65)⟩,⟨Z1083,(R Z4989 u76 76),Z1083,Z1083⟩,⟨Z2022,(R Z6022 u118 118),Z2022,Z2022⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4332 u36 36),(R Z7576 u118 118),(R u79 Z344 79)⟩,⟨(R u26 Z1308 26),(R Z5155 u36 36),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2242,(R Z6227 u118 118),Z2242,Z2242⟩,⟨(R Z3229 u118 118),Z6995,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4640,(R Z7695 u118 118),(R u15 Z630 15)⟩,⟨(R u26 Z1506 26),(R Z5410 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),Z6599,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),Z4836,Z7845,(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R Z5762 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),Z6760,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7192,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4084 u36 36) u76 76),(R Z7351 u118 118),(R u84 Z173 84)⟩,⟨(R u88 Z1156 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z6070,Z2107,Z2107⟩,⟨Z3109,Z6919,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z415 1),Z4440,(R Z7624 u116 116),(R u1 Z415 1)⟩,⟨Z1382,Z5182,Z1382,Z1382⟩,⟨Z2326,(R Z6342 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z7015,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,Z4698,(R Z7731 u116 116),Z693⟩,⟨Z1530,(R Z5491 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2548 49),(R Z6679 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4865 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1846,(R Z5782 u36 36),Z1846,Z1846⟩,⟨Z2912,(R Z6815 u116 116),Z2912,Z2912⟩,⟨Z3765,(R Z7225 u118 118),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34069 ok34069)
